"""Does this statement already exist? The lemma store of a Lake checkout and its dependencies.

`index` stream-scans the built `.olean` files (no import, no elaboration) into the checkout's catalog,
rescanning only the modules rebuilt since the last index. `lookup` elaborates a statement in a warm session
worker, takes its normalized key (`NormStmtExpr`: binder names, universe names, implicit versus explicit
binders and `>`/`≥`/`≠` versus `<`/`≤`/`¬ =` do not matter; binder order does) and lists every theorem with
that key; `--algebraic` adds those that say the same up to ring arithmetic and the order of variables and
hypotheses (`AlgebraKey`), checked by Lean; `--name` searches names instead. `dups` lists the theorems
of some modules whose statement is already proved elsewhere.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import subprocess
import sys
import tempfile
import time
from collections.abc import Callable
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from typing import Any

from .catalog import Catalog, CatalogRow, ModuleFile
from .session import _rpc, default_session_dir, ensure_daemon
from .toolchain import (
    CACHE_ROOT,
    LIBRARY_PATH_VAR,
    compile_module,
    dependency_dir,
    dependency_dirs,
    file_imports,
    find_checkout,
    toolchain_sysroot,
)

SCAN_DIR = Path(__file__).resolve().parent / "scan"
KEY_MODULES = (SCAN_DIR / "NormScan.lean", SCAN_DIR / "AlgebraValue.lean")


def lean_tool_env(sysroot: Path, lean_path: list[str] | None = None) -> dict[str, str]:
    lib = str(sysroot / "lib" / "lean")
    return {**os.environ, "LEAN_SYSROOT": str(sysroot), "LEAN_PATH": ":".join([*(lean_path or []), lib]),
            LIBRARY_PATH_VAR: lib}


def scan_binary(sysroot: Path) -> Path:
    """`scan/Scan.lean` linked with the keys' modules, built once per toolchain and source."""
    main_src = (SCAN_DIR / "Scan.lean").read_text(encoding="utf-8")
    h = hashlib.sha256(str(sysroot).encode())
    for mod, src in [*((m.stem, m.read_text(encoding="utf-8")) for m in KEY_MODULES), ("Main", main_src)]:
        h.update(f"\0{mod}\0{src}".encode())
    out = CACHE_ROOT / "bin" / f"scan-{h.hexdigest()[:16]}"
    exe = out / "leanboost-scan"
    if exe.is_file():
        return exe
    out.mkdir(parents=True, exist_ok=True)
    bin_dir, env = sysroot / "bin", lean_tool_env(sysroot, [str(out)])
    objects = [compile_module(sysroot, m, out, env) for m in KEY_MODULES]
    (out / "Main.lean").write_text(main_src, encoding="utf-8")
    subprocess.run([bin_dir / "lean", "-c", "Main.c", "Main.lean"], cwd=out, env=env, check=True)
    subprocess.run([bin_dir / "leanc", "-O2", *objects, "Main.c", "-o", "leanboost-scan.tmp", "-lleanshared",
                    f"-Wl,-rpath,{sysroot / 'lib' / 'lean'}"], cwd=out, env=env, check=True)
    os.replace(out / "leanboost-scan.tmp", exe)
    return exe


def package_name(checkout: Path) -> str:
    toml = checkout / "lakefile.toml"
    if toml.is_file() and (m := re.search(r'^name\s*=\s*"([^"]+)"', toml.read_text(), re.MULTILINE)):
        return m.group(1)
    lean = checkout / "lakefile.lean"
    if lean.is_file() and (m := re.search(r"^package\s+«?([^\s»]+)»?", lean.read_text(), re.MULTILINE)):
        return m.group(1)
    return checkout.name


def store_path(checkout: Path) -> Path:
    return checkout / ".lake" / "leanboost" / "lemmas.sqlite"


def open_catalog(checkout: Path) -> Catalog:
    return Catalog(store_path(checkout), home_package=package_name(checkout))


def _built(package: str, lib: Path) -> list[ModuleFile]:
    out = []
    for dirpath, _, names in os.walk(lib, followlinks=True):
        for name in names:
            if name.endswith(".olean"):
                path = Path(dirpath) / name
                module = ".".join(path.relative_to(lib).with_suffix("").parts)
                out.append(ModuleFile(module, package, path))
    return out


# The toolchain's own libraries whose theorems a proof can use.
TOOLCHAIN_ROOTS = ("Init", "Std", "Lean")


def _lean_build(olean: Path) -> bytes:
    """What Lean compares before it reads an `.olean`: the format version, the Lean version and its commit."""
    with olean.open("rb") as f:
        header = f.read(80)
    return header[5:6] + header[7:]  # after `olean`; byte 6 holds flags


def built_modules(checkout: Path, *, dependencies: bool = True) -> list[ModuleFile]:
    """Every module with a built `.olean`: the checkout's own, each Lake dependency's, then the toolchain's."""
    mods = _built(package_name(checkout), checkout / ".lake" / "build" / "lib" / "lean")
    if dependencies:
        for name, pkg in dependency_dirs(checkout):
            mods += _built(name, pkg / ".lake" / "build" / "lib" / "lean")
        core = toolchain_sysroot(checkout) / "lib" / "lean"
        mods += [m for m in _built("lean4", core) if m.module.split(".")[0] in TOOLCHAIN_ROOTS]
    return mods


def scan(sysroot: Path, modules: list[ModuleFile], jobs: int | None = None) -> list[CatalogRow]:
    """Stream-scan the modules' `.olean` parts (public, server, private), many modules in several processes."""
    if not modules:
        return []
    scan_binary(sysroot)  # built once, before they need it
    jobs = min(jobs or max(1, min(8, (os.cpu_count() or 1) // 2)), (len(modules) + 99) // 100)
    with ThreadPoolExecutor(jobs) as pool:
        return [r for rows in pool.map(lambda i: _scan(sysroot, modules[i::jobs]), range(jobs)) for r in rows]


def _scan(sysroot: Path, modules: list[ModuleFile]) -> list[CatalogRow]:
    def parts(m: ModuleFile) -> list[str]:
        server, private = Path(f"{m.olean}.server"), Path(f"{m.olean}.private")
        return [str(server), str(private)] if server.is_file() else ["", ""]

    manifest = ["\t".join([m.module, m.package, str(m.olean), *parts(m)]) for m in modules]
    with tempfile.TemporaryDirectory(prefix="leanboost-scan-") as tmp:
        mpath, tpath, spath = (Path(tmp) / n for n in ("manifest.tsv", "thms.tsv", "stats.tsv"))
        mpath.write_text("\n".join(manifest) + "\n")
        proc = subprocess.run([scan_binary(sysroot), "stream-scan", mpath, tpath, spath], env=lean_tool_env(sysroot),
                              capture_output=True, text=True, check=False)
        if proc.returncode != 0 or " errors=0 " not in proc.stderr:
            raise RuntimeError(f"stream-scan failed: {proc.stderr.strip()[-2000:]}")
        with tpath.open(encoding="utf-8") as f:
            return [CatalogRow.from_scan_line(line) for line in f]


def index(checkout: Path, *, dependencies: bool = True) -> dict[str, Any]:
    """Bring the checkout's catalog up to date with what is built now.

    After a toolchain bump, the `.olean` of a module Lake has not rebuilt yet is still there, and Lean refuses to
    read it. Such a module keeps the theorems it had in the catalog, if any, until it is rebuilt."""
    t0 = time.monotonic()
    catalog = open_catalog(checkout)
    try:
        built = built_modules(checkout, dependencies=dependencies)
        changed = catalog.stale(built)
        sysroot = toolchain_sysroot(checkout)
        current = _lean_build(sysroot / "lib" / "lean" / "Init.olean")
        stale = [m for m in changed if _lean_build(m.olean) == current]
        rows = scan(sysroot, stale)
        catalog.replace_modules(stale, rows)
        gone = catalog.modules() - {m.module for m in built} if dependencies else set()
        catalog.drop_modules(gone)
        return {"built": len(built), "scanned": len(stale), "other_lean": len(changed) - len(stale), "theorems_scanned": len(rows), "dropped": len(gone),
                **catalog.counts(), "seconds": round(time.monotonic() - t0, 1), "store": str(catalog.db_path)}
    finally:
        catalog.close()


def statement_key(checkout: Path, statement: str, imports: tuple[str, ...], opens: tuple[str, ...], *,
                  file_path: Path | None, timeout: float, candidates: list[str] | None = None) -> dict[str, Any]:
    """The statement's key, from the checkout's session daemon (started if needed). With `candidates`, also its
    algebra key, and whether each of these theorems proves it."""
    sock = ensure_daemon(default_session_dir(checkout), checkout)
    req: dict[str, Any] = {"op": "statement_key", "statement": statement, "imports": list(imports),
                           "opens": list(opens), "timeout": timeout}
    if file_path is not None:
        req["file_path"] = str(file_path.resolve())
    if candidates is not None:
        req["candidates"] = candidates
    return _rpc(sock, req, timeout + 120)


def duplicates(catalog: Catalog, modules: list[str]) -> list[dict[str, Any]]:
    """Each usable theorem of `modules` whose statement another usable theorem elsewhere already has."""
    out = []
    for m in modules:
        for r in catalog.in_module(m):
            if r["kind"] == "aux":
                continue
            others = [o for o in catalog.by_keys([r["norm_key"]])
                      if o["kind"] != "aux" and (o["module"], o["decl_name"]) != (r["module"], r["decl_name"])]
            if others:
                out.append({**r, "same_statement": others})
    return out


def describe(row: dict[str, Any]) -> str:
    tags = {"priv": ["private"], "aux": ["internal"]}.get(row["kind"], [])
    if not row["exported"]:
        tags.append("not exported")
    return f"{row['source_pkg']}\t{row['decl_name']}\t{row['module']}" + (f"\t[{', '.join(tags)}]" if tags else "")


def _checkout(args: argparse.Namespace) -> Path:
    start = args.checkout or (Path(args.file).resolve().parent if getattr(args, "file", None) else Path.cwd())
    found = find_checkout(Path(start).resolve())
    if found is None:
        raise SystemExit("leanboost-lemmas: not inside a built Lake checkout (no lean-toolchain and .lake); "
                         "pass --checkout DIR")
    return found


def cmd_index(args: argparse.Namespace) -> int:
    report = index(_checkout(args), dependencies=not args.own)
    if args.json:
        print(json.dumps(report))
    else:
        print(f"{report['modules']} modules, {report['theorems']} theorems in {report['store']}; rescanned "
              f"{report['scanned']} of {report['built']} built modules ({report['theorems_scanned']} theorems) "
              f"in {report['seconds']} s" + (f"; dropped {report['dropped']} no longer built" if report["dropped"] else "")
              + (f"; left out {report['other_lean']} built by another Lean version" if report["other_lean"] else ""))
    return 0


def _merged(per_catalog: list[list[dict[str, Any]]]) -> list[dict[str, Any]]:
    """The checkout's rows, then each extra catalog's rows for declarations not listed yet."""
    seen: set[str] = set()
    out = []
    for rows in per_catalog:
        for r in rows:
            if r["decl_name"] not in seen:
                seen.add(r["decl_name"])
                out.append(r)
    return out


def cmd_lookup(args: argparse.Namespace) -> int:
    checkout = _checkout(args)
    if missing := [str(p) for p in args.catalogs if not p.is_file()]:
        print(f"leanboost-lemmas lookup: no catalog at {', '.join(missing)}", file=sys.stderr)
        return 2
    home = package_name(checkout)
    catalogs = [open_catalog(checkout), *(Catalog(p, home_package=home, read_only=True) for p in args.catalogs)]
    if all(c.empty() for c in catalogs):
        print("leanboost-lemmas: the catalog is empty; run `leanboost-lemmas index` first", file=sys.stderr)
        return 2
    if args.name is not None:
        found = [c.by_name(args.name, args.limit) for c in catalogs]
        rows = _merged(found)[: args.limit]
        more = sum(f[0]["total"] - len(f) for f in found if f)
        if args.json:
            print(json.dumps({"name": args.name, "total": len(rows) + more, "matches": rows}))
            return 0 if rows else 1
        for r in rows:
            print(describe(r))
        if more:
            print(f"(up to {more} more; --limit raises the cap)")
        return 0 if rows else 1
    if not args.statement:
        print("leanboost-lemmas lookup: give a STATEMENT or --name", file=sys.stderr)
        return 2
    file_path = Path(args.file) if args.file else None
    default = ("Mathlib",) if dependency_dir(checkout, "mathlib") else ("Init",)
    imports = (*(file_imports(file_path) if file_path else ()), *args.imports) or default
    if args.algebraic and not catalogs[0].has_algebra_keys():
        print("leanboost-lemmas: the catalog has no algebra keys yet; run `leanboost-lemmas index` first",
              file=sys.stderr)
        return 2

    def ask(candidates: list[str] | None) -> dict[str, Any]:
        more = {} if candidates is None else {"candidates": candidates}
        return statement_key(checkout, args.statement, imports, tuple(args.opens), file_path=file_path,
                             timeout=args.timeout, **more)

    t = time.monotonic()
    try:
        key = ask([] if args.algebraic else None)
    except ConnectionError as exc:
        print(json.dumps({"ok": False, "error": str(exc)}) if args.json else f"leanboost-lemmas lookup: {exc}", file=sys.stderr)
        return 3
    if not key.get("ok"):
        print(json.dumps(key) if args.json else f"leanboost-lemmas lookup: {key.get('error')}")
        return 2
    wall = time.monotonic() - t
    keys = key.get("norm_keys_any_level_order") or [key["norm_key"]]
    rows = _merged([c.by_keys(keys) for c in catalogs])
    shown = [r for r in rows if args.all or r["kind"] != "aux"]
    algebraic = _algebraic(args, key, catalogs, {r["decl_name"] for r in rows}, ask) if args.algebraic else {}
    if args.json:
        print(json.dumps({**key, "wall_ms": round(wall * 1000, 1), "matches": shown, **algebraic}))
        return 0 if shown or _any_proof(algebraic) else 1
    print(f"key {key['norm_key']}, elaborated in {wall:.2f} s: {len(shown)} match(es)")
    for r in shown:
        reordered = "\t[universe parameters in another order]" if r["norm_key"] != key["norm_key"] else ""
        print(describe(r) + reordered)
    if hidden := len(rows) - len(shown):
        print(f"({hidden} internal declaration(s) with this statement hidden; --all lists them)")
    if args.algebraic:
        _print_algebraic(algebraic, bool(key.get("identity")))
    return 0 if shown or _any_proof(algebraic) else 1


def _algebraic(args: argparse.Namespace, key: dict[str, Any], catalogs: list[Catalog], exact: set[str],
               ask: Callable[[list[str]], dict[str, Any]]) -> dict[str, Any]:
    """The theorems with the statement's algebra key that are no `exact` match, each with what Lean says of it.

    The key only suggests. Lean applies each theorem to the statement's own variables and has to prove it."""
    def alone(answer: dict[str, Any]) -> str | None:
        checked = (answer.get("algebra") or {}).get("checked") or []
        return next((c["proof"] for c in checked if "decl_name" not in c), None)

    if key.get("identity"):  # no theorem with this key is in the index: all identities would have the same one
        return {"arithmetic_proof": alone(key), "algebraic_matches": [], "algebraic_total": 0}
    if key.get("algebra_key") is None:
        return {"algebraic_error": "this statement has no algebra key: it is too large, or the session daemon is from "
                                   "an older leanboost (`leanboost-session stop` ends it)",
                "algebraic_matches": [], "algebraic_total": 0}
    rows = [r for r in _merged([c.by_algebra_key(key["algebra_key"]) for c in catalogs if c.has_algebra_keys()])
            if r["decl_name"] not in exact]
    if general := key.get("general_keys"):
        same = exact | {r["decl_name"] for r in rows}
        rows += [{**r, "general": True} for r in _merged([c.by_general_keys(general) for c in catalogs
                                                         if c.has_algebra_keys()]) if r["decl_name"] not in same]
    first = rows[: min(args.limit, 20)]
    proof = None
    if first:
        answer = ask([r["decl_name"] for r in first])
        found, proof = answer.get("algebra") or {}, alone(answer)
        checked = {c.get("decl_name"): c for c in found.get("checked") or []}
        for r in first:
            c = checked.get(r["decl_name"], {})
            r["status"] = c.get("status", "not checked")
            if "proof" in c:
                r["proof"], r["intro"] = c["proof"], found.get("intro", [])
        first.sort(key=lambda r: r["status"] != "proves")
    return {"arithmetic_proof": proof, "algebraic_matches": first, "algebraic_total": len(rows)}


def _any_proof(algebraic: dict[str, Any]) -> bool:
    return bool(algebraic.get("arithmetic_proof")) or any(r["status"] == "proves"
                                                        for r in algebraic.get("algebraic_matches", []))


def _print_algebraic(found: dict[str, Any], identity: bool) -> None:
    if error := found.get("algebraic_error"):
        print(error)
        return
    if proof := found["arithmetic_proof"]:
        print(f"arithmetic alone proves it: {proof}")
    elif identity:
        print("its two sides are equal by arithmetic, but Lean did not confirm it: a division by 0, perhaps")
    if not identity:
        rows = found["algebraic_matches"]
        print("the same up to ring arithmetic and the order of variables and hypotheses: "
              f"{found['algebraic_total']} more")
        for r in rows:
            says = f"proves it: {r['proof']}" if r["status"] == "proves" else f"[{r['status']}]"
            print(f"{describe(r)}\t{'[general] ' if r.get('general') else ''}{says}")
        if more := found["algebraic_total"] - len(rows):
            print(f"({more} more not checked; --limit raises the cap, up to 20)")


def cmd_dups(args: argparse.Namespace) -> int:
    catalog = open_catalog(_checkout(args))
    if missing := [m for m in args.modules if m not in catalog.modules()]:
        error = (f"{', '.join(missing)} not in the index: build {'it' if len(missing) == 1 else 'them'} "
                 f"(`lake build {' '.join(missing)}`), then run `leanboost-lemmas index`")
        print(json.dumps({"error": error, "not_indexed": missing}) if args.json else f"leanboost-lemmas dups: {error}")
        return 2
    found = duplicates(catalog, args.modules)
    if args.json:
        print(json.dumps(found))
    for d in [] if args.json else found:
        print(f"{d['decl_name']}\t{d['module']}")
        for o in d["same_statement"]:
            print(f"    = {describe(o)}")
    if not args.json:
        print(f"{len(found)} theorem(s) in {len(args.modules)} module(s) restate one proved elsewhere")
    return 1 if found else 0


def build_parser() -> argparse.ArgumentParser:
    ap = argparse.ArgumentParser(prog="leanboost-lemmas", description=__doc__.split("\n\n")[0])
    add_commands(ap.add_subparsers(dest="cmd", required=True))
    return ap


def add_commands(sub: argparse._SubParsersAction[argparse.ArgumentParser]) -> None:
    p = sub.add_parser("index", help="scan built .olean files into the checkout's catalog")
    p.add_argument("--checkout", type=Path)
    p.add_argument("--own", action="store_true", help="only the checkout's own modules, not its dependencies")
    p.add_argument("--json", action="store_true")
    p.set_defaults(run=cmd_index)

    p = sub.add_parser("lookup", help="theorems with the same statement, or whose name contains --name")
    p.add_argument("statement", nargs="?")
    p.add_argument("--name")
    p.add_argument("--file", help="elaborate in this file's context (its imports and local definitions)")
    p.add_argument("--import", dest="imports", action="append", default=[])
    p.add_argument("--open", dest="opens", action="append", default=[])
    p.add_argument("--algebraic", action="store_true",
                   help="also theorems that say the same up to ring arithmetic and the order of variables and "
                        "hypotheses, each with the tactic by which Lean proves the statement from it")
    p.add_argument("--checkout", type=Path)
    p.add_argument("--catalog", dest="catalogs", type=Path, action="append", default=[],
                   help="also search this catalog, read-only, after the checkout's (repeatable)")
    p.add_argument("--timeout", type=float, default=60.0)
    p.add_argument("--limit", type=int, default=50)
    p.add_argument("--all", action="store_true", help="include internal declarations")
    p.add_argument("--json", action="store_true")
    p.set_defaults(run=cmd_lookup)

    p = sub.add_parser("dups", help="theorems of MODULES whose statement is already proved elsewhere")
    p.add_argument("modules", nargs="+")
    p.add_argument("--checkout", type=Path)
    p.add_argument("--json", action="store_true")
    p.set_defaults(run=cmd_dups)


def main(argv: list[str] | None = None) -> int:
    args = build_parser().parse_args(argv)
    return args.run(args)


if __name__ == "__main__":
    sys.exit(main())
