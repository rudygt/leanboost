#!/usr/bin/env python3
"""Shadow analyzer for the home-layer fanout cutoff  (branch: explore/scoped-build-graph, v1).

Given a Lake checkout and a base git ref it computes, for the current diff:

  * the changed / added / deleted *library* modules (git diff),
  * the full importer closure -- the set `fast_verify` rebuilds today (the fanout),
  * per changed module, whether the change is "additive-inert": it only *adds*
    new declarations and touches no global-elaboration channel
    (@[simp]/instance/notation/macro/elab/attribute/deriving/...),
  * the predicted build set and how many importer modules a first-ring cutoff
    would SKIP if every changed module is inert.

MEASURE ONLY. It never builds, indexes or changes anything.

Scope note: this is the *home layer* -- the checkout's own library (default
`TauCeti`). Mathlib / deps never enter the import graph here, so a Mathlib base
switch cannot affect these numbers. That is the whole point of doing v1 first.

Soundness note: the inert test here is a SOURCE-DIFF heuristic -- it flags a
global channel by the text of the added lines and treats any non-trivial removed
line as a possible signature change. It is good enough to measure the win in
shadow; the sound version compares the scanned olean interface (decl norm_keys +
attribute set from leanboost's scan) and is v1b. Do NOT gate a real build on this
file.

Usage: affected.py --checkout DIR [--base REF] [--lib TauCeti] [--json] [--list N]
"""
from __future__ import annotations

import argparse
import json
import re
import subprocess
import sys
from collections import deque
from pathlib import Path

# Reuse leanboost's interface-change detector (the sound, tested copy) rather than a local fork, so
# the two never drift. Bootstrap the repo's src/ onto sys.path so this stays runnable standalone.
_REPO_SRC = Path(__file__).resolve().parents[2] / "src"
if _REPO_SRC.is_dir() and str(_REPO_SRC) not in sys.path:
    sys.path.insert(0, str(_REPO_SRC))
from leanboost.interface import interface_delta  # noqa: E402

# --------------------------------------------------------------------------- #
# Lean header import parser (ported verbatim from the vendored fast_verify.py) #
# --------------------------------------------------------------------------- #
_SPACE = re.compile(r"\s*")
_TOKEN = re.compile(r"(?:«[^»]*»|[^\s«»/-])+")
_COMMENT_EDGE = re.compile(r"/-|-/")
HEADER_PREFIX = 16_384


def header_import_edges(text: str, complete: bool):
    """Parse a Lean header into (is_module, [(module, is_public, is_meta, is_all), ...]).

    Returns None when `text` is a prefix that ends before the header does.
    """
    edges: list[tuple[str, bool, bool, bool]] = []
    is_module = is_public = is_meta = is_all = False
    expecting_name = False
    position = 0
    n = len(text)
    while True:
        position = _SPACE.match(text, position).end()
        if position == n:
            return (is_module, edges) if complete else None
        if text.startswith("--", position):
            end = text.find("\n", position)
            if end == -1:
                return (is_module, edges) if complete else None
            position = end
            continue
        if text.startswith("/-", position):
            depth, position = 1, position + 2
            while depth:
                edge = _COMMENT_EDGE.search(text, position)
                if edge is None:
                    return (is_module, edges) if complete else None
                depth += 1 if edge.group() == "/-" else -1
                position = edge.end()
            continue
        token = _TOKEN.match(text, position)
        if token is None:
            return (is_module, edges)
        if token.end() == n and not complete:
            return None
        position = token.end()
        word = token.group()
        if expecting_name:
            if word == "all":
                is_all = True
            else:
                edges.append((word.replace("«", "").replace("»", ""), is_public, is_meta, is_all))
                expecting_name = False
                is_public = is_meta = is_all = False
        elif word == "module":
            is_module = True
        elif word == "public":
            is_public = True
        elif word == "meta":
            is_meta = True
        elif word == "import":
            expecting_name = True
        elif word == "prelude":
            pass
        else:
            return (is_module, edges)


def imports_from_bytes(data: bytes) -> list[str]:
    parsed = header_import_edges(data[:HEADER_PREFIX].decode("utf-8", "replace"), complete=len(data) <= HEADER_PREFIX)
    if parsed is None:
        parsed = header_import_edges(data.decode("utf-8", "replace"), complete=True)
    return [name for name, *_ in parsed[1]]


def file_imports(path: Path) -> list[str]:
    return imports_from_bytes(path.read_bytes())


# --------------------------------------------------------------------------- #
# Import graph over the library                                               #
# --------------------------------------------------------------------------- #
def module_name(path: str) -> str:
    return path[:-5].replace("/", ".") if path.endswith(".lean") else path.replace("/", ".")


def library_sources(root: Path, lib: str) -> list[str]:
    out = []
    if (root / (lib + ".lean")).is_file():
        out.append(lib + ".lean")
    base = root / lib
    if base.is_dir():
        out += [str(p.relative_to(root)) for p in base.rglob("*.lean")]
    return out


def build_reverse_graph(root: Path, lib: str) -> dict[str, set[str]]:
    """dep module -> set of modules that import it (library edges only), from the working tree."""
    rev: dict[str, set[str]] = {}
    for src in library_sources(root, lib):
        mod = module_name(src)
        for imp in file_imports(root / src):
            if imp == lib or imp.startswith(lib + "."):
                rev.setdefault(imp, set()).add(mod)
    return rev


def _cat_blobs(root: Path, shas: list[str]) -> dict[str, bytes]:
    """Read many blobs in one `git cat-file --batch` pass, in request order."""
    inp = ("\n".join(shas) + "\n").encode()
    buf = subprocess.run(["git", "-C", str(root), "cat-file", "--batch"], input=inp,
                         stdout=subprocess.PIPE, check=True).stdout
    res: dict[str, bytes] = {}
    pos = 0
    for sha in shas:
        nl = buf.index(b"\n", pos)
        parts = buf[pos:nl].decode().split()
        pos = nl + 1
        if len(parts) >= 3 and parts[1] == "blob":
            size = int(parts[2])
            res[sha] = buf[pos:pos + size]
            pos += size + 1  # content + trailing newline
        else:
            res[sha] = b""  # missing
    return res


def build_reverse_graph_ref(root: Path, lib: str, ref: str) -> dict[str, set[str]]:
    """Same graph, built from a git ref instead of the working tree (read-only, no checkout)."""
    out = subprocess.run(["git", "-C", str(root), "ls-tree", "-r", "-z", ref, "--", lib, lib + ".lean"],
                         stdout=subprocess.PIPE, text=True, check=True).stdout
    entries: list[tuple[str, str]] = []
    for rec in out.split("\0"):
        if not rec:
            continue
        meta, path = rec.split("\t", 1)
        _, typ, sha = meta.split()
        if typ == "blob" and path.endswith(".lean"):
            entries.append((path, sha))
    blobs = _cat_blobs(root, [sha for _, sha in entries])
    rev: dict[str, set[str]] = {}
    for path, sha in entries:
        mod = module_name(path)
        for imp in imports_from_bytes(blobs.get(sha, b"")):
            if imp == lib or imp.startswith(lib + "."):
                rev.setdefault(imp, set()).add(mod)
    return rev


def affected_closure(seeds: set[str], rev: dict[str, set[str]]) -> set[str]:
    seen = set(seeds)
    queue = deque(seeds)
    while queue:
        cur = queue.popleft()
        for importer in rev.get(cur, ()):
            if importer not in seen:
                seen.add(importer)
                queue.append(importer)
    return seen


# --------------------------------------------------------------------------- #
# Git scope + inert classifier                                               #
# --------------------------------------------------------------------------- #
def git(root: Path, *args: str) -> str:
    return subprocess.run(["git", "-C", str(root), *args], capture_output=True, text=True, check=True).stdout


def resolve_base(root: Path, base: str | None) -> str:
    for cand in ([base] if base else ["origin/main", "origin/master", "main", "master"]):
        try:
            git(root, "rev-parse", "--verify", "--quiet", cand)
            return cand
        except subprocess.CalledProcessError:
            continue
    raise SystemExit("affected.py: could not resolve a base ref; pass --base")


def git_scope(root: Path, lib: str, rng: str) -> tuple[list[str], list[str], list[str]]:
    """(added, changed, deleted) library .lean paths over diff range `rng` (e.g. base...HEAD)."""
    out = git(root, "diff", "--name-status", rng)
    added: list[str] = []
    changed: list[str] = []
    deleted: list[str] = []

    def in_lib(p: str) -> bool:
        return p.endswith(".lean") and (p.startswith(lib + "/") or p == lib + ".lean")

    for line in out.splitlines():
        parts = line.split("\t")
        status = parts[0]
        if status.startswith("R"):  # rename: old deleted, new is the change
            old, new = parts[1], parts[2]
            if in_lib(old):
                deleted.append(old)
            if in_lib(new):
                changed.append(new)
            continue
        path = parts[-1]
        if not in_lib(path):
            continue
        if status.startswith("D"):
            deleted.append(path)
        elif status.startswith("A"):
            added.append(path)
        else:
            changed.append(path)
    return added, changed, deleted


def _show(root: Path, ref: str, path: str) -> str:
    try:
        return git(root, "show", f"{ref}:{path}")
    except subprocess.CalledProcessError:
        return ""  # path absent at that ref


def classify_inert(root: Path, path: str, mb: str, tip: str) -> dict:
    """Source-level interface-change classifier (delegates to leanboost.interface).

    "inert" here == the change preserves the module's public interface (no removed CODE line and no
    added global environment-extension entry), so importers need not rebuild. See
    leanboost/interface.py for the soundness contract and residual gaps.
    """
    d = interface_delta(_show(root, mb, path), _show(root, tip, path))
    return {
        "inert": not d.changed,
        "removed_nontrivial": d.signature_changes,
        "global_channels": d.new_attributes,
        "channel_samples": d.attribute_samples,
        "removed_samples": d.signature_samples,
    }


# --------------------------------------------------------------------------- #
# Main                                                                        #
# --------------------------------------------------------------------------- #
def analyze(root: Path, lib: str, base: str, ref: str | None = None) -> dict:
    tip = ref or "HEAD"
    rng = f"{base}...{tip}"
    mb = git(root, "merge-base", base, tip).strip()
    added, changed, deleted = git_scope(root, lib, rng)
    changed_mods = sorted(module_name(p) for p in changed)
    added_mods = sorted(module_name(p) for p in added)
    deleted_mods = sorted(module_name(p) for p in deleted)

    rev = build_reverse_graph_ref(root, lib, tip) if ref else build_reverse_graph(root, lib)
    # New files have no importers at the base; deleted + changed existing modules drive the fanout.
    seeds = set(changed_mods) | set(deleted_mods)
    closure = affected_closure(seeds, rev)
    importers = sorted(closure - seeds)  # the modules rebuilt only because they import a change
    # First ring = direct (1-hop) importers. An additive change perturbs each seed's olean, so
    # fast_verify's wave build rebuilds this ring, finds the interface unchanged, and stops there.
    # So the first-ring cutoff's win *over fast_verify today* is ~this ring (not the full closure).
    direct = set()
    for s in seeds:
        direct |= rev.get(s, set())
    direct -= seeds

    classes = {m: classify_inert(root, p, mb, tip) for m, p in zip(changed_mods, changed)}
    any_channel = any(c["global_channels"] for c in classes.values())
    any_removed = any(c["removed_nontrivial"] for c in classes.values())
    # A new file / deletion is not "inert" source-wise, but a new file cannot affect existing importers,
    # and a deletion always can -> only deletions block the whole-closure skip.
    all_inert = all(c["inert"] for c in classes.values()) and not deleted_mods

    if all_inert:
        predicted_build = sorted(set(changed_mods) | set(added_mods))
        skipped = importers
    else:
        predicted_build = sorted(closure | set(added_mods))
        skipped = []

    return {
        "lib": lib,
        "base": base,
        "tip": tip,
        "n_changed": len(changed_mods),
        "changed": changed_mods,
        "added_files": added_mods,
        "deleted": deleted_mods,
        "n_library_modules": len(rev) + 1,
        "n_affected_full_closure": len(closure),   # naive full importer closure (win vs CI / naive build)
        "n_importers": len(importers),             # the fanout beyond the change itself
        "n_first_ring": len(direct),               # direct importers (~fast_verify's actual extra build)
        "inert_by_module": classes,
        "all_inert": all_inert,
        "any_channel": any_channel,
        "any_removed_code": any_removed,
        "n_predicted_build": len(predicted_build),
        "n_would_skip": len(skipped),
        "skipped_sample": skipped[:40],
    }


def main(argv: list[str]) -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--checkout", type=Path, required=True)
    ap.add_argument("--base", default=None)
    ap.add_argument("--ref", default=None, help="analyze this git ref instead of the working tree (read-only)")
    ap.add_argument("--lib", default="TauCeti")
    ap.add_argument("--json", action="store_true")
    ap.add_argument("--list", type=int, default=20, help="how many skipped importer modules to print")
    args = ap.parse_args(argv)

    root = args.checkout.resolve()
    base = resolve_base(root, args.base)
    report = analyze(root, args.lib, base, ref=args.ref)

    if args.json:
        print(json.dumps(report, indent=2))
        return 0

    r = report
    print(f"checkout : {root}")
    print(f"base     : {base}   (library: {r['lib']}, {r['n_library_modules']} modules)")
    print(f"changed  : {len(r['changed'])} modified, {len(r['added_files'])} new, {len(r['deleted'])} deleted")
    for m in r["changed"]:
        c = r["inert_by_module"][m]
        mark = "INERT " if c["inert"] else "block "
        why = ""
        if not c["inert"]:
            bits = []
            if c["removed_nontrivial"]:
                bits.append(f"{c['removed_nontrivial']} removed line(s) e.g. {c['removed_samples']}")
            if c["global_channels"]:
                bits.append(f"{c['global_channels']} global-channel line(s) e.g. {c['channel_samples']}")
            why = "  <- " + "; ".join(bits)
        print(f"   [{mark}] {m}{why}")
    for m in r["added_files"]:
        print(f"   [new   ] {m}  (no base importers)")
    for m in r["deleted"]:
        print(f"   [DEL   ] {m}  (deletion forces full closure)")
    print()
    print(f"full closure : {r['n_affected_full_closure']} modules import a change (transitively) "
          f"-- the naive build / what CI reruns")
    print(f"first ring   : {r['n_first_ring']} DIRECT importers "
          f"-- ~what fast_verify rebuilds then discards for an additive change")
    if r["all_inert"]:
        print(f"CUTOFF       : all changes additive-inert -> build {r['n_predicted_build']} (changed+new); "
              f"skip the {r['n_first_ring']} first-ring rebuilds fast_verify does today "
              f"(and the {r['n_would_skip']} full-closure modules a naive build would do)")
        if r["skipped_sample"]:
            print("  would skip e.g.:")
            for m in r["skipped_sample"][: args.list]:
                print(f"    - {m}")
            if r["n_would_skip"] > args.list:
                print(f"    ... (+{r['n_would_skip'] - args.list} more)")
    else:
        print("CUTOFF       : a change is non-inert (or a deletion) -> no first-ring skip; full closure stands")
    print("\n(shadow estimate; source-diff heuristic; does not build or change anything)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
