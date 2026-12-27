"""Semantic fidelity & per-command profiling helpers for Lean optimization loops.

- `compare_interface(baseline, candidate)` checks that every public (`visibility == "user"`)
  declaration in `baseline` still exists in `candidate` with the same kind, universe parameters,
  alpha-equivalent type (preserving `BinderInfo`), non-theorem value hash, attributes, and no newly
  added axioms (and never `sorryAx`), that the file's `attribute [...]` commands are unchanged, and that every
  `example` is still there with the statement it had and no new `sorry`.
- `compare_profile(baseline, candidate)` reports total and per-declaration elaboration time and
  deterministic heartbeat deltas.
"""

from __future__ import annotations

import argparse
import json
import sys
from collections import Counter
from pathlib import Path
from typing import Any


def _public_by_name(snapshot: dict[str, Any]) -> dict[str, dict[str, Any]]:
    return {
        d["name"]: d
        for d in snapshot.get("declarations") or []
        if d.get("visibility") == "user"
    }


def _private_by_name(snapshot: dict[str, Any]) -> dict[str, dict[str, Any]]:
    return {
        d["name"]: d
        for d in snapshot.get("declarations") or []
        if d.get("visibility") == "priv"
    }


def _statements(snapshot: dict[str, Any], *, sorry: bool = False) -> list[str]:
    """The statement of each `example`, or only of those that use `sorry`."""
    return [e["statement"] for e in snapshot.get("examples") or [] if e.get("sorry") or not sorry]


def _short(text: str) -> str:
    return text if len(text) <= 100 else text[:97] + "..."


_ENV_FACTS = (
    ("reducibility", "reducibility_changed"),
    ("instance_priority", "instance_changed"),
    ("is_class", "class_changed"),
)


def compare_interface(
    baseline: dict[str, Any],
    candidate: dict[str, Any],
    *,
    strict_binder_names: bool = False,
    forbid_added_public: bool = False,
) -> dict[str, Any]:
    """Verify that `candidate` preserves the public semantic interface of `baseline`."""
    violations: list[dict[str, Any]] = []

    # A baseline that failed to elaborate, or is not an interface snapshot, has few or no declarations to
    # compare: with nothing to compare, every candidate would pass.
    if not baseline.get("ok") or not isinstance(baseline.get("declarations"), list):
        detail = (str(baseline.get("error") or "the baseline failed to elaborate") if "declarations" in baseline
                  else "the baseline is not an interface snapshot")
        violations.append({"kind": "baseline_invalid", "decl": None, "detail": detail})

    if not candidate.get("ok"):
        diags = [d for d in candidate.get("diagnostics") or [] if d.get("severity") == "error"]
        msg = diags[0]["message"] if diags else str(candidate.get("error") or "candidate failed to elaborate")
        violations.append({"kind": "elaboration_error", "decl": None, "detail": msg})

    base_pub = _public_by_name(baseline)
    cand_pub = _public_by_name(candidate)

    for name, b in sorted(base_pub.items()):
        c = cand_pub.get(name)
        if c is None:
            violations.append({"kind": "missing_decl", "decl": name, "detail": "public declaration was removed"})
            continue
        if c.get("kind") != b.get("kind"):
            violations.append({
                "kind": "kind_changed",
                "decl": name,
                "detail": f"{b.get('kind')} -> {c.get('kind')}",
            })
        if c.get("level_params") != b.get("level_params"):
            violations.append({
                "kind": "level_params_changed",
                "decl": name,
                "detail": f"{b.get('level_params')} -> {c.get('level_params')}",
            })
        if c.get("alpha_type_hash") != b.get("alpha_type_hash"):
            detail = "type changed"
            if c.get("norm_type_hash") == b.get("norm_type_hash"):
                detail = "type binder info or >/>=/!= spelling changed (same norm_type_hash)"
            violations.append({"kind": "type_changed", "decl": name, "detail": detail})
        elif strict_binder_names and c.get("raw_type_hash") != b.get("raw_type_hash"):
            violations.append({"kind": "binder_names_changed", "decl": name, "detail": "raw_type_hash changed"})

        if b.get("kind") != "theorem" and c.get("value_hash") != b.get("value_hash"):
            violations.append({
                "kind": "value_changed",
                "decl": name,
                "detail": f"non-theorem ({b.get('kind')}) body changed",
            })

        if c.get("attrs") != b.get("attrs"):
            violations.append({
                "kind": "attrs_changed",
                "decl": name,
                "detail": f"{b.get('attrs')} -> {c.get('attrs')}",
            })

        # What the environment records, however the source said it (`abbrev`, `instance (priority := ...)`,
        # `class`). Snapshots saved before these fields existed are not compared on them.
        for key, kind in _ENV_FACTS:
            if key in b and key in c and b[key] != c[key]:
                violations.append({"kind": kind, "decl": name, "detail": f"{b[key]} -> {c[key]}"})

        base_ax = set(b.get("axioms") or [])
        cand_ax = set(c.get("axioms") or [])
        new_ax = sorted(cand_ax - base_ax)
        if new_ax:
            violations.append({
                "kind": "new_axioms",
                "decl": name,
                "detail": f"added axiom(s): {', '.join(new_ax)}",
            })

    if candidate.get("attribute_commands") != baseline.get("attribute_commands"):
        violations.append({
            "kind": "attribute_commands_changed",
            "decl": None,
            "detail": f"{baseline.get('attribute_commands')} -> {candidate.get('attribute_commands')}",
        })

    # An `example` declares nothing, so only its text shows a change. Snapshots saved before they were recorded are
    # not compared on them.
    if "examples" in baseline and "examples" in candidate:
        base_ex, cand_ex = Counter(_statements(baseline)), Counter(_statements(candidate))
        for statement in base_ex - cand_ex:
            violations.append({"kind": "example_changed", "decl": None,
                               "detail": f"removed, or its statement changed: {_short(statement)}"})
        for statement in Counter(_statements(candidate, sorry=True)) - Counter(_statements(baseline, sorry=True)):
            violations.append({"kind": "sorry_introduced", "decl": None, "detail": f"uses sorry: {_short(statement)}"})

    # A private definition's value is part of what the public ones that use it mean.
    base_priv = _private_by_name(baseline)
    for name, c in sorted(_private_by_name(candidate).items()):
        b = base_priv.get(name)
        if b is None or b.get("kind") == "theorem" or c.get("kind") == "theorem":
            continue
        changed = [key for key in ("kind", "level_params", "alpha_type_hash", "value_hash") if c.get(key) != b.get(key)]
        changed += [key for key, _ in _ENV_FACTS if key in b and key in c and b[key] != c[key]]
        if changed:
            violations.append({
                "kind": "private_def_changed",
                "decl": name,
                "detail": f"private {b.get('kind')} changed: {', '.join(changed)}",
            })

    # Never allow `sorryAx` in any declaration (public or private) unless baseline already had it on that decl.
    base_all = {d["name"]: d for d in baseline.get("declarations") or []}
    for d in candidate.get("declarations") or []:
        name = d["name"]
        cand_ax = set(d.get("axioms") or [])
        if "sorryAx" in cand_ax:
            base_d = base_all.get(name)
            if base_d is None or "sorryAx" not in set(base_d.get("axioms") or []):
                if not any(v["kind"] == "new_axioms" and v["decl"] == name for v in violations):
                    violations.append({
                        "kind": "sorry_introduced",
                        "decl": name,
                        "detail": "declaration depends on sorryAx",
                    })

    added_public = sorted(set(cand_pub) - set(base_pub))
    if forbid_added_public:
        for name in added_public:
            violations.append({"kind": "added_public", "decl": name, "detail": "new public declaration added"})

    ok = len(violations) == 0
    return {
        "ok": ok,
        "baseline_public": len(base_pub),
        "candidate_public": len(cand_pub),
        "added_public": added_public,
        "violations": violations,
    }


def _decl_key(cmd: dict[str, Any]) -> str:
    decls = sorted(cmd.get("decls") or [])
    if decls:
        return ", ".join(decls)
    return f"line:{cmd.get('start_line', 0)} {cmd.get('preview', '')[:40]}"


def _warnings(prof: dict[str, Any]) -> Counter[tuple[str, str]]:
    """A profile's warnings as `(declaration, message)`, without positions: an edit moves lines, so a warning
    that stays in its declaration stays the same warning. One outside any declaration counts under `""`."""
    spans = [(int(c.get("start_line") or 0), int(c.get("end_line") or 0), ", ".join(sorted(c.get("decls") or [])))
             for c in prof.get("commands") or []]
    out: Counter[tuple[str, str]] = Counter()
    for d in prof.get("diagnostics") or []:
        if d.get("severity") != "warning":
            continue
        line = int(d.get("line") or 0)
        decl = next((name for start, end, name in spans if start <= line <= end), "")
        out[(decl, str(d.get("message", "")).strip())] += 1
    return out


def compare_profile(baseline: dict[str, Any], candidate: dict[str, Any]) -> dict[str, Any]:
    """Compare total and per-declaration elaboration time, heartbeats, and proof complexity."""
    b_ms = float(baseline.get("total_elab_ms") or 0.0)
    c_ms = float(candidate.get("total_elab_ms") or 0.0)
    b_hb = int(baseline.get("total_heartbeats") or 0)
    c_hb = int(candidate.get("total_heartbeats") or 0)
    b_tac = int(baseline.get("total_tactics") or 0)
    c_tac = int(candidate.get("total_tactics") or 0)
    b_tok = int(baseline.get("total_tokens") or 0)
    c_tok = int(candidate.get("total_tokens") or 0)
    b_lines = int(baseline.get("total_lines") or 0)
    c_lines = int(candidate.get("total_lines") or 0)
    b_warns, c_warns = _warnings(baseline), _warnings(candidate)
    b_warn, c_warn = b_warns.total(), c_warns.total()
    # Every candidate warning must be one the baseline has: trading a warning for another is not simpler.
    new_warnings = [{"decl": decl, "message": msg} for (decl, msg), n in sorted((c_warns - b_warns).items())
                    for _ in range(n)]

    def by_decl(prof: dict[str, Any]) -> dict[str, tuple[float, int, int, int]]:
        out: dict[str, tuple[float, int, int, int]] = {}
        for cmd in prof.get("commands") or []:
            decls = sorted(cmd.get("decls") or [])
            if not decls:
                continue
            k = ", ".join(decls)
            pm, ph, ptac, ptok = out.get(k, (0.0, 0, 0, 0))
            out[k] = (
                pm + float(cmd.get("elab_ms") or 0.0),
                ph + int(cmd.get("heartbeats") or 0),
                ptac + int(cmd.get("tactics") or 0),
                ptok + int(cmd.get("tokens") or 0),
            )
        return out

    b_map = by_decl(baseline)
    c_map = by_decl(candidate)
    deltas = []
    for name in sorted(set(b_map) | set(c_map)):
        bm, bh, btac, btok = b_map.get(name, (0.0, 0, 0, 0))
        cm, ch, ctac, ctok = c_map.get(name, (0.0, 0, 0, 0))
        if bh != ch or btac != ctac or btok != ctok or abs(bm - cm) >= 1.0:
            deltas.append({
                "decl": name,
                "baseline_ms": round(bm, 2),
                "candidate_ms": round(cm, 2),
                "delta_ms": round(cm - bm, 2),
                "baseline_hb": bh,
                "candidate_hb": ch,
                "delta_hb": ch - bh,
                "baseline_tactics": btac,
                "candidate_tactics": ctac,
                "delta_tactics": ctac - btac,
                "baseline_tokens": btok,
                "candidate_tokens": ctok,
                "delta_tokens": ctok - btok,
            })
    deltas.sort(key=lambda d: (d["delta_tokens"], d["delta_hb"]))
    # Anti-golf Pareto check: structurally simpler (fewer tactics or tokens), no new warnings,
    # and heartbeats within +5% of baseline.
    hb_ok = b_hb == 0 or c_hb <= int(b_hb * 1.05)
    simpler = (c_tac < b_tac or c_tok < b_tok) and c_tac <= b_tac and c_tok <= b_tok
    # Against a baseline that failed to elaborate, "simpler" means nothing.
    pareto_simpler = bool(baseline.get("ok")) and bool(candidate.get("ok")) and simpler and hb_ok and not new_warnings
    return {
        "baseline_ms": round(b_ms, 2),
        "candidate_ms": round(c_ms, 2),
        "delta_ms": round(c_ms - b_ms, 2),
        "speedup_ms": round(b_ms / c_ms, 3) if c_ms > 0 else None,
        "baseline_heartbeats": b_hb,
        "candidate_heartbeats": c_hb,
        "delta_heartbeats": c_hb - b_hb,
        "speedup_heartbeats": round(b_hb / c_hb, 3) if c_hb > 0 else None,
        "baseline_tactics": b_tac,
        "candidate_tactics": c_tac,
        "delta_tactics": c_tac - b_tac,
        "baseline_tokens": b_tok,
        "candidate_tokens": c_tok,
        "delta_tokens": c_tok - b_tok,
        "baseline_lines": b_lines,
        "candidate_lines": c_lines,
        "delta_lines": c_lines - b_lines,
        "baseline_warnings": b_warn,
        "candidate_warnings": c_warn,
        "new_warnings": new_warnings,
        "baseline_ok": bool(baseline.get("ok")),
        "pareto_simpler": pareto_simpler,
        "decl_deltas": deltas,
    }


def _load_baseline(args: argparse.Namespace, prog: str) -> tuple[bool, dict[str, Any] | None]:
    """Read `--baseline` before anything is saved: `--save` to the same file would replace it first."""
    if not args.baseline:
        return True, None
    try:
        if args.save and Path(args.save).resolve() == Path(args.baseline).resolve():
            raise ValueError("--save and --baseline must be different files")
        return True, json.loads(Path(args.baseline).read_text(encoding="utf-8"))
    except (OSError, ValueError) as exc:
        print(f"{prog}: {exc}", file=sys.stderr)
        return False, None


def cli_profile(args: argparse.Namespace) -> int:
    from .session import _cli_overlay, _resolve_root, _rpc, default_session_dir, ensure_daemon

    f = Path(args.file).resolve()
    root = _resolve_root(args.root, f)
    ok, text = _cli_overlay(args, f, root, "leanboost-profile", save_path=args.save)
    ok_base, base = _load_baseline(args, "leanboost-profile")
    if not ok or not ok_base:
        return 2
    sdir = Path(args.session_dir) if args.session_dir else default_session_dir(root)
    try:
        sock = ensure_daemon(sdir, root, require_overlay=text is not None)
    except ConnectionError as exc:
        print(f"leanboost-profile: {exc}", file=sys.stderr)
        return 3
    req: dict[str, Any] = {"op": "profile", "file_path": str(f), "fresh": bool(args.fresh), "timeout": args.timeout}
    if text is not None:
        req["text"] = text
    res = _rpc(sock, req, timeout=args.timeout + 30.0)
    if args.save:
        Path(args.save).write_text(json.dumps(res, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")

    diff: dict[str, Any] | None = None
    if base is not None:
        diff = compare_profile(base, res)

    if args.json:
        out = dict(res, diff=diff) if diff is not None else res
        print(json.dumps(out, ensure_ascii=False))
        return 0 if res.get("ok") else 1

    if not res.get("ok") and "commands" not in res:
        print(f"leanboost-profile: {res.get('error', 'profile failed')}", file=sys.stderr)
        return 1

    cmds = list(res.get("commands") or [])
    total_ms = float(res.get("total_elab_ms") or 0.0)
    total_hb = int(res.get("total_heartbeats") or 0)
    total_tac = int(res.get("total_tactics") or 0)
    total_tok = int(res.get("total_tokens") or 0)
    sorters = {
        "heartbeats": lambda c: int(c.get("heartbeats") or 0),
        "time": lambda c: float(c.get("elab_ms") or 0.0),
        "tactics": lambda c: int(c.get("tactics") or 0),
        "tokens": lambda c: int(c.get("tokens") or 0),
    }
    ranked = sorted(cmds, key=sorters[args.sort], reverse=True)[: args.top]

    mode = "fresh" if args.fresh else "warm"
    print(
        f"{res.get('rel_path', f.name)} ({mode}): {len(cmds)} commands, "
        f"{total_ms:.1f} ms, {total_hb:,} hb, {total_tac} tactics, {total_tok:,} tokens "
        f"(wall {res.get('wall_ms', 0):.0f} ms)"
    )
    for c in ranked:
        ms = float(c.get("elab_ms") or 0.0)
        hb = int(c.get("heartbeats") or 0)
        tac = int(c.get("tactics") or 0)
        tok = int(c.get("tokens") or 0)
        pct_hb = (100.0 * hb / total_hb) if total_hb else 0.0
        tag = " [cached]" if c.get("cached") else ""
        err = " [ERR]" if c.get("has_errors") else ""
        print(
            f"  L{c['start_line']}-L{c['end_line']:<5} {ms:7.1f} ms  "
            f"{hb:10,} hb ({pct_hb:4.1f}%)  {tac:4} tac  {tok:5} tok  {_decl_key(c)}{tag}{err}"
        )
    if diff is not None:
        pareto = "PARETO-SIMPLER" if diff["pareto_simpler"] else "not pareto-simpler"
        print(
            f"\nvs baseline ({pareto}): {diff['delta_ms']:+.1f} ms ({diff['speedup_ms']}x), "
            f"{diff['delta_heartbeats']:+,} hb ({diff['speedup_heartbeats']}x), "
            f"{diff['delta_tactics']:+} tactics, {diff['delta_tokens']:+} tokens, "
            f"{diff['delta_lines']:+} lines"
        )
        for w in diff["new_warnings"][:10]:
            first = w["message"].splitlines()[0] if w["message"] else ""
            print(f"  new warning in {w['decl'] or '(no declaration)'}: {first}")
        for d in diff["decl_deltas"][:10]:
            print(
                f"  {d['delta_tokens']:+6} tok  {d['delta_tactics']:+4} tac  "
                f"{d['delta_hb']:+10,} hb  {d['delta_ms']:+7.1f} ms  {d['decl']}"
            )
    return 0 if res.get("ok") else 1


def cli_fidelity(args: argparse.Namespace) -> int:
    from .session import _cli_overlay, _resolve_root, _rpc, default_session_dir, ensure_daemon

    f = Path(args.file).resolve()
    root = _resolve_root(args.root, f)
    ok, text = _cli_overlay(args, f, root, "leanboost-fidelity", save_path=args.save)
    ok_base, base = _load_baseline(args, "leanboost-fidelity")
    if not ok or not ok_base:
        return 2
    sdir = Path(args.session_dir) if args.session_dir else default_session_dir(root)
    try:
        sock = ensure_daemon(sdir, root, require_overlay=text is not None)
    except ConnectionError as exc:
        print(f"leanboost-fidelity: {exc}", file=sys.stderr)
        return 3
    req: dict[str, Any] = {"op": "interface", "file_path": str(f), "timeout": args.timeout}
    if text is not None:
        req["text"] = text
    res = _rpc(sock, req, timeout=args.timeout + 30.0)
    if args.save:
        Path(args.save).write_text(json.dumps(res, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")

    if base is not None:
        verdict = compare_interface(
            base,
            res,
            strict_binder_names=bool(args.strict_binder_names),
            forbid_added_public=bool(args.forbid_added_public),
        )
        if args.json:
            print(json.dumps(verdict, ensure_ascii=False))
        else:
            status = "PASS" if verdict["ok"] else "FAIL"
            print(
                f"leanboost-fidelity: {status} ({verdict['baseline_public']} baseline / "
                f"{verdict['candidate_public']} candidate public decls, "
                f"{len(verdict['violations'])} violation(s))"
            )
            for v in verdict["violations"]:
                where = f"{v['decl']}: " if v["decl"] else ""
                print(f"  [{v['kind']}] {where}{v['detail']}")
            if verdict["added_public"]:
                print(f"  added public decl(s): {', '.join(verdict['added_public'])}")
        return 0 if verdict["ok"] else 1

    if args.json:
        print(json.dumps(res, ensure_ascii=False))
    else:
        pub = sum(1 for d in res.get("declarations") or [] if d.get("visibility") == "user")
        priv = sum(1 for d in res.get("declarations") or [] if d.get("visibility") == "priv")
        print(
            f"{res.get('rel_path', f.name)}: ok={res.get('ok')}, "
            f"{pub} public, {priv} private decl(s) in {res.get('wall_ms', 0):.0f} ms"
        )
    return 0 if res.get("ok") else 1
