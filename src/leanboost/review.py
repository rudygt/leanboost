"""Review one proof edit in the current project, without writing either version to disk."""

from __future__ import annotations

import argparse
import json
import math
import subprocess
import sys
from pathlib import Path
from typing import TYPE_CHECKING, Any

from .fidelity import compare_interface, compare_profile

if TYPE_CHECKING:
    from .session import FileSessionPool


def _git_source(file: Path, revision: str) -> str:
    if not revision:
        raise ValueError("--base requires a Git revision")
    result = subprocess.run(
        ["git", "cat-file", "blob", "--end-of-options", f"{revision}:./{file.name}"],
        cwd=file.parent, capture_output=True,
    )
    if result.returncode:
        reason = result.stderr.decode("utf-8", errors="replace").strip()
        raise ValueError(f"cannot read {file.name} at {revision}. {reason}")
    return result.stdout.decode("utf-8")


def _complete(result: dict[str, Any], key: str) -> bool:
    """The comparison helpers tolerate old snapshots with missing fields. A live review needs both reports."""
    if not isinstance(result.get(key), list) or not isinstance(result.get("diagnostics"), list):
        return False
    if key == "declarations":
        return all(isinstance(result.get(k), list) for k in ("attribute_commands", "examples"))
    return all(isinstance(result.get(k), int) for k in ("total_tactics", "total_tokens", "total_heartbeats"))


def review(
    pool: FileSessionPool, file: Path, baseline: str, text: str, *, timeout: float, require_simpler: bool
) -> dict[str, Any]:
    """Run on the daemon. Reuse each version's checkpoints for both reports."""
    from .session import extract_header_info

    if not isinstance(baseline, str) or not isinstance(text, str):
        raise ValueError("review requires both versions of the file")
    before = extract_header_info(file, pool.root, text=baseline)
    after = extract_header_info(file, pool.root, text=text)
    if before["header_spec"] != after["header_spec"]:
        return {"ok": False, "status": "invalid", "error": "review requires unchanged imports and module header"}
    if pool.lakefile_error:
        return {"ok": False, "status": "unchecked", "error": pool.lakefile_error}

    interfaces, profiles = [], []
    for label, src in (("baseline", baseline), ("candidate", text)):
        for run, reports, key in ((pool.interface, interfaces, "declarations"), (pool.profile, profiles, "commands")):
            res = run(file, text=src, timeout=timeout)
            if not res.get("ok") or res.get("has_errors") or res.get("header_errors"):
                errors = [d for d in res.get("diagnostics") or [] if d.get("severity") == "error"]
                reason = res.get("error") or "\n".join(map(str, res.get("header_errors") or []))
                return {
                    "ok": False, "status": "failed" if label == "candidate" and res.get("has_errors") else "unchecked",
                    "error": f"{label}: {reason or 'failed to elaborate'}", "diagnostics": errors,
                }
            if not _complete(res, key):
                return {"ok": False, "status": "unchecked", "error": f"{label} has an incomplete report ({key})"}
            reports.append(res)

    fidelity = compare_interface(*interfaces, strict_binder_names=True, forbid_added_public=True)
    profile = compare_profile(*profiles)
    ok = fidelity["ok"] and (profile["pareto_simpler"] or not require_simpler)
    return {"ok": ok, "status": "passed" if ok else "failed", "fidelity": fidelity, "profile": profile}


def _print_review(report: dict[str, Any]) -> None:
    if "error" in report:
        print(f"leanboost review: {report['error']}", file=sys.stderr)
        for d in report.get("diagnostics", []):
            print(f"{report['file']}:{d['line']}:{d['col']}: {d['message']}", file=sys.stderr)
        return
    fidelity, diff = report["fidelity"], report["profile"]
    print(f"{'PASS' if report['ok'] else 'FAIL'}  {report['file']} vs {report['baseline']} (current dependencies)")
    print(f"Fidelity  {'PASS' if fidelity['ok'] else 'FAIL'}")
    for v in fidelity["violations"]:
        print(f"  {v['decl'] or 'file'}  {v['kind']}  {v['detail']}")
    required = " (required)" if report["require_simpler"] else ""
    print(f"Simpler   {'yes' if diff['pareto_simpler'] else 'no'}{required}")
    print(f"Change    {diff['delta_tactics']:+} tactics, {diff['delta_tokens']:+} tokens, "
          f"{diff['delta_heartbeats']:+,} heartbeats, {len(diff['new_warnings'])} new warnings")
    for w in diff["new_warnings"][:5]:
        print(f"  {w['decl'] or 'file'}  {w['message']}")
    changes = [d for d in diff["decl_deltas"] if d["delta_hb"] or d["delta_tactics"] or d["delta_tokens"]]
    for d in sorted(changes, key=lambda row: abs(row["delta_hb"]), reverse=True)[:5]:
        print(f"  {d['decl']}  {d['delta_tactics']:+} tactics, {d['delta_tokens']:+} tokens, "
              f"{d['delta_hb']:+,} heartbeats")


def cli_review(args: argparse.Namespace) -> int:
    from .check import _ask
    from .session import _resolve_root, default_session_dir, ensure_daemon, load_overlay_text

    base = args.base if args.content is None and args.edits is None else "disk"
    try:
        if not math.isfinite(args.timeout) or args.timeout <= 0:
            raise ValueError("--timeout must be positive and finite")
        file = Path(args.file).resolve(strict=True)
        root = _resolve_root(args.root, file)
        disk = file.read_bytes().decode("utf-8")
        candidate = load_overlay_text(file, content_path=args.content, edits_path=args.edits, root=root, base_text=disk)
        if candidate is None:
            baseline, candidate = _git_source(file, base), disk
        else:
            baseline = disk
    except (OSError, ValueError) as exc:
        report = {"ok": False, "status": "invalid", "error": str(exc)}
    else:
        sdir = Path(args.session_dir) if args.session_dir else default_session_dir(root)
        try:
            sock = ensure_daemon(sdir, root, require_overlay=True)
            report = _ask(sock, {
                "op": "review", "file_path": str(file), "baseline": baseline, "text": candidate,
                "require_simpler": args.require_simpler, "timeout": args.timeout,
            }, 4 * args.timeout, file.name)
        except ConnectionError as exc:
            report = {"ok": False, "error": str(exc)}
        if "status" not in report:
            report = {"ok": False, "status": "unchecked", "error": report.get("error", "incomplete daemon reply")}
    report.update(file=args.file, baseline=base, require_simpler=args.require_simpler)
    if args.json:
        print(json.dumps(report, ensure_ascii=False))
    else:
        _print_review(report)
    return {"passed": 0, "failed": 1, "invalid": 2, "unchecked": 3}[report["status"]]
