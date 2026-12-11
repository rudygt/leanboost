#!/usr/bin/env python3
"""Check every candidate a `leanboost-discover` run evaluated again with leanboost alone, and measure each check.

The twin of `replay_plain_lean.py`: for each run log, a fresh daemon checks the file's original text, then each
candidate in the order the loop checked it, as the loop did (the candidate written to the file, then a profile).
No interface (fidelity) checks run, so these are the compile checks alone. Each check records its wall time, the
CPU time of the daemon and every process under it, and the summed proportional memory (PSS) of that tree after
the check; a sampler also records the tree's peak while the file's checks run. The file is restored afterwards.

    experiments/discover-pilot/replay_leanboost.py --project ~/papers/formal-papers --run ~/papers/runs/pilot-1
"""

from __future__ import annotations

import argparse
import json
import signal
import statistics
import subprocess
import sys
import time
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
SRC = HERE.parent.parent / "src"  # the leanboost checkout this folder is part of
sys.path.insert(0, str(SRC))
sys.path.insert(0, str(HERE))

from discover_pilot import PeakMemory, tree_cpu_s, tree_pss_mib  # noqa: E402

from leanboost.session import _rpc, ensure_daemon  # noqa: E402


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--project", required=True, type=Path)
    ap.add_argument("--run", required=True, type=Path, help="the pilot's run directory, holding *.jsonl logs")
    ap.add_argument("--timeout", type=float, default=600.0)
    ap.add_argument("--out", type=Path, default=None, help="results JSON (default: <run>/replay_leanboost.json)")
    args = ap.parse_args()
    # Stopping the job (SIGTERM) unwinds through the `finally` below, which restores the file.
    signal.signal(signal.SIGTERM, lambda *_: sys.exit(143))

    project, run = args.project.resolve(), args.run.resolve()
    sdir = run / "replay-session"
    session = [sys.executable, "-m", "leanboost.session"]
    rows: list[dict[str, Any]] = []
    files: list[dict[str, Any]] = []
    for log in sorted(run.glob("*.jsonl")):
        events = [json.loads(line) for line in log.read_text(encoding="utf-8").splitlines() if line.strip()]
        start = next((e for e in events if e.get("event") == "start"), None)
        if start is None or not start.get("work_file"):
            continue
        work = Path(start["work_file"])
        if not work.is_absolute():  # logs in this repository give paths relative to the project
            work = project / work
        cands = log.with_name(log.stem + ".candidates")
        # The first check is an ordinary one on a new daemon: cold, and kept warm for the next, as an agent's
        # first check is. (A `fresh` profile, which the loop's baseline uses, keeps nothing.)
        checks = [{"kind": "baseline", "sha": start["baseline_candidate"]}]
        checks += [{"kind": "candidate", "sha": e["candidate"], "loop_check_s": e.get("check_s")}
                   for e in events if e.get("event") == "iteration" and e.get("candidate")]
        original = work.read_text(encoding="utf-8")
        subprocess.run([*session, "stop", "--root", str(project), "--session-dir", str(sdir)], capture_output=True)
        sock = ensure_daemon(sdir, project)
        daemon_pid = int(_rpc(sock, {"op": "ping"}, 10.0)["pid"])
        memory = PeakMemory(daemon_pid)
        memory.start()
        try:
            for check in checks:
                work.write_text((cands / f"{check['sha']}.lean").read_text(encoding="utf-8"), encoding="utf-8")
                cpu0, t0 = tree_cpu_s(daemon_pid), time.perf_counter()
                res = _rpc(sock, {"op": "profile", "file_path": str(work), "fresh": False,
                                  "timeout": args.timeout}, timeout=args.timeout + 30.0)
                wall = time.perf_counter() - t0
                row = {"log": log.name, **check, "wall_s": round(wall, 3),
                       "cpu_s": round(tree_cpu_s(daemon_pid) - cpu0, 3), "pss_after_mib": round(tree_pss_mib(daemon_pid), 1),
                       "ok": bool(res.get("ok")), "reused_cmds": res.get("reused_cmds"), "added_cmds": res.get("added_cmds")}
                rows.append(row)
                print(f"{log.stem} {check['kind']} {check['sha'][:10]}: {row['wall_s']} s, cpu {row['cpu_s']} s, "
                      f"pss {row['pss_after_mib']} MiB", flush=True)
        finally:
            work.write_text(original, encoding="utf-8")
            peak = memory.stop()
            subprocess.run([*session, "stop", "--root", str(project), "--session-dir", str(sdir)], capture_output=True)
        files.append({"log": log.name, "peak_pss_mib": peak})

    cands = [r for r in rows if r["kind"] == "candidate"]
    base = [r for r in rows if r["kind"] == "baseline"]
    summary = {
        "candidate_checks": len(cands),
        "candidate_wall_s": round(sum(r["wall_s"] for r in cands), 1),
        "candidate_cpu_s": round(sum(r["cpu_s"] for r in cands), 1),
        "candidate_median_wall_s": round(statistics.median(r["wall_s"] for r in cands), 3) if cands else None,
        "baseline_wall_s": round(sum(r["wall_s"] for r in base), 1),
        "baseline_cpu_s": round(sum(r["cpu_s"] for r in base), 1),
        "peak_pss_mib": max((f["peak_pss_mib"] for f in files), default=None),
    }
    out = args.out or run / "replay_leanboost.json"
    out.write_text(json.dumps({"summary": summary, "files": files, "rows": rows}, indent=1), encoding="utf-8")
    print(json.dumps(summary, indent=1))
    return 0


if __name__ == "__main__":
    sys.exit(main())
