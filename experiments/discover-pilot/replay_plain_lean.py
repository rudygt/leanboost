#!/usr/bin/env python3
"""Check every candidate a `leanboost-discover` run evaluated again with plain Lean, and compare the cost.

Reads the run's JSONL logs (`--log`) and the candidate texts saved next to them (`<log stem>.candidates/`).
Each candidate, and each file's original text, is checked once by a fresh `lean` process: the check an
agent without leanboost runs on every attempt. For each it records wall time, CPU time (user + system) and
peak memory, and whether plain Lean's verdict (compiles or not) agrees with the one leanboost logged.

`lean` runs directly in the environment `lake env` sets up, with the project's `leanOptions` as `-D`
flags, as leanboost applies them. Skipping `lake env` on each check keeps the baseline as cheap as plain
Lean can be.

    experiments/discover-pilot/replay_plain_lean.py --project ~/papers/formal-papers --run ~/papers/runs/pilot-1
"""

from __future__ import annotations

import argparse
import json
import os
import statistics
import subprocess
import sys
import tempfile
import time
from pathlib import Path
from typing import Any

sys.path.insert(0, str(Path(__file__).resolve().parent.parent.parent / "src"))

from leanboost.session import extract_header_info, lean_options_for, read_lakefile  # noqa: E402


def lake_environment(project: Path) -> tuple[dict[str, str], str]:
    """The environment `lake env` gives a command in `project`, and the `lean` it runs."""
    out = subprocess.run(["lake", "env", "env", "-0"], cwd=project, capture_output=True, check=True).stdout
    env = dict(item.split("=", 1) for item in out.decode().split("\0") if "=" in item)
    lean = subprocess.run(["lake", "env", "sh", "-c", "command -v lean"], cwd=project, capture_output=True,
                          text=True, check=True).stdout.strip()
    return env, lean


def run_lean(lean: str, args: list[str], path: Path, env: dict[str, str], cwd: Path, timeout: float) -> dict[str, Any]:
    """One `lean` process on `path`: its exit code, wall time, CPU time and peak resident memory."""
    with tempfile.TemporaryFile() as log:  # a file, not a pipe: a long error log cannot stall `lean`
        start = time.perf_counter()
        proc = subprocess.Popen([lean, *args, str(path)], cwd=cwd, env=env, stdout=log, stderr=subprocess.STDOUT)
        deadline = start + timeout
        while True:
            pid, status, usage = os.wait4(proc.pid, os.WNOHANG)
            if pid:
                break
            if time.perf_counter() > deadline:
                proc.kill()
                os.wait4(proc.pid, 0)
                return {"timeout": True, "wall_s": round(time.perf_counter() - start, 3)}
            time.sleep(0.01)
        wall = time.perf_counter() - start
        log.seek(0)
        output = log.read().decode(errors="replace")
    return {
        "exit": os.waitstatus_to_exitcode(status),
        "wall_s": round(wall, 3),
        "cpu_s": round(usage.ru_utime + usage.ru_stime, 3),
        "max_rss_mib": round(usage.ru_maxrss / 1024, 1),
        "output_tail": output[-600:],
    }


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--project", required=True, type=Path, help="the Lake project the run checked files in")
    ap.add_argument("--run", required=True, type=Path, help="the pilot's run directory, holding *.jsonl logs")
    ap.add_argument("--timeout", type=float, default=600.0)
    ap.add_argument("--out", type=Path, default=None, help="results JSON (default: <run>/replay.json)")
    args = ap.parse_args()

    project = args.project.resolve()
    env, lean = lake_environment(project)
    lakefile = read_lakefile(project)
    rows: list[dict[str, Any]] = []
    for log in sorted(args.run.glob("*.jsonl")):
        events = [json.loads(line) for line in log.read_text(encoding="utf-8").splitlines() if line.strip()]
        start = next((e for e in events if e.get("event") == "start"), None)
        if start is None or not start.get("work_file"):
            continue
        work = Path(start["work_file"])
        if not work.is_absolute():  # logs in this repository give paths relative to the project
            work = project / work
        module = extract_header_info(work, project)["module_name"]
        opts = [f"-D{k}={v}" for k, v in lean_options_for(lakefile, module).items()]
        cands = log.with_name(log.stem + ".candidates")
        checks = [{"kind": "baseline", "sha": start["baseline_candidate"], "leanboost_compiled": True,
                   "leanboost_s": start.get("baseline_s")}]
        checks += [{"kind": "candidate", "sha": e["candidate"], "leanboost_compiled": e.get("compiled"),
                    "leanboost_s": e.get("check_s"), "target": e.get("target"), "accepted": e.get("accepted")}
                   for e in events if e.get("event") == "iteration" and e.get("candidate")]
        for check in checks:
            # Next to the original, so that relative paths and the module's directory are the same.
            tmp = work.with_name(f"LbReplay_{check['sha'][:12]}.lean")
            tmp.write_text((cands / f"{check['sha']}.lean").read_text(encoding="utf-8"), encoding="utf-8")
            try:
                res = run_lean(lean, opts, tmp, env, project, args.timeout)
            finally:
                tmp.unlink(missing_ok=True)
            plain_ok = res.get("exit") == 0
            row = {"log": log.name, **check, **res, "plain_compiled": plain_ok,
                   "agree": None if res.get("timeout") else plain_ok == bool(check["leanboost_compiled"])}
            rows.append(row)
            print(f"{log.stem} {check['kind']} {check['sha'][:10]}: plain {res.get('wall_s')} s "
                  f"cpu {res.get('cpu_s')} s, compiled {plain_ok}, agrees {row['agree']}", flush=True)

    timed = [r for r in rows if not r.get("timeout")]
    summary = {
        "checks": len(rows),
        "timeouts": len(rows) - len(timed),
        "verdict_disagreements": [r for r in timed if r["agree"] is False],
        "plain_wall_s": round(sum(r["wall_s"] for r in timed), 1),
        "plain_cpu_s": round(sum(r["cpu_s"] for r in timed), 1),
        "plain_median_wall_s": round(statistics.median(r["wall_s"] for r in timed), 3) if timed else None,
        "plain_peak_rss_mib": max((r["max_rss_mib"] for r in timed), default=None),
        "leanboost_check_s": round(sum(float(r["leanboost_s"] or 0) for r in rows), 1),
    }
    out = args.out or args.run / "replay.json"
    out.write_text(json.dumps({"summary": summary, "rows": rows}, indent=1), encoding="utf-8")
    print(json.dumps({k: v for k, v in summary.items() if k != "verdict_disagreements"}, indent=1))
    print(f"verdict disagreements: {len(summary['verdict_disagreements'])}; details in {out}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
