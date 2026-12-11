#!/usr/bin/env python3
"""Run `leanboost-discover` over several files of one project within one LLM budget, and measure leanboost.

For each file, in order: start a fresh leanboost daemon, run the loop on the file in place with the
Bedrock proposer (`experiments/discover-pilot/bedrock_proposer.py`), then save what it changed as `<run>/<name>.diff` and
restore the file, so the checkout ends as it started. Files run one at a time; the run stops starting new
ones when the ledger cannot cover another call.

Besides the loop's own logs, it records the CPU time (user + system) of the daemon and every process
under it, workers included, and the peak of their summed proportional memory (PSS), sampled each second.
`experiments/discover-pilot/replay_plain_lean.py` then checks the same candidates with plain Lean for the comparison.

    experiments/discover-pilot/discover_pilot.py --project ~/papers/formal-papers --run ~/papers/runs/pilot-1 \\
      --budget-usd 25 PaperLib/A.lean PaperLib/B.lean
"""

from __future__ import annotations

import argparse
import json
import os
import shlex
import signal
import subprocess
import sys
import threading
import time
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
SRC = HERE.parent.parent / "src"  # the leanboost checkout this folder is part of
sys.path.insert(0, str(SRC))
sys.path.insert(0, str(HERE))

from bedrock_proposer import ledger_spent  # noqa: E402

from leanboost.session import _rpc, ensure_daemon  # noqa: E402

CLK_TCK = os.sysconf("SC_CLK_TCK")
MIN_CALL_USD = 1.05  # about one call's worst case (32K tokens out, a 150 KB file in) at the default prices


def process_tree(root_pid: int) -> list[int]:
    """`root_pid` and every live process under it."""
    children: dict[int, list[int]] = {}
    for entry in os.listdir("/proc"):
        if not entry.isdigit():
            continue
        try:
            stat = Path(f"/proc/{entry}/stat").read_text()
        except OSError:
            continue
        ppid = int(stat.rsplit(")", 1)[1].split()[1])
        children.setdefault(ppid, []).append(int(entry))
    tree, todo = [], [root_pid]
    while todo:
        pid = todo.pop()
        tree.append(pid)
        todo += children.get(pid, [])
    return tree


def tree_cpu_s(root_pid: int) -> float:
    """CPU seconds of the tree: each live process's own time plus that of the children it has reaped. A worker
    that exits is reaped by the daemon, so its time stays counted."""
    total = 0
    for pid in process_tree(root_pid):
        try:
            fields = Path(f"/proc/{pid}/stat").read_text().rsplit(")", 1)[1].split()
        except OSError:
            continue
        total += sum(int(fields[i]) for i in (11, 12, 13, 14))  # utime, stime, cutime, cstime
    return total / CLK_TCK


def tree_pss_mib(root_pid: int) -> float:
    total_kib = 0
    for pid in process_tree(root_pid):
        try:
            for line in Path(f"/proc/{pid}/smaps_rollup").read_text().splitlines():
                if line.startswith("Pss:"):
                    total_kib += int(line.split()[1])
                    break
        except OSError:
            continue
    return total_kib / 1024


class PeakMemory(threading.Thread):
    def __init__(self, root_pid: int) -> None:
        super().__init__(daemon=True)
        # Not `_stop`: `threading.Thread` has a method of that name, which `join` calls.
        self.root_pid, self.peak_mib, self._done = root_pid, 0.0, threading.Event()

    def run(self) -> None:
        while not self._done.wait(1.0):
            self.peak_mib = max(self.peak_mib, tree_pss_mib(self.root_pid))

    def stop(self) -> float:
        self._done.set()
        self.join(5)
        return round(self.peak_mib, 1)


def proposer_command(ledger: Path, budget_usd: float, extra: str) -> str:
    """The `--proposer-cmd` for `leanboost-discover`. `--no-project`: the proposer needs only `anthropic`, and
    without it `uv` would build the leanboost checkout this script sits in for every call."""
    return (f"uv run --quiet --no-project --with 'anthropic[bedrock]' {shlex.quote(str(HERE / 'bedrock_proposer.py'))} "
            f"--ledger {shlex.quote(str(ledger))} --budget-usd {budget_usd} {extra}")


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("files", nargs="+", help="files to run the loop on, relative to --project")
    ap.add_argument("--project", required=True, type=Path)
    ap.add_argument("--run", required=True, type=Path, help="directory for logs, diffs and the summary")
    ap.add_argument("--budget-usd", required=True, type=float)
    ap.add_argument("--ledger", type=Path, default=None, help="default: <run>/ledger.jsonl")
    ap.add_argument("--mode", default="simplify", choices=("auto", "speed", "simplify", "pareto"))
    ap.add_argument("--max-iters", type=int, default=8)
    ap.add_argument("--max-attempts-per-target", type=int, default=3)
    ap.add_argument("--timeout", type=float, default=300.0, help="per Lean check, seconds")
    ap.add_argument("--proposer-timeout", type=float, default=400.0)
    ap.add_argument("--proposer-args", default="", help="extra arguments for bedrock_proposer.py")
    args = ap.parse_args()

    project, run = args.project.resolve(), args.run.resolve()
    run.mkdir(parents=True, exist_ok=True)
    ledger = (args.ledger or run / "ledger.jsonl").resolve()
    sdir = run / "session"
    proposer = proposer_command(ledger, args.budget_usd, args.proposer_args)
    env = {**os.environ, "PYTHONPATH": str(SRC)}
    session = [sys.executable, "-m", "leanboost.session"]
    # A rerun into the same run directory keeps the files already done and skips them.
    summary_path = run / "pilot.json"
    results: list[dict[str, Any]] = json.loads(summary_path.read_text())["files"] if summary_path.exists() else []
    done_files = {r["file"] for r in results}

    # Each file is restored from git after its loop, so edits of your own in it would be lost.
    dirty = subprocess.run(["git", "status", "--porcelain", "--", *args.files], cwd=project,
                           capture_output=True, text=True, check=True).stdout.strip()
    if dirty:
        print(f"uncommitted changes in the files to run, commit or stash them first:\n{dirty}", file=sys.stderr)
        return 2
    # Stopping the run (systemctl stop, kill) restores the file being worked on, as the end of a loop does.
    signal.signal(signal.SIGTERM, lambda *_: sys.exit(143))

    def run_loop(rel: str, name: str) -> subprocess.CompletedProcess:
        proc = subprocess.run(
            [sys.executable, "-m", "leanboost.discover", rel, "--root", str(project), "--session-dir", str(sdir),
             "--mode", args.mode, "--max-iters", str(args.max_iters),
             "--max-attempts-per-target", str(args.max_attempts_per_target), "--timeout", str(args.timeout),
             "--proposer-cmd", proposer, "--proposer-timeout", str(args.proposer_timeout),
             "--log", str(run / f"{name}.jsonl"), "--json"],
            cwd=project, env=env, capture_output=True, text=True)
        proc.cpu_s = tree_cpu_s(daemon_pid) - cpu0  # read before the daemon stops
        proc.wall_s = time.perf_counter() - wall0
        return proc

    for rel in args.files:
        if rel in done_files:
            print(f"{rel}: already done in this run, skipping", flush=True)
            continue
        spent = ledger_spent(ledger)
        if spent + MIN_CALL_USD > args.budget_usd:
            print(f"budget: ${spent:.2f} of ${args.budget_usd:.2f} spent, stopping before {rel}", flush=True)
            break
        name = rel.replace("/", ".").removesuffix(".lean")
        subprocess.run([*session, "stop", "--root", str(project), "--session-dir", str(sdir)], env=env,
                       capture_output=True)
        sock = ensure_daemon(sdir, project)
        daemon_pid = int(_rpc(sock, {"op": "ping"}, 10.0)["pid"])
        cpu0, wall0 = tree_cpu_s(daemon_pid), time.perf_counter()
        memory = PeakMemory(daemon_pid)
        memory.start()
        print(f"[{name}] loop starts (spent so far ${spent:.2f})", flush=True)
        try:
            done = run_loop(rel, name)
        finally:
            peak = memory.stop()
            diff = subprocess.run(["git", "diff", "--", rel], cwd=project, capture_output=True, text=True).stdout
            (run / f"{name}.diff").write_text(diff, encoding="utf-8")
            subprocess.run(["git", "checkout", "--", rel], cwd=project, check=True)
            subprocess.run([*session, "stop", "--root", str(project), "--session-dir", str(sdir)], env=env,
                           capture_output=True)
        wall, cpu = done.wall_s, done.cpu_s
        (run / f"{name}.stderr").write_text(done.stderr, encoding="utf-8")
        try:
            report = json.loads(done.stdout)
        except json.JSONDecodeError:
            report = {"ok": False, "error": f"discover exited {done.returncode}", "stdout": done.stdout[-2000:]}
        row = {"file": rel, "ok": report.get("ok"), "error": report.get("error"), "accepted": report.get("accepted"),
               "iterations": report.get("iterations"), "diff": report.get("diff"), "wall_s": round(wall, 1),
               "leanboost_cpu_s": round(cpu, 1), "leanboost_peak_pss_mib": peak,
               "spent_usd_after": round(ledger_spent(ledger), 3)}
        results.append(row)
        print(f"[{name}] accepted {row['accepted']}/{row['iterations']}, {row['wall_s']} s wall, "
              f"leanboost cpu {row['leanboost_cpu_s']} s, peak {peak} MiB, spent ${row['spent_usd_after']:.2f}",
              flush=True)
        summary_path.write_text(json.dumps({"files": results}, indent=1), encoding="utf-8")
    return 0


if __name__ == "__main__":
    sys.exit(main())
