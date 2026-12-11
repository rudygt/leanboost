#!/usr/bin/env python3
"""Time leanboost on a PFR file: the steps behind the README's "Measured" table.

Needs a built checkout of https://github.com/teorth/pfr (`lake exe cache get && lake build`); for the
native column, also `leanboost-session native` in it. Each repetition copies the file (default
`PFR/Endgame.lean`) to `PFR/LeanboostTiming.lean` and times, as separate CLI processes:

1. `lake env lean` on the copy (interpreted mode only: native code does not change it),
2. the first `leanboost-session check` after stopping the daemon (worker start and whole file),
3. the same check again, nothing changed,
4. a theorem appended at the end,
5. `skip` inserted after the first `:= by` line between lines 200 and 300 (a proof in the middle).

Each check starts as soon as the previous one ends (`--pause 0`), as the README table was measured.
A pause lets the worker finish the file's last command between checks, as it does while an agent
reads a result. Prints every sample, then the median of each step. The first repetition after the
machine has been idle can be seconds slower while the OS reads Mathlib from disk again.

    scripts/bench_pfr.py --project ~/pfr --mode native --reps 3
"""

from __future__ import annotations

import argparse
import json
import os
import shutil
import statistics
import subprocess
import sys
import time
from pathlib import Path

COPY = "PFR/LeanboostTiming.lean"
APPENDED = "\ntheorem leanboost_timing_extra (n : ℕ) : n + 0 = n := by simp\n"


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--project", required=True, type=Path, help="a built PFR checkout")
    ap.add_argument("--file", default="PFR/Endgame.lean", help="the file to time, relative to --project")
    ap.add_argument("--mode", choices=("native", "interpreted"), default="native",
                    help="interpreted sets LEANBOOST_NO_NATIVE=1 (default: native)")
    ap.add_argument("--reps", type=int, default=3)
    ap.add_argument("--pause", type=float, default=0.0, help="seconds between checks (default: 0)")
    ap.add_argument("--src", type=Path, default=Path(__file__).resolve().parent.parent / "src",
                    help="the leanboost sources to time (default: this checkout's)")
    args = ap.parse_args()

    project = args.project.resolve()
    original = project / args.file
    copy = project / COPY
    if not original.is_file():
        ap.error(f"no such file: {original}")
    if copy.exists():
        ap.error(f"{copy} exists; remove it first")
    env = {**os.environ, "PYTHONPATH": str(args.src.resolve()),
           "LEANBOOST_NO_NATIVE": "1" if args.mode == "interpreted" else "0", "LEANBOOST_CHECK_FIX": "0"}
    session = [sys.executable, "-m", "leanboost.session"]

    def run(cmd: list[str]) -> tuple[float, str]:
        start = time.perf_counter()
        done = subprocess.run(cmd, cwd=project, env=env, text=True, capture_output=True)
        elapsed = time.perf_counter() - start
        if done.returncode != 0:
            raise RuntimeError(f"{' '.join(cmd)} exited {done.returncode}:\n{done.stdout[-2000:]}{done.stderr[-2000:]}")
        return elapsed, done.stdout

    def check(*flags: str) -> tuple[float, str]:
        time.sleep(args.pause)
        return run([*session, "check", COPY, *flags])

    def stop() -> None:
        subprocess.run([*session, "stop", "--root", "."], cwd=project, env=env, capture_output=True)

    samples: dict[str, list[float]] = {}

    def record(rep: int, step: str, seconds: float, extra: str = "") -> None:
        samples.setdefault(step, []).append(seconds)
        print(f"{args.mode} {rep} {step}: {seconds:.3f} s{extra}", flush=True)

    try:
        for rep in range(1, args.reps + 1):
            shutil.copyfile(original, copy)
            if args.mode == "interpreted":
                record(rep, "lake env lean", run(["lake", "env", "lean", COPY])[0])
            stop()
            record(rep, "first check", check()[0])
            status = json.loads(run([*session, "status", "--root", "."])[1])
            worker = status["workers"][0]
            if worker.get("native") != (args.mode == "native"):
                raise RuntimeError(f"expected a {args.mode} worker, got {worker}")
            record(rep, "of which worker start", float(worker["startup_s"]))
            record(rep, "nothing changed", check()[0])
            with copy.open("a", encoding="utf-8") as f:
                f.write(APPENDED)
            record(rep, "theorem appended", check()[0])
            lines = copy.read_text(encoding="utf-8").splitlines(keepends=True)
            at = next(i for i in range(200, 299) if lines[i - 1].rstrip("\n").endswith(":= by"))
            indent = lines[at][: len(lines[at]) - len(lines[at].lstrip())]
            lines.insert(at, f"{indent}skip\n")
            copy.write_text("".join(lines), encoding="utf-8")
            seconds, out = check("--json")
            res = json.loads(out)
            record(rep, "proof edited mid-file", seconds,
                   f" (reused {res.get('reused_cmds')} commands, re-elaborated {res.get('added_cmds')})")
            stop()
    finally:
        stop()
        copy.unlink(missing_ok=True)

    print(f"\nMedians of {args.reps} ({args.mode}, pause {args.pause:g} s):")
    for step, values in samples.items():
        print(f"  {step:<24} {statistics.median(values):.3f} s  [{min(values):.3f}, {max(values):.3f}]")
    return 0


if __name__ == "__main__":
    sys.exit(main())
