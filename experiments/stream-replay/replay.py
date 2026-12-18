#!/usr/bin/env python3
"""Stage 1 of the streaming experiment: replay recorded proof searches through streaming `try_many`.

The recorded searches (LeanMR `trees-100-k16-b30.json`: 100 Lean Workbook theorems, BFS-Prover-V2-7B proposing
16 tactics per expansion, best-first, 30 expansions at most) fix every proposal, so Lean alone replays them. For
each expansion, in the recorded order, this builds the theorem with the tactics that lead to the expanded node and
a `sorry` there, and streams `try_many` over that node's recorded tactics (`--parallel` at a time, the recorded
10 s timeout, no stop on proof). From when each result reaches the client it scores three policies:

  wait-all   the client acts when the whole batch is back (today's `try_many`)
  proof      the client acts at the first proof, or when the batch is back if none proves
  stream     the client acts at the first useful result: a proof, or a new goal state

A result is useful by the recording's own flags (`proved`, or `new`: a state the tree had not seen), so the
policies are compared on the same work. It also checks the replay against the recording: each verdict, and the
goals of each new state.

With `--cancel`, every batch is cancelled at its first useful result instead, to measure how long the worker takes
to stop and how much tactic time cancelling saves.

Usage: replay.py --trees trees-100-k16-b30.json --project MATHLIB_CHECKOUT --out run.jsonl
                 [--first 0] [--n 100] [--parallel 4] [--timeout 10] [--cancel]
"""

from __future__ import annotations

import argparse
import json
import statistics
import sys
import threading
import time
from pathlib import Path
from typing import Any

from leanboost.session import FileSessionPool

HEADER = "import Mathlib\nimport Aesop\nopen BigOperators Real Nat Topology Rat"


def node_source(statement: str, prefix: list[str]) -> tuple[str, int]:
    """The file for a node reached by `prefix`, and the line of its `sorry`, where the tactics are tried."""
    assert statement.endswith(":= by sorry"), statement[-40:]
    lines = [HEADER, "", statement[: -len(" sorry")]]
    for tac in prefix:
        lines.append("  " + tac.replace("\n", "\n    "))
    lines.append("  sorry")
    text = "\n".join(lines) + "\n"
    return text, text.count("\n")


def prefix_of(nodes: dict[int, dict[str, Any]], node_id: int) -> list[str]:
    path: list[str] = []
    n = nodes[node_id]
    while n["parent"] is not None:
        path.append(n["tactic"])
        n = nodes[n["parent"]]
    return path[::-1]


def norm_verdict(v: str) -> str:
    return "error" if v == "heartbeat" else v


def replay_tree(pool: FileSessionPool, tree: dict[str, Any], project: Path, args: argparse.Namespace,
                out: Any) -> None:
    nodes = {n["id"]: n for n in tree["nodes"]}
    by_node: dict[int, list[dict[str, Any]]] = {}
    for b in tree["branches"]:
        by_node.setdefault(b["node"], []).append(b)
    path = project / "ReplayStream" / f"{tree['id']}.lean"
    for exp_no, exp in enumerate(tree["expansions"]):
        branches = by_node.get(exp["node"], [])
        if not branches:
            continue
        tactics = [b["tactic"] for b in branches]
        useful = [b["verdict"] == "proved" or bool(b.get("new")) for b in branches]
        text, line = node_source(tree["statement"], prefix_of(nodes, exp["node"]))
        arrivals: dict[int, float] = {}
        t_ms: dict[int, float] = {}
        cancel = threading.Event()
        cancel_at: list[float] = []
        t0 = time.monotonic()

        def on_event(ev: dict[str, Any], t0: float = t0, useful: list[bool] = useful,
                     arrivals: dict[int, float] = arrivals, t_ms: dict[int, float] = t_ms,
                     cancel: threading.Event = cancel, cancel_at: list[float] = cancel_at) -> None:
            if ev.get("event") != "result":
                return
            i = int(ev["index"])
            arrivals[i] = (time.monotonic() - t0) * 1000.0
            if isinstance(ev.get("t_ms"), (int, float)):
                t_ms[i] = float(ev["t_ms"])
            if args.cancel and useful[i] and ev.get("status") in ("ok", "proved") and not cancel.is_set():
                cancel_at.append(arrivals[i])
                cancel.set()

        error = None
        try:
            res = pool.try_many(path, line, tactics, timeout=args.timeout, stop_on_proved=False,
                                max_parallel=args.parallel, text=text, on_event=on_event, cancel=cancel)
        except Exception as exc:  # noqa: BLE001 - recorded, and the replay goes on
            res, error = {}, f"{type(exc).__name__}: {exc}"
        final_ms = (time.monotonic() - t0) * 1000.0
        results = {r["index"]: r for r in res.get("results") or [] if isinstance(r, dict)}
        rows = []
        for i, b in enumerate(branches):
            r = results.get(i, {})
            goals_match = None
            if b["verdict"] == "ok" and r.get("status") == "ok" and b.get("child") is not None:
                want = [g.strip() for g in nodes[b["child"]]["goals"]]
                goals_match = [g.strip() for g in r.get("goals_after") or []] == want
            rows.append({
                "i": i, "recorded": b["verdict"], "recorded_ms": b["ms"], "useful": useful[i],
                "status": r.get("status"), "elab_ms": r.get("elab_ms"), "t_ms": t_ms.get(i),
                "arrive_ms": arrivals.get(i), "goals_match": goals_match,
                "error": (r.get("error") or "")[:160] if r.get("status") not in ("ok", "proved") else None,
            })
        record = {
            "tree": tree["id"], "exp": exp_no, "node": exp["node"], "depth": nodes[exp["node"]]["depth"],
            "gen_s": exp.get("gen_s"), "n": len(tactics), "final_ms": final_ms, "status": res.get("status"),
            "batch_ms": res.get("elab_ms"), "sync_ms": res.get("sync_ms"), "cached_cmds": res.get("cached_cmds"),
            "cancelled": res.get("cancelled"), "cancel_at_ms": cancel_at[0] if cancel_at else None,
            "error": error or (res.get("error") if not results else None), "rows": rows,
        }
        out.write(json.dumps(record, ensure_ascii=False) + "\n")
        out.flush()


def pct(xs: list[float], q: float) -> float:
    if not xs:
        return float("nan")
    xs = sorted(xs)
    return xs[min(len(xs) - 1, int(q * len(xs)))]


def summarize(path: Path) -> None:
    recs = [json.loads(line) for line in path.read_text(encoding="utf-8").splitlines() if line.strip()]
    ok = [r for r in recs if not r["error"]]
    print(f"expansions: {len(recs)} replayed, {len(recs) - len(ok)} failed to run")
    for r in recs:
        if r["error"]:
            print(f"  failed: {r['tree']} exp {r['exp']}: {str(r['error'])[:140]}")

    # Agreement with the recording.
    pairs: dict[tuple[str, str], int] = {}
    goal_checks = [row["goals_match"] for r in ok for row in r["rows"] if row["goals_match"] is not None]
    for r in ok:
        for row in r["rows"]:
            key = (norm_verdict(row["recorded"]), str(row["status"]))
            pairs[key] = pairs.get(key, 0) + 1
    agree = sum(n for (a, b), n in pairs.items() if a == b)
    total = sum(pairs.values())
    print(f"\nverdicts: {agree}/{total} agree with the recording ({100.0 * agree / max(1, total):.1f}%)")
    for (a, b), n in sorted(pairs.items(), key=lambda kv: -kv[1]):
        if a != b:
            print(f"  recorded {a:8s} replayed {b:9s} {n}")
    if goal_checks:
        print(f"new-state goals equal to the recording: {sum(goal_checks)}/{len(goal_checks)}")

    # When the client can act, per expansion (ms from sending the request).
    wait_all, proof, stream, gains = [], [], [], []
    slow, slow_fast_useful = 0, 0
    for r in ok:
        rows = r["rows"]
        end = r["final_ms"]
        proofs = [row["arrive_ms"] for row in rows if row["status"] == "proved" and row["arrive_ms"] is not None]
        uses = [row["arrive_ms"] for row in rows
                if row["useful"] and row["status"] in ("ok", "proved") and row["arrive_ms"] is not None]
        wait_all.append(end)
        proof.append(min(proofs) if proofs else end)
        first_use = min(uses) if uses else end
        stream.append(first_use)
        if uses:
            gains.append(end - first_use)
        longest = max((row["elab_ms"] or 0.0) for row in rows)
        if longest >= 1000.0:
            slow += 1
            if any(row["useful"] and row["status"] in ("ok", "proved") and (row["elab_ms"] or 0) <= 50.0
                   for row in rows):
                slow_fast_useful += 1

    def line(name: str, xs: list[float]) -> None:
        print(f"  {name:9s} total {sum(xs) / 1000.0:8.1f} s   median {statistics.median(xs):7.0f} ms   "
              f"p90 {pct(xs, 0.9):7.0f} ms   p99 {pct(xs, 0.99):7.0f} ms")

    if ok:
        print(f"\nwhen the client can act on an expansion ({len(ok)} expansions):")
        line("wait-all", wait_all)
        line("proof", proof)
        line("stream", stream)
        big = [g for g in gains if g >= 500.0]
        print(f"  stream acts earlier than wait-all in {sum(1 for g in gains if g > 0)} expansions; "
              f"by 500 ms or more in {len(big)}, saving {sum(big) / 1000.0:.1f} s there")
        print(f"  expansions whose slowest tactic took 1 s or more: {slow}; "
              f"with a useful result within 50 ms: {slow_fast_useful}")
        gen = [r["gen_s"] for r in ok if isinstance(r["gen_s"], (int, float))]
        if gen:
            print(f"  recorded model time over these expansions: {sum(gen):.1f} s")
        sync = [r["final_ms"] - (r["batch_ms"] or 0.0) for r in ok if r["batch_ms"] is not None]
        if sync:
            print(f"  outside the batch (elaborating the node's prefix, transport): median "
                  f"{statistics.median(sync):.0f} ms, total {sum(sync) / 1000.0:.1f} s")

    cancels = [r for r in ok if r["cancel_at_ms"] is not None]
    if cancels:
        stop = [r["final_ms"] - r["cancel_at_ms"] for r in cancels]
        print(f"\ncancelled at the first useful result: {len(cancels)} expansions")
        print(f"  from cancel to the batch's reply: median {statistics.median(stop):.0f} ms, "
              f"p90 {pct(stop, 0.9):.0f} ms, max {max(stop):.0f} ms")
        dropped = sum(1 for r in cancels for row in r["rows"] if row["status"] == "cancelled")
        print(f"  tactics stopped or never started: {dropped}")


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--trees", type=Path, required=True)
    ap.add_argument("--project", type=Path, required=True, help="a Lake checkout with Mathlib built")
    ap.add_argument("--out", type=Path, required=True)
    ap.add_argument("--first", type=int, default=0)
    ap.add_argument("--n", type=int, default=100)
    ap.add_argument("--parallel", type=int, default=4)
    ap.add_argument("--timeout", type=float, default=10.0)
    ap.add_argument("--cancel", action="store_true", help="cancel each batch at its first useful result")
    ap.add_argument("--summary-only", action="store_true")
    args = ap.parse_args()
    if args.summary_only:
        summarize(args.out)
        return 0
    trees = json.loads(args.trees.read_text(encoding="utf-8"))["trees"][args.first: args.first + args.n]
    project = args.project.resolve()
    pool = FileSessionPool(root=project, max_open=1)
    # Start the worker and import Mathlib before timing anything.
    warm = project / "ReplayStream" / "Warmup.lean"
    pool.check(warm, text=HEADER + "\n\nexample : True := trivial\n", timeout=900)
    t0 = time.monotonic()
    try:
        with args.out.open("a", encoding="utf-8") as out:
            for k, tree in enumerate(trees):
                replay_tree(pool, tree, project, args, out)
                print(f"[{time.monotonic() - t0:7.0f} s] {k + 1}/{len(trees)} {tree['id']}", file=sys.stderr,
                      flush=True)
    finally:
        pool.close()
    summarize(args.out)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
