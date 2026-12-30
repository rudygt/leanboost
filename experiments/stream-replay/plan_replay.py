"""Compare dispatch orders on LeanMR's fixed tactic batches, with each tree held out.

Run with Python 3.10+ and the local sibling checkouts. No Lean process or network.
Top-k counts use logged verdicts. Times simulate independent lanes at fixed recorded
durations, ignoring startup, IPC, contention and cancellation overhead. Only closing
the current goal ends a batch early. No changes to the recorded search frontier.
"""

import argparse
import gzip
import heapq
import json
from collections import Counter, defaultdict
from pathlib import Path

MISC = Path(__file__).resolve().parents[3]
TREES = MISC / "leanmr/research/firecracker-clones/moat/results-trees/trees-100-k16-b30.json"
REPLAY = MISC / "leanmr-strategy/research/stream-replay/observe2.jsonl.gz"


def load(trees, replay):
    data = json.loads(trees.read_text())["trees"]
    logs = {}
    if replay:
        with gzip.open(replay, "rt") as f:
            for line in f:
                r = json.loads(line)
                key = r["tree"], r["node"]
                assert key not in logs and not r["error"] and not r["cancelled"]
                logs[key] = r["rows"]
    assert len({t["statement"] for t in data}) == len(data)
    batches = defaultdict(list)
    for tree in data:
        for b in tree["branches"]:
            key = tree["id"], b["node"]
            batch = batches[key]
            i = len(batch)
            if replay:
                row = logs[key][i]
                assert (row["i"], row["recorded"], row["recorded_ms"]) == (i, b["verdict"], b["ms"])
                ms, status = row["elab_ms"], row["status"]
            else:
                ms, status = b["ms"], b["verdict"]
            assert status in {"proved", "ok", "error", "heartbeat", "timeout"} and ms >= 0
            # Only features visible at dispatch. Preserve original order for ties.
            family = next(iter(b["tactic"].split()), "")
            batch.append(((family, b["count"] > 1), status == "proved", ms))
    if replay:
        assert {k: len(v) for k, v in logs.items()} == {k: len(v) for k, v in batches.items()}
    return batches


def timing(batch, lanes):
    """Return time to proof or exhaustion, plus time to collect every sibling."""
    ready = [0.0] * lanes
    first = float("inf")
    for _, closed, ms in batch:
        finish = ready[0] + ms
        heapq.heapreplace(ready, finish)
        if closed:
            first = min(first, finish)
    return min(first, max(ready)), max(ready)


def evaluate(batches, lanes):
    totals = defaultdict(Counter)
    held = defaultdict(Counter)
    for (tree, _), batch in batches.items():
        for feature, closed, ms in batch:
            for key in (None, feature):
                for stats in (totals[key], held[tree, key]):
                    stats.update(n=1, closed=int(closed), ms=ms)
    result = defaultdict(Counter)
    for (tree, _), batch in batches.items():
        prior = totals[None] - held[tree, None]
        assert prior["n"] > 0
        scores = {}
        for feature, _, _ in batch:
            group = totals[feature] - held[tree, feature]
            # Smooth each family with twenty observations at the training mean.
            n = group["n"] + 20
            p = (group["closed"] + 20 * prior["closed"] / prior["n"]) / n
            cost = (group["ms"] + 20 * prior["ms"] / prior["n"]) / n
            scores[feature] = {"recorded": 0, "probability": p, "probability/cost": p / cost,
                               "shortest": -cost, "longest": cost}
        for policy in next(iter(scores.values())):
            order = sorted(batch, key=lambda x: -scores[x[0]][policy])
            first, all_ms = timing(order, lanes)
            result[policy].update(
                first=int(order[0][1]),
                wave=int(any(row[1] for row in order[:lanes])),
                proofs=int(any(row[1] for row in order)),
                stop_ms=first,
                full_ms=all_ms,
                serial_ms=timing(order, 1)[0],
            )
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--trees", type=Path, default=TREES)
    parser.add_argument("--replay", type=Path, help="Complete matching LeanBoost observation log, e.g. " + str(REPLAY))
    parser.add_argument("--lanes", type=int, default=4)
    args = parser.parse_args()
    if args.lanes < 1:
        parser.error("--lanes must be positive")
    batches = load(args.trees, args.replay)
    print(len(batches), "batches,", sum(map(len, batches.values())), "attempts,", args.lanes, "lanes")
    print("order                 top1  wave  any   serial_s   stop_s    all_s")
    for policy, r in evaluate(batches, args.lanes).items():
        print(f"{policy:20} {r['first']:5} {r['wave']:5} {r['proofs']:4}"
              f" {r['serial_ms']/1000:10.1f} {r['stop_ms']/1000:8.1f} {r['full_ms']/1000:8.1f}")
