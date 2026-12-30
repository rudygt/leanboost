"""Summarize paired runs, accounting separately for new sessions and warm edits."""
import json
from pathlib import Path
import sys

from replay import SPANS


def summarize(path):
    rows = [json.loads(line) for line in Path(path).read_text().splitlines()]
    trials = {r["trial"] for r in rows}
    expected = {(t, m, start, tactic) for t in trials for m, spans in SPANS.items()
                for start, tactic in [(0, "initial")] + [(a, b) for a, _ in spans
                                                        for b in ("rfl", "assumption", "simp", "restore")]}
    keys = {(r["trial"], r["module"], r["line"], r["tactic"]) for r in rows}
    if not rows or len(keys) != len(rows) or keys != expected:
        raise ValueError("incomplete or duplicated replay")
    if any(r["plain_ok"] != r["boost_ok"] or (r["tactic"] in ("initial", "restore")
                                              and not r["plain_ok"]) for r in rows):
        raise ValueError("status mismatch or rejected baseline")
    print(f'{len(rows)} pairs, {sum(r["plain_ok"] for r in rows)} accepted')
    for name in [*SPANS, "all", "warm", "first"]:
        batch = [r for r in rows if name == r["module"] or name == "all"
                 or (name == "warm" and r["line"]) or (name == "first" and not r["line"])]
        plain = sum(r["plain"] for r in batch)
        boost = sum(r["boost"] + r["setup"] + (r.get("close", 0) if name not in ("warm", "first") else 0)
                    for r in batch)
        print(f"{name:15} {len(batch):2} {plain:7.3f}s {boost:7.3f}s {plain/boost:.2f}x {1-boost/plain:.1%}")


if __name__ == "__main__":
    summarize(sys.argv[1] if len(sys.argv) > 1 else Path(__file__).with_name("paired.jsonl"))
