"""Shuffle Lean modules without giving extra lottery tickets to files with more hints."""
import argparse
from collections import Counter
import json
from pathlib import Path
import random


def schedule(paths, history, seed=None, exclude=(), cooldown=0):
    """History runs oldest to newest, including attempts with no accepted changes."""
    if cooldown < 0:
        raise ValueError("cooldown must be nonnegative")
    visits = Counter(history)
    recent = set(history[-cooldown:]) if cooldown else set()
    eligible = sorted(set(paths).difference(exclude, recent))
    random.Random(seed).shuffle(eligible)
    # Stable sorting preserves the shuffle within each visit count.
    return sorted(eligible, key=lambda path: visits[path])


def paths_in(path):
    if path:
        for line in path.read_text().splitlines():
            if line.strip() and not line.lstrip().startswith("#"):
                yield line.strip()


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("hints", type=Path, help="JSONL from scan.py")
    cli.add_argument("--history", type=Path, help="One attempted relative path per line")
    cli.add_argument("--exclude", type=Path, help="One frozen or currently assigned path per line")
    cli.add_argument("--cooldown", type=int, default=0, help="Skip the last N attempts")
    cli.add_argument("--seed", type=int, help="Replay a specific shuffle")
    cli.add_argument("--limit", type=int)
    args = cli.parse_args()
    if args.cooldown < 0 or (args.limit is not None and args.limit < 0):
        cli.error("limit and cooldown must be nonnegative")
    with args.hints.open() as stream:
        modules = {json.loads(row)["path"] for row in stream if row.strip()}
    order = schedule(modules, list(paths_in(args.history)), args.seed,
                     paths_in(args.exclude), args.cooldown)
    for path in order[:args.limit]:
        print(path)
