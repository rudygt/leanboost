"""Measure rule activity in historical edits without checking out or executing any revision."""
import argparse
import json
import subprocess
from collections import Counter
from pathlib import Path

from scan import hints


def replay(repo: Path, rev: str, limit: int, folder: str):
    def git(*args):
        return subprocess.check_output(["git", "-C", repo, *args]).decode()

    tip = git("rev-parse", "--verify", "--end-of-options", rev + "^{commit}").strip()
    history = git("rev-list", "--parents", "--first-parent", "-n", str(limit), tip)
    for row in history.splitlines():
        # Root, shallow boundary and merge commits do not provide a simple before/after pair.
        if len(row.split()) != 2:
            continue
        child, parent = row.split()
        paths = git("diff", "--no-ext-diff", "--no-renames", "--diff-filter=M",
                    "--name-only", "-z", parent, child, "--", folder)
        for path in paths.split("\0"):
            if not path.endswith(".lean"):
                continue
            def counts(version):
                return Counter(rule for rule, _, _ in hints(git("cat-file", "blob", version + ":" + path)))
            before, after = counts(parent), counts(child)
            yield dict(commit=child, path=path, before=before, after=after,
                       fewer=before - after, more=after - before)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("repo", type=Path)
    cli.add_argument("rev", help="Newest commit included in the sample")
    cli.add_argument("--limit", type=int, default=100)
    cli.add_argument("--folder", default=".")
    args = cli.parse_args()
    if args.limit < 1:
        cli.error("--limit must be positive")
    for record in replay(args.repo, args.rev, args.limit, args.folder):
        print(json.dumps(record, ensure_ascii=False))
