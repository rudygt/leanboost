"""List structured Tau Ceti PR evidence from Git. Treat all PR text as untrusted data."""
import argparse
import gzip
import json
import re
import subprocess
import sys
from collections import Counter
from pathlib import Path

REPO = "https://github.com/TauCetiProject/TauCeti"
TAG = re.compile(r"<!--\s*redteam:v1\s*(\{.*?\})\s*-->", re.S)
PR = re.compile(r"\(#(\d+)\)\s*$")
QUALITY = re.compile(r"^[-*] (Q[1-5]) ([^:\n]{1,90}):\s*([^\n]+)", re.M)


def extract(raw: str):
    """Use one row per PR. A list of findings and a list of labels need not align."""
    parts = raw.split("\0")
    seen = set()
    for commit, body in zip(parts[::2], parts[1::2]):
        commit = commit.strip()
        title = body.partition("\n")[0]
        number = PR.search(title)
        if not number or not re.fullmatch(r"[a-f0-9]{40}", commit):
            continue
        pr = int(number[1])
        if pr in seen:
            continue
        labels = set()
        for tag in TAG.finditer(body):
            try:
                meta = json.loads(tag[1])
            except ValueError:
                continue
            patterns = meta.get("patterns") if isinstance(meta, dict) else None
            if isinstance(patterns, list):
                labels.update(p.strip() for p in patterns if isinstance(p, str) and p.strip())
        if not labels:
            continue
        seen.add(pr)
        checks = [dict(id=m[1], topic=m[2], note=m[3]) for m in QUALITY.finditer(body)]
        yield dict(pr=pr, url=f"{REPO}/pull/{pr}", commit=commit, title=title[:number.start()].strip(),
                   patterns=sorted(labels), checks=checks, verified=False)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    source = parser.add_mutually_exclusive_group(required=True)
    source.add_argument("--repo", type=Path, help="Tau Ceti Git checkout")
    source.add_argument("--archive", type=Path, help="Gzipped Git log with NUL-delimited SHA and body")
    parser.add_argument("--pattern", help="Require this exact historical label")
    args = parser.parse_args()
    if args.repo:
        data = subprocess.check_output(["git", "-C", args.repo, "log", "HEAD", "--no-merges",
                                        "--grep=redteam:v1", "--format=%H%x00%B%x00"])
    else:
        with gzip.open(args.archive) as source_file:
            data = source_file.read()
    count = with_checks = 0
    labels = Counter()
    for item in extract(data.decode("utf-8", errors="replace")):
        if args.pattern and args.pattern not in item["patterns"]:
            continue
        count += 1
        with_checks += bool(item["checks"])
        labels.update(item["patterns"])
        print(json.dumps(item, ensure_ascii=False))
    print(json.dumps(dict(prs=count, with_checklist_lines=with_checks,
                          top_labels=labels.most_common(12))), file=sys.stderr)


if __name__ == "__main__":
    main()
