#!/usr/bin/env python3
"""Refuse to publish anything private: the gate every commit to this repo passes.

Scans every file git tracks (or the paths given, or with `--staged` what is staged for the next commit,
as the pre-commit hook does) for what must never reach a public repo:
home-directory paths, AWS account ids and ARNs, cloud and forge credentials, private keys, and
email addresses other than GitHub no-reply ones. Exit 1 lists each hit as `path:line: kind`.

A line that must keep a match on purpose (a test fixture, say) ends with `public-ok: <reason>`.
"""

from __future__ import annotations

import os
import re
import subprocess
import sys
from pathlib import Path

CHECKS = {
    "home directory path": re.compile(r"/(?:home|Users)/[A-Za-z0-9._-]+/"),
    "Windows user path": re.compile(r"[A-Za-z]:\\Users\\[^\\\s]+", re.IGNORECASE),
    "AWS ARN with account id": re.compile(r"arn:aws[a-z-]*:[a-z0-9-]+:[a-z0-9-]*:\d{12}:"),
    "AWS account id": re.compile(r"(?i)account[_ -]?id\W{0,4}\d{12}\b"),
    "AWS access key": re.compile(r"\b(?:AKIA|ASIA)[0-9A-Z]{16}\b"),
    "GitHub token": re.compile(r"\b(?:ghp|gho|ghu|ghs|ghr|github_pat)_[A-Za-z0-9_]{20,}"),
    "API key": re.compile(r"\bsk-(?:ant-|proj-)?[A-Za-z0-9_-]{20,}"),
    "private key": re.compile(r"-----BEGIN [A-Z ]*PRIVATE KEY-----"),
    "email address": re.compile(r"\b[A-Za-z0-9._%+-]+@[A-Za-z0-9.-]+\.[A-Za-z]{2,}\b"),
}
ALLOWED_EMAIL = re.compile(r"@users\.noreply\.github\.com$|@example\.(?:com|org|invalid)$|^noreply@")
WAIVER = "public-ok:"
BINARY_SNIFF = 8192


def tracked(root: Path) -> list[Path]:
    out = subprocess.run(["git", "-C", str(root), "ls-files", "-z"], capture_output=True, check=True)
    return [root / name for name in out.stdout.decode().split("\0") if name]


def staged(root: Path) -> list[tuple[str, bytes]]:
    """The staged version of each file the next commit adds or changes (not the working tree's)."""
    git = ["git", "-C", str(root)]
    names = subprocess.run([*git, "diff", "--cached", "--name-only", "-z", "--diff-filter=ACMR"],
                           capture_output=True, check=True).stdout
    return [(name, subprocess.run([*git, "cat-file", "blob", f":{name}"], capture_output=True, check=True).stdout)
            for name in (os.fsdecode(n) for n in names.split(b"\0")) if name]


def hits(raw: bytes) -> list[tuple[int, str]]:
    if b"\0" in raw[:BINARY_SNIFF]:
        return [(0, "binary file (publish text sources only, or review it by hand and waive it here)")]
    found = []
    for number, line in enumerate(raw.decode("utf-8", errors="replace").splitlines(), 1):
        if WAIVER in line:
            continue
        for kind, pattern in CHECKS.items():
            for match in pattern.finditer(line):
                if kind == "email address" and ALLOWED_EMAIL.search(match.group(0)):
                    continue
                found.append((number, kind))
    return found


def main(argv: list[str]) -> int:
    root = Path(subprocess.run(["git", "rev-parse", "--show-toplevel"], capture_output=True, text=True,
                               check=True).stdout.strip())
    if argv == ["--staged"]:
        files = staged(root)
    else:
        paths = [Path(p).resolve() for p in argv] or tracked(root)
        files = [(str(p.relative_to(root)), p.read_bytes()) for p in paths if p.is_file()]
    bad = 0
    for name, raw in files:
        if (root / name).resolve() == Path(__file__).resolve():
            continue  # this file spells the patterns out
        for number, kind in hits(raw):
            print(f"{name}:{number}: {kind}")
            bad += 1
    if bad:
        print(f"check-public: {bad} finding(s); fix them or mark a deliberate line with `{WAIVER} <reason>`")
        return 1
    print(f"check-public: {len(files)} file(s) clean")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
