"""Read-only proof improvement hints. The scanner never edits or executes the input."""
from __future__ import annotations

import argparse
import hashlib
import json
import re
import sys
from collections import Counter
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[3] / "src"))
from leanboost.places import mask

# Keep rule names stable across scans and replay logs.
RULES = {
    "term-proof": ("proof", "Try the existing term directly. Check expected-type inference."),
    "direct-lemma": ("proof", "Try the named lemma directly, with arguments inferred from the goal."),
    "change-simp": ("proof", "Test unfolding the definition in simp. Keep intentional coercions."),
    "finite-setup": ("scope", "Check for one narrower shared Fintype instance within this file."),
    "omit-scope": ("review", "Review binder scope and compare declaration signatures before any edit."),
}
NAME = r"[^\W\d][\w']*(?:\.[^\W\d][\w']*)*"
TERM = re.compile(rf":=\s+by\s+(?:rfl|exact[ \t]+{NAME})[ \t]*$", re.M)
CHANGE = re.compile(r"^( +)change +([^\n]+)\n\1simp(?: |$)", re.M)
SIMP = re.compile(r"^ +simp +\[([^\[\]\n]+)\] *$", re.M)
FINITE = re.compile(r"^ +letI? +:= +Fintype\.ofFinite(?: +|$)", re.M)
OMIT = re.compile(r"^omit +[^\n]+? +in *$", re.M)


def hints(text: str):
    """Yield rule, one-based source line and theme-specific evidence."""
    code = mask(text)
    for m in TERM.finditer(code):
        # Avoid calling the first line of a multiline term or tactic sequence a proof.
        after = code[m.end():].lstrip("\n")
        if after and after[0].isspace():
            continue
        yield "term-proof", code.count("\n", 0, m.start()) + 1, {}
    for m in CHANGE.finditer(code):
        if not re.search(r"\bat\b", m[2]):
            yield "change-simp", code.count("\n", 0, m.start()) + 1, {}
    for m in SIMP.finditer(code):
        names = [s.strip() for s in m[1].split(",")]
        if 1 <= len(names) <= 4 and all(re.fullmatch(NAME, name) for name in names):
            yield "direct-lemma", code.count("\n", 0, m.start()) + 1, {"names": names}
    hits = [code.count("\n", 0, m.start()) + 1 for m in FINITE.finditer(code)]
    if len(hits) >= 3:
        yield "finite-setup", hits[0], {"lines": hits}
    for m in OMIT.finditer(code):
        yield "omit-scope", code.count("\n", 0, m.start()) + 1, {}


def scan(root: Path, emit: bool = False):
    files = 0
    counts, modules = Counter(), Counter()
    for path in sorted(root.rglob("*.lean")):
        rel = path.relative_to(root)
        if path.is_symlink() or any(p.startswith(".") for p in rel.parts):
            continue
        data = path.read_bytes()
        files += 1
        found = set()
        for rule, line, details in hints(data.decode("utf-8")):
            counts[rule] += 1
            found.add(rule)
            if emit:
                kind, advice = RULES[rule]
                print(json.dumps(dict(path=rel.as_posix(), line=line, rule=rule, kind=kind,
                                      sha256=hashlib.sha256(data).hexdigest(), verified=False,
                                      advice=advice, **details), ensure_ascii=False))
        modules.update(found)
    return dict(files=files, rules={r: dict(hits=counts[r], files=modules[r]) for r in RULES})


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("source", type=Path)
    cli.add_argument("--jsonl", action="store_true", help="Write unverified hints to stdout and counts to stderr.")
    args = cli.parse_args()
    if not args.source.is_dir():
        cli.error("Pass a directory containing Lean sources")
    print(json.dumps(scan(args.source, args.jsonl), indent=2), file=sys.stderr if args.jsonl else sys.stdout)
