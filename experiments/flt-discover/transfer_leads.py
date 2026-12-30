"""Find other uses of lemmas replaced in an accepted Lean source diff."""

import argparse
import csv
import difflib
import re
import sys
from collections import defaultdict
from pathlib import Path

DECL = re.compile(
    r"^(?:(?:private|protected|noncomputable|unsafe) )*"
    r"(?:lemma|theorem|instance|def|example|abbrev|structure|class)\s+(?:_root_\.)?(\S+)"
)
QUALIFIED = re.compile(r"\b[A-Z]\w*(?:\.[\w']+)+")
WORD = re.compile(r"[\w']+")


def sources(root):
    return sorted(p for p in root.rglob("*.lean") if ".lake" not in p.relative_to(root).parts)


def symbols(lines):
    found = set()
    for line in lines:
        for name in QUALIFIED.findall(line.partition("--")[0]):
            # Ignore short projections and namespaces without descriptive lemma names.
            parts = name.split(".")
            while len(parts) > 1 and (parts[-1].startswith("infer") or
                                      parts[-1] in {"mp", "mpr", "le", "symm", "trans"}):
                parts.pop()
            if len(parts) > 1 and parts[0] != "By" and "_" in parts[-1] and len(parts[-1]) >= 6:
                found.add(".".join(parts))
    return found


def edits(before, after):
    for path in sources(after):
        rel = path.relative_to(after)
        original = before / rel
        if not original.is_file():
            continue
        a, b = original.read_text().splitlines(), path.read_text().splitlines()
        if a == b:
            continue
        for tag, i, j, k, end in difflib.SequenceMatcher(None, a, b, autojunk=False).get_opcodes():
            if tag != "replace":
                continue
            old, new = symbols(a[i:j]), symbols(b[k:end])
            if old - new and new - old:
                yield str(rel), k + 1, old - new, new - old


def family(word):
    # A strict bound can also be used for a weak goal. Keep the actual spelling in output.
    return "_".join("le" if part == "lt" else part for part in word.split("_"))


def leads(before, after, search, max_hits=25):
    changes = list(edits(before, after))
    wanted = {family(x.split(".")[-1]) for _, _, old, _ in changes for x in old}
    index = defaultdict(list)
    for path in sources(search):
        rel = str(path.relative_to(search))
        decl = ""
        for num, line in enumerate(path.read_text().splitlines(), 1):
            match = DECL.match(line)
            if match:
                decl = match[1]
                continue
            if not decl:
                continue
            for word in set(WORD.findall(line.partition("--")[0])):
                if "_" in word and family(word) in wanted:
                    index[family(word)].append((rel, decl, num, word))
    rows = []
    for source, line, old, new in changes:
        evidence = defaultdict(list)
        for ref in sorted(old):
            candidates = index[family(ref.split(".")[-1])]
            if max_hits and len(candidates) > max_hits:
                continue
            for path, decl, num, word in candidates:
                if source != path and decl not in new:
                    evidence[path, decl].append((num, word))
        for (path, decl), hits in evidence.items():
            first = None
            for num, word in sorted(set(hits)):
                if first is None or num - first > 10:
                    first = num
                    words = set()
                    rows.append((path, first, decl, words, source, line, old, new))
                words.add(word)
    return sorted(rows, key=lambda r: (-len(r[3]), len(r[6]) + len(r[7]), r[0], r[1], r[4], r[5]))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("before", type=Path)
    parser.add_argument("after", type=Path)
    parser.add_argument("--search", type=Path, help="Defaults to the after tree")
    parser.add_argument("--max-hits", type=int, default=25,
                        help="Skip names with more than this many hits, 0 keeps all")
    args = parser.parse_args()
    if args.max_hits < 0:
        parser.error("--max-hits must be nonnegative")
    for root in (args.before, args.after, args.search or args.after):
        if not sources(root):
            parser.error(f"No Lean sources in {root}")
    writer = csv.writer(sys.stdout, delimiter="\t", lineterminator="\n")
    writer.writerow(["path", "line", "declaration", "matched", "source", "source_line",
                     "removed", "introduced"])
    for row in leads(args.before, args.after, args.search or args.after, args.max_hits):
        writer.writerow([", ".join(sorted(x)) if isinstance(x, set) else x for x in row])


if __name__ == "__main__":
    main()
