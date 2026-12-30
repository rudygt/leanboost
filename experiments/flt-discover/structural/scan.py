"""Find nearby repeated proof obligations and named arguments. Read-only, no Lean."""
import argparse
import csv
import re
import sys
from collections import defaultdict
from pathlib import Path


SURJECTION = re.compile(r"\b(?:obtain|rcases)\b.*\brfl\b.*?\.([\w']*surj(?:ective)?)(?:\W|$)")
ARG = re.compile(r"\((«[^»]+»|[\w']+)\s*:=\s*([^()\s]+)\s*\)")
DECL = re.compile(r"^(?:@\[.*?\]\s+)?(?:(?:private|protected|noncomputable)\s+)*"
                  r"(?:def|abbrev|theorem|lemma|instance|structure)\s+(?:_root_\.)?(\S+)")
FIELDS = re.compile(r"^  (map_[\w']+)\s+.*?:=\s*by\s*$")


def hits(source):
    """Keep source coordinates. A textual match still needs a mathematical check."""
    decl = field = ""
    for line, raw in enumerate(source.splitlines(), 1):
        code = raw.partition("--")[0].rstrip()
        if not code:
            continue
        if not code[0].isspace():
            match = DECL.match(code)
            decl, field = match[1].rstrip(":") if match else "", ""
            if match and (not decl or decl.startswith(("(", "[", "{"))):
                decl = f"anonymous@{line}"
        if not decl:
            continue
        if match := FIELDS.match(code):
            field = match[1]
        if match := SURJECTION.search(code):
            yield "surjection", match[1], line, decl, field
        for arg in ARG.finditer(code):
            key, value = arg.groups()
            if key == value or value.isdecimal():
                yield "named argument", key + " := " + value, line, decl, ""


def clusters(root, frozen, distance=80):
    """Group consecutive hits within a module. Report distinct lines, never token estimates."""
    for path in sorted(root.rglob("*.lean")):
        rel = path.relative_to(root)
        if ".lake" in rel.parts or str(rel) in frozen:
            continue
        groups = defaultdict(list)
        for kind, key, line, name, field in hits(path.read_text()):
            runs = groups[kind, key]
            if not runs or line - runs[-1][-1][0] > distance:
                runs.append([])
            if not runs[-1] or runs[-1][-1][0] != line:
                runs[-1].append((line, name, field))
        for (kind, key), runs in groups.items():
            for run in runs:
                if len(run) < 2:
                    continue
                # Do not let a shared spelling pull unrelated declarations into a structure.
                shared = {name for _, name, _ in run
                          if len({f for _, n, f in run if n == name and f}) >= 2}
                for name in sorted(shared):
                    lines = [str(i) for i, n, _ in run if n == name]
                    yield True, len(lines), kind, key, str(rel), ",".join(lines), name
                rest = [(i, n) for i, n, _ in run if n not in shared]
                if len(rest) >= 2:
                    yield (False, len(rest), kind, key, str(rel), ",".join(str(i) for i, _ in rest),
                           ", ".join(dict.fromkeys(n for _, n in rest)))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("proof_root", type=Path)
    parser.add_argument("frozen_files", type=Path)
    args = parser.parse_args()
    root = args.proof_root.resolve()
    if not (root/"FLT.lean").is_file():
        parser.error("Pass a proof-tokens directory")
    frozen = {line.split()[0] for line in args.frozen_files.read_text().splitlines()
              if line.strip() and not line.startswith("#")}
    out = csv.writer(sys.stdout, delimiter="\t", lineterminator="\n")
    out.writerow(["multiple_map_fields", "lines", "pattern", "spelling", "module", "locations", "declarations"])
    out.writerows(sorted(clusters(root, frozen), key=lambda r: (not r[0], -r[1], r[4], r[5])))


if __name__ == "__main__":
    main()
