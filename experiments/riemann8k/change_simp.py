"""Find possible transfers of the Witt vector proof edit in an FLT checkout."""
import csv
import re
import sys
from pathlib import Path

DECL = re.compile(r"(?ms)^(?:lemma|theorem) _root_\.([^\s:]+).*?(?=^\S|\Z)")
PAIR = re.compile(r"(?m)^( +)(change [^\n]+)\n\1(simp(?: [^\n]*)?)$")
SEED = "Nat.wittW.slot_teich_mul"


def leads(root, count_text):
    for path in sorted(root.rglob("*.lean")):
        if ".lake" in path.parts:
            continue
        source = path.read_text()
        for decl in DECL.finditer(source):
            if decl[1] == SEED or ":= by" not in decl[0]:
                continue
            for match in PAIR.finditer(decl[0], decl[0].index(":= by") + 5):
                if re.search(r"\bat\s+", match[2]):
                    continue
                start = decl.start() + match.start()
                line = source.count("\n", 0, start) + 1
                cut, _, errors, _ = count_text(match[2] + "\n")
                if not errors:
                    yield (cut, path.relative_to(root).as_posix(), line, decl[1], match[2], match[3])


if __name__ == "__main__":
    checkout = Path(sys.argv[1]).resolve()
    sys.path.insert(0, str(checkout / "judge"))
    from flttokens import count_text

    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(["change_line_tokens", "module", "line", "theorem", "change_line", "simp_line"])
    writer.writerows(sorted(leads(checkout / "proof-tokens", count_text), key=lambda r: -r[0]))
