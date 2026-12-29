"""Summarize the results `simplify.py` wrote: by kind of edit, how many were suggested, tried and kept.

`--judge DIR` (FLTspeedrun's `judge/`) and `--source DIR` (the folder the files came from) add the contest's token
count before and after.
"""

import argparse
import json
import sys
from collections import Counter, defaultdict
from pathlib import Path

ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
ap.add_argument("dir", type=Path)
ap.add_argument("--judge", type=Path)
ap.add_argument("--source", type=Path)
ap.add_argument("--show", type=int, default=0, help="print up to this many kept edits of each kind")
args = ap.parse_args()

count = None
if args.judge:
    sys.path.insert(0, str(args.judge))
    from flttokens import count_text as count

kinds: dict[str, Counter[str]] = defaultdict(Counter)
total: Counter[str] = Counter()
kept: dict[str, list[str]] = defaultdict(list)
for f in sorted(args.dir.glob("*.json")):
    r = json.loads(f.read_text())
    if not r.get("ok"):
        print("FAILED", f.stem, str(r.get("error"))[:300])
        continue
    for k, n in r["suggested"].items():
        kinds[k]["suggested"] += n
    for x in r["results"]:
        kinds[x["kind"]]["tried"] += x["verdict"] in ("ok", "no")
        kinds[x["kind"]]["worked"] += x["verdict"] == "ok"
        kinds[x["kind"]]["kept"] += x["kept"]
        kinds[x["kind"]][x["verdict"]] += 1
        if x["kept"]:
            kept[x["kind"]].append(f"{f.stem}:{x['line']}  {x['old'][:300]!r} -> {x['new']!r}")
    p = r.get("profile") or {}
    row = {k: p.get(f"delta_{k}") or 0 for k in ("tactics", "tokens", "lines", "heartbeats")}
    total.update(row)
    total.update(files=1, steps=r["steps"], seconds=round(r["loop_s"]))
    if count:
        src = args.source / (f.stem.replace(".", "/") + ".lean")
        new = f.with_suffix(".lean").read_text() if f.with_suffix(".lean").exists() else src.read_text()
        row["contest"] = count(new)[0] - count(src.read_text())[0]
        total["contest"] += row["contest"]
    bad = [v["kind"] for v in (r.get("fidelity") or {}).get("violations", [])]
    print(f.stem, row, "fidelity", bad or "ok", r.get("stopped") or "", f"{r['loop_s']} s", r["rounds"])
print("TOTAL", {k: round(v, 1) for k, v in total.items()})
for k, c in kinds.items():
    print(f"  {k:6} suggested {c['suggested']:4}  tried {c['tried']:4}  worked {c['worked']:4} "
          f"({100 * c['worked'] / max(1, c['tried']):.0f}%)  kept {c['kept']:4}  not tried "
          f"{ {k: v for k, v in c.items() if k in ('no place', 'no time', 'original fails here')} }")
for k, xs in kept.items():
    for x in xs[: args.show]:
        print(k, x)
