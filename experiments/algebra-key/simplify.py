"""Shorten proofs with algebra keys, without a model.

`steps` gives every tactic step the keys of its goals before and after (`worker/AlgebraKey.lean`). They suggest edits:

- `step`:  a tactic whose goals keep their keys only rearranged algebra: delete it, or a run of such tactics
- `rule`:  the same for one rule of a `rw [...]`
- `ring`:  the goal is an equation that arithmetic alone proves: `ring` in place of the rest of the block
- `hyp`:   a hypothesis says the same as the goal: `linarith` or the like in place of the rest of the block
- `blind`: a deletion picked at random among the steps no key suggests, to compare with

Each edit is checked with leanboost and kept if the file still compiles without a new warning. The file on disk is
never written: the result goes to `--out`.
"""

from __future__ import annotations

import argparse
import json
import random
import re
import time
from collections import Counter, defaultdict
from dataclasses import dataclass
from pathlib import Path
from typing import Any

from leanboost.fidelity import compare_interface, compare_profile
from leanboost.local_engine import LocalForkEngine
from leanboost.session import FileSessionPool

Span = tuple[int, int, int, int]
CLOSERS = {"ring": ["ring"], "hyp": ["linarith", "omega", "exact_mod_cast {h}", "simpa using {h}"]}


@dataclass(frozen=True)
class Edit:
    kind: str
    start: int
    end: int
    text: str
    what: str
    group: int  # edits of one group are alternatives: the first that works is kept


class Source:
    def __init__(self, text: str) -> None:
        self.text = text
        self.starts = [0]
        for line in text.split("\n"):
            self.starts.append(self.starts[-1] + len(line) + 1)

    def at(self, line: int, col: int) -> int:
        return self.starts[line - 1] + col


def tokens(text: str) -> int:
    """A rough count, to order alternatives by."""
    return len(re.findall(r"\w[\w'.!?]*|[^\w\s]", text))


def goal_keys(goals: list[dict[str, Any]]) -> list[tuple[str, str]]:
    return [(g["target"], g["hyps"]) for g in goals]


def suggest(src: Source, report: dict[str, Any], closers: dict[str, list[str]], blind: int, seed: int) -> list[Edit]:
    # A tactic after `<;>` or in a macro runs several times: it counts as algebra only if every run is.
    runs: dict[Span, list[dict[str, Any]]] = defaultdict(list)
    for s in report["steps"]:
        runs[tuple(s["span"])].append(s)
    same = {span: all(goal_keys(s["before"]) == goal_keys(s["after"]) for s in ss) for span, ss in runs.items()}
    edits: list[Edit] = []
    others: list[Edit] = []
    group = 0

    def cut(items: list[tuple[int, int]], i: int, j: int) -> tuple[int, int]:
        """The text of items `i` to `j` of a list, with the separator that goes with them."""
        if j + 1 < len(items):
            gap = src.text[items[j][1]:items[j + 1][0]]
            comment = re.search(r"--|/-", gap)
            return items[i][0], items[j][1] + (comment.start() if comment else len(gap))
        return items[i - 1][1], items[j][1]

    for lst in report["lists"]:
        spans = [tuple(x) for x in lst["items"]]
        items = [(src.at(a, b), src.at(c, d)) for a, b, c, d in spans]
        n = len(items)
        kind = "step" if lst["kind"] == "tactics" else "rule"
        flags = [same.get(sp, False) for sp in spans]
        i = 0
        while i < n:
            if not flags[i]:
                if n > 1 and spans[i] in runs:
                    others.append(Edit("blind", *cut(items, i, i), "", src.text[slice(*items[i])], 0))
                i += 1
                continue
            j = i
            while j + 1 < n and flags[j + 1]:
                j += 1
            options = [(i, j)] + ([(k, k) for k in range(i, j + 1)] if j > i else [])
            for a, b in options:
                if b - a + 1 < n:
                    group += 1
                    edits.append(Edit(kind, *cut(items, a, b), "", src.text[items[a][0]:items[b][1]], group))
            i = j + 1
        if kind == "rule":
            continue
        # The first steps of a block from which a closing tactic could finish, the longest rest first.
        tried = 0
        for i, sp in enumerate(spans):
            before = [s["before"] for s in runs.get(sp, [])]
            if not before or any(len(g) != 1 for g in before):
                continue
            old = src.text[items[i][0]:items[-1][1]]
            goals = [g[0] for g in before]
            found = "ring" if all(g["identity"] for g in goals) else "hyp" if all(g.get("hyp") for g in goals) else ""
            if not found:
                continue
            hyp = goals[0].get("hyp") or ""
            group += 1
            for c in closers[found]:
                if "{h}" in c and ("✝" in hyp or not hyp):
                    continue
                new = c.format(h=hyp)
                if tokens(new) < tokens(old):
                    edits.append(Edit(found, items[i][0], items[-1][1], new, old, group))
            tried += 1
            if tried == 3:
                break
    random.Random(seed).shuffle(others)
    return edits + [Edit(e.kind, e.start, e.end, e.text, e.what, -k - 1) for k, e in enumerate(others[:blind])]


def apply(text: str, edits: list[Edit]) -> str:
    for e in sorted(edits, key=lambda e: -e.start):
        text = text[:e.start] + e.text + text[e.end:]
    return text


def warnings(res: dict[str, Any]) -> Counter[str]:
    return Counter(d["message"] for d in res.get("diagnostics") or [] if d["severity"] == "warning")


def run(pool: FileSessionPool, file: Path, text: str, args: argparse.Namespace) -> dict[str, Any]:
    t0 = time.monotonic()
    report = pool.steps(file, text=text, timeout=args.timeout)
    if not report.get("ok"):
        return {"ok": False, "error": report.get("error") or report.get("diagnostics")}
    src = Source(text)
    closers = {k: v for k, v in CLOSERS.items()}
    edits = suggest(src, report, closers, args.blind, args.seed)
    out: dict[str, Any] = {
        "steps": len(report["steps"]), "key_ms": report["key_ms"], "steps_s": round(time.monotonic() - t0, 1),
        "suggested": Counter(e.kind for e in edits), "results": [],
    }
    base = pool.check(file, text=text, timeout=args.timeout)
    base_warn = warnings(base)
    taken: list[Edit] = []
    done: set[int] = set()
    stats: dict[str, Counter[str]] = defaultdict(Counter)
    # The largest edit first, so that a small one inside it does not rule it out.
    for e in sorted(edits, key=lambda e: (e.start - e.end, e.start, tokens(e.text))):
        if e.group in done or any(t.start < e.end and e.start < t.end for t in taken):
            continue
        if time.monotonic() - t0 > args.budget:
            out["stopped"] = "time budget"
            break
        cand = apply(text, [*taken, e])
        t1 = time.monotonic()
        res = pool.check(file, text=cand, timeout=args.timeout)
        ok = bool(res.get("ok")) and not res.get("has_errors") and not (warnings(res) - base_warn)
        stats[e.kind]["ok" if ok else "no"] += 1
        out["results"].append({"kind": e.kind, "ok": ok, "start": e.start, "line": text.count("\n", 0, e.start) + 1,
                               "old": e.what[:400], "new": e.text, "s": round(time.monotonic() - t1, 2)})
        if ok and e.kind != "blind":
            done.add(e.group)
            taken.append(e)
    out["stats"] = {k: dict(v) for k, v in stats.items()}
    out["loop_s"] = round(time.monotonic() - t0, 1)
    current = apply(text, taken)
    if taken:
        reports = [(pool.interface(file, text=t, timeout=args.timeout), pool.profile(file, text=t, fresh=True,
                                                                                    timeout=args.timeout))
                   for t in (text, current)]
        out["fidelity"] = compare_interface(reports[0][0], reports[1][0], strict_binder_names=True,
                                            forbid_added_public=True)
        diff = compare_profile(reports[0][1], reports[1][1])
        out["profile"] = {k: v for k, v in diff.items() if k != "decl_deltas"}
    out["ok"] = True
    return {**out, "text": current}


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("files", nargs="+")
    ap.add_argument("--root", type=Path, default=Path())
    ap.add_argument("--out", type=Path, required=True)
    ap.add_argument("--blind", type=int, default=0, help="how many random deletions to try as well")
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--timeout", type=float, default=600)
    ap.add_argument("--budget", type=float, default=1800, help="seconds per file")
    args = ap.parse_args()
    root = args.root.resolve()
    args.out.mkdir(parents=True, exist_ok=True)
    pool = FileSessionPool(root=root, max_open=1, engine=LocalForkEngine())
    try:
        for name in args.files:
            file = root / name
            res = run(pool, file, file.read_text(encoding="utf-8"), args)
            stem = name.removesuffix(".lean").replace("/", ".")
            if "text" in res:
                (args.out / f"{stem}.lean").write_text(res.pop("text"), encoding="utf-8")
            (args.out / f"{stem}.json").write_text(json.dumps(res, indent=1, ensure_ascii=False), encoding="utf-8")
            p = res.get("profile") or {}
            print(name, res.get("suggested") and dict(res["suggested"]), res.get("stats"),
                  {k: p.get(k) for k in ("delta_tactics", "delta_tokens", "delta_lines", "delta_heartbeats")},
                  "fidelity", sorted({f"{v['kind']}: {v['detail']}" for v in (res.get("fidelity") or {}).get("violations", [])})
                  or "ok", f"{res.get('loop_s')} s", res.get("error") or "",
                  flush=True)
    finally:
        pool.close()


if __name__ == "__main__":
    main()
