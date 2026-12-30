"""Shorten proofs with algebra keys, without a model.

`steps` gives every tactic step the keys of its goals before and after (`worker/AlgebraKey.lean`). They suggest edits:

- `step`:  a tactic whose goals keep their keys only rearranged algebra: delete it, or a run of such tactics
- `rule`:  the same for one rule of a `rw [...]`
- `ring`:  the goal is an equation that arithmetic alone proves: `ring` in place of the rest of the block
- `hyp`:   a hypothesis says the same as the goal, or an equation that is a multiple of it: `linarith` or the like in place
           of the rest of the block
- `combo`: the goal is a combination of equations in context: `linear_combination` in place of the rest of the block
- `loop`:  some steps later the goals have the same keys again: delete the steps between
- `blind`: a deletion picked at random among the steps no key suggests, to compare with

Each edit is tried with `try_many` at the goal of the step it is in: the rest of the block, with the edit, has to
close the goal. Those that do are applied together, and kept if the file compiles without a new warning. Then the
same again on the result. The file on disk is never written: the result goes to `--out`.
"""

from __future__ import annotations

import argparse
import bisect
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
from leanboost.toolchain import find_lean_sysroot

Span = tuple[int, int, int, int]
CLOSERS = {"ring": ["ring", "field_simp", "field_simp\nring"], "hyp": ["linarith", "omega", "exact_mod_cast {h}", "simpa using {h}"]}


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


def suggest(src: Source, report: dict[str, Any], closers: dict[str, list[str]], blind: int, seed: int,
            single: bool = False) -> list[Edit]:
    # A tactic after `<;>` or in a macro runs several times: it counts as algebra only if every run is.
    runs: dict[Span, list[dict[str, Any]]] = defaultdict(list)
    for s in report["steps"]:
        runs[tuple(s["span"])].append(s)
    # Not in definitions, where another proof is another value.
    same = {span: all(goal_keys(s["before"]) == goal_keys(s["after"]) and all(g["prop"] for g in s["before"]) for s in ss)
            for span, ss in runs.items()}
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
        before_keys = [[goal_keys(s["before"]) for s in runs.get(sp, [])] for sp in spans]
        for i in range(n):
            if not flags[i] and before_keys[i] and all(g["prop"] for s in runs[spans[i]] for g in s["before"]):
                for j in range(n - 1, i + 1, -1):
                    if before_keys[i] == before_keys[j]:
                        group += 1
                        edits.append(Edit("loop", items[i][0], items[j][0], "", src.text[items[i][0]:items[j][0]], group))
                        break
        # The first steps of a block from which a closing tactic could finish, the longest rest first.
        tried = 0
        for i, sp in enumerate(spans):
            before = [s["before"] for s in runs.get(sp, [])]
            if not before or any(len(g) != 1 or not g[0]["prop"] for g in before):
                continue
            old = src.text[items[i][0]:items[-1][1]]
            # `omega` for `exact h` is a token less, but the proof is no simpler.
            if i == n - 1 and not single and re.fullmatch(r"(exact|assumption|apply)\b\s*[\w'.✝]*", old):
                continue
            goals = [g[0] for g in before]
            found = "ring" if all(g["identity"] for g in goals) else "hyp" if all(g.get("hyp") for g in goals) else ""
            options = closers.get(found, [])
            combos = goals[0].get("combos") or []
            if found != "ring" and combos and all(g.get("combos") == combos for g in goals):
                # With a hypothesis that is the goal up to a factor, after the simpler closers.
                found = found or "combo"
                options = options + [f"linear_combination {c}" for c in combos]
            if not found:
                continue
            hyp = goals[0].get("hyp") or ""
            group += 1
            for c in options:
                if "{h}" in c and ("✝" in hyp or not hyp):
                    continue
                new = c if c.startswith("linear_") else c.format(h=hyp).replace("\n", "\n" + " " * spans[i][1])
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


def dedent(text: str, col: int) -> str:
    """`text`, which starts at column `col`, moved to column 0."""
    first, *rest = text.split("\n")
    return "\n".join([first, *(ln[min(col, len(ln) - len(ln.lstrip())):] for ln in rest)])


def chunk_of(text: str, pos: int) -> tuple[int, int]:
    """The top-level command around `pos`, roughly: from one line that starts in column 0 after a blank to the next."""
    starts = [m.start() for m in re.finditer(r"(?m)(?<=\n\n)^\S", text)]
    k = bisect.bisect_right(starts, pos)
    return (starts[k - 1] if k else 0, starts[k] if k < len(starts) else len(text))


@dataclass(frozen=True)
class Probe:
    """The rest of the innermost block from the step an edit is in, before and after the edit."""

    line: int
    col: int
    old: str
    new: str


def probe_of(src: Source, blocks: list[list[tuple[int, int, int, int]]], e: Edit) -> Probe | None:
    for spans in blocks:  # the smallest first
        items = [(src.at(a, b), src.at(c, d)) for a, b, c, d in spans]
        if items[0][0] <= e.start and e.end <= items[-1][1]:
            i = next(i for i, it in enumerate(items) if it[1] >= e.start)
            start, end = items[i][0], items[-1][1]
            if e.start < start:
                return None
            new = src.text[start:e.start] + e.text + src.text[e.end:end]
            col = spans[i][1]
            return Probe(spans[i][0], col, dedent(src.text[start:end], col), dedent(new, col))
    return None


def probe(pool: FileSessionPool, file: Path, src: Source, report: dict[str, Any], edits: list[Edit],
          args: argparse.Namespace, deadline: float) -> list[tuple[Edit, str, float]]:
    """For each edit, whether the block still closes its goal with it (`ok`, `no`, or why it is not known), and the
    time it takes in proportion to the time the block took."""
    commands = pool.profile(file, text=src.text, timeout=args.timeout).get("commands") or []
    blocks = [[tuple(x) for x in lst["items"]] for lst in report["lists"] if lst["kind"] == "tactics" and lst["items"]]
    blocks.sort(key=lambda sp: src.at(*sp[-1][2:]) - src.at(*sp[0][:2]))
    places: dict[tuple[int, int, str], list[tuple[Edit, str]]] = defaultdict(list)
    out: list[tuple[Edit, str, float]] = []
    for e in edits:
        if (p := probe_of(src, blocks, e)) is None:
            out.append((e, "no place", 0))
        else:
            places[p.line, p.col, p.old].append((e, p.new))
    for (line, col, old), group in sorted(places.items()):
        if time.monotonic() > deadline:
            out += [(e, "no time", 0) for e, _ in group]
            continue
        def attempt(tactics: list[str], limit: float) -> dict[Any, dict[str, Any]]:
            res = pool.try_many(file, line, tactics, col=col, text=src.text, timeout=limit, stop_on_proved=False,
                                max_parallel=args.parallel)
            return {r.get("tactic"): r for r in res.get("results") or []}

        def proved(r: dict[str, Any] | None) -> bool:
            return bool(r) and (r.get("proof_status") == "Completed" or r.get("status") == "proved")

        # The block as it is goes along with the first edits: if it cannot be tried here, nor can an edit. An edit gets
        # the time of the whole command, with room, and once the block's own time is known, that.
        whole = next((c["elab_ms"] for c in commands if c["start_line"] <= line <= c["end_line"]), 1000 * args.try_timeout)
        news = list(dict.fromkeys(new for _, new in group))
        now = max(1, args.parallel - 1)
        by = attempt([old, *news[:now]], min(args.try_timeout, 2 + 3 * whole / 1000))
        base = by.get(old)
        if not proved(base):
            out += [(e, "original fails here", 0) for e, _ in group]
            continue
        base_ms = (base or {}).get("elab_ms") or 0
        if news[now:]:
            by |= attempt(news[now:], min(args.try_timeout, 1 + 2 * base_ms / 1000))
        for e, new in group:
            ms = by.get(new, {}).get("elab_ms") or 0
            verdict = "ok" if proved(by.get(new)) else "no"
            out.append((e, verdict, ms / (base_ms + 200)))  # not to call 20 ms instead of 2 ms slow
    return out


def problems(res: dict[str, Any]) -> Counter[str]:
    return Counter(d["message"] for d in res.get("diagnostics") or [] if d["severity"] in ("error", "warning"))


def run(pool: FileSessionPool, file: Path, text: str, args: argparse.Namespace) -> dict[str, Any]:
    t0 = time.monotonic()
    deadline = t0 + args.budget
    original = text
    out: dict[str, Any] = {"rounds": [], "results": [], "suggested": Counter(), "key_ms": 0.0, "steps": 0}
    # The first request elaborates the file; everything after it reuses that, command by command.
    report = pool.steps(file, text=text, timeout=args.timeout)
    if "steps" not in report:
        return {"ok": False, "error": report.get("error") or report.get("diagnostics")}
    known = problems(report)
    out["baseline_errors"] = sum(d["severity"] == "error" for d in report["diagnostics"])
    before = (pool.interface(file, text=text, timeout=args.timeout), pool.profile(file, text=text, timeout=args.timeout))
    out["load_s"] = round(time.monotonic() - t0, 1)
    tried: set[tuple[str, int, int, str]] = set()  # in a command that did not change since, an edit fails again
    for number in range(args.rounds):
        t1 = time.monotonic()
        if number:
            report = pool.steps(file, text=text, timeout=args.timeout)
        src = Source(text)
        out["key_ms"] += report["key_ms"]
        out["steps"] = out["steps"] or len(report["steps"])
        edits = []
        for e in suggest(src, report, CLOSERS, 0 if number else args.blind, args.seed, args.single):
            a, b = chunk_of(text, e.start)
            key = (text[a:b], e.start - a, e.end - a, e.text)
            if key not in tried:
                tried.add(key)
                edits.append(e)
        out["suggested"].update(e.kind for e in edits)
        t2 = time.monotonic()
        verdicts = probe(pool, file, src, report, edits, args, deadline)
        t3 = time.monotonic()
        chosen: list[Edit] = []
        for e, verdict, ratio in sorted(verdicts, key=lambda v: (v[0].start - v[0].end, v[0].start, tokens(v[0].text), v[2])):
            slow = ratio > args.max_slowdown
            if verdict == "ok" and e.kind != "blind" and not slow and not any(
                    t.group == e.group or (t.start < e.end and e.start < t.end) for t in chosen):
                chosen.append(e)

        def fine(edits: list[Edit], src: str = text) -> bool:
            return not problems(pool.check(file, text=apply(src, edits), timeout=args.timeout)) - known

        # One command at a time: leanboost elaborates that one and keeps the rest. Together edits can fail where each
        # works alone; then one after another.
        taken: list[Edit] = []
        commands: dict[int, list[Edit]] = defaultdict(list)
        for e in chosen:
            commands[chunk_of(text, e.start)[0]].append(e)
        for _, group in sorted(commands.items()):
            if fine([*taken, *group]):
                taken += group
            elif len(group) > 1:
                for e in group:
                    if fine([*taken, e]):
                        taken.append(e)
        kept = set(taken)
        for e, verdict, ratio in verdicts:
            out["results"].append({"round": number, "kind": e.kind, "verdict": verdict, "kept": e in kept,
                                   "slowdown": round(ratio, 2), "line": text.count("\n", 0, e.start) + 1,
                                   "old": e.what[:400], "new": e.text})
        out["rounds"].append({"suggested": len(edits), "worked": sum(v == "ok" for _, v, _ in verdicts),
                              "kept": len(taken), "steps_s": round(t2 - t1, 1), "probe_s": round(t3 - t2, 1),
                              "check_s": round(time.monotonic() - t3, 1)})
        text = apply(text, taken)
        if not taken or time.monotonic() > deadline:
            break
    if any(r["verdict"] == "no time" for r in out["results"]):
        out["stopped"] = "time budget"
    if text != original:
        after = (pool.interface(file, text=text, timeout=args.timeout), pool.profile(file, text=text, timeout=args.timeout))
        out["fidelity"] = compare_interface(before[0], after[0], strict_binder_names=True, forbid_added_public=True)
        out["profile"] = {k: v for k, v in compare_profile(before[1], after[1]).items() if k != "decl_deltas"}
        out["final_problems"] = sum((problems(after[1]) - known).values())
    out["loop_s"] = round(time.monotonic() - t0, 1)
    return {**out, "ok": True, "text": text}


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("files", nargs="+")
    ap.add_argument("--root", type=Path, default=Path())
    ap.add_argument("--out", type=Path, required=True)
    ap.add_argument("--lean-path", help="compiled libraries, for a folder without a Lake build")
    ap.add_argument("--single", action="store_true", help="also replace a lone `exact h`, which only saves a token")
    ap.add_argument("--blind", type=int, default=0, help="how many random deletions to try as well")
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--timeout", type=float, default=600)
    ap.add_argument("--budget", type=float, default=1800, help="seconds per file")
    ap.add_argument("--rounds", type=int, default=3)
    ap.add_argument("--parallel", type=int, default=2)
    ap.add_argument("--try-timeout", type=float, default=20, help="seconds per edit")
    ap.add_argument("--max-slowdown", type=float, default=1e9, help="drop an edit that takes this many times longer")
    args = ap.parse_args()
    root = args.root.resolve()
    args.out.mkdir(parents=True, exist_ok=True)
    pool = FileSessionPool(root=root, max_open=1, engine=LocalForkEngine())
    if args.lean_path:
        found = (find_lean_sysroot(root), tuple(args.lean_path.split(":")))
        pool._resolve_context = lambda imports: found  # type: ignore[method-assign]
        # Else the pool finds no Lake build here and starts one, of Mathlib too.
        pool._restoring_imports = lambda p, run, timeout, **_: run(False)  # type: ignore[method-assign]
    try:
        for name in args.files:
            file = root / name
            res = run(pool, file, file.read_text(encoding="utf-8"), args)
            stem = name.removesuffix(".lean").replace("/", ".")
            if "text" in res:
                (args.out / f"{stem}.lean").write_text(res.pop("text"), encoding="utf-8")
            (args.out / f"{stem}.json").write_text(json.dumps(res, indent=1, ensure_ascii=False), encoding="utf-8")
            p = res.get("profile") or {}
            print(name, res.get("suggested") and dict(res["suggested"]), res.get("rounds"),
                  {k: p.get(k) for k in ("delta_tactics", "delta_tokens", "delta_lines", "delta_heartbeats")},
                  "fidelity", sorted({f"{v['kind']}: {v['detail']}" for v in (res.get("fidelity") or {}).get("violations", [])})
                  or "ok", f"{res.get('loop_s')} s", res.get("error") or "",
                  flush=True)
    finally:
        pool.close()


if __name__ == "__main__":
    main()
