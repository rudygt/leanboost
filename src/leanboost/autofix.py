"""Edits Lean already spells out in its diagnostics, and names close to an unknown one.

`plan(text, diagnostics)` turns three kinds of diagnostic into exact source edits:

- `This simp argument is unused`: drop the argument from its `[...]` list (the list too, if empty);
- `` `old` has been deprecated: Use `new` instead``: rename the identifier at the diagnostic's range;
- a hint whose suggestion is a character diff (deleted characters carry U+0335, inserted ones
  U+0332), such as `letI` → `let`, when the source at the range is the diff's old text.

Positions are Lean's: 1-based lines, columns in codepoints, which are Python string indices. An
edit is only planned when the source at the range is what the message names, and callers re-check
the file and keep the edits only if no new diagnostic appears.

`similar_names(store, name)` lists catalog declarations an unknown identifier may have meant.
"""

from __future__ import annotations

import difflib
import re
from collections.abc import Iterable
from dataclasses import dataclass
from typing import Any

STRIKE, UNDERLINE = "̵", "̲"
UNUSED_SIMP = "This simp argument is unused"
DEPRECATED = re.compile(r"`([^`]+)` has been deprecated(?:[:,][^`]*?`([^`]+)` instead)?")
SIMP_HEAD = re.compile(r"\b(?:simp|simpa|simp_all|dsimp|simp_arith|field_simp|norm_num|only)[!?]?\b[^\[\n]*$")
UNKNOWN_NAME = re.compile(r"Unknown (?:identifier|constant) `([^`]+)`")


@dataclass(frozen=True)
class Edit:
    start: int
    end: int
    new: str
    what: str


def _offsets(text: str) -> list[int]:
    starts = [0]
    for i, ch in enumerate(text):
        if ch == "\n":
            starts.append(i + 1)
    return starts


def _offset(starts: list[int], text: str, line: int, col: int) -> int | None:
    if not 1 <= line <= len(starts):
        return None
    end = starts[line] - 1 if line < len(starts) else len(text)
    off = starts[line - 1] + col
    return off if off <= end else None


def _span(starts: list[int], text: str, d: dict[str, Any]) -> tuple[int, int] | None:
    a = _offset(starts, text, int(d.get("line", 0)), int(d.get("col", 0)))
    b = _offset(starts, text, int(d.get("end_line", d.get("line", 0))), int(d.get("end_col", d.get("col", 0))))
    if a is None or b is None or b < a:
        return None
    return a, b


def _bracket_list(text: str, at: int) -> tuple[int, int] | None:
    """The `[` and `]` offsets of the innermost bracket list around `at`."""
    depth = 0
    i = at
    while i > 0:
        i -= 1
        ch = text[i]
        if ch in ")]}":
            depth += 1
        elif ch in "([{":
            if depth == 0:
                if ch != "[":
                    return None
                break
            depth -= 1
    else:
        return None
    open_ = i
    depth = 0
    for j in range(open_ + 1, len(text)):
        ch = text[j]
        if ch in "([{":
            depth += 1
        elif ch in ")]}":
            if depth == 0:
                return (open_, j) if ch == "]" else None
            depth -= 1
    return None


def _items(text: str, open_: int, close: int) -> list[tuple[int, int]]:
    """Spans of the comma-separated items between `open_` and `close`, whitespace included."""
    spans, depth, start = [], 0, open_ + 1
    for j in range(open_ + 1, close):
        ch = text[j]
        if ch in "([{":
            depth += 1
        elif ch in ")]}":
            depth -= 1
        elif ch == "," and depth == 0:
            spans.append((start, j))
            start = j + 1
    spans.append((start, close))
    return spans


def _unused_simp_edits(text: str, starts: list[int], diags: list[dict[str, Any]]) -> list[Edit]:
    by_list: dict[tuple[int, int], list[tuple[int, int]]] = {}
    for d in diags:
        span = _span(starts, text, d)
        if span is None:
            continue
        lst = _bracket_list(text, span[0])
        if lst is None or not SIMP_HEAD.search(text[max(0, lst[0] - 120) : lst[0]]):
            continue
        by_list.setdefault(lst, []).append(span)
    edits = []
    for (open_, close), spans in by_list.items():
        items = _items(text, open_, close)
        drop = {i for i, (a, b) in enumerate(items) for s, e in spans if a <= s and e <= b and text[s:e].strip()}
        if not drop:
            continue
        names = ", ".join(f"`{text[a:b].strip()}`" for i, (a, b) in enumerate(items) if i in drop)
        line = text.count("\n", 0, open_) + 1
        what = f"removed unused simp argument(s) {names} (line {line})"
        kept = [text[a:b] for i, (a, b) in enumerate(items) if i not in drop]
        if not kept:
            lead = open_
            while lead > 0 and text[lead - 1] in " \t":
                lead -= 1
            edits.append(Edit(lead, close + 1, "", what))
            continue
        first, last = items[0], items[-1]
        lead_ws = text[first[0] : first[1]][: len(text[first[0] : first[1]]) - len(text[first[0] : first[1]].lstrip())]
        last_raw = text[last[0] : last[1]]
        trail_ws = last_raw[len(last_raw.rstrip()) :]
        kept[0] = lead_ws + kept[0].lstrip()
        kept[-1] = kept[-1].rstrip() + trail_ws
        edits.append(Edit(open_ + 1, close, ",".join(kept), what))
    return edits


def _rename(text: str, span: tuple[int, int], old: str, new: str, line: int, col: int) -> Edit | None:
    here = text[span[0] : span[1]]
    if here == old:
        return Edit(span[0], span[1], new, f"replaced deprecated `{old}` with `{new}` ({line}:{col})")
    old_ns, _, old_last = old.rpartition(".")
    new_ns, _, new_last = new.rpartition(".")
    # `foo` for `Ns.foo` (an open namespace) or `h.foo` (generalized field notation): only when the
    # replacement keeps the namespace, so the same spelling still resolves.
    if old_ns == new_ns and here.rpartition(".")[2] == old_last:
        prefix = here[: len(here) - len(old_last)]
        return Edit(span[0], span[1], prefix + new_last, f"replaced deprecated `{old}` with `{new}` ({line}:{col})")
    return None


def _decode_diff(line: str) -> tuple[str, str] | None:
    if STRIKE not in line and UNDERLINE not in line:
        return None
    old, new = [], []
    chars = list(line)
    i = 0
    while i < len(chars):
        ch = chars[i]
        mark = chars[i + 1] if i + 1 < len(chars) and chars[i + 1] in (STRIKE, UNDERLINE) else None
        if mark == STRIKE:
            old.append(ch)
        elif mark == UNDERLINE:
            new.append(ch)
        elif ch not in (STRIKE, UNDERLINE):
            old.append(ch)
            new.append(ch)
        i += 2 if mark else 1
    o, n = "".join(old).strip(), "".join(new).strip()
    for prefix in ("[apply] ",):
        if o.startswith(prefix) and n.startswith(prefix):
            o, n = o[len(prefix) :], n[len(prefix) :]
    return (o, n) if o != n else None


def plan(text: str, diagnostics: Iterable[dict[str, Any]]) -> list[Edit]:
    """Non-overlapping edits for the fixable diagnostics, in source order."""
    starts = _offsets(text)
    diags = [d for d in diagnostics if d.get("severity") in ("error", "warning")]
    edits = _unused_simp_edits(text, starts, [d for d in diags if str(d.get("message", "")).startswith(UNUSED_SIMP)])
    for d in diags:
        msg = str(d.get("message", ""))
        if msg.startswith(UNUSED_SIMP):
            continue
        span = _span(starts, text, d)
        if span is None:
            continue
        edit = None
        m = DEPRECATED.search(msg)
        if m and "has a different type" in msg:
            continue  # the replacement's statement differs, so the proof around it needs rework
        if m and m.group(2):
            edit = _rename(text, span, m.group(1), m.group(2), int(d["line"]), int(d["col"]))
        if edit is None:
            for hint in msg.splitlines():
                diff = _decode_diff(hint)
                if diff and text[span[0] : span[1]] == diff[0]:
                    edit = Edit(span[0], span[1], diff[1], f"applied Lean's suggestion `{diff[0]}` → `{diff[1]}` ({d['line']}:{d['col']})")
                    break
        if edit is not None:
            edits.append(edit)
    chosen: list[Edit] = []
    for e in sorted(edits, key=lambda e: (e.start, e.end)):
        if chosen and e.start < chosen[-1].end:
            continue
        chosen.append(e)
    return chosen


def apply(text: str, edits: list[Edit]) -> str:
    for e in sorted(edits, key=lambda e: e.start, reverse=True):
        text = text[: e.start] + e.new + text[e.end :]
    return text


def fixed_messages(diagnostics: Iterable[dict[str, Any]], text: str, edits: list[Edit]) -> list[str]:
    """Messages of the diagnostics whose range one of `edits` covers."""
    starts = _offsets(text)
    out = []
    for d in diagnostics:
        span = _span(starts, text, d)
        if span and any(e.start <= span[0] and span[1] <= e.end for e in edits):
            out.append(str(d.get("message", "")))
    return out


def no_new_diagnostics(before: list[dict[str, Any]], fixed: list[str], after: list[dict[str, Any]]) -> bool:
    """Whether every error or warning after the edits was already there and is not one they fixed."""
    remaining = [str(d.get("message", "")) for d in before if d.get("severity") in ("error", "warning")]
    for message in fixed:
        if message in remaining:
            remaining.remove(message)
    for d in after:
        if d.get("severity") not in ("error", "warning"):
            continue
        message = str(d.get("message", ""))
        if message not in remaining:
            return False
        remaining.remove(message)
    return True


def _tokens(name: str) -> list[str]:
    words = re.split(r"[_.']+|(?<=[a-z0-9])(?=[A-Z])", name)
    return sorted({w for w in words if len(w) >= 3}, key=len, reverse=True)


def similar_names(conn, name: str, limit: int = 5, home_package: str = "") -> list[tuple[str, str, str]]:
    """`(declaration, module, package)` rows of the catalog close to `name`, best first.

    `conn` is a sqlite3 connection to the lemma store. Exact full-name hits (the declaration exists,
    so an import is missing) come first, then the same final component in another namespace, then
    names sharing its longest words that read most alike. Among equals, a dependency's declaration comes
    before one of `home_package` (the project itself)."""
    ns, _, last = name.rpartition(".")
    toks = _tokens(last)[:3]

    def like(text: str) -> str:
        return text.replace("\\", "\\\\").replace("%", "\\%").replace("_", "\\_")

    # One query per way of being close, each with its own limit, so a broad one cannot crowd out the rest.
    queries = [("decl_name IN (?, ?)", [name, last]), ("decl_name LIKE ? ESCAPE '\\'", ["%." + like(last)])]
    if toks:
        queries.append((" AND ".join("decl_name LIKE ?" for _ in toks), [f"%{t}%" for t in toks]))
    if ns:  # same namespace (possibly under an opened one), same first letters: `Rat.Steady.co` → `….Rat.Steady.coe`
        queries.append(("decl_name LIKE ? ESCAPE '\\'", [f"%{like(ns)}.{like(last[:2])}%"]))
    rows = [r for where, params in queries for r in conn.execute(
        f"SELECT decl_name, module, source_pkg FROM catalog WHERE kind = 'user' AND {where} LIMIT 2000", params)]
    flat = name.lower().replace(".", "_")

    def alike(decl: str) -> float:
        # `Continuous.subtype_val` for `continuous_subtype_val`: dotted and snake spellings mix up.
        return max(
            difflib.SequenceMatcher(None, decl.rpartition(".")[2], last).ratio(),
            difflib.SequenceMatcher(None, decl.lower().replace(".", "_"), flat).ratio(),
        )

    def score(row: tuple[str, str, str]) -> tuple[float, ...]:
        decl = row[0]
        d_ns, _, d_last = decl.rpartition(".")
        return (
            decl == name,
            d_last == last,
            alike(decl) + 0.2 * difflib.SequenceMatcher(None, d_ns, ns).ratio(),
            row[2] != home_package,
            -len(decl),
        )

    ranked = sorted({tuple(r) for r in rows}, key=score, reverse=True)
    good = [r for r in ranked if r[0] == name or r[0].rpartition(".")[2] == last or alike(r[0]) >= 0.75]
    return good[:limit]
