"""Find a proof in a file by the name of its theorem, so that `goals` and `try` need no line number.

A name survives edits and a line number does not. The file's text is read, not an elaborated state: names are
wanted most while the file is broken, when Lean may not know the theorem yet. The worker then picks the tactic
inside the declaration (`Place.locate` in `worker/Session.lean`)."""

from __future__ import annotations

import bisect
import difflib
import re
from dataclasses import dataclass
from typing import Any

_PART = r"(?:«[^»\n]*»|[^\W\d][\w'!?]*)"
_NAME = rf"{_PART}(?:\.{_PART})*"
_KEYWORDS = (r"theorem|lemma|def|abbrev|irreducible_def|instance|example|opaque|axiom|"
             r"structure|class\s+inductive|class\s+abbrev|class|inductive|coinductive")
_DECL = re.compile(
    rf"(?<![\w.'«`])(?P<kw>{_KEYWORDS})(?=[\s:({{\[⦃])"
    rf"(?:\s*\((?:priority|prio)\b[^)]*\))?(?:\s+(?P<name>{_NAME}))?")
_SCOPE = re.compile(
    r"^[ \t]*(?:@\[[^\]]*\][ \t]*)?(?:(?:noncomputable|public|private|meta|local)[ \t]+)*"
    rf"(?P<scope>namespace|section|mutual|end)\b(?:[ \t]+(?P<of>{_NAME}))?", re.MULTILINE)
_SKIP = re.compile(r"--|/-|(?<![\w'])r(?P<hashes>#*)\"|\"|'(?:\\[^\n]{1,8}?|[^\\'\n])'|«[^»\n]*»|[^\W\d][\w'!?]*")
_SORRY = re.compile(r"(?<![\w.'«])sorry(?![\w'!?])")
# Attributes that add theorems named after the one they are on: `foo_assoc`, `foo_hom_app`.
_GENERATES = re.compile(r"\b(?:simps[!?]?|reassoc|elementwise|to_additive|to_dual|mk_iff|ext)\b")


class PlaceError(ValueError):
    """The file has no such place, or several."""


@dataclass(frozen=True)
class Declaration:
    name: str | None  # with its namespaces; None for an `example` or an unnamed instance
    line: int  # of its keyword
    last_line: int  # the line before the next declaration's keyword
    attributes: str


def mask(text: str) -> str:
    """`text` with comments, strings and character literals blanked out, every position kept."""
    out: list[str] = []
    pos = 0
    while m := _SKIP.search(text, pos):
        tok, end = m.group(), m.end()
        if tok == "--":
            end = text.find("\n", end)
            end = len(text) if end < 0 else end
        elif tok == "/-":
            depth = 1
            while depth:
                n = re.compile(r"/-|-/").search(text, end)
                if n is None:
                    end = len(text)
                    break
                depth += 1 if n.group() == "/-" else -1
                end = n.end()
        elif m.group("hashes") is not None:
            close = text.find('"' + m.group("hashes"), end)
            end = len(text) if close < 0 else close + 1 + len(m.group("hashes"))
        elif tok == '"':
            while end < len(text) and text[end] != '"':
                end += 2 if text[end] == "\\" else 1
            end = min(end + 1, len(text))
        elif tok[0] != "'":  # an identifier, which can hold a `'`
            out.append(text[pos:end])
            pos = end
            continue
        out.append(text[pos : m.start()])
        out.append(re.sub(r"[^\n]", " ", text[m.start() : end]))
        pos = end
    out.append(text[pos:])
    return "".join(out)


def sorry_columns(masked_line: str) -> list[int]:
    return [m.start() for m in _SORRY.finditer(masked_line)]


def _line_starts(text: str) -> list[int]:
    return [0, *(m.end() for m in re.finditer("\n", text))]


def declarations(masked: str) -> list[Declaration]:
    """The declarations of a `mask`ed text, in order."""
    starts = _line_starts(masked)
    events = sorted([*_SCOPE.finditer(masked), *_DECL.finditer(masked)], key=lambda m: m.start())
    scopes: list[tuple[str, bool]] = []  # each open component, and whether it is a namespace's
    found: list[tuple[str | None, int, str]] = []
    previous = 0
    for m in events:
        if "scope" in m.re.groupindex:
            kind, of = m.group("scope"), m.group("of")
            parts = re.findall(_PART, of) if of else [""]
            if kind == "end":
                del scopes[max(0, len(scopes) - len(parts)) :]
            elif kind == "mutual":
                scopes.append(("", False))
            else:
                scopes += [(p, kind == "namespace" and bool(p)) for p in parts]
            continue
        before = masked[previous : m.start()]
        if re.search(r"\bderiving\s+$", before):
            continue
        name = m.group("name")
        if name is not None:
            inside = ".".join(p for p, is_namespace in scopes if is_namespace)
            name = name.removeprefix("_root_.") if name.startswith("_root_.") else f"{inside}.{name}".lstrip(".")
        at = before.rfind("\n\n")
        block = before[max(at, 0) :]
        found.append((name, bisect.bisect_right(starts, m.start()), block[block.find("@[") :] if "@[" in block else ""))
        previous = m.end()
    lines = [line for _, line, _ in found] + [len(starts) + 1]
    return [Declaration(name, line, max(line, lines[i + 1] - 1), attrs) for i, (name, line, attrs) in enumerate(found)]


def _listed(decls: list[Declaration]) -> str:
    return ", ".join(f"{d.name} (line {d.line})" for d in decls)


def find_declaration(decls: list[Declaration], name: str) -> Declaration:
    """The declaration called `name`: in full, or without leading namespaces. A theorem that an attribute generates
    (`foo_assoc` of `@[reassoc] theorem foo`) gives the declaration it comes from."""
    name = name.removeprefix("_root_.")
    named = [d for d in decls if d.name]
    hits = [d for d in named if d.name == name] or [d for d in named if (d.name or "").endswith(f".{name}")]
    if not hits:
        word = re.compile(rf"(?<![\w.'])(?:{_PART}\.)*{re.escape(name)}(?![\w'])")
        hits = [d for d in named if word.search(d.attributes)]
    if not hits:
        last = name.rsplit(".", 1)[-1]
        made = [d for d in named if _GENERATES.search(d.attributes)
                and last.startswith((d.name or "").rsplit(".", 1)[-1] + "_")]
        made = [d for d in made if name.startswith(f"{d.name}_")] or made
        longest = max((len((d.name or "").rsplit(".", 1)[-1]) for d in made), default=0)
        hits = [d for d in made if len((d.name or "").rsplit(".", 1)[-1]) == longest]
    if len(hits) == 1:
        return hits[0]
    if hits:
        raise PlaceError(f"several declarations are called `{name}`: {_listed(hits)}; give more of the name, or a line")
    short = {(d.name or "").rsplit(".", 1)[-1]: d for d in named}
    close = [short[s] for s in difflib.get_close_matches(name.rsplit(".", 1)[-1], short, n=3)]
    hint = f"; did you mean {_listed(close)}?" if close else ""
    raise PlaceError(f"no declaration `{name}` in this file{hint}")


def resolve(text: str, place: str, sorry: int | None = None) -> dict[str, Any]:
    """The request fields for a declaration's name, or for `sorry`: the only one in the file."""
    masked = mask(text)
    starts, decls = _line_starts(masked), declarations(masked)
    sorries = []
    for m in _SORRY.finditer(masked):
        line = bisect.bisect_right(starts, m.start())
        sorries.append((line, m.start() - starts[line - 1]))
    if place == "sorry":
        if sorry is not None:
            if not 1 <= sorry <= len(sorries):
                raise PlaceError(f"the file has {len(sorries)} `sorry`, no number {sorry}")
            sorries = [sorries[sorry - 1]]
        if len(sorries) == 1:
            return {"line": sorries[0][0], "col": sorries[0][1]}
        if not sorries:
            raise PlaceError("no `sorry` in this file")
        where = [next((d.name or "an unnamed declaration" for d in reversed(decls) if d.line <= line), "no declaration")
                 for line, _ in sorries]
        listed = ", ".join(f"{line}:{col} in {w}" for (line, col), w in zip(sorries, where, strict=True))
        raise PlaceError(f"several `sorry` in this file: {listed}; name the declaration instead")
    decl = find_declaration(decls, place)
    own = [s for s in sorries if decl.line <= s[0] <= decl.last_line]
    if sorry is not None and not 1 <= sorry <= len(own):
        raise PlaceError(f"`{decl.name}` has {len(own)} `sorry`, no number {sorry}")
    fields: dict[str, Any] = {"name": decl.name, "last_line": decl.last_line, "sorries": [list(s) for s in own]}
    if sorry is not None:
        fields["sorry"] = sorry
    return {"line": decl.line, "decl": fields}


def describe(res: dict[str, Any]) -> str:
    """Which place of a named declaration a `goals` or `try` result is about; empty for a line."""
    name, place = res.get("decl"), res.get("place")
    if not name:
        return ""
    own = [tuple(s) for s in res.get("sorries") or []]
    if place != "sorry":
        return f"{name}, {place}"
    number = res.get("sorry") or 1
    others = [f"{line}:{col}" for i, (line, col) in enumerate(own, 1) if i != number]
    return f"{name}, sorry {number} of {len(own)}" + (f" (others at {', '.join(others)})" if others else "")
