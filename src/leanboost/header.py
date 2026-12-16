"""The header of a Lean file, read the way Lean's own header parser reads it.

Lean's grammar (`Lean.Parser.Module.header`) is
`("module")? ("prelude")? (("public")? ("meta")? "import" ("all")? ident)*`, and the tokens may be separated by
any whitespace and comments: several imports can share a line, and code can follow a comment's closing `-/` on
the line it ends. Doc comments (`/--`, `/-!`) are commands, not whitespace, so one ends the header."""

from __future__ import annotations

import re
from dataclasses import dataclass

# One component of a module name: `«any text»`, or an identifier as Lean's tokenizer reads one.
_NAME_PART = r"(?:«[^»]*»|[^\W\d][\w'!?₀-ₜᵢ-ᵪⱼ]*)"
_NAME = re.compile(rf"{_NAME_PART}(?:\.{_NAME_PART})*")
_WORD = re.compile(r"[^\W\d][\w'!?]*")


@dataclass(frozen=True)
class HeaderImport:
    name: str
    public: bool = False
    meta: bool = False
    all: bool = False


@dataclass(frozen=True)
class LeanHeader:
    is_module: bool
    prelude: bool
    imports: tuple[HeaderImport, ...]
    end: int
    """Where the header source ends in the text: after the last header token, the comments and spaces that follow
    it, and the line break that ends its line. 0 when the file has no header tokens."""

    @property
    def names(self) -> tuple[str, ...]:
        return tuple(i.name for i in self.imports)


def _skip_trivia(text: str, pos: int, *, stop_at_newline: bool = False) -> int:
    """The first position at or after `pos` that is not whitespace or a comment. With `stop_at_newline`, the
    position just after the first line break outside a comment, if that comes first. An unterminated block
    comment runs to the end of the text, as Lean reads it."""
    n = len(text)
    while pos < n:
        c = text[pos]
        if c == "\n" and stop_at_newline:
            return pos + 1
        if c.isspace():
            pos += 1
        elif text.startswith("--", pos):
            nl = text.find("\n", pos)
            pos = n if nl < 0 else nl
        elif text.startswith("/-", pos) and text[pos + 2 : pos + 3] not in ("-", "!"):
            depth, pos = 1, pos + 2
            while pos < n and depth:
                if text.startswith("/-", pos):
                    depth, pos = depth + 1, pos + 2
                elif text.startswith("-/", pos):
                    depth, pos = depth - 1, pos + 2
                else:
                    pos += 1
        else:
            break
    return pos


def _keyword(text: str, pos: int, word: str) -> int | None:
    """The position after `word` at `pos` if it is that whole token there."""
    m = _WORD.match(text, pos)
    return m.end() if m and m.group() == word else None


def scan_header(text: str) -> LeanHeader:
    """Read the header at the start of `text` (a whole file or only its header)."""
    imports: list[HeaderImport] = []
    is_module = prelude = False
    last = 0  # the end of the last header token
    pos = _skip_trivia(text, 0)
    if (p := _keyword(text, pos, "module")) is not None:
        is_module, last = True, p
        pos = _skip_trivia(text, p)
    if (p := _keyword(text, pos, "prelude")) is not None:
        prelude, last = True, p
        pos = _skip_trivia(text, p)
    while True:
        # `public`/`meta` also start commands (`public section`, `meta def`), so they belong to the header only
        # when `import` follows, as in Lean's `atomic` prefix.
        p, public, meta = pos, False, False
        if (q := _keyword(text, p, "public")) is not None:
            public, p = True, _skip_trivia(text, q)
        if (q := _keyword(text, p, "meta")) is not None:
            meta, p = True, _skip_trivia(text, q)
        if (q := _keyword(text, p, "import")) is None:
            break
        p = _skip_trivia(text, q)
        all_ = False
        if (q := _keyword(text, p, "all")) is not None and _NAME.match(text, r := _skip_trivia(text, q)):
            all_, p = True, r
        m = _NAME.match(text, p)
        if m is None:
            break  # Lean reports the error when it parses the file
        imports.append(HeaderImport(m.group(), public=public, meta=meta, all=all_))
        last = m.end()
        pos = _skip_trivia(text, last)
    end = _skip_trivia(text, last, stop_at_newline=True) if last else 0
    return LeanHeader(is_module, prelude, tuple(imports), end)
