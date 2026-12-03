"""Lean sources that state a theorem from a bare statement, for keying it by its normalized form."""

from __future__ import annotations

import re


def strip_covered_imports(code: str, base_imports: list[str]) -> str:
    """Drop leading `import ...` lines already provided by the warm worker environment."""
    covered = set(base_imports)
    has_mathlib = "Mathlib" in covered
    out_lines: list[str] = []
    at_header = True
    for line in code.splitlines():
        s = line.strip()
        if at_header and (not s or s.startswith("--")):
            out_lines.append(line)
            continue
        if at_header and s.startswith("import "):
            mod = s[7:].strip()
            if mod in covered or mod == "Init" or (has_mathlib and (mod.startswith("Mathlib") or mod in {"Aesop", "Std", "Batteries", "Qq"})):
                continue
        at_header = False
        out_lines.append(line)
    return "\n".join(out_lines) + ("\n" if code.endswith("\n") else "")


QUERY_NAME = "leanboostLookupQuery"
_DECL_HEAD = re.compile(
    r"^(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable)\s+)*(?:theorem|lemma)\s+"
    r"[^\s.{(\[⦃:]+(?:\.[^\s.{(\[⦃:]+)*(?P<univs>\.\{[^}]*\})?"
)


_LEVEL_EXPR = re.compile(r"\b(?:Type|Sort)\s+(\([^()]*\)|[^\s()\[\]{},]+)|\.\{([^}]*)\}")
_LEVEL_NAME = re.compile(r"[^\W\d_][^\s()\[\]{},+*]*")
_STRICT_AUTO_LEVEL = re.compile(r"[a-z][0-9_'₀-ₜᵢ-ᵪ]*")


def _undeclared_levels(statement: str) -> str:
    """`.{uR, uS}` for the universe names that strict auto-binding rejects (it binds only `u`, `v₁`, `u_2`)."""
    names: list[str] = []
    for m in _LEVEL_EXPR.finditer(statement):
        for name in _LEVEL_NAME.findall(m.group(1) or m.group(2)):
            if name not in ("max", "imax") and not _STRICT_AUTO_LEVEL.fullmatch(name) and name not in names:
                names.append(name)
    return f".{{{', '.join(names)}}}" if names else ""


def statement_sources(statement: str, opens: tuple[str, ...]) -> list[str]:
    """Lean sources declaring `statement` as theorem `leanboostLookupQuery`, the likeliest reading first."""
    s = statement.strip()
    proof = " := by sorry"
    if m := _DECL_HEAD.match(s):
        readings = [f"{m.group('univs') or _undeclared_levels(s)}{s[m.end():]}"]
        if ":=" in s:
            proof = ""
    elif s.startswith(":"):
        readings = [f"{_undeclared_levels(s)} {s}"]
    elif s[:1] in "({[⦃":
        readings = [f"{_undeclared_levels(s)} {s}", f"{_undeclared_levels(s)} : {s}"]
    else:
        readings = [f"{_undeclared_levels(s)} : {s}"]
    # Strict auto-binding: `α` and `u_1` still bind implicitly, a misspelt `Finset.crd` is an error.
    prefix = "set_option relaxedAutoImplicit false in\n" + (f"open {' '.join(opens)} in\n" if opens else "")
    return [f"{prefix}theorem {QUERY_NAME}{r}{proof}\n" for r in readings]


