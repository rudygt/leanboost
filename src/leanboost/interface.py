"""Public-interface change detection for the scoped build (see experiments/scoped-graph).

A change to a Lean module can affect a module that imports it ONLY IF it changes the upstream
module's *public interface* -- the part the Lean module system exports to importers:

  * the signature of an exported declaration, or the value of an exported definition, or
  * an exported environment-extension entry: an ``instance``, a ``@[simp]`` lemma,
    ``notation``/``macro``/``syntax``, or any other global ``attribute``.

An edit confined to proof terms (``:= by ...``), ``private`` declarations, or comments preserves the
public interface, so importers need not be re-elaborated -- even though Lake's content hash still
marks them dirty. Detecting that lets a build skip the whole importer closure, recovering the rebuild
that Lean's module system elides for the interface-preserving case, without a full module-system
migration.

This detector is SOURCE-LEVEL and errs on the side of "changed" (safe to gate a build on, with CI as
the backstop). Comments and docstrings are stripped first; then a change preserves the interface
only when it is one of:

  * whitespace, comment or docstring edits;
  * additions of complete new declarations that are PROVABLY outside the interface of existing code:
    each is a ``theorem``/``lemma``/``def``/``abbrev``/``example``/``opaque``/``inductive``/
    ``structure`` (optionally ``private``/``protected``/``noncomputable``/...), inserted at a
    declaration boundary (not inside an existing declaration), carrying no attribute other than a
    few inert ones (``nolint``, ``inline``, ``noinline``, ``specialize``) and no ``deriving``, and
    whose name is not mentioned by later code of the same module (where it could change name
    resolution); scope commands (``namespace``/``section``/``open``/``variable``/``set_option``/...)
    count only when they cannot reach existing code (inside a scope the addition itself opens and
    closes, as an ``... in`` prefix of a new declaration, or followed by nothing but ``end``).

Everything else counts as a change: any removed or edited code line (a changed signature or
definition value is never missed; a proof-body rewrite is a safe-but-missed win), any line inserted
inside an existing declaration (a new field, constructor, binder or ``match`` arm), any
``export``, any ``import`` except a private one in a file of Lean's module system (a plain
``import`` after a ``module`` header is not visible to importers; ``public import`` is, and in a
non-module file every import is transitive), and any command not recognized above.

Residual gaps, CI-caught: a new public name can change how an IMPORTER resolves an unqualified name or
dot notation (the detector does not see importers' source); and a new private import can, in rare
cases, change how the module's own existing statements elaborate (a newly visible instance is tried
first), which changes their exported form. The fully-sound version diffs the base
vs new module's environment-extension entries semantically (future work: the rebuilt ``.olean`` is
not byte-identical to CI's even when the interface is unchanged, so a byte comparison does not do).

Scope the caller owns: the import graph, deletions, and new files. ``change_interface_delta`` only
sees the modules it is handed source for. Pass ONLY modified existing modules:

  * a DELETED module is interface-changing (its importers must now import something else) -- account
    for it separately;
  * a brand-new file is interface-preserving by construction (nothing imported it at the base, so
    its content -- even a new ``@[simp]`` -- cannot reach an existing importer) and must NOT be
    passed here.
"""
from __future__ import annotations

import difflib
import re
from dataclasses import dataclass, field

__all__ = [
    "strip_comments",
    "interface_delta",
    "change_interface_delta",
    "InterfaceDelta",
    "ChangeInterfaceDelta",
]

# Declarations whose addition is outside the interface of existing code (see the module docstring).
_DECL_KEYWORDS = frozenset({"theorem", "lemma", "def", "abbrev", "example", "opaque", "inductive", "structure"})
_MODIFIERS = frozenset({"private", "protected", "public", "noncomputable", "nonrec", "partial", "unsafe"})
# Attributes that register no environment-extension entry an importer consults.
_INERT_ATTRIBUTES = frozenset({"nolint", "inline", "noinline", "specialize"})
# Commands that register environment-extension entries (reported as "new global").
_EXTENSION_COMMANDS = frozenset({
    "instance", "class", "attribute", "deriving", "notation", "notation3", "macro", "macro_rules", "elab",
    "elab_rules", "syntax", "infix", "infixl", "infixr", "prefix", "postfix", "declare_syntax_cat",
    "binder_predicate", "initialize", "builtin_initialize", "unif_hint", "add_decl_doc", "scoped", "local",
})
# Commands that change the elaboration context of the code below them.
_CONTEXT_COMMANDS = frozenset({"open", "variable", "universe", "set_option", "include", "omit"})
_SCOPE_OPENERS = frozenset({"namespace", "section", "mutual"})
_READ_ONLY_COMMANDS = frozenset({"#check", "#print", "#reduce", "#guard_msgs"})
# The first word of a line that starts a command (used to check an insertion point).
_COMMAND_WORDS = (_DECL_KEYWORDS | _MODIFIERS | _EXTENSION_COMMANDS | _CONTEXT_COMMANDS | _SCOPE_OPENERS
                  | {"end", "import", "export", "meta", "axiom"})
_WORD = re.compile(r"[#\w.]+")


_CHAR_LITERAL = re.compile(r"'(?:\\(?:u\{[0-9a-fA-F]+\}|x[0-9a-fA-F]{2}|.)|[^\\'\n])'")


def _ident_char(c: str) -> bool:
    return c.isalnum() or c in "_'.!?"


def strip_comments(text: str) -> str:
    """Remove Lean line (``--``) and nested block (``/- -/``, incl. ``/-- -/`` docstrings) comments.

    Keeps newlines (so line structure survives the diff) and copies string literals verbatim so a
    ``--``/``/-`` inside a string is not mistaken for a comment.
    """
    out: list[str] = []
    i, n, depth = 0, len(text), 0
    while i < n:
        if depth:
            if text.startswith("/-", i):
                depth += 1; i += 2; continue
            if text.startswith("-/", i):
                depth -= 1; i += 2; continue
            if text[i] == "\n":
                out.append("\n")
            i += 1; continue
        if text.startswith("/-", i):
            depth = 1; i += 2; continue
        if text.startswith("--", i):
            j = text.find("\n", i)
            if j == -1:
                break
            i = j; continue
        if text[i] == "'" and (m := _CHAR_LITERAL.match(text, i)) and (i == 0 or not _ident_char(text[i - 1])):
            # a character literal such as '"' or '-' (not the prime of an identifier like `h'`)
            out.append(m.group(0)); i = m.end(); continue
        if text[i] == '"':
            out.append('"'); i += 1
            while i < n:
                out.append(text[i])
                if text[i] == "\\" and i + 1 < n:
                    out.append(text[i + 1]); i += 2; continue
                if text[i] == '"':
                    i += 1; break
                i += 1
            continue
        out.append(text[i]); i += 1
    return "".join(out)


@dataclass
class InterfaceDelta:
    """Whether one module's change touches its public interface, and why.

    ``changed`` is True when importers may be affected. The interface-breaking reasons are a
    removed/changed line (``signature_changes``: a signature or definition value), a newly added
    global environment-extension entry (``new_attributes``: an instance/simp lemma/notation/macro/
    attribute/deriving), and any other addition not proven to stay outside the interface
    (``other_changes``: an insertion inside an existing declaration, an import/export, a scope or
    context command that reaches existing code, a new name existing code below now resolves to).
    """

    changed: bool
    signature_changes: int
    new_attributes: int
    signature_samples: list[str] = field(default_factory=list)
    attribute_samples: list[str] = field(default_factory=list)
    other_changes: int = 0
    other_samples: list[str] = field(default_factory=list)

    def reason(self) -> str:
        if not self.changed:
            return "interface preserved"
        bits = []
        if self.new_attributes:
            bits.append(f"new global x{self.new_attributes} ({'; '.join(self.attribute_samples)})")
        if self.signature_changes:
            bits.append(f"signature x{self.signature_changes} ({'; '.join(self.signature_samples)})")
        if self.other_changes:
            bits.append(f"other x{self.other_changes} ({'; '.join(self.other_samples)})")
        return "; ".join(bits) or "interface changed"


def _split_top_level(text: str, sep: str = ",") -> list[str]:
    parts, depth, cur = [], 0, []
    for ch in text:
        if ch in "([{":
            depth += 1
        elif ch in ")]}":
            depth -= 1
        if ch == sep and depth == 0:
            parts.append("".join(cur)); cur = []
        else:
            cur.append(ch)
    parts.append("".join(cur))
    return parts


def _head(text: str) -> tuple[list[str], list[str], str, str] | None:
    """Split an item into (attribute names, modifiers, command word, rest), or None while an
    attribute list is still open (the item continues on the next line)."""
    s = text.lstrip()
    attrs: list[str] = []
    while s.startswith("@["):
        depth, k = 0, None
        for idx, ch in enumerate(s):
            if ch == "[":
                depth += 1
            elif ch == "]":
                depth -= 1
                if depth == 0:
                    k = idx
                    break
        if k is None:
            return None
        for a in _split_top_level(s[2:k]):
            words = [w for w in a.split() if w not in ("scoped", "local")]
            attrs.append(words[0] if words else "")
        s = s[k + 1:].lstrip()
    mods: list[str] = []
    while (m := _WORD.match(s)) and m.group(0) in _MODIFIERS:
        mods.append(m.group(0))
        s = s[m.end():].lstrip()
    if not s:
        return None  # attributes/modifiers only so far: the declaration follows
    m = _WORD.match(s)
    word = m.group(0) if m else s.split(None, 1)[0]
    return attrs, mods, word, s[len(word):]


def _items(lines: list[str]) -> list[str]:
    """Group added lines into commands: a new command starts at column 0, unless the previous one is
    still an open attribute list or only attributes/modifiers."""
    items: list[list[str]] = []
    for line in lines:
        starts = line[:1] not in (" ", "\t", "")
        if items and (not starts or _head("\n".join(items[-1])) is None):
            items[-1].append(line)
        elif line.strip():
            items.append([line])
    return ["\n".join(i) for i in items]


def _declared_names(word: str, rest: str) -> list[str]:
    """Short names a new declaration introduces (that later code could now resolve to)."""
    names = []
    if word != "example" and (m := re.match(r"\s*([^\s:({\[⦃]+)", rest)):
        names.append(m.group(1).split(".")[-1])
    if word in ("structure", "inductive"):
        names += re.findall(r"^\s+\|\s*([^\s:({\[]+)", rest, re.MULTILINE)  # constructors
        names += re.findall(r"^\s+([^\s:({\[|]+)\s*:", rest, re.MULTILINE)  # fields
    return [n for n in names if n and n not in ("where", "extends", "mk")]


def _mentions(text: str, name: str) -> bool:
    return re.search(r"(?<![\w'])" + re.escape(name) + r"(?![\w'!?])", text) is not None


def _continues_declaration(line: str) -> bool:
    """Does this base line (the one right after an insertion) continue an existing declaration?"""
    if line[:1] in (" ", "\t"):
        return True
    if line.startswith(("@[", "#")):
        return False
    return line.split(None, 1)[0] not in _COMMAND_WORDS


def _compact(item: str, limit: int = 90) -> str:
    text = " ".join(item.split())
    return text if len(text) <= limit else text[: limit - 1] + "…"


_IMPORT = re.compile(r"^(public\s+)?(meta\s+)?import\b")


def _is_module_file(lines: list[str]) -> bool:
    """Does the (comment-stripped) source start with the `module` header of Lean's module system?"""
    first = next((l.strip() for l in lines if l.strip()), "")
    return first == "module"


def _hunk_changes(added: list[str], base: list[str], at: int, module_file: bool = False) -> tuple[list[str], list[str]]:
    """An insertion of `added` before base line `at`: (new global entries, other interface changes)."""
    globals_, other = [], []
    lines = [l for l in added if l.strip()]
    if not lines:
        return globals_, other
    below = [l for l in base[at:] if l.strip()]
    if lines[0][:1] in (" ", "\t"):
        return globals_, [f"inside an existing declaration: {lines[0].strip()}"]
    if below and _continues_declaration(below[0]):
        return globals_, [f"inside an existing declaration (before: {below[0].strip()})"]
    only_end_below = all(re.match(r"end\b", l) for l in below)
    later_code = "\n".join(base[at:])
    scopes: list[str] = []
    items = _items(added)
    for n, item in enumerate(items):
        first = _compact(item)
        head = _head(item)
        if head is None:
            # attributes or modifiers with no declaration of their own: they attach to the existing
            # declaration below
            (globals_ if item.lstrip().startswith("@[") else other).append(f"on the existing declaration below: {first}")
            continue
        attrs, _, word, rest = head
        # `open Foo in theorem ...` on one line: judge the declaration it prefixes
        while word in _CONTEXT_COMMANDS | {"#guard_msgs"} and (m := re.search(r"\bin\b\s*(\S.*)$", rest, re.DOTALL)):
            nxt = _head(m.group(1))
            if nxt is None:
                break
            a2, _, word, rest = nxt
            attrs = attrs + a2
        bad_attrs = [a for a in attrs if a not in _INERT_ATTRIBUTES]
        if bad_attrs:
            globals_.append(first)
        elif word in _DECL_KEYWORDS:
            if re.search(r"\bderiving\b", rest):
                globals_.append(f"deriving: {first}")
            else:
                for name in _declared_names(word, rest):
                    if _mentions(later_code, name):
                        other.append(f"new name `{name}` is used by existing code below")
        elif word in _EXTENSION_COMMANDS:
            globals_.append(first)
        elif word in _SCOPE_OPENERS:
            scopes.append(word)
        elif word == "end":
            if scopes:
                scopes.pop()
            else:
                other.append(f"closes an existing scope: {first}")
        elif word in _CONTEXT_COMMANDS or word == "#guard_msgs":
            if re.search(r"\bin\s*$", item):  # applies to the next command only
                if n == len(items) - 1:
                    other.append(f"applies to the existing declaration below: {first}")
            elif not scopes and not only_end_below:
                other.append(f"changes the context of existing code below: {first}")
        elif word in _READ_ONLY_COMMANDS:
            pass
        elif (m := _IMPORT.match(item.strip())) and module_file and not m.group(1):
            pass  # a private import of a `module` file: importers do not see it
        else:  # import, export, axiom, custom commands, ...
            other.append(first)
    if scopes:
        other.append(f"opens a {scopes[0]} that existing code below now sits in")
    return globals_, other


def _insertion_changes(added: list[str], base: list[str], at: int, module_file: bool) -> tuple[list[str], list[str]]:
    """Like `_hunk_changes`, but over every alignment of the insertion: when the inserted block ends
    with the base line just above it (or starts with the one just below), the diff could have placed
    it one line up (down) and still describe the same new file -- a new theorem ending in `rfl`
    inserted after another ending in `rfl`. Any alignment whose verdict is clean proves the change."""
    candidates = [(added, at)]
    lines, pos = list(added), at
    while pos > 0 and lines and lines[-1] == base[pos - 1] and len(candidates) < 50:
        lines, pos = [base[pos - 1], *lines[:-1]], pos - 1
        candidates.append((lines, pos))
    lines, pos = list(added), at
    while pos < len(base) and lines and lines[0] == base[pos] and len(candidates) < 100:
        lines, pos = [*lines[1:], base[pos]], pos + 1
        candidates.append((lines, pos))
    results = [_hunk_changes(a, base, p, module_file) for a, p in candidates]
    return min(results, key=lambda r: (len(r[0]) + len(r[1]), r is not results[0]))


def interface_delta(base_src: str, new_src: str) -> InterfaceDelta:
    """Classify one module's change from its base and new source (comment-stripped line diff)."""
    base_lines = strip_comments(base_src).splitlines()
    new_lines = strip_comments(new_src).splitlines()
    module_file = _is_module_file(base_lines) and _is_module_file(new_lines)
    removed: list[str] = []
    globals_: list[str] = []
    other: list[str] = []
    matcher = difflib.SequenceMatcher(a=base_lines, b=new_lines, autojunk=False)
    for tag, i1, i2, j1, j2 in matcher.get_opcodes():
        if tag in ("replace", "delete"):
            removed += [l for l in base_lines[i1:i2] if l.strip()]
        if tag == "insert":
            g, o = _insertion_changes(new_lines[j1:j2], base_lines, i1, module_file)
            globals_ += g
            other += o
        elif tag == "replace":
            # already a change (lines removed); still report the global entries it adds
            g, _ = _hunk_changes(new_lines[j1:j2], base_lines, i2, module_file)
            globals_ += g
    return InterfaceDelta(
        changed=bool(removed or globals_ or other),
        signature_changes=len(removed),
        new_attributes=len(globals_),
        signature_samples=[l.strip() for l in removed[:3]],
        attribute_samples=globals_[:3],
        other_changes=len(other),
        other_samples=other[:3],
    )


@dataclass
class ChangeInterfaceDelta:
    """The whole change's interface delta: ``changed`` iff any modified module's interface changed."""

    changed: bool
    per_module: dict[str, InterfaceDelta]


def change_interface_delta(modules: dict[str, tuple[str, str]]) -> ChangeInterfaceDelta:
    """Does the whole change touch any importer's public interface?

    ``modules`` maps module name -> (base_src, new_src), for MODIFIED EXISTING modules only (see the
    module docstring: deletions and brand-new files are the caller's responsibility). ``changed`` is
    False exactly when every modified module preserves its public interface, i.e. when the importer
    closure can be skipped.
    """
    per = {m: interface_delta(b, n) for m, (b, n) in modules.items()}
    return ChangeInterfaceDelta(changed=any(v.changed for v in per.values()), per_module=per)
