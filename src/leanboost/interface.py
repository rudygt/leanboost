"""Public-interface change detection for the scoped build (see experiments/scoped-graph).

A change to a Lean module can affect a module that imports it ONLY IF it changes the upstream
module's *public interface* -- the part the Lean module system exports to importers:

  * the signature of an exported declaration, or
  * an exported environment-extension entry: an ``instance``, a ``@[simp]`` lemma,
    ``notation``/``macro``/``syntax``, or any other global ``attribute``.

An edit confined to proof terms (``:= by ...``), ``private`` declarations, or comments preserves the
public interface, so importers need not be re-elaborated -- even though Lake's content hash still
marks them dirty. Detecting that lets a build skip the whole importer closure, recovering the rebuild
that Lean's module system elides for the interface-preserving case, without a full module-system
migration.

This detector is SOURCE-LEVEL and deliberately conservative (safe to gate a build on, with CI as the
backstop):

  * comments/docstrings are stripped first, so a doc edit never counts as an interface change;
  * ANY removed non-blank code line counts as an interface change -- a removed or changed signature
    is never missed (a proof-body rewrite that only removes lines is a safe-but-missed win);
  * ANY added line that registers a global environment-extension entry counts as an interface change
    (``@[simp]``/``instance``/``notation``/``macro``/``attribute``/``deriving``/``to_additive``/...).

Residual gaps are rare and CI-caught: a custom macro that expands to one of these channels without a
literal marker, and name-shadowing (a new decl that changes unqualified name resolution downstream).
The fully-sound version diffs the base vs new olean's environment-extension entries (future work).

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

# A global environment-extension entry: a channel keyword anywhere inside ``@[...]``, any
# channel-introducing command, any ``attribute [...]`` command (conservative), or ``deriving``.
# Over-approximates (safe); see the module docstring for the residual gaps.
_ATTR_CHANNELS = (
    r"simp|instance|default_instance|reducible|irreducible|ext|norm_num|aesop|coe|to_additive|"
    r"fun_prop|gcongr|positivity|mono|bound|grind|congr|app_unexpander|elab|builtin"
)
_GLOBAL_CHANNEL = re.compile(
    r"@\[[^\]]*\b(?:" + _ATTR_CHANNELS + r")\b"
    r"|^\s*(?:scoped\s+|local\s+)?(?:instance|notation|notation3|macro|macro_rules|elab|elab_rules|syntax|"
    r"infix|infixl|infixr|prefix|postfix|declare_syntax_cat|binder_predicate)\b"
    r"|^\s*attribute\s*\["
    r"|\bderiving\b"
)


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

    ``changed`` is True when importers may be affected. The two interface-breaking reasons are a
    removed/changed signature (``signature_changes``) and a newly added global environment-extension
    entry (``new_attributes``: an instance/simp lemma/notation/macro/attribute/deriving).
    """

    changed: bool
    signature_changes: int
    new_attributes: int
    signature_samples: list[str] = field(default_factory=list)
    attribute_samples: list[str] = field(default_factory=list)

    def reason(self) -> str:
        if not self.changed:
            return "interface preserved"
        bits = []
        if self.new_attributes:
            bits.append(f"new global x{self.new_attributes} ({'; '.join(self.attribute_samples)})")
        if self.signature_changes:
            bits.append(f"signature x{self.signature_changes} ({'; '.join(self.signature_samples)})")
        return "; ".join(bits) or "interface changed"


def interface_delta(base_src: str, new_src: str) -> InterfaceDelta:
    """Classify one module's change from its base and new source (comment-stripped line diff)."""
    base_lines = strip_comments(base_src).splitlines()
    new_lines = strip_comments(new_src).splitlines()
    added, removed = [], []
    for line in difflib.unified_diff(base_lines, new_lines, n=0, lineterm=""):
        if line.startswith(("+++", "---", "@@")):
            continue
        if line.startswith("+"):
            added.append(line[1:])
        elif line.startswith("-"):
            removed.append(line[1:])
    signature = [l for l in removed if l.strip()]
    attributes = [l.strip() for l in added if _GLOBAL_CHANNEL.search(l)]
    return InterfaceDelta(
        changed=bool(signature or attributes),
        signature_changes=len(signature),
        new_attributes=len(attributes),
        signature_samples=[l.strip() for l in signature[:3]],
        attribute_samples=attributes[:3],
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
