"""Soundness tests for `leanboost.interface`: when does a change touch a module's public interface?

The contract is conservative (safe to gate a build on): a change is interface-*preserving* only when
it neither removes/changes a code line nor adds a global environment-extension entry. Everything else
must be flagged interface-*changing* so importers rebuild. These tests pin both directions, with the
emphasis on never letting a channel marker or a removed line slip through as "preserved".
"""
from __future__ import annotations

import unittest

from leanboost.interface import (
    ChangeInterfaceDelta,
    InterfaceDelta,
    change_interface_delta,
    interface_delta,
    strip_comments,
)

BASE = "theorem a : 1 = 1 := rfl\ntheorem b : 2 = 2 := rfl\n"


class StripComments(unittest.TestCase):
    def test_line_comment_removed(self):
        self.assertEqual(strip_comments("foo -- bar").rstrip(), "foo")

    def test_line_comment_keeps_code_before_it(self):
        self.assertEqual(strip_comments("x := 1 -- note\ny := 2\n"), "x := 1 \ny := 2\n")

    def test_block_comment_removed(self):
        self.assertEqual(strip_comments("a /- c -/ b"), "a  b")

    def test_nested_block_comment(self):
        self.assertEqual(strip_comments("/- a /- b -/ c -/x"), "x")

    def test_docstring_removed(self):
        self.assertEqual(strip_comments("/-- an instance of Foo -/\ndef f := 1\n"), "\ndef f := 1\n")

    def test_string_literal_verbatim(self):
        # A `--` or `/-` inside a string must NOT be treated as a comment.
        self.assertEqual(strip_comments('msg := "a -- b /- c"'), 'msg := "a -- b /- c"')

    def test_newlines_preserved_in_block(self):
        # A 3-line block comment leaves 3 blank lines, so `code` stays on line 4 (line structure
        # survives the diff).
        self.assertEqual(strip_comments("/-\nx\n-/\ncode\n"), "\n\n\ncode\n")


class InterfacePreserving(unittest.TestCase):
    """Changes that must be classified `changed == False` (importers safe to skip)."""

    def test_no_change(self):
        self.assertFalse(interface_delta(BASE, BASE).changed)

    def test_added_plain_theorem(self):
        # The canonical additive win: a new theorem with no attribute cannot reach existing importers.
        new = BASE + "theorem c : 3 = 3 := rfl\n"
        d = interface_delta(BASE, new)
        self.assertFalse(d.changed)
        self.assertEqual(d.new_attributes, 0)
        self.assertEqual(d.signature_changes, 0)
        self.assertEqual(d.reason(), "interface preserved")

    def test_added_private_def(self):
        new = BASE + "private def helper : Nat := 0\n"
        self.assertFalse(interface_delta(BASE, new).changed)

    def test_comment_only_edit(self):
        new = BASE + "-- a trailing comment\n"
        self.assertFalse(interface_delta(BASE, new).changed)

    def test_docstring_only_edit(self):
        new = "/-- doc -/\n" + BASE
        self.assertFalse(interface_delta(BASE, new).changed)

    def test_whitespace_only_edit(self):
        new = BASE + "\n\n"
        self.assertFalse(interface_delta(BASE, new).changed)

    def test_added_theorem_whose_string_mentions_simp(self):
        # `simp` only inside a string literal is not a channel marker.
        new = BASE + 'theorem c : s = "use simp here" := rfl\n'
        self.assertFalse(interface_delta(BASE, new).changed)


class InterfaceChanging(unittest.TestCase):
    """Changes that must be classified `changed == True` (importers must rebuild)."""

    def test_removed_code_line(self):
        new = "theorem a : 1 = 1 := rfl\n"  # dropped theorem b
        d = interface_delta(BASE, new)
        self.assertTrue(d.changed)
        self.assertGreaterEqual(d.signature_changes, 1)
        self.assertIn("signature", d.reason())

    def test_changed_proof_body(self):
        # Conservative: a proof-body rewrite removes a line, so it is flagged (safe-but-missed win).
        base = "theorem a : p := by simp\n"
        new = "theorem a : p := by ring\n"
        self.assertTrue(interface_delta(base, new).changed)

    def test_added_simp_attribute(self):
        new = BASE + "@[simp] theorem c : 3 = 3 := rfl\n"
        d = interface_delta(BASE, new)
        self.assertTrue(d.changed)
        self.assertEqual(d.new_attributes, 1)
        self.assertIn("new global", d.reason())

    def test_added_simp_attribute_on_own_line(self):
        new = BASE + "@[simp]\ntheorem c : 3 = 3 := rfl\n"
        self.assertTrue(interface_delta(BASE, new).changed)

    def test_added_multi_attribute_list(self):
        new = BASE + "@[simp, norm_cast] theorem c : 3 = 3 := rfl\n"
        self.assertTrue(interface_delta(BASE, new).changed)

    def test_added_to_additive(self):
        new = BASE + "@[to_additive] theorem c : 3 = 3 := rfl\n"
        self.assertTrue(interface_delta(BASE, new).changed)

    def test_added_instance(self):
        new = BASE + "instance : Foo Bar := ⟨0⟩\n"
        self.assertTrue(interface_delta(BASE, new).changed)

    def test_added_scoped_instance(self):
        new = BASE + "scoped instance : Foo Bar := ⟨0⟩\n"
        self.assertTrue(interface_delta(BASE, new).changed)

    def test_added_notation(self):
        new = BASE + 'notation:65 a " ⊕ " b => Sum a b\n'
        self.assertTrue(interface_delta(BASE, new).changed)

    def test_added_local_notation(self):
        new = BASE + 'local notation "foo" => 1\n'
        self.assertTrue(interface_delta(BASE, new).changed)

    def test_added_macro(self):
        new = BASE + 'macro "foo" : term => `(1)\n'
        self.assertTrue(interface_delta(BASE, new).changed)

    def test_added_infix(self):
        new = BASE + 'infixl:65 " ⊕ " => Sum\n'
        self.assertTrue(interface_delta(BASE, new).changed)

    def test_added_attribute_command(self):
        new = BASE + "attribute [simp] a\n"
        self.assertTrue(interface_delta(BASE, new).changed)

    def test_added_deriving(self):
        new = BASE + "structure S where\n  x : Nat\n  deriving Repr\n"
        self.assertTrue(interface_delta(BASE, new).changed)


class ChangeAggregate(unittest.TestCase):
    def test_all_preserving(self):
        a = (BASE, BASE + "theorem c : 3 = 3 := rfl\n")
        b = ("def g := 1\n", "def g := 1\ndef h := 2\n")
        v = change_interface_delta({"A": a, "B": b})
        self.assertIsInstance(v, ChangeInterfaceDelta)
        self.assertFalse(v.changed)
        self.assertFalse(v.per_module["A"].changed)
        self.assertFalse(v.per_module["B"].changed)

    def test_one_module_changes(self):
        a = (BASE, BASE + "theorem c : 3 = 3 := rfl\n")  # preserving
        b = ("def g := 1\n", "@[simp] def g := 1\n")  # channel added
        v = change_interface_delta({"A": a, "B": b})
        self.assertTrue(v.changed)
        self.assertFalse(v.per_module["A"].changed)
        self.assertTrue(v.per_module["B"].changed)

    def test_empty(self):
        v = change_interface_delta({})
        self.assertFalse(v.changed)
        self.assertEqual(v.per_module, {})

    def test_samples_capped_at_three(self):
        new = BASE + "".join(f"@[simp] theorem t{i} : {i} = {i} := rfl\n" for i in range(5))
        d = interface_delta(BASE, new)
        self.assertEqual(d.new_attributes, 5)
        self.assertLessEqual(len(d.attribute_samples), 3)


# A module with a namespace, a structure, a multi-line definition and a multi-line signature, for
# insertions at and inside declaration boundaries.
MODULE = """namespace Foo

structure S where
  a : Nat

def f (n : Nat) : Nat :=
  match n with
  | 0 => 1
  | _ => 2

theorem t (x : Nat) :
    x = x := rfl

end Foo
"""


def insert_after(anchor: str, text: str, base: str = MODULE) -> str:
    i = base.index(anchor) + len(anchor)
    return base[:i] + text + base[i:]


class AdditionsThatChangeTheInterface(unittest.TestCase):
    """Pure additions (no removed line) that still reach importers. Each was once misclassified as
    interface-preserving: an addition is preserving only when it is provably outside the interface."""

    def assertChanged(self, new: str, base: str = MODULE) -> InterfaceDelta:
        d = interface_delta(base, new)
        self.assertTrue(d.changed, f"missed: {new!r}")
        return d

    def test_instances_with_any_modifier(self):
        for decl in ("public instance : Inhabited Nat := ⟨0⟩", "noncomputable instance : Inhabited Nat := ⟨0⟩",
                     "protected instance : Inhabited Nat := ⟨0⟩", "public notation \"⋆\" => 1",
                     "public macro \"m\" : term => `(1)", "public syntax \"s\" : term"):
            with self.subTest(decl=decl):
                self.assertGreaterEqual(self.assertChanged(insert_after("end Foo\n", decl + "\n")).new_attributes, 1)

    def test_attribute_command_with_modifier(self):
        for cmd in ("scoped attribute [simp] Foo.t", "local attribute [simp] Foo.t", "attribute [local simp] Foo.t"):
            with self.subTest(cmd=cmd):
                self.assertChanged(insert_after("end Foo\n", cmd + "\n"))

    def test_multi_line_attribute_list(self):
        new = insert_after("end Foo\n", "@[\n  simp\n]\ntheorem u : 1 = 1 := rfl\n")
        self.assertEqual(self.assertChanged(new).new_attributes, 1)

    def test_any_attribute_outside_the_inert_list(self):
        for attr in ("norm_cast", "expose", "push_cast", "simps", "measurability", "continuity", "csimp", "refl",
                     "symm", "trans", "match_pattern", "deprecated", "extern \"f\"", "my_custom_attr"):
            with self.subTest(attr=attr):
                self.assertChanged(insert_after("end Foo\n", f"@[{attr}] theorem u : 1 = 1 := rfl\n"))

    def test_attribute_line_added_to_an_existing_declaration(self):
        d = self.assertChanged(MODULE.replace("theorem t", "@[simp]\ntheorem t"))
        self.assertGreaterEqual(d.new_attributes, 1)

    def test_imports_and_exports(self):
        for line in ("import Mathlib.Order.Basic", "public import Mathlib.Order.Basic",
                     "meta import Mathlib.Order.Basic", "import all Mathlib.Order.Basic"):
            with self.subTest(line=line):
                self.assertChanged(line + "\n" + MODULE)
        self.assertChanged(insert_after("end Foo\n", "export Foo (f)\n"))

    def test_context_commands_above_existing_code(self):
        for cmd in ("namespace Bar", "section", "public section", "noncomputable section", "variable {α : Type}",
                    "universe u", "open Nat", "set_option autoImplicit true", "include x", "omit x", "end Foo"):
            with self.subTest(cmd=cmd):
                self.assertGreaterEqual(self.assertChanged(insert_after("namespace Foo\n", cmd + "\n")).other_changes, 1)

    def test_open_in_prefixing_an_existing_declaration(self):
        self.assertChanged(MODULE.replace("theorem t", "open Nat in\ntheorem t"))

    def test_insertions_inside_existing_declarations(self):
        cases = {
            "structure field": ("  a : Nat\n", "  b : Nat\n"),
            "match arm of a definition": ("  | 0 => 1\n", "  | 1 => 3\n"),
            "binder line in a signature": ("theorem t (x : Nat)", "\n    (y : Nat)"),
        }
        for name, (anchor, text) in cases.items():
            with self.subTest(name=name):
                self.assertChanged(insert_after(anchor, text))

    def test_inductive_constructor(self):
        base = "inductive T where\n  | a\n  | b\n\ntheorem z : 1 = 1 := rfl\n"
        self.assertChanged(insert_after("  | a\n", "  | c\n", base), base)

    def test_new_name_used_by_existing_code_below(self):
        # In `namespace Foo`, a new `Foo.x` changes what the later `x` in `theorem t` can resolve to.
        d = self.assertChanged(insert_after("namespace Foo\n", "\ndef x : Nat := 0\n"))
        self.assertIn("`x`", d.reason())

    def test_new_field_name_used_below(self):
        self.assertChanged(insert_after("namespace Foo\n", "\nstructure R where\n  x : Nat\n"))

    def test_deriving_on_new_structure(self):
        self.assertChanged(insert_after("end Foo\n", "structure T where\n  u : Nat\nderiving Repr\n"))

    def test_unknown_command(self):
        self.assertChanged(insert_after("end Foo\n", "my_register_simp_set foo\n"))

    def test_axiom(self):
        self.assertChanged(insert_after("end Foo\n", "axiom ax : False\n"))


class AdditionsThatPreserveTheInterface(unittest.TestCase):
    """The additive win the detector exists for: new declarations that cannot reach importers."""

    def assertPreserved(self, new: str, base: str = MODULE) -> None:
        d = interface_delta(base, new)
        self.assertFalse(d.changed, d.reason())

    def test_new_theorem_between_existing_declarations(self):
        self.assertPreserved(insert_after("  | _ => 2\n", "\ntheorem f_zero : f 0 = 1 := by\n  simp [f]\n"))

    def test_new_theorem_first_in_namespace(self):
        self.assertPreserved(insert_after("namespace Foo\n", "\ntheorem one : 1 = 1 := rfl\n"))

    def test_new_private_noncomputable_and_protected_declarations(self):
        for decl in ("private def helper : Nat := 0", "noncomputable def g : Nat := 0",
                     "protected theorem Foo.p : 1 = 1 := rfl", "private lemma q : 1 = 1 := rfl",
                     "abbrev N := Nat", "opaque o : Nat", "example : 1 = 1 := rfl"):
            with self.subTest(decl=decl):
                self.assertPreserved(insert_after("end Foo\n", decl + "\n"))

    def test_new_structure_and_inductive(self):
        self.assertPreserved(insert_after("end Foo\n", "structure T where\n  u : Nat\n  v : Nat\n"))
        self.assertPreserved(insert_after("end Foo\n", "inductive Color where\n  | red\n  | green\n"))

    def test_inert_attributes(self):
        self.assertPreserved(insert_after("end Foo\n", "@[inline] def g : Nat := 0\n"))
        self.assertPreserved(insert_after("end Foo\n", "@[\n  nolint unusedArguments\n]\ntheorem w (h : 1 = 1) : 2 = 2 := rfl\n"))

    def test_scope_opened_and_closed_by_the_addition(self):
        self.assertPreserved(insert_after(
            "end Foo\n", "section\nvariable (n : Nat)\nopen Nat\ntheorem w : n = n := rfl\nend\n"))
        self.assertPreserved(insert_after("end Foo\n", "namespace Bar\ntheorem w : 1 = 1 := rfl\nend Bar\n"))

    def test_open_in_prefix_of_a_new_declaration(self):
        self.assertPreserved(insert_after("end Foo\n", "open Nat in\ntheorem w : 2 = 2 := rfl\n"))
        self.assertPreserved(insert_after("end Foo\n", "open Nat in theorem w : 2 = 2 := rfl\n"))
        self.assertPreserved(insert_after("end Foo\n", "set_option linter.unusedVariables false in\ntheorem w : 2 = 2 := rfl\n"))

    def test_context_command_followed_only_by_end(self):
        self.assertPreserved(insert_after("    x = x := rfl\n", "\nvariable (z : Nat)\ntheorem w : z = z := rfl\n"))

    def test_read_only_command(self):
        self.assertPreserved(insert_after("end Foo\n", "#check Foo.t\n"))


class ModuleSystemImports(unittest.TestCase):
    """In a file of Lean's module system a plain `import` is private: importers do not see it."""

    BASE = "module\n\npublic import Mathlib.Logic.Basic\n\ntheorem a : 1 = 1 := rfl\n"

    def with_import(self, line: str) -> str:
        return self.BASE.replace("public import Mathlib.Logic.Basic\n", f"public import Mathlib.Logic.Basic\n{line}\n")

    def test_private_imports_preserve_the_interface(self):
        for line in ("import Mathlib.Order.Basic", "meta import Mathlib.Order.Basic", "import all Mathlib.Order.Basic"):
            with self.subTest(line=line):
                d = interface_delta(self.BASE, self.with_import(line))
                self.assertFalse(d.changed, d.reason())

    def test_public_import_changes_the_interface(self):
        for line in ("public import Mathlib.Order.Basic", "public meta import Mathlib.Order.Basic"):
            with self.subTest(line=line):
                self.assertTrue(interface_delta(self.BASE, self.with_import(line)).changed)

    def test_import_in_a_non_module_file_changes_the_interface(self):
        base = "import Mathlib.Logic.Basic\n\ntheorem a : 1 = 1 := rfl\n"
        self.assertTrue(interface_delta(base, base.replace("Basic\n", "Basic\nimport Mathlib.Order.Basic\n", 1)).changed)


class DiffAlignment(unittest.TestCase):
    def test_new_theorem_after_one_with_the_same_last_line(self):
        # The diff can align the new theorem's last line with the existing theorem's, so the inserted
        # block starts with an indented `rfl`; another alignment of the same edit is a clean addition.
        base = "theorem a : 1 = 1 := by\n  rfl\n\ntheorem z : 3 = 3 := rfl\n"
        new = base.replace("  rfl\n\n", "  rfl\n\ntheorem b : 2 = 2 := by\n  rfl\n\n", 1)
        d = interface_delta(base, new)
        self.assertFalse(d.changed, d.reason())


class CharacterLiterals(unittest.TestCase):
    def test_quote_character_does_not_open_a_string(self):
        # `'"'` is a character literal; the comment after it must still be stripped.
        self.assertEqual(strip_comments("def q := '\"' -- c\n").rstrip(), "def q := '\"'")

    def test_prime_in_an_identifier_is_not_a_character_literal(self):
        self.assertEqual(strip_comments("theorem t (h' : p) : p := h' -- c\n").rstrip(), "theorem t (h' : p) : p := h'")

    def test_character_literal_then_simp_attribute(self):
        new = BASE + "def q := '\"'\n@[simp] theorem v : 2 = 2 := rfl\n"
        self.assertTrue(interface_delta(BASE, new).changed)


if __name__ == "__main__":
    unittest.main()
