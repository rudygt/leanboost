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


if __name__ == "__main__":
    unittest.main()
