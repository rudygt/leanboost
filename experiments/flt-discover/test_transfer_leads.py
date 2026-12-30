"""Small source-only fixtures for the cross-file hint finder."""

import tempfile
import unittest
from pathlib import Path

from transfer_leads import leads


class TransferTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.old = Path(tmp.name) / "old"
        self.new = Path(tmp.name) / "new"
        self.old.mkdir()
        self.new.mkdir()
        (self.old / "A.lean").write_text(
            "lemma first := by\n  exact Nat.floor_le Nat.lt_floor_add_one\n  exact Nat.floor_le\n"
        )
        (self.new / "A.lean").write_text(
            "lemma first := by\n  exact Nat.floor_eq_iff.mp rfl\n  exact Nat.floor_le\n"
        )

    def test_group_and_rank(self):
        (self.new / "B.lean").write_text(
            "theorem _root_.Other := by\n  have := h.floor_le\n"
            "  exact Nat.lt_floor_add_one x\nlemma Last := by\n  exact h.floor_le\n"
        )
        rows = leads(self.old, self.new, self.new)
        self.assertEqual(len(rows), 2)
        self.assertEqual(rows[0][:4], ("B.lean", 2, "Other", {"floor_le", "lt_floor_add_one"}))
        self.assertEqual(rows[0][7], {"Nat.floor_eq_iff"})
        self.assertEqual(rows[1][2], "Last")
        self.assertEqual(len(leads(self.old, self.new, self.new, max_hits=1)), 1)

    def test_bound_variants_and_comments(self):
        (self.old / "A.lean").write_text("lemma f := by\n  rw [Real.log_le_iff_le_exp]\n")
        (self.new / "A.lean").write_text("lemma f := by\n  apply Real.le_exp_of_log_le\n")
        (self.new / "B.lean").write_text(
            "lemma g := by\n  -- Real.log_le_iff_le_exp\n  rw [Real.log_lt_iff_lt_exp]\n"
        )
        rows = leads(self.old, self.new, self.new)
        self.assertEqual(len(rows), 1)
        self.assertEqual(rows[0][:4], ("B.lean", 3, "g", {"log_lt_iff_lt_exp"}))
        self.assertEqual(rows[0][7], {"Real.le_exp_of_log_le"})

    def test_skip_cache_and_definition_of_suggested_lemma(self):
        lake = self.new / ".lake"
        lake.mkdir()
        (lake / "Package.lean").write_text("lemma g := by\n  exact Nat.floor_le\n")
        (self.new / "Lib.lean").write_text(
            "lemma _root_.Nat.floor_eq_iff := by\n  exact Nat.floor_le\n"
        )
        self.assertEqual(leads(self.old, self.new, self.new), [])


if __name__ == "__main__":
    unittest.main()
