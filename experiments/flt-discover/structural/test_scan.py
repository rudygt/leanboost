from pathlib import Path
import tempfile
import unittest

from scan import clusters


class Scan(unittest.TestCase):
    def test_grouping(self):
        source = """theorem other : True := by
  obtain ⟨x, rfl⟩ := a.mk_surjective
def _root_.Example.ring where
  map_add' a b := by
    obtain ⟨x,rfl⟩ := a.mk_surjective
    obtain ⟨y,rfl⟩ := b.mk_surjective
  map_mul' a b := by
    obtain ⟨z,rfl⟩ := a.mk_surjective
theorem sample : True := by
  have h := f («p» := «p») (a := b) -- (a := a)
  have k := g («p» := «p») (a := b)
"""
        with tempfile.TemporaryDirectory(dir=Path(__file__).parent) as work:
            root = Path(work)
            for name in ("Example.lean", "Frozen.lean", ".lake/Copy.lean"):
                path = root/name
                path.parent.mkdir(exist_ok=True)
                path.write_text(source)
            self.assertEqual(list(clusters(root, {"Frozen.lean"})), [
                (True, 3, "surjection", "mk_surjective", "Example.lean", "5,6,8", "Example.ring"),
                (False, 2, "named argument", "«p» := «p»", "Example.lean", "10,11", "sample"),
            ])

    def test_distance_and_distinct_lines(self):
        with tempfile.TemporaryDirectory(dir=Path(__file__).parent) as work:
            root = Path(work)
            (root/"F.lean").write_text("lemma t : True := by\n  f (x := x) (x := x)\n\n  g (x := x)\n")
            self.assertEqual(list(clusters(root, set(), distance=1)), [])
            self.assertEqual(next(clusters(root, set(), distance=2))[5], "2,4")
