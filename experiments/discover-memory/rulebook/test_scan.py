import unittest
from pathlib import Path
from tempfile import TemporaryDirectory

from scan import hints, scan


class RuleTests(unittest.TestCase):
    def test_mask_and_locations(self):
        src = ('/- -- := by rfl\n/- omit h in -/ -/\n'
               'def s := " := by exact x"\n'
               'lemma x : True := by exact trivial -- one line\n'
               'lemma y : 1 = 1 := by\n  rfl\n')
        self.assertEqual(list(hints(src)), [('term-proof', 4, {}), ('term-proof', 5, {})])

    def test_longer_proof_and_local_change(self):
        src = 'example : True := by\n  exact f\n    a\n  change True at h\n  simp\n'
        self.assertEqual(list(hints(src)), [])

    def test_direct_and_adjacent(self):
        src = '  change Real.coneUp (h + c) = _\n  simp [Real.coneUp, PiLp.single_add]\n'
        self.assertEqual(list(hints(src)), [
            ('change-simp', 1, {}),
            ('direct-lemma', 2, {'names': ['Real.coneUp', 'PiLp.single_add']}),
        ])

    def test_repeated_setup_is_one_review_per_file(self):
        src = '  letI := Fintype.ofFinite I\n'
        self.assertEqual(list(hints(src * 2)), [])
        self.assertEqual(list(hints(src * 3)), [('finite-setup', 1, {'lines': [1, 2, 3]})])

    def test_read_only_and_skip_dependencies(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / '.lake').mkdir()
            (root / '.lake/A.lean').write_text('omit h in\n')
            path = root / 'A.lean'
            path.write_text('omit a in\nomit b in\n')
            before = path.read_bytes()
            result = scan(root)
            self.assertEqual(result['files'], 1)
            self.assertEqual(result['rules']['omit-scope'], {'hits': 2, 'files': 1})
            self.assertEqual(path.read_bytes(), before)


if __name__ == '__main__':
    unittest.main()
