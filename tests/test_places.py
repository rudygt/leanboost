"""`leanboost.places`: find a declaration by name in a file's text."""

from __future__ import annotations

import unittest

from leanboost.places import PlaceError, declarations, mask, resolve

TEXT = """module
/-- theorem fake : False -/
namespace A.B
@[simps, simp]
def iso (n : Nat) : Nat := "theorem no : 1 := sorry" |>.length

@[to_additive add_foo /-- its docstring -/]
theorem mul_foo' : 'a' = 'a' := by
  /- sorry /- nested -/ sorry -/
  sorry
end B
noncomputable section
instance (priority := 100) named : Inhabited Nat := ⟨0⟩
instance : Inhabited Nat := by sorry
theorem _root_.top : True := by
  have : a.sorry = 1 := sorry; sorry
mutual
theorem m1 : True := trivial
theorem m2 : True := trivial
end
end
theorem «odd name».x : True := trivial
end A
@[reassoc]
theorem top.x : True := trivial
deriving instance Foo for Bar
"""


class TestPlaces(unittest.TestCase):
    def test_names_and_extents(self) -> None:
        masked = mask(TEXT)
        self.assertEqual(len(masked), len(TEXT))
        self.assertEqual([(d.name, d.line, d.last_line) for d in declarations(masked)], [
            ("A.B.iso", 5, 7), ("A.B.mul_foo'", 8, 12), ("A.named", 13, 13), (None, 14, 14), ("top", 15, 17),
            ("A.m1", 18, 18), ("A.m2", 19, 21), ("A.«odd name».x", 22, 24), ("top.x", 25, 27)])

    def test_a_name_with_or_without_its_namespaces(self) -> None:
        for name in ("A.B.mul_foo'", "B.mul_foo'", "mul_foo'", "_root_.A.B.mul_foo'"):
            got = resolve(TEXT, name)
            self.assertEqual((got["line"], got["decl"]["name"], got["decl"]["sorries"]), (8, "A.B.mul_foo'", [[10, 2]]))
        self.assertEqual(resolve(TEXT, "top", 2)["decl"]["sorry"], 2)

    def test_a_generated_name_gives_the_declaration_it_comes_from(self) -> None:
        for name, source in (("iso_apply", "A.B.iso"), ("add_foo", "A.B.mul_foo'"), ("top.x_assoc", "top.x")):
            self.assertEqual(resolve(TEXT, name)["decl"]["name"], source)

    def test_the_only_sorry_of_a_file(self) -> None:
        self.assertEqual(resolve("example : True := by\n  sorry -- sorry\n", "sorry"), {"line": 2, "col": 2})
        self.assertEqual(resolve(TEXT, "sorry", 2), {"line": 14, "col": 31})

    def test_what_cannot_be_found(self) -> None:
        for name, number, why in (
            ("x", None, "several declarations are called `x`"), ("mul_fo", None, "did you mean A.B.mul_foo' (line 8)?"),
            ("fake", None, "no declaration `fake`"), ("top", 3, "`top` has 2 `sorry`, no number 3"),
            ("sorry", None, "10:2 in A.B.mul_foo', 14:31 in an unnamed declaration, 16:24 in top"),
            ("named_x", None, "no declaration `named_x`"),
        ):
            with self.assertRaises(PlaceError) as ctx:
                resolve(TEXT, name, number)
            self.assertIn(why, str(ctx.exception))


if __name__ == "__main__":
    unittest.main()
