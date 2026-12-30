import unittest
from types import SimpleNamespace
from mutations import rewrites

DECL = "theorem _root_.example₁ : True := by\n"


def edits(body):
    return list(rewrites(DECL + body + "\n", lambda ctx: None))


class Mutations(unittest.TestCase):
    def test_closed_prefix(self):
        for body in ("  simpa using h", "  have : i = j := e\n  subst j\n  simp",
                     "  rw [foo, bar]\n  simp", "  simp [foo, bar]"):
            rows = edits(body)
            self.assertTrue(rows)
            self.assertEqual(len(set(x[1] for x in rows)), len(rows))
            for _, code in rows:
                self.assertTrue(code.startswith(DECL[:-3]))
                self.assertTrue(code.endswith("\n"))
                self.assertNotEqual(code, DECL + body + "\n")

    def test_candidates(self):
        self.assertIn(("cases-equality", DECL+"  cases e\n  simp\n"),
                      edits("  have : i = j := e\n  subst j\n  simp"))
        self.assertIn(("drop-hint", DECL+"  simp [bar]\n"), edits("  simp [foo, bar]"))
        self.assertIn(("drop-operator", DECL+"  exact f x\n"), edits("  exact f <| x"))
        self.assertIn(("simpa-term", DECL[:-3]+"h\n"), edits("  simpa using h"))

    def test_builtin_dedup(self):
        expr = DECL[:-3]+"True.intro\n"
        rows = list(rewrites(DECL+"  exact True.intro\n",
                             lambda ctx: SimpleNamespace(replacement=expr)))
        self.assertEqual([rule for rule, text in rows if text == expr], ["builtin"])

    def test_excludes_comments_and_terms(self):
        self.assertEqual([], edits("  simp -- comment"))
        self.assertEqual([], list(rewrites("theorem test : True := True.intro", None)))
