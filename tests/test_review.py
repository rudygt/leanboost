"""One-file proof reviews from Git or a dry-run overlay."""

from __future__ import annotations

import io
import json
import shutil
import subprocess
import tempfile
import unittest
from contextlib import redirect_stdout
from pathlib import Path
from unittest.mock import Mock, patch

from leanboost.__main__ import main
from leanboost.review import review
from leanboost.session import FileSessionPool, stop_daemon
from leanboost.toolchain import find_lean_sysroot, lean_version

STATEMENT = "theorem swap (a b : Nat) : a + b = b + a := by\n"
BEFORE = STATEMENT + "  have h := Nat.add_comm a b\n  exact h\n"
SHORTER = STATEMENT + "  exact Nat.add_comm a b\n"
DRIFT = STATEMENT.replace("= b + a", "= a + b") + "  rfl\n"
RENAMED = "theorem swap (x b : Nat) : x + b = b + x := by\n  exact Nat.add_comm x b\n"
BROKEN = STATEMENT + "  exact 5\n"


class TestReview(unittest.TestCase):
    def test_incomplete_snapshots_never_pass(self) -> None:
        pool = Mock(spec=FileSessionPool, root=None, lakefile_error=None)
        interface = {"ok": True, "diagnostics": [], "declarations": [], "attribute_commands": [],
                     "examples": []}
        profile = {"ok": True, "diagnostics": [], "commands": [], "total_heartbeats": 10,
                   "total_tactics": 1, "total_tokens": 1}
        for key in ("declarations", "examples", "commands", "total_tokens", "diagnostics"):
            with self.subTest(key=key):
                pool.interface.side_effect = [interface, {k: v for k, v in interface.items() if k != key}]
                pool.profile.side_effect = [profile, {k: v for k, v in profile.items() if k != key}]
                report = review(pool, Path("Test.lean"), BEFORE, SHORTER, timeout=1, require_simpler=False)
                self.assertFalse(report["ok"])
                self.assertEqual(report["status"], "unchecked")


class TestReviewCLI(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        try:
            sysroot = find_lean_sysroot()
        except RuntimeError as exc:
            raise unittest.SkipTest("a Lean toolchain is required") from exc
        tmp = tempfile.TemporaryDirectory(prefix="leanboost-review-")
        cls.addClassCleanup(tmp.cleanup)
        cls.root = Path(tmp.name) / "proj"
        (cls.root / ".lake").mkdir(parents=True)
        (cls.root / "lean-toolchain").write_text(f"leanprover/lean4:v{lean_version(sysroot)}\n", encoding="utf-8")
        cls.file = cls.root / "Sub" / "Swap.lean"
        cls.file.parent.mkdir()
        cls.sessions = Path(tmp.name) / "sessions"
        cls.addClassCleanup(stop_daemon, cls.sessions)

    def setUp(self) -> None:
        self.file.write_text(BEFORE, encoding="utf-8")

    def _cli(self, *args: str, stdin: str = "") -> tuple[int, str]:
        output = io.StringIO()
        with redirect_stdout(output), patch("sys.stdin", io.StringIO(stdin)):
            rc = main(["review", str(self.file), "--session-dir", str(self.sessions), *args])
        return rc, output.getvalue()

    @unittest.skipUnless(shutil.which("git"), "requires git")
    def test_git_uses_worktree_and_explicit_revisions(self) -> None:
        def git(*args: str) -> str:
            return subprocess.check_output(
                ["git", "-c", "user.name=Test", "-c", "user.email=test@example.com",
                 "-c", "core.hooksPath=/dev/null", *args], cwd=self.root, text=True,
            )

        git("init", "-q")
        git("add", "Sub/Swap.lean")
        git("commit", "--no-gpg-sign", "-qm", "before")
        self.file.write_text(SHORTER, encoding="utf-8")
        rc, out = self._cli("--require-simpler")
        self.assertEqual(rc, 0, out)
        self.assertIn("vs HEAD", out)
        self.assertIn("Fidelity  PASS", out)
        self.assertIn("-1 tactics", out)
        self.assertEqual(git("show", ":Sub/Swap.lean"), BEFORE)
        self.assertEqual(self.file.read_text(encoding="utf-8"), SHORTER)
        git("commit", "--no-gpg-sign", "-qam", "shorter")
        rc, out = self._cli("--json", "--base", "HEAD~1", "--require-simpler")
        self.assertEqual(rc, 0, out)
        self.assertLess(json.loads(out)["profile"]["delta_tokens"], 0)
        rc, out = self._cli("--json", "--base", "missing-revision")
        self.assertEqual(rc, 2, out)
        self.assertIn("missing-revision", json.loads(out)["error"])

    def test_overlay_strict_fidelity(self) -> None:
        for candidate, kind in [
            (DRIFT, "type_changed"),
            (RENAMED, "binder_names_changed"),
            (SHORTER + "theorem extra : True := trivial\n", "added_public"),
            (STATEMENT + "  sorry\n", "new_axioms"),
        ]:
            with self.subTest(kind=kind):
                rc, out = self._cli("--content", "-", "--json", stdin=candidate)
                self.assertEqual(rc, 1, out)
                report = json.loads(out)
                self.assertEqual(report["baseline"], "disk")
                self.assertIn(kind, [v["kind"] for v in report["fidelity"]["violations"]])
                if candidate == DRIFT:
                    self.assertTrue(report["profile"]["pareto_simpler"])
        self.assertEqual(self.file.read_text(encoding="utf-8"), BEFORE)

    def test_an_example_keeps_its_statement_and_gains_no_sorry(self) -> None:
        example = "example : (2 : Nat) = 2 := by\n  have h : (2 : Nat) = 2 := rfl\n  exact h\n"
        self.file.write_text(BEFORE + example, encoding="utf-8")
        statement = example.partition(":=")[0]
        for candidate, kinds in [
            (statement + ":= rfl\n", []),
            (statement + ":= by\n  sorry\n", ["sorry_introduced"]),
            ("set_option warn.sorry false\n" + statement + ":= by\n  sorry\n", ["sorry_introduced"]),
            ("", ["example_changed"]),
            ("example : (2 : Nat) = 2 ∨ False := .inl rfl\n", ["example_changed"]),
            (statement + ":= rfl\nexample : True := trivial\n", []),
        ]:
            with self.subTest(candidate=candidate):
                rc, out = self._cli("--content", "-", "--json", stdin=BEFORE + candidate)
                self.assertEqual([v["kind"] for v in json.loads(out)["fidelity"]["violations"]], kinds)
                self.assertEqual(rc, 1 if kinds else 0, out)

    def test_simpler_is_optional_and_edits_do_not_write(self) -> None:
        for flags, code in [([], 0), (["--require-simpler"], 1)]:
            rc, out = self._cli("--content", "-", "--json", *flags, stdin=BEFORE)
            self.assertEqual(rc, code, out)
            self.assertFalse(json.loads(out)["profile"]["pareto_simpler"])
        edits = json.dumps([{"old": BEFORE, "new": SHORTER}])
        rc, out = self._cli("--edits", "-", "--require-simpler", "--json", stdin=edits)
        self.assertEqual(rc, 0, out)
        self.assertTrue(json.loads(out)["profile"]["pareto_simpler"])
        self.assertEqual(self.file.read_text(encoding="utf-8"), BEFORE)

    def test_distinguishes_invalid_inputs_broken_candidates_and_broken_baselines(self) -> None:
        rc, out = self._cli("--content", "-", "--json", stdin="import Init\n" + SHORTER)
        self.assertEqual(rc, 2, out)
        self.assertIn("imports", json.loads(out)["error"])
        rc, out = self._cli("--content", "-", "--json", stdin=BROKEN)
        self.assertEqual(rc, 1, out)
        self.assertEqual(json.loads(out)["diagnostics"][0]["line"], 2)
        self.file.write_text(BROKEN, encoding="utf-8")
        rc, out = self._cli("--content", "-", "--json", stdin=SHORTER)
        self.assertEqual(rc, 3, out)
        self.assertIn("baseline", json.loads(out)["error"])

    def test_unavailable_session_gives_an_unchecked_report(self) -> None:
        with patch("leanboost.session.ensure_daemon", side_effect=ConnectionError("no running session")):
            rc, out = self._cli("--content", "-", "--json", stdin=SHORTER)
        self.assertEqual(rc, 3, out)
        self.assertEqual(json.loads(out)["status"], "unchecked")
