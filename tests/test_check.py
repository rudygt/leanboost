"""`leanboost-session check`: Lean's own fixes applied on request, and names suggested for unknown ones."""

from __future__ import annotations

import io
import os
import shutil
import tempfile
import unittest
from contextlib import redirect_stderr, redirect_stdout
from pathlib import Path
from typing import Any
from unittest.mock import patch

from leanboost.catalog import Catalog, CatalogRow, ModuleFile
from leanboost.lemmas import store_path
from leanboost.session import main as session_main
from leanboost.session import stop_daemon
from leanboost.toolchain import find_lean_sysroot, lean_version

SOURCE = (
    "theorem newName (n : Nat) : n + 0 = n := Nat.add_zero n\n"
    '@[deprecated newName (since := "2026-01-01")]\n'
    "theorem oldName (n : Nat) : n + 0 = n := Nat.add_zero n\n\n"
    "theorem uses (n m : Nat) : n + 0 + m = n + m := by\n"
    "  simp only [Nat.add_zero, Nat.mul_one]\n\n"
    "theorem uses2 (n : Nat) : n + 0 = n := oldName n\n\n"
    "theorem swap (a b : Nat) : a + b = b + a := Nat.add_com a b\n"
)


def _has_lean() -> bool:
    try:
        find_lean_sysroot()
    except Exception:  # noqa: BLE001 - any failure to locate Lean means skip
        return False
    return True


@unittest.skipUnless(_has_lean(), "a Lean toolchain is required")
class TestCheckCommand(unittest.TestCase):
    def setUp(self) -> None:
        self.tmp = Path(tempfile.mkdtemp(prefix="test-leanboost-check-"))
        self.addCleanup(shutil.rmtree, self.tmp, True)
        self.root = self.tmp / "proj"
        (self.root / ".lake").mkdir(parents=True)
        (self.root / "lean-toolchain").write_text(f"leanprover/lean4:v{lean_version(find_lean_sysroot())}\n")
        self.sessions = self.tmp / "session"
        self.addCleanup(stop_daemon, self.sessions)
        olean = self.tmp / "Basic.olean"
        olean.write_bytes(b"x")
        catalog = Catalog(store_path(self.root), home_package="proj")
        catalog.replace_modules([ModuleFile("Init.Data.Nat.Basic", "lean4", olean)], [
            CatalogRow("Init.Data.Nat.Basic", "Nat.add_comm", "k1", "lean4", "user", True),
            CatalogRow("Init.Data.Nat.Basic", "Nat.add_assoc", "k2", "lean4", "user", True),
        ])
        catalog.close()
        self.file = self.root / "Fix.lean"
        self.file.write_text(SOURCE, encoding="utf-8")
        env = patch.dict(os.environ, {"LEANBOOST_CHECK_FIX": "0"})
        env.start()
        self.addCleanup(env.stop)

    def check(self, *flags: str) -> tuple[int, str]:
        out = io.StringIO()
        with redirect_stdout(out), redirect_stderr(out):
            rc = session_main(["check", str(self.file), "--root", str(self.root),
                               "--session-dir", str(self.sessions), *flags])
        return rc, out.getvalue()

    def test_fix_applies_leans_edits_and_suggests_the_misspelt_name(self) -> None:
        rc, out = self.check("--fix")
        self.assertEqual(rc, 1, out)  # the misspelt name is still an error
        self.assertIn("fixed: ", out)
        self.assertIn("`Nat.mul_one`", out)
        self.assertIn("`oldName` with `newName`", out)
        self.assertIn("was edited on disk by these fixes", out)
        self.assertRegex(out, r"Fix.lean:10:\d+: error: .*Nat\.add_com.*\n  did you mean `Nat.add_comm`")
        self.assertIn("Fix.lean: 1 error(s), 0 warning(s)", out)
        text = self.file.read_text(encoding="utf-8")
        self.assertIn("simp only [Nat.add_zero]\n", text)
        self.assertIn("n + 0 = n := newName n", text)

    def test_a_save_during_the_fix_recheck_is_not_rolled_back(self) -> None:
        from leanboost import check as check_mod

        saved = SOURCE + "\ntheorem extra : False := trivial\n"  # also a new error, so the edits are not kept
        real, calls = check_mod._check, []

        def save_then_check(sock: Path, file: Path, timeout: float) -> dict[str, Any]:
            calls.append(file)
            if len(calls) == 2:  # an editor saves while Lean's edits are re-checked
                file.write_text(saved, encoding="utf-8")
            return real(sock, file, timeout)

        with patch.object(check_mod, "_check", save_then_check):
            rc, out = self.check("--fix")
        self.assertEqual(len(calls), 2, out)
        self.assertEqual(self.file.read_text(encoding="utf-8"), saved)
        self.assertIn("changed on disk while Lean's suggested edits were re-checked", out)

    def test_without_fix_the_file_is_left_alone_and_names_are_still_suggested(self) -> None:
        rc, out = self.check()
        self.assertEqual(rc, 1, out)
        self.assertEqual(self.file.read_text(encoding="utf-8"), SOURCE)
        self.assertNotIn("fixed: ", out)
        self.assertIn("did you mean `Nat.add_comm`", out)
        self.assertIn("Fix.lean: 1 error(s), 2 warning(s)", out)


class TestUncheckedExitStatus(unittest.TestCase):
    """A file the session could not check at all exits 3, apart from Lean errors (1), so callers can fall back."""

    def setUp(self) -> None:
        self.tmp = Path(tempfile.mkdtemp(prefix="test-leanboost-check-"))
        self.addCleanup(shutil.rmtree, self.tmp, True)
        (self.tmp / "lean-toolchain").write_text("leanprover/lean4:v4.0.0\n")
        self.file = self.tmp / "A.lean"
        self.file.write_text("theorem t : True := trivial\n")
        daemon = patch("leanboost.check.ensure_daemon", return_value=self.tmp / "session.sock")
        daemon.start()
        self.addCleanup(daemon.stop)

    def run_check(self, answer: Any) -> tuple[int, str]:
        out = io.StringIO()
        with patch("leanboost.check._rpc", side_effect=answer), redirect_stdout(out), redirect_stderr(out):
            rc = session_main(["check", str(self.file), "--root", str(self.tmp), "--no-fix"])
        return rc, out.getvalue()

    def test_a_dead_session_exits_3(self) -> None:
        rc, out = self.run_check(ConnectionRefusedError("refused"))
        self.assertEqual(rc, 3, out)
        self.assertIn("session unavailable", out)
        self.assertIn("A.lean: not checked", out)
        self.assertNotIn("error(s)", out)

    def test_a_timeout_is_a_failed_check_not_an_unchecked_file(self) -> None:
        rc, out = self.run_check(lambda *a, **k: {"ok": False, "status": "timeout", "error": "slow"})
        self.assertEqual(rc, 1, out)
        self.assertIn("timed out after 300s", out)
        self.assertNotIn("error(s)", out)

    def test_no_start_without_a_running_session_exits_3_and_starts_nothing(self) -> None:
        out = io.StringIO()
        with patch("leanboost.check.ensure_daemon") as start, redirect_stdout(out), redirect_stderr(out):
            rc = session_main(["check", str(self.file), "--root", str(self.tmp),
                               "--session-dir", str(self.tmp / "none"), "--no-start"])
        self.assertEqual(rc, 3, out.getvalue())
        self.assertIn("no running session", out.getvalue())
        start.assert_not_called()

    def test_lean_errors_exit_1(self) -> None:
        diag = {"line": 1, "col": 0, "severity": "error", "message": "boom"}
        rc, out = self.run_check(lambda *a, **k: {"ok": False, "diagnostics": [diag]})
        self.assertEqual(rc, 1, out)
        self.assertIn("A.lean:1:0: error: boom", out)


if __name__ == "__main__":
    unittest.main()
