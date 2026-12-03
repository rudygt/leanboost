"""`leanboost-session check`: Lean's own fixes applied on request, and names suggested for unknown ones."""

from __future__ import annotations

import io
import os
import shutil
import tempfile
import unittest
from contextlib import redirect_stderr, redirect_stdout
from pathlib import Path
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

    def test_without_fix_the_file_is_left_alone_and_names_are_still_suggested(self) -> None:
        rc, out = self.check()
        self.assertEqual(rc, 1, out)
        self.assertEqual(self.file.read_text(encoding="utf-8"), SOURCE)
        self.assertNotIn("fixed: ", out)
        self.assertIn("did you mean `Nat.add_comm`", out)
        self.assertIn("Fix.lean: 1 error(s), 2 warning(s)", out)


if __name__ == "__main__":
    unittest.main()
