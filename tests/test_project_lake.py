"""Which `lake` leanboost runs to build a project: always the project's own toolchain."""

from __future__ import annotations

import os
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

from leanboost.toolchain import project_lake


def _toolchain(elan: Path, version: str) -> Path:
    bin_dir = elan / "toolchains" / f"leanprover--lean4---v{version}" / "bin"
    bin_dir.mkdir(parents=True)
    for tool in ("lean", "leanc", "lake"):
        (bin_dir / tool).write_text("")
    return bin_dir / "lake"


class TestProjectLake(unittest.TestCase):
    def setUp(self) -> None:
        self._tmp = tempfile.TemporaryDirectory()
        base = Path(self._tmp.name)
        self.elan, self.root = base / "elan", base / "proj"
        self.root.mkdir()
        (self.root / "lean-toolchain").write_text("leanprover/lean4:v4.34.1\n")
        self.env = patch.dict(os.environ, {"ELAN_HOME": str(self.elan), "PATH": str(base / "empty")}, clear=False)
        self.env.start()
        os.environ.pop("LEAN_SYSROOT", None)

    def tearDown(self) -> None:
        self.env.stop()
        self._tmp.cleanup()

    def test_uses_the_projects_toolchain_not_the_newest_installed(self) -> None:
        # The bug: with no lake on PATH (a daemon started without elan on PATH), the newest installed
        # toolchain's lake rebuilt a 4.34.1 project's Batteries and Mathlib with 4.38 and broke them.
        own = _toolchain(self.elan, "4.34.1")
        _toolchain(self.elan, "4.38.0-rc1")
        self.assertEqual(project_lake(self.root), str(own))

    def test_prefers_lake_on_path(self) -> None:
        # Normally elan's proxy, which itself runs the project's toolchain.
        _toolchain(self.elan, "4.34.1")
        with patch("leanboost.toolchain.shutil.which", return_value="/usr/bin/lake"):
            self.assertEqual(project_lake(self.root), "/usr/bin/lake")

    def test_refuses_rather_than_guess_another_version(self) -> None:
        _toolchain(self.elan, "4.38.0-rc1")
        with patch("leanboost.toolchain.shutil.which", return_value=None):
            with self.assertRaises(RuntimeError):
                project_lake(self.root)

    def test_refuses_without_a_lean_toolchain(self) -> None:
        # find_lean_sysroot would fall back to the newest installed toolchain here.
        (self.root / "lean-toolchain").unlink()
        _toolchain(self.elan, "4.38.0-rc1")
        with patch("leanboost.toolchain.shutil.which", return_value=None):
            with self.assertRaises(RuntimeError):
                project_lake(self.root)


if __name__ == "__main__":
    unittest.main()
