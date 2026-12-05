"""The publish gate: the pre-commit hook scans exactly the contents being committed."""

from __future__ import annotations

import shutil
import subprocess
import tempfile
import unittest
from pathlib import Path

REPO = Path(__file__).resolve().parents[1]
SECRET = "AKIA" + "Q" * 16  # an AWS access key id, spelled out so that this file passes the gate


class TestPreCommitGate(unittest.TestCase):
    def setUp(self) -> None:
        self.repo = Path(tempfile.mkdtemp(prefix="leanboost-gate-"))
        self.addCleanup(shutil.rmtree, self.repo, True)
        for rel in ("scripts/check-public.py", ".githooks/pre-commit"):
            (self.repo / rel).parent.mkdir(exist_ok=True)
            shutil.copy(REPO / rel, self.repo / rel)
        self.git("init", "-q")
        self.git("config", "core.hooksPath", ".githooks")
        self.git("add", "-A")
        self.git("commit", "-qm", "gate")

    def git(self, *args: str, check: bool = True) -> subprocess.CompletedProcess[str]:
        return subprocess.run(["git", "-c", "user.name=t", "-c", "user.email=t@example.com", *args],
                              cwd=self.repo, capture_output=True, text=True, check=check)

    def refused(self) -> str:
        r = self.git("commit", "-qm", "next", check=False)
        self.assertNotEqual(r.returncode, 0, f"the commit went through:\n{r.stdout}{r.stderr}")
        return r.stdout + r.stderr

    def test_a_secret_staged_but_gone_from_the_working_tree_is_refused(self) -> None:
        notes = self.repo / "notes.txt"
        notes.write_text(f"key {SECRET}\n")
        self.git("add", "notes.txt")
        notes.write_text("nothing here\n")
        self.assertIn("notes.txt:1: AWS access key", self.refused())

    def test_a_secret_in_a_file_whose_name_has_spaces_is_refused(self) -> None:
        (self.repo / "my notes.txt").write_text(f"key {SECRET}\n")
        self.git("add", "my notes.txt")
        self.assertIn("my notes.txt:1: AWS access key", self.refused())

    def test_a_clean_commit_goes_through(self) -> None:
        (self.repo / "ok.txt").write_text("fine\n")
        self.git("add", "ok.txt")
        self.assertEqual(self.git("commit", "-qm", "ok", check=False).returncode, 0)


if __name__ == "__main__":
    unittest.main()
