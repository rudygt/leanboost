"""The publish gate: the pre-commit hook scans exactly the contents being committed, and `--history`
scans everything a clone of the repository would hold."""

from __future__ import annotations

import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

REPO = Path(__file__).resolve().parents[1]
SECRET = "AKIA" + "Q" * 16  # an AWS access key id, spelled out so that this file passes the gate
PRIVATE_EMAIL = "dev" + "@" + "corp.test"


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


class TestHistory(unittest.TestCase):
    def setUp(self) -> None:
        self.repo = Path(tempfile.mkdtemp(prefix="leanboost-history-"))
        self.addCleanup(shutil.rmtree, self.repo, True)
        (self.repo / "scripts").mkdir()
        shutil.copy(REPO / "scripts/check-public.py", self.repo / "scripts/check-public.py")
        self.git("init", "-q")
        self.commit("gate")

    def git(self, *args: str, email: str = "t@example.com") -> None:
        subprocess.run(["git", "-c", "user.name=t", "-c", f"user.email={email}", *args],
                       cwd=self.repo, capture_output=True, check=True)

    def commit(self, message: str, email: str = "t@example.com") -> None:
        self.git("add", "-A")
        self.git("commit", "-q", "--allow-empty", "-m", message, email=email)

    def gate(self, *args: str) -> subprocess.CompletedProcess[str]:
        return subprocess.run([sys.executable, "scripts/check-public.py", *args],
                              cwd=self.repo, capture_output=True, text=True)

    def test_a_secret_deleted_in_a_later_commit_is_found(self) -> None:
        notes = self.repo / "notes.txt"
        notes.write_text(f"key {SECRET}\n")
        self.commit("add notes")
        notes.write_text("nothing here\n")
        self.commit("scrub notes")
        self.assertEqual(self.gate().returncode, 0)  # the tracked files are clean now
        r = self.gate("--history")
        self.assertEqual(r.returncode, 1, r.stdout)
        self.assertIn("notes.txt:1: AWS access key", r.stdout)

    def test_a_private_address_in_a_commit_identity_or_message_is_found(self) -> None:
        self.commit("tidy", email=PRIVATE_EMAIL)
        self.commit(f"rotate {SECRET}")
        r = self.gate("--history")
        self.assertEqual(r.returncode, 1, r.stdout)
        self.assertRegex(r.stdout, r"commit [0-9a-f]{10}:1: email address")
        self.assertRegex(r.stdout, r"commit [0-9a-f]{10}:3: AWS access key")

    def test_a_tag_message_is_scanned(self) -> None:
        self.git("tag", "-a", "v1", "-m", f"release by {PRIVATE_EMAIL}")
        r = self.gate("--history")
        self.assertEqual(r.returncode, 1, r.stdout)
        self.assertIn("tag v1:", r.stdout)

    def test_a_clean_history_passes(self) -> None:
        (self.repo / "ok.txt").write_text("fine\n")
        self.commit("ok")
        self.git("tag", "-a", "v1", "-m", "first release")
        r = self.gate("--history")
        self.assertEqual(r.returncode, 0, r.stdout)


if __name__ == "__main__":
    unittest.main()
