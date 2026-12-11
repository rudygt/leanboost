"""The pilot scripts in `experiments/discover-pilot/`: budget gate, cost arithmetic, reply parsing and process measurement."""

from __future__ import annotations

import importlib.util
import json
import os
import shlex
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPTS = Path(__file__).resolve().parent.parent / "experiments" / "discover-pilot"


def load(name: str):
    sys.path.insert(0, str(SCRIPTS))
    spec = importlib.util.spec_from_file_location(name, SCRIPTS / f"{name}.py")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


proposer = load("bedrock_proposer")
pilot = load("discover_pilot")
replay = load("replay_plain_lean")
PRICES = {"in": 4.0, "out": 20.0, "cache_write": 5.0, "cache_read": 0.2}


class TestBedrockProposer(unittest.TestCase):
    def test_cost_counts_every_kind_of_token_at_its_rate(self) -> None:
        usage = {"input_tokens": 1_000_000, "output_tokens": 1_000_000, "cache_creation_input_tokens": 1_000_000,
                 "cache_read_input_tokens": 1_000_000}
        self.assertAlmostEqual(proposer.cost(usage, PRICES), 4.0 + 20.0 + 5.0 + 0.2)

    def test_the_worst_case_covers_a_full_length_reply(self) -> None:
        self.assertGreaterEqual(proposer.worst_case(4000, 16000, PRICES), 16000 * 20.0 / 1e6)

    def test_the_file_context_keeps_the_end_of_a_long_file(self) -> None:
        with tempfile.TemporaryDirectory() as d:
            f = Path(d) / "A.lean"
            f.write_text("a" * 10 + "b" * 10, encoding="utf-8")
            self.assertEqual(proposer.file_context(str(f), 100), "a" * 10 + "b" * 10)
            self.assertEqual(proposer.file_context(str(f), 10), "b" * 10)
            self.assertEqual(proposer.file_context(str(f), 0), "")
            self.assertEqual(proposer.file_context(str(Path(d) / "missing.lean"), 100), "")

    def test_the_file_context_cuts_out_the_target_so_edits_to_it_keep_the_cached_text(self) -> None:
        with tempfile.TemporaryDirectory() as d:
            f = Path(d) / "A.lean"
            f.write_text("import Mathlib\n\ntheorem t : True := by\n  trivial\n\ntheorem u : True := t\n", encoding="utf-8")
            before = proposer.file_context(str(f), 1000, 3, 4)
            self.assertEqual(before, f"import Mathlib\n\n{proposer.TARGET_MARK}\n\ntheorem u : True := t\n")
            f.write_text("import Mathlib\n\ntheorem t : True := trivial\n\ntheorem u : True := t\n", encoding="utf-8")
            self.assertEqual(proposer.file_context(str(f), 1000, 3, 3), before)

    def test_declining_is_allowed_only_after_the_target_has_had_its_attempts(self) -> None:
        with tempfile.TemporaryDirectory() as d:
            ledger = Path(d) / "ledger.jsonl"
            rows = [{"file": "/A.lean", "target": "t"}, {"file": "/A.lean", "target": "t", "error": "404"},
                    {"file": "/A.lean", "target": "u"}, {"file": "/B.lean", "target": "t"}, {"file": "/A.lean", "target": "t"}]
            ledger.write_text("".join(json.dumps(r) + "\n" for r in rows))
            self.assertEqual(proposer.earlier_attempts(ledger, "/A.lean", "t"), 2)
            self.assertEqual(proposer.earlier_attempts(ledger, "/A.lean", "v"), 0)
        self.assertEqual(proposer.decline_rule(0, 2), proposer.PROPOSE)
        self.assertEqual(proposer.decline_rule(1, 2), proposer.PROPOSE)
        self.assertIn("NONE", proposer.decline_rule(2, 2))
        self.assertNotIn("NONE", proposer.SYSTEM)

    def test_the_last_lean_block_is_the_rewrite_and_none_declines(self) -> None:
        reply = "Here:\n```lean\ntheorem a : True := by\n  trivial\n```\nor better:\n```lean\ntheorem a : True := trivial\n```\n"
        self.assertEqual(proposer.lean_block(reply), "theorem a : True := trivial\n")
        self.assertIsNone(proposer.lean_block("NONE"))
        self.assertIsNone(proposer.lean_block("no code here"))

    def test_a_call_that_could_overrun_the_budget_is_not_made(self) -> None:
        with tempfile.TemporaryDirectory() as d:
            ledger = Path(d) / "ledger.jsonl"
            ledger.write_text(json.dumps({"cost_usd": 9.9}) + "\n" + json.dumps({"cost_usd": 0.05}) + "\n")
            self.assertAlmostEqual(proposer.ledger_spent(ledger), 9.95)
            done = subprocess.run([sys.executable, str(SCRIPTS / "bedrock_proposer.py"), "--ledger", str(ledger),
                                   "--budget-usd", "10"], input=json.dumps({"prompt": "x" * 100}), text=True,
                                  capture_output=True, env={**os.environ, "PYTHONPATH": ""})
            self.assertEqual(done.returncode, proposer.BUDGET_EXHAUSTED, done.stderr)
            self.assertIn("budget", done.stderr)
            self.assertEqual(len(ledger.read_text().splitlines()), 2)  # no call, so nothing new in the ledger


class TestMeasurement(unittest.TestCase):
    def test_the_tree_of_a_process_includes_its_children_and_their_cpu(self) -> None:
        child = subprocess.Popen([sys.executable, "-c", "import time\nt=time.time()\nwhile time.time()-t<0.3: pass\ntime.sleep(5)"])
        try:
            self.assertTrue(pilot_wait(lambda: pilot.tree_cpu_s(os.getpid()) > 0.2))
            self.assertIn(child.pid, pilot.process_tree(os.getpid()))
        finally:
            child.kill()
            child.wait()

    def test_the_memory_sampler_stops_and_reports_a_peak(self) -> None:
        sampler = pilot.PeakMemory(os.getpid())
        sampler.start()
        self.assertTrue(pilot_wait(lambda: sampler.peak_mib > 0, timeout=5))
        self.assertGreater(sampler.stop(), 0.0)
        self.assertFalse(sampler.is_alive())

    def test_a_replayed_check_reports_exit_cpu_and_memory(self) -> None:
        with tempfile.TemporaryDirectory() as d:
            fake = Path(d) / "lean"
            fake.write_text("#!/bin/sh\necho \"checking $1\"\nexit 1\n")
            fake.chmod(0o755)
            res = replay.run_lean(str(fake), [], Path(d) / "A.lean", dict(os.environ), Path(d), timeout=30)
            self.assertEqual(res["exit"], 1)
            self.assertIn("checking", res["output_tail"])
            self.assertGreaterEqual(res["cpu_s"], 0.0)
            self.assertGreater(res["max_rss_mib"], 0.0)


def pilot_wait(cond, timeout: float = 5.0) -> bool:
    import time

    end = time.monotonic() + timeout
    while time.monotonic() < end:
        if cond():
            return True
        time.sleep(0.05)
    return False


if __name__ == "__main__":
    unittest.main()


class TestScriptsRunFromTheirFolder(unittest.TestCase):
    def test_each_script_finds_leanboost_without_pythonpath(self) -> None:
        # -I and -S: neither PYTHONPATH nor an installed leanboost, only the path the script sets itself
        env = {k: v for k, v in os.environ.items() if k != "PYTHONPATH"}
        for name in ("discover_pilot", "replay_leanboost", "replay_plain_lean", "evidence"):
            with self.subTest(name), tempfile.TemporaryDirectory() as d:
                code = (f"import runpy, sys; sys.argv = [{str(SCRIPTS / (name + '.py'))!r}, '--help']; "
                        f"runpy.run_path(sys.argv[0], run_name='__main__')")
                proc = subprocess.run([sys.executable, "-I", "-S", "-c", code], cwd=d, env=env, capture_output=True, text=True)
                self.assertNotIn("ModuleNotFoundError", proc.stderr, proc.stderr)


class TestPilotDriver(unittest.TestCase):
    def test_it_refuses_files_with_uncommitted_changes(self) -> None:
        """Each file is restored from git after its loop, which would throw away edits of your own."""
        from unittest.mock import patch

        pilot = load("discover_pilot")
        with tempfile.TemporaryDirectory() as d:
            project, run = Path(d) / "proj", Path(d) / "run"
            project.mkdir()
            f = project / "Foo.lean"
            f.write_text("theorem t : True := trivial\n", encoding="utf-8")
            git = ["git", "-c", "user.name=t", "-c", "user.email=t@example.com"]
            for cmd in (["init", "-q"], ["add", "Foo.lean"], ["commit", "-qm", "x"]):
                subprocess.run([*git, *cmd], cwd=project, check=True)
            f.write_text("theorem t : True := by trivial\n", encoding="utf-8")
            argv = ["discover_pilot.py", "--project", str(project), "--run", str(run), "--budget-usd", "1", "Foo.lean"]
            with patch.object(sys, "argv", argv), patch.object(pilot, "ensure_daemon") as daemon:
                self.assertEqual(pilot.main(), 2)
            daemon.assert_not_called()
            self.assertEqual(f.read_text(), "theorem t : True := by trivial\n")

    def test_the_proposer_runs_without_building_the_leanboost_checkout(self) -> None:
        pilot = load("discover_pilot")
        cmd = shlex.split(pilot.proposer_command(Path("/run/ledger.jsonl"), 5.0, "--effort medium"))
        self.assertEqual(cmd[:3], ["uv", "run", "--quiet"])
        self.assertIn("--no-project", cmd[: cmd.index("--with")])
        self.assertEqual(cmd[-2:], ["--effort", "medium"])
