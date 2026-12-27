"""Streaming `try_many`: each tactic's result as it finishes, and cancelling the rest (pool, Client, CLI)."""

from __future__ import annotations

import io
import json
import os
import shutil
import tempfile
import threading
import time
import unittest
from contextlib import redirect_stderr, redirect_stdout
from pathlib import Path
from typing import Any
from unittest.mock import patch

from leanboost import Client, TacticStream
from leanboost.local_engine import LocalForkWorker
from leanboost.session import FileSessionPool, ensure_daemon, stop_daemon
from leanboost.session import main as session_main
from leanboost.toolchain import find_lean_sysroot, lean_version

# `rw` swaps `a + b` back and forth forever, since `rfl` never closes `_ = c`; `rw [← h]` makes progress at once.
SRC = "theorem t (a b c : Nat) (h : b + a = c) : a + b = c := by\n  sorry\n"
LOOP = "repeat rw [Nat.add_comm]"


def _has_lean() -> bool:
    try:
        find_lean_sysroot()
    except Exception:  # noqa: BLE001
        return False
    return True


@unittest.skipUnless(_has_lean(), "a Lean toolchain is required")
class TestPoolStream(unittest.TestCase):
    no_fork = "0"

    def setUp(self) -> None:
        env = patch.dict(os.environ, {"LEANBOOST_NO_FORK": self.no_fork})
        env.start()
        self.addCleanup(env.stop)
        self.tmp = Path(tempfile.mkdtemp(prefix="test-leanboost-stream-"))
        self.addCleanup(shutil.rmtree, self.tmp, True)
        self.pool = FileSessionPool(root=self.tmp, max_open=1, lean_options={})
        self.addCleanup(self.pool.close)
        self.file = self.tmp / "T.lean"
        self.file.write_text(SRC, encoding="utf-8")
        self.pool.check(self.file)

    def test_results_arrive_as_tactics_finish(self) -> None:
        events: list[tuple[float, dict[str, Any]]] = []
        t0 = time.monotonic()
        tactics = ["sleep 1500; omega", "rw [← h]", "simp", "omega"]
        res = self.pool.try_many(self.file, 2, tactics, timeout=5, stop_on_proved=False,
                                 on_event=lambda ev: events.append((time.monotonic() - t0, ev)))
        self.assertEqual(res["status"], "proved", res)
        self.assertFalse(res["cancelled"])
        self.assertEqual(events[0][1]["event"], "start")
        self.assertEqual(events[0][1]["goals_before"], res["goals_before"])
        results = [ev for _, ev in events[1:]]
        self.assertTrue(all(ev["event"] == "result" for ev in results))
        self.assertEqual(sorted(ev["index"] for ev in results), [0, 1, 2, 3])
        self.assertEqual(results[-1]["index"], 0, "the slow tactic finishes last")
        # The fast results were handed over while the slow one still ran, not when the batch ended.
        fast_at = max(at for at, ev in events[1:] if ev["index"] != 0)
        self.assertLess(fast_at, events[-1][0] - 1.0)
        times = [ev["t_ms"] for ev in results]
        self.assertEqual(times, sorted(times))
        by_index = {r["index"]: r for r in res["results"]}
        for ev in results:
            self.assertEqual(ev["status"], by_index[ev["index"]]["status"])

    def test_cancel_stops_the_tactics_still_running(self) -> None:
        stop = threading.Event()

        def on_event(ev: dict[str, Any]) -> None:
            if ev.get("event") == "result" and ev.get("ok"):
                stop.set()

        # The last tactic may start before the cancel arrives, so it must not be one that can finish by then.
        t0 = time.monotonic()
        res = self.pool.try_many(self.file, 2, [LOOP, "rw [← h]", LOOP, "sleep 3000", LOOP], timeout=20,
                                 stop_on_proved=False, max_parallel=4, on_event=on_event, cancel=stop)
        self.assertLess(time.monotonic() - t0, 5.0)
        self.assertTrue(res["cancelled"])
        self.assertEqual([r["status"] for r in res["results"]],
                         ["cancelled", "ok", "cancelled", "cancelled", "cancelled"], res)
        # The worker is still warm and answers the next request.
        self.assertEqual(self.pool.try_tactic(self.file, 2, "omega")["status"], "proved")

    def test_an_error_in_on_event_cancels_and_is_raised(self) -> None:
        def on_event(ev: dict[str, Any]) -> None:
            if ev.get("event") == "result":
                raise KeyError("consumer bug")

        t0 = time.monotonic()
        with self.assertRaises(KeyError):
            self.pool.try_many(self.file, 2, ["rw [← h]", LOOP], timeout=20, stop_on_proved=False, on_event=on_event)
        self.assertLess(time.monotonic() - t0, 5.0)

    def test_a_worker_that_cannot_stream_hands_over_everything_at_the_end(self) -> None:
        events: list[dict[str, Any]] = []
        with patch.object(LocalForkWorker, "streams", False):
            res = self.pool.try_many(self.file, 2, ["simp", "omega"], stop_on_proved=False, on_event=events.append)
        self.assertEqual([ev["event"] for ev in events], ["start", "result", "result"])
        self.assertEqual([ev["index"] for ev in events[1:]], [0, 1])
        self.assertNotIn("t_ms", events[1])
        self.assertEqual(res["status"], "proved")


class TestPoolStreamNoFork(TestPoolStream):
    no_fork = "1"


@unittest.skipUnless(_has_lean(), "a Lean toolchain is required")
class TestClientStream(unittest.TestCase):
    def setUp(self) -> None:
        self.tmp = Path(tempfile.mkdtemp(prefix="test-leanboost-stream-client-"))
        self.addCleanup(shutil.rmtree, self.tmp, True)
        (self.tmp / "T.lean").write_text(SRC, encoding="utf-8")
        self.lean = Client(project=self.tmp)
        self.addCleanup(self.lean.close)

    def test_attempts_in_finishing_order_then_the_result(self) -> None:
        stream = self.lean.try_many_stream("T.lean", 2, ["sleep 800; omega", "simp", "rw [← h]"],
                                           stop_on_proved=False, timeout=5)
        self.assertIsInstance(stream, TacticStream)
        with stream:
            seen = list(stream)
            self.assertEqual(seen[-1].index, 0)
            self.assertEqual({a.index for a in seen}, {0, 1, 2})
            self.assertTrue(all(a.finished_ms is not None for a in seen))
            self.assertEqual(stream.goals_before, ("a b c : Nat\nh : b + a = c\n⊢ a + b = c",))
            self.assertEqual(seen[0].goals_before, stream.goals_before)
            result = stream.result()
        self.assertEqual([a.index for a in result], [0, 1, 2])
        self.assertEqual([a.status for a in result], ["proved", "error", "ok"])

    def test_cancel_after_the_first_useful_state(self) -> None:
        t0 = time.monotonic()
        with self.lean.try_many_stream("T.lean", 2, [LOOP, "rw [← h]", "sleep 5000"], stop_on_proved=False,
                                       timeout=20) as stream:
            for attempt in stream:
                if attempt.ok:
                    self.assertEqual(attempt.goals, ("a b c : Nat\nh : b + a = c\n⊢ a + b = b + a",))
                    stream.cancel()
            statuses = [a.status for a in stream.result()]
        self.assertEqual(statuses, ["cancelled", "ok", "cancelled"])
        self.assertLess(time.monotonic() - t0, 5.0)

    def test_leaving_the_block_cancels(self) -> None:
        t0 = time.monotonic()
        with self.lean.try_many_stream("T.lean", 2, ["rw [← h]", "sleep 5000"], stop_on_proved=False,
                                       timeout=20) as stream:
            for _ in stream:
                break
        self.assertLess(time.monotonic() - t0, 5.0)
        self.assertTrue(self.lean.try_tactic("T.lean", 2, "omega").proved)


@unittest.skipUnless(_has_lean(), "a Lean toolchain is required")
class TestCliStream(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.tmp = Path(tempfile.mkdtemp(prefix="leanboost-stream-cli-"))
        cls.root = cls.tmp / "proj"
        (cls.root / ".lake").mkdir(parents=True)
        (cls.root / "lean-toolchain").write_text(
            f"leanprover/lean4:v{lean_version(find_lean_sysroot())}\n", encoding="utf-8")
        (cls.root / "T.lean").write_text(SRC, encoding="utf-8")
        cls.sessions = cls.tmp / "session"
        ensure_daemon(cls.sessions, cls.root)

    @classmethod
    def tearDownClass(cls) -> None:
        stop_daemon(cls.sessions)
        shutil.rmtree(cls.tmp, ignore_errors=True)

    def _cli(self, *argv: str) -> tuple[int, str]:
        buf = io.StringIO()
        with redirect_stdout(buf), redirect_stderr(buf):
            rc = session_main([*argv, "--root", str(self.root), "--session-dir", str(self.sessions)])
        return rc, buf.getvalue()

    def test_search_tactics_show_the_proof_lean_suggests(self) -> None:
        f = self.root / "Swap.lean"
        f.write_text("theorem swap (a b : Nat) : a + b = b + a := by\n  sorry\n", encoding="utf-8")
        for cmd, extra in [("try", []), ("try-many", []), ("try-many", ["--stream"])]:
            with self.subTest(cmd=cmd, extra=extra):
                rc, out = self._cli(cmd, str(f), "swap", "exact?", *extra)
                self.assertEqual(rc, 0, out)
                self.assertEqual(out.count("Try this:"), 1, out)
                self.assertIn("Nat.add_comm", out)
        f.write_text("example (p : Prop) (h : p) : p := by\n  sorry\n", encoding="utf-8")
        rc, out = self._cli("try", str(f), "2", "try?")
        self.assertEqual(rc, 0, out)
        self.assertIn("Try these:", out)
        self.assertIn("assumption", out)
        f.write_text("theorem swap (a b : Nat) : a + b = b + a := by\n  sorry\n", encoding="utf-8")
        rc, out = self._cli("try", str(f), "swap", "exact?", "--json")
        self.assertEqual(rc, 0, out)
        self.assertIn("Nat.add_comm", json.loads(out)["diagnostics"][0]["message"])

    def test_a_recursive_call_is_proved_with_a_note(self) -> None:
        f = self.root / "Rec.lean"
        step = "    have h : 0 + n = n := by\n      sorry\n    omega\n"
        for src, call in [
            ("theorem r : (n : Nat) → 0 + n = n\n  | 0 => rfl\n  | n+1 => by\n" + step, "r"),
            ("theorem r (n : Nat) : 0 + n = n := by\n  cases n with\n  | zero => rfl\n  | succ n =>\n" + step, "r"),
            ("theorem w (n : Nat) : 0 + n = n := go n\nwhere\n  go : (n : Nat) → 0 + n = n\n  | 0 => rfl\n"
             "  | n+1 => by\n" + step, "go"),
        ]:
            with self.subTest(src=src):
                f.write_text(src, encoding="utf-8")
                line = str(src.splitlines().index("      sorry") + 1)
                rc, out = self._cli("try", str(f), line, f"exact {call} n")
                self.assertEqual(rc, 0, out)
                self.assertIn("PROVED", out)
                self.assertIn("recursive use of ", out)
                self.assertIn(call, out.partition("recursive use of ")[2])
                rc, out = self._cli("try", str(f), line, "simp")
                self.assertEqual(rc, 0, out)
                self.assertNotIn("recursive use of ", out)
                rc, out = self._cli("try", str(f), line, f"exact {call} (n + 1)")
                self.assertEqual(rc, 1, out)

    def test_stream_prints_each_result_then_the_summary(self) -> None:
        rc, out = self._cli("try-many", str(self.root / "T.lean"), "2", "sleep 500; omega", "simp", "--stream",
                            "--all")
        self.assertEqual(rc, 0, out)
        lines = out.rstrip().splitlines()
        self.assertTrue(lines[0].startswith("  [1] ERROR"), out)
        self.assertTrue(lines[1].startswith("  [0] PROVED"), out)
        self.assertIn(" ms", lines[1].rsplit("@", 1)[1])
        self.assertTrue(lines[2].startswith("PROVED"), out)

    def test_stream_json_is_events_then_the_result(self) -> None:
        rc, out = self._cli("try-many", str(self.root / "T.lean"), "2", "simp", "omega", "--stream", "--json")
        self.assertEqual(rc, 0, out)
        msgs = [json.loads(line) for line in out.strip().splitlines()]
        self.assertEqual(msgs[0]["event"], "start")
        self.assertEqual(sorted(m["index"] for m in msgs[1:-1]), [0, 1])
        self.assertNotIn("event", msgs[-1])
        self.assertEqual(msgs[-1]["status"], "proved")


if __name__ == "__main__":
    unittest.main()
