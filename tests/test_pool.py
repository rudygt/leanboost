"""`WorkerPool` with fake workers: which worker a request gets, when workers start, and when they close."""

from __future__ import annotations

import random
import threading
import time
import unittest
from collections.abc import Callable
from typing import Any
from unittest.mock import patch

from leanboost.pool import WorkerPool, _add


class FakeWorker:
    def __init__(self, kib: int) -> None:
        self.kib = kib
        self.closed = self.dead = False
        self.lock = threading.Lock()  # a real worker runs one request at a time

    def alive(self) -> bool:
        return not self.closed and not self.dead

    def parent_dirty_kib(self) -> int:
        return self.kib

    def close(self) -> None:
        self.closed = True


class Starts:
    """A `start` for the pool that records every worker it makes; while `gate` is clear, starts hang."""

    def __init__(self, kib: int = 0) -> None:
        self.kib = kib
        self.made: list[FakeWorker] = []
        self.calls = 0
        self.fail: str | None = None
        self.gate = threading.Event()
        self.gate.set()

    def __call__(self) -> FakeWorker:
        self.calls += 1
        self.gate.wait(5)
        if self.fail:
            raise RuntimeError(self.fail)
        w = FakeWorker(self.kib)
        self.made.append(w)
        return w

    def ok(self) -> FakeWorker:
        """A start that works whatever `fail` says, and is not counted."""
        return FakeWorker(self.kib)


class Held:
    """A lease taken in a thread of its own and held until `release()`."""

    def __init__(self, pool: WorkerPool, key: str, file: str, start: Starts, **kw: Any) -> None:
        self.taken, self._go = threading.Event(), threading.Event()
        self.worker: FakeWorker | None = None
        self.cold: bool | None = None
        self.error: Exception | None = None
        self._t = threading.Thread(target=self._run, args=(pool, key, file, start), kwargs=kw, daemon=True)
        self._t.start()

    def _run(self, pool: WorkerPool, key: str, file: str, start: Starts, **kw: Any) -> None:
        try:
            with pool.lease(key, file, start, **kw) as lease:
                self.worker, self.cold = lease.worker, lease.cold
                self.taken.set()
                self._go.wait(5)
        except Exception as exc:  # noqa: BLE001 - the test reads it
            self.error = exc
            self.taken.set()

    def release(self) -> None:
        self._go.set()
        self._t.join(5)


def wait_until(cond: Callable[[], bool], timeout: float = 5.0) -> bool:
    deadline = time.monotonic() + timeout
    while not cond():
        if time.monotonic() > deadline:
            return False
        time.sleep(0.01)
    return True


def check(pool: WorkerPool, key: str, file: str, start: Starts, took: float = 0.0) -> None:
    """A check of `file` that finishes after `took` seconds."""
    with pool.lease(key, file, start) as lease:
        time.sleep(took)
        lease.checked = True


def arrive(pool: WorkerPool, key: str, file: str) -> Callable[[], None]:
    """Count a request for `file` as waiting, as the pool does from when a request comes until it has a worker;
    call the result to take it back. Between a worker's start and the next turn of the request that asked for
    it, other requests run: the pool must keep the worker for it. That window is too short to hit with a real
    request, so tests open it with this."""
    with pool._cond:
        _add(pool._waiting_files, (key, file), 1)

    def leave() -> None:
        with pool._cond:
            _add(pool._waiting_files, (key, file), -1)

    return leave


class TestWorkerPool(unittest.TestCase):
    def new_pool(self, *, replicas: int = 4, max_open: int = 4, budget: int = 0, concurrent: bool = False) -> WorkerPool:
        pool = WorkerPool(max_open=max_open, replicas=replicas, memory_budget_kib=budget, concurrent=concurrent)
        self.addCleanup(pool.close)
        return pool

    def hold(self, pool: WorkerPool, key: str, file: str, start: Starts, **kw: Any) -> Held:
        h = Held(pool, key, file, start, **kw)
        self.addCleanup(h.release)
        return h

    def test_files_of_one_header_run_at_once_on_workers_of_their_own(self) -> None:
        pool, start = self.new_pool(replicas=2), Starts()
        a, b = self.hold(pool, "k", "A.lean", start), self.hold(pool, "k", "B.lean", start)
        self.assertTrue(a.taken.wait(5) and b.taken.wait(5))
        self.assertIsNot(a.worker, b.worker)
        self.assertEqual(len(start.made), 2)

    def test_a_file_goes_back_to_the_worker_that_holds_its_checkpoints(self) -> None:
        pool, start = self.new_pool(replicas=3), Starts()
        held = {f: self.hold(pool, "k", f, start) for f in ("A", "B", "C")}
        self.assertTrue(all(h.taken.wait(5) for h in held.values()))
        worker_of = {f: h.worker for f, h in held.items()}
        self.assertEqual(len(set(map(id, worker_of.values()))), 3)
        for h in held.values():
            h.release()
        for f in ("C", "A", "B", "A"):
            with pool.lease("k", f, start) as lease:
                self.assertIs(lease.worker, worker_of[f])
                self.assertFalse(lease.cold)
        self.assertEqual(len(start.made), 3)

    def test_a_new_file_takes_an_idle_worker_instead_of_starting_one(self) -> None:
        pool, start = self.new_pool(replicas=4), Starts()
        colds = []
        for f in ("A", "B", "C"):
            with pool.lease("k", f, start) as lease:
                colds.append(lease.cold)
        self.assertEqual(colds, [True, False, False])
        self.assertEqual(len(start.made), 1)

    def test_past_its_replicas_a_header_queues_requests_for_its_workers(self) -> None:
        pool, start = self.new_pool(replicas=1), Starts()
        a = self.hold(pool, "k", "A", start)
        self.assertTrue(a.taken.wait(5))
        b = self.hold(pool, "k", "B", start)
        self.assertFalse(b.taken.wait(0.2))
        a.release()
        self.assertTrue(b.taken.wait(5))
        self.assertIs(b.worker, a.worker)
        self.assertEqual(len(start.made), 1)

    def test_a_waiting_request_takes_the_first_worker_to_free_up(self) -> None:
        pool, start = self.new_pool(replicas=2), Starts()
        a = self.hold(pool, "k", "A", start)
        self.assertTrue(a.taken.wait(5))
        start.gate.clear()  # the second worker's start hangs
        b = self.hold(pool, "k", "B", start)
        self.assertTrue(wait_until(lambda: start.calls == 2))
        self.assertFalse(b.taken.wait(0.2))
        a.release()
        self.assertTrue(b.taken.wait(5))
        self.assertIs(b.worker, a.worker)
        start.gate.set()  # the second worker still joins the pool, for the next request
        self.assertTrue(wait_until(lambda: len(pool.workers()) == 2))

    def test_a_file_whose_worker_is_busy_moves_to_another_worker_once_one_is_free(self) -> None:
        pool, start = self.new_pool(replicas=2), Starts()
        for f in ("A", "B"):  # checked one after the other: both files stay on the first worker
            check(pool, "k", f, start)
        a = self.hold(pool, "k", "A", start)
        self.assertTrue(a.taken.wait(5))
        b = self.hold(pool, "k", "B", start)
        self.assertTrue(b.taken.wait(5))
        self.assertIsNot(b.worker, a.worker)
        self.assertTrue(b.cold)
        a.release()
        b.release()
        with pool.lease("k", "B", start) as lease:
            self.assertIs(lease.worker, b.worker)  # B now belongs to the worker that last ran it

    def test_a_file_whose_worker_is_busy_takes_it_back_if_it_frees_up_first(self) -> None:
        pool, start = self.new_pool(replicas=2), Starts()
        for f in ("A", "B"):
            check(pool, "k", f, start)
        a = self.hold(pool, "k", "A", start)
        self.assertTrue(a.taken.wait(5))
        start.gate.clear()
        b = self.hold(pool, "k", "B", start)
        self.assertTrue(wait_until(lambda: start.calls == 2))
        self.assertFalse(b.taken.wait(0.2))
        a.release()
        self.assertTrue(b.taken.wait(5))
        self.assertIs(b.worker, a.worker)
        start.gate.set()
        self.assertTrue(wait_until(lambda: len(pool.workers()) == 2))
        with pool.lease("k", "C", start) as lease:  # a worker that holds no file takes a new one
            self.assertIsNot(lease.worker, a.worker)
            self.assertTrue(lease.cold)

    def test_a_file_whose_worker_is_busy_moves_to_an_idle_worker_that_holds_other_files(self) -> None:
        pool, start = self.new_pool(replicas=2), Starts()
        for f in ("A", "B"):
            check(pool, "k", f, start)
        g1, g2 = self.hold(pool, "k", "G1", start), self.hold(pool, "k", "G2", start)
        self.assertTrue(g1.taken.wait(5) and g2.taken.wait(5))
        for h in (g1, g2):
            h.release()
        a = self.hold(pool, "k", "A", start)
        self.assertTrue(a.taken.wait(5))
        with pool.lease("k", "B", start) as lease:
            self.assertIsNot(lease.worker, a.worker)  # the other worker holds G2, but it would sit idle
        self.assertEqual(len(start.made), 2)

    def test_a_file_waits_for_its_busy_worker_as_long_as_its_full_check_took_then_moves(self) -> None:
        pool, start = self.new_pool(replicas=2), Starts()
        check(pool, "k", "A", start)
        check(pool, "k", "B", start, 0.6)  # B's full check, on the worker that also holds A
        a = self.hold(pool, "k", "A", start)
        self.assertTrue(a.taken.wait(5))
        b = self.hold(pool, "k", "B", start)
        self.assertFalse(b.taken.wait(0.3))
        self.assertEqual(start.calls, 1)  # until then, waiting costs less than checking B in full elsewhere
        self.assertTrue(b.taken.wait(5))
        self.assertIsNot(b.worker, a.worker)
        self.assertEqual(start.calls, 2)

    def test_a_file_waits_as_long_as_its_slowest_check_since_it_moved_took(self) -> None:
        pool, start = self.new_pool(replicas=2), Starts()
        check(pool, "k", "A", start)  # a stub: its first check is quick
        check(pool, "k", "A", start, 0.6)  # the file grew
        check(pool, "k", "B", start)
        b = self.hold(pool, "k", "B", start)
        self.assertTrue(b.taken.wait(5))
        a = self.hold(pool, "k", "A", start)
        self.assertFalse(a.taken.wait(0.3))
        self.assertTrue(a.taken.wait(5))
        self.assertIsNot(a.worker, b.worker)

    def test_only_a_check_that_finished_sets_how_long_its_file_waits(self) -> None:
        pool, start = self.new_pool(replicas=2), Starts()
        with pool.lease("k", "A", start):
            time.sleep(0.6)  # a check that timed out, or a slow `try`
        with self.assertRaises(RuntimeError), pool.lease("k", "A", start):
            time.sleep(0.6)
            raise RuntimeError("the worker crashed")
        check(pool, "k", "A", start)
        with pool.lease("k", "A", start):
            time.sleep(0.6)
        check(pool, "k", "B", start)
        b = self.hold(pool, "k", "B", start)
        self.assertTrue(b.taken.wait(5))
        a = self.hold(pool, "k", "A", start)
        self.assertTrue(a.taken.wait(0.3))  # the quick check that finished is what counts
        self.assertIsNot(a.worker, b.worker)

    def test_a_file_with_no_finished_check_takes_another_worker_when_its_own_is_busy(self) -> None:
        pool, start = self.new_pool(replicas=2), Starts()
        with pool.lease("k", "A", start):
            pass  # a `try`, or a check that timed out
        b = self.hold(pool, "k", "B", start)
        self.assertTrue(b.taken.wait(5))
        a = self.hold(pool, "k", "A", start)
        self.assertTrue(a.taken.wait(0.3))
        self.assertTrue(a.cold)  # a worker started for it
        self.assertEqual(len(start.made), 2)

    def test_a_worker_holds_only_as_many_files_as_it_keeps_checkpoints_for(self) -> None:
        pool, start = self.new_pool(replicas=2), Starts()
        with patch("leanboost.pool.MAX_FILES", 2):
            check(pool, "k", "A", start, 0.6)
            for f in ("B", "C"):  # the worker now keeps B's and C's checkpoints, not A's
                check(pool, "k", f, start)
            c = self.hold(pool, "k", "C", start)
            self.assertTrue(c.taken.wait(5))
            a = self.hold(pool, "k", "A", start)
            self.assertTrue(a.taken.wait(0.3))  # nothing to wait for on C's worker
            self.assertIsNot(a.worker, c.worker)

    def test_a_worker_that_frees_up_goes_to_a_request_waiting_for_one_of_its_files(self) -> None:
        pool, start = self.new_pool(replicas=2), Starts()
        first = {f: self.hold(pool, "k", f, start) for f in ("A", "B")}
        self.assertTrue(all(h.taken.wait(5) for h in first.values()))
        wa, wb = first["A"].worker, first["B"].worker
        for h in first.values():
            h.release()
        a1, b1 = self.hold(pool, "k", "A", start), self.hold(pool, "k", "B", start)
        self.assertTrue(a1.taken.wait(5) and b1.taken.wait(5))
        b2, a2 = self.hold(pool, "k", "B", start), self.hold(pool, "k", "A", start)
        self.assertFalse(b2.taken.wait(0.2) or a2.taken.is_set())  # both wait
        a1.release()
        self.assertTrue(a2.taken.wait(5))
        self.assertIs(a2.worker, wa)
        self.assertFalse(b2.taken.wait(0.2))  # B waits for its own worker rather than take A's
        b1.release()
        self.assertTrue(b2.taken.wait(5))
        self.assertIs(b2.worker, wb)
        self.assertEqual(len(start.made), 2)

    def test_past_max_open_only_idle_headers_are_closed(self) -> None:
        pool, start = self.new_pool(max_open=1), Starts()
        a = self.hold(pool, "k1", "A", start)
        self.assertTrue(a.taken.wait(5))
        with pool.lease("k2", "B", start) as b:
            self.assertFalse(a.worker.closed)  # busy: the pool holds two headers for now
        a.release()
        with pool.lease("k3", "C", start) as c:
            self.assertTrue(a.worker.closed and b.worker.closed)
        self.assertEqual([w for _, w, _ in pool.workers()], [c.worker])

    def test_a_restart_replaces_every_worker_of_the_header_and_closes_busy_ones_when_done(self) -> None:
        pool, start = self.new_pool(replicas=2), Starts()
        a, b = self.hold(pool, "k", "A", start), self.hold(pool, "k", "B", start)
        self.assertTrue(a.taken.wait(5) and b.taken.wait(5))
        with pool.lease("k", "C", start, restart=True) as c:
            self.assertTrue(c.cold)
            self.assertNotIn(c.worker, (a.worker, b.worker))
            self.assertFalse(a.worker.closed or b.worker.closed)
        a.release()
        b.release()
        self.assertTrue(a.worker.closed and b.worker.closed)
        self.assertEqual([w for _, w, _ in pool.workers()], [c.worker])
        with pool.lease("k", "A", start) as lease:
            self.assertIs(lease.worker, c.worker)  # A's worker is gone, so A takes the idle one

    def test_a_failed_start_fails_every_request_waiting_for_it_and_the_next_request_tries_again(self) -> None:
        pool, start = self.new_pool(replicas=2), Starts()
        start.fail = "unknown package 'Mathlib'"
        start.gate.clear()
        a, b = self.hold(pool, "k", "A", start), self.hold(pool, "k", "B", start)
        self.assertTrue(wait_until(lambda: start.calls == 2))
        start.gate.set()
        self.assertTrue(a.taken.wait(5) and b.taken.wait(5))
        for h in (a, b):
            self.assertIsNone(h.worker)
            self.assertIn("unknown package 'Mathlib'", str(h.error))
        start.fail = None
        with pool.lease("k", "A", start) as lease:
            self.assertTrue(lease.cold)
        self.assertEqual(start.calls, 3)

    def test_a_request_whose_start_failed_fails_when_the_start_it_waits_for_fails_too(self) -> None:
        pool = self.new_pool(replicas=2)
        gates, calls = [threading.Event(), threading.Event()], []

        def start() -> FakeWorker:
            n = len(calls)
            calls.append(n)
            if n < len(gates):
                gates[n].wait(5)
            raise RuntimeError("unknown package 'Mathlib'")

        a, b = self.hold(pool, "k", "A", start), self.hold(pool, "k", "B", start)
        self.assertTrue(wait_until(lambda: len(calls) == 2))
        gates[0].set()  # one start fails while the other still runs: its request waits for that one
        self.assertFalse(a.taken.wait(0.2) and b.taken.wait(0.2))
        gates[1].set()  # and that start fails too
        self.assertTrue(a.taken.wait(5) and b.taken.wait(5))
        for h in (a, b):
            self.assertIn("unknown package 'Mathlib'", str(h.error))
        self.assertEqual(len(calls), 2)  # neither request starts a third worker

    def test_a_request_that_waited_out_a_failed_start_starts_a_worker_once_the_others_are_gone(self) -> None:
        pool, start = self.new_pool(replicas=2), Starts()
        a = self.hold(pool, "k", "A", start)
        self.assertTrue(a.taken.wait(5))
        start.fail = "out of memory"
        b = self.hold(pool, "k", "B", start)
        self.assertTrue(wait_until(lambda: start.calls == 2))
        self.assertFalse(b.taken.wait(0.2))  # the second worker did not start: B waits for A's
        start.fail = None
        a.worker.dead = True
        a.release()
        self.assertTrue(b.taken.wait(5))
        self.assertIsNone(b.error)  # the failed start is not B's to report: it gets a new worker
        self.assertTrue(b.cold)
        self.assertEqual(start.calls, 3)

    def test_a_request_that_waited_out_a_failed_start_starts_no_other_worker_while_it_waits(self) -> None:
        pool, start = self.new_pool(replicas=3), Starts()
        a = self.hold(pool, "k", "A", start)
        self.assertTrue(a.taken.wait(5))
        start.fail = "out of memory"
        b = self.hold(pool, "k", "B", start)
        self.assertTrue(wait_until(lambda: start.calls == 2))
        with pool.lease("other", "C", start.ok):  # the pool changes, and B looks again
            pass
        self.assertFalse(b.taken.wait(0.2))
        self.assertEqual(start.calls, 2)
        a.release()
        self.assertTrue(b.taken.wait(5))
        self.assertIs(b.worker, a.worker)

    def test_workers_retired_for_a_request_that_then_fails_are_closed(self) -> None:
        pool, start = self.new_pool(), Starts()
        with pool.lease("k", "A", start) as first:
            pass
        with (
            patch.object(pool, "_new_replica", side_effect=RuntimeError("no worker")),
            self.assertRaises(RuntimeError),
            pool.lease("k", "A", start, restart=True),
        ):
            pass
        self.assertTrue(first.worker.closed)
        self.assertEqual(pool.workers(), [])

    def test_past_max_open_a_header_that_a_request_waits_for_stays(self) -> None:
        pool, start = self.new_pool(max_open=2), Starts()
        with pool.lease("k1", "A", start) as a:
            pass
        with pool.lease("k2", "B", start) as b:
            pass
        leave = arrive(pool, "k1", "A")
        with pool.lease("k3", "C", start):
            self.assertFalse(a.worker.closed)  # the least recently used, but a request is about to take it
            self.assertTrue(b.worker.closed)
        leave()

    def test_over_the_budget_a_new_worker_stays_for_the_request_that_waits_for_it(self) -> None:
        pool, start, other = self.new_pool(replicas=2, budget=1000), Starts(kib=400), Starts(kib=400)
        a = self.hold(pool, "k", "A", start)
        self.assertTrue(a.taken.wait(5))
        start.gate.clear()
        b = self.hold(pool, "k", "B", start)
        self.assertTrue(wait_until(lambda: start.calls == 2))
        a.release()
        self.assertTrue(b.taken.wait(5))  # B took A's worker: the one started for it has no request yet
        start.gate.set()
        self.assertTrue(wait_until(lambda: len(pool.workers()) == 2))
        new = start.made[1]
        leave = arrive(pool, "k", "C")
        with pool.lease("o", "O", other):
            self.assertFalse(new.closed)  # 1200 is over the budget, but a request is about to take it
        leave()
        with pool.lease("o", "O", other):
            self.assertTrue(new.closed)  # no request waits for it: it goes, as the least recently used

    def test_a_lookup_on_a_new_worker_leaves_its_first_request_the_cold_one(self) -> None:
        pool, start = self.new_pool(replicas=2), Starts()
        a = self.hold(pool, "k", "A", start)
        self.assertTrue(a.taken.wait(5))
        start.gate.clear()
        b = self.hold(pool, "k", "B", start)
        self.assertTrue(wait_until(lambda: start.calls == 2))
        a.release()
        self.assertTrue(b.taken.wait(5))  # B holds A's worker, so the one started for it is new and idle
        start.gate.set()
        self.assertTrue(wait_until(lambda: len(pool.workers()) == 2))
        new = start.made[1]
        with pool.lease_matching(lambda w: w is new) as found:
            self.assertIs(found, new)
        with pool.lease("k", "C", start) as c:
            self.assertIs(c.worker, new)
            self.assertTrue(c.cold)  # C reports the start: the lookup before it reports nothing

    def test_no_extra_worker_starts_past_the_memory_budget(self) -> None:
        pool, start = self.new_pool(replicas=4, budget=1000), Starts(kib=600)
        a = self.hold(pool, "k", "A", start)
        self.assertTrue(a.taken.wait(5))
        b = self.hold(pool, "k", "B", start)
        self.assertFalse(b.taken.wait(0.2))
        a.release()
        self.assertTrue(b.taken.wait(5))
        self.assertIs(b.worker, a.worker)
        self.assertEqual(len(start.made), 1)

    def test_the_memory_budget_counts_the_workers_still_starting(self) -> None:
        pool, start = self.new_pool(replicas=4, budget=2000), Starts(kib=600)
        a = self.hold(pool, "k", "A", start)
        self.assertTrue(a.taken.wait(5))
        start.gate.clear()
        waiting = [self.hold(pool, "k", f, start) for f in ("B", "C", "D")]
        self.assertTrue(wait_until(lambda: start.calls == 3))
        time.sleep(0.2)
        self.assertEqual(start.calls, 3)  # 600 ready and 2 x 600 starting fit 2000; a third start would not
        start.gate.set()
        a.release()
        self.assertTrue(all(h.taken.wait(5) for h in waiting))

    def test_with_a_budget_a_new_header_starts_one_worker_until_its_size_is_known(self) -> None:
        pool, start = self.new_pool(replicas=4, budget=1000), Starts(kib=600)
        start.gate.clear()
        held = [self.hold(pool, "k", f, start) for f in ("A", "B", "C")]
        time.sleep(0.2)
        self.assertEqual(start.calls, 1)
        start.gate.set()
        self.assertTrue(wait_until(lambda: sum(h.taken.is_set() for h in held) == 1))
        for h in held:
            h._go.set()
        for h in held:
            h.release()
        self.assertTrue(all(h.taken.is_set() and h.error is None for h in held))
        self.assertEqual(len(start.made), 1)  # a second 600 would not fit 1000

    def test_over_the_budget_idle_workers_close_least_recently_used_first_and_busy_ones_stay(self) -> None:
        pool = self.new_pool(budget=1000)
        start_a, start_b, start_c = Starts(kib=600), Starts(kib=600), Starts(kib=1200)
        a = self.hold(pool, "a", "A", start_a)
        self.assertTrue(a.taken.wait(5))
        for _ in range(2):
            with pool.lease("b", "B", start_b) as b:
                self.assertFalse(a.worker.closed)  # over the budget, but busy
        self.assertEqual(len(start_b.made), 1)  # b fits the budget alone, so it stays warm
        a.release()
        with pool.lease("b", "B", start_b):
            self.assertTrue(a.worker.closed)  # idle now, and least recently used
        with pool.lease("c", "C", start_c) as c:
            self.assertTrue(b.worker.closed)
            self.assertFalse(c.worker.closed)  # over the budget alone, but a fresh one would be no smaller
        with pool.lease("c", "C", start_c) as lease:
            self.assertTrue(lease.cold)  # after a request, a worker over the budget alone is replaced
            self.assertIsNot(lease.worker, c.worker)
        self.assertTrue(c.worker.closed)

    def test_a_dead_worker_is_replaced(self) -> None:
        pool, start = self.new_pool(), Starts()
        with pool.lease("k", "A", start) as first:
            pass
        first.worker.dead = True
        with pool.lease("k", "A", start) as lease:
            self.assertTrue(lease.cold)
        self.assertIsNot(lease.worker, first.worker)
        self.assertTrue(first.worker.closed)

    def test_a_worker_that_takes_several_requests_at_once_serves_them_all(self) -> None:
        pool, start = self.new_pool(replicas=4, concurrent=True), Starts()
        start.gate.clear()  # both requests arrive before the worker is ready
        a, b = self.hold(pool, "k", "A", start), self.hold(pool, "k", "B", start)
        self.assertTrue(wait_until(lambda: start.calls == 1))
        start.gate.set()
        self.assertTrue(a.taken.wait(5) and b.taken.wait(5))
        self.assertIs(a.worker, b.worker)
        self.assertEqual(len(start.made), 1)

    def test_lease_matching_finds_a_ready_worker_or_none(self) -> None:
        pool, start = self.new_pool(), Starts()
        with pool.lease("k", "A", start) as lease:
            pass
        with pool.lease_matching(lambda x: x is lease.worker) as found:
            self.assertIs(found, lease.worker)
        with pool.lease_matching(lambda x: False) as found:
            self.assertIsNone(found)

    def test_a_closed_pool_closes_every_worker_and_refuses_leases(self) -> None:
        pool, start = self.new_pool(), Starts()
        a = self.hold(pool, "k", "A", start)
        self.assertTrue(a.taken.wait(5))
        pool.close()
        self.assertTrue(a.worker.closed)
        with self.assertRaises(RuntimeError), pool.lease("k", "B", start):
            pass

    def test_a_worker_that_dies_before_its_first_request_still_gets_it(self) -> None:
        pool, start = self.new_pool(), Starts()

        def start_dead() -> FakeWorker:
            w = start()
            w.dead = True
            return w

        with pool.lease("k", "A", start_dead) as dead:
            self.assertTrue(dead.cold and dead.worker.dead)  # the request finds out, instead of the pool restarting forever
        with pool.lease("k", "A", start) as lease:
            self.assertTrue(lease.cold)
        self.assertTrue(dead.worker.closed)
        self.assertIsNot(lease.worker, dead.worker)

    def test_under_load_every_request_gets_a_worker_that_is_still_open(self) -> None:
        pool = self.new_pool(replicas=2, max_open=2, budget=2500)
        starts = {k: Starts(kib=600) for k in ("k1", "k2", "k3")}
        errors: list[str] = []

        def client(seed: int) -> None:
            rng = random.Random(seed)
            for _ in range(60):
                key = rng.choice(list(starts))
                file = f"F{rng.randrange(6)}"
                with pool.lease(key, file, starts[key], restart=rng.random() < 0.05) as lease:
                    w = lease.worker
                    lease.checked = True
                    if not w.lock.acquire(blocking=False):
                        errors.append(f"{key}/{file}: another request holds the worker")
                        continue
                    if w.closed:
                        errors.append(f"{key}/{file}: the worker was closed")
                    time.sleep(rng.random() * 0.003)
                    w.lock.release()

        threads = [threading.Thread(target=client, args=(i,)) for i in range(8)]
        for t in threads:
            t.start()
        for t in threads:
            t.join(30)
        self.assertFalse(any(t.is_alive() for t in threads), "a request never got a worker")
        self.assertEqual(errors, [])
        self.assertLessEqual(len(pool.workers()), 2 * len(starts))


if __name__ == "__main__":
    unittest.main()
