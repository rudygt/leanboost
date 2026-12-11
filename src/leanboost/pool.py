"""Warm workers shared by concurrent requests: the pool behind `FileSessionPool` and `RemoteSessionHub`.

Workers are keyed by the import set (header) they elaborated. Up to `replicas` workers share a key, so requests
for different files of one import set run at the same time. A file sticks to the worker that last ran it:
that worker keeps the file's checkpoints, and a recheck there elaborates only what changed. A request for a
file no worker holds takes an idle worker of its key, or waits for one. A request for a file whose worker is
busy waits for that worker, for at most as long as the file's last full check took, and not at all if no check
of the file has finished. Past that, waiting would cost more than checking the file in full elsewhere, so the
request takes another idle worker of its key, or one started for it, and the file moves there. An idle worker
goes first to a request waiting for one of its files.

While requests wait and the key has fewer than `replicas` workers, the pool starts another in the background,
if the memory budget leaves room for it. A request never waits for a start when a busy worker frees up sooner.

The pool closes a worker only when no request holds it: past `max_open` keys (least recently used first),
past the memory budget, after it died, or when a caller asks for a restart. Keys that requests hold or wait
for stay past `max_open`; the pool comes back within it when the next new key starts, not when they end.
"""

from __future__ import annotations

import contextlib
import os
import threading
import time
from collections import Counter, OrderedDict
from collections.abc import Callable, Iterator
from dataclasses import dataclass

from .engine import Worker

# Workers per import set; extra ones start only while requests wait for one.
DEFAULT_REPLICAS = int(os.environ.get("LEANBOOST_REPLICAS") or min(4, os.cpu_count() or 1))
# Files whose checkpoints each worker keeps (`max_files` in every request to it).
MAX_FILES = max(1, int(os.environ.get("LEANBOOST_MAX_FILES", "16")))
# Files the pool remembers a worker for, least recently used dropped first.
AFFINITY_LIMIT = 4096


def _add(counts: Counter, k: object, n: int) -> None:
    counts[k] += n
    if not counts[k]:
        del counts[k]


@dataclass(eq=False)
class Lease:
    """A worker leased for one request on a file."""

    worker: Worker
    cold: bool  # the request is the worker's first
    checked: bool = False  # set by the holder once a check of the whole file finished on the worker


@dataclass(eq=False)
class _Request:
    """A request for a worker, from when it comes until it has one."""

    key: str
    file: str
    arrived: float
    failures: int  # failed starts of its key that are not its to report: those before it came
    hungry: bool = False  # it takes any free worker of its key, or a new one (counted in `_hungry`)
    settled: bool = False  # a start failed while it waited and its key had other workers: it waits for those
    settled_failures: int = 0  # the failed starts of its key when it last settled


@dataclass(eq=False)
class _Replica:
    key: str
    worker: Worker | None = None  # None until its start finishes
    busy: int = 0  # leases holding it
    served: int = 0  # leases on a file ever taken on it
    files: int = 0  # files bound to it
    used: int = 0  # the pool's clock at its last lease
    retired: bool = False  # out of the pool: closed when its last lease ends


class WorkerPool:
    def __init__(self, *, max_open: int, replicas: int, memory_budget_kib: int, concurrent: bool = False) -> None:
        """`concurrent`: workers take several requests at once (the remote engine's), so each key has one, shared."""
        self.max_open = max(1, max_open)
        self.concurrent = concurrent
        self.replicas = 1 if concurrent else max(1, replicas)
        self.memory_budget_kib = memory_budget_kib  # 0: unknown, no limit
        self._cond = threading.Condition()
        self._live: list[_Replica] = []  # starting or ready, not retired
        self._draining: list[_Replica] = []  # retired while leased
        self._affinity: OrderedDict[tuple[str, str], _Replica] = OrderedDict()
        self._hungry: Counter[str] = Counter()  # requests that would take any free worker of the key, or a new one
        self._waiting_files: Counter[tuple[str, str]] = Counter()
        # How long a full check of each file takes, as far as the pool knows: its last finished check on a worker
        # new to it, or a longer finished check on that worker since.
        self._full_s: OrderedDict[tuple[str, str], float] = OrderedDict()
        self._failures: dict[str, tuple[int, Exception]] = {}
        self._clock = 0
        self._closed = False

    @contextlib.contextmanager
    def lease(
        self, key: str, file: str, start: Callable[[], Worker], *, restart: bool = False
    ) -> Iterator[Lease]:
        """A worker of `key` for a request on `file`, and whether it is the worker's first request.

        `start` starts a worker for `key`; it runs in a thread of the pool. `restart` retires every worker of
        `key` first, for a caller that knows their imports changed. Do not take a second lease while holding
        one: with every worker of a key leased, the second would wait for the first. A holder that runs a check of
        the whole file sets `checked` once it finished: how long a request for the file waits for its busy worker
        comes from such leases only."""
        r, cold, fresh = self._claim(key, file, start, restart)
        assert r.worker is not None
        lease, t0 = Lease(r.worker, cold), time.monotonic()
        try:
            yield lease
        finally:
            self._release(r, (key, file) if lease.checked else None, fresh, time.monotonic() - t0)

    @contextlib.contextmanager
    def lease_matching(self, match: Callable[[Worker], bool]) -> Iterator[Worker | None]:
        """A ready worker of any key that `match` accepts, or None if there is none: an idle one first, else the
        least busy, even where a worker runs one request at a time. A lookup is short, so it waits on that worker
        rather than start another."""
        with self._cond:
            found = [r for r in self._live if r.worker is not None and r.worker.alive() and match(r.worker)]
            r = min(found, key=lambda x: (0 if self._takes_more(x) else x.busy, -x.used), default=None)
            if r is not None:
                self._take(r, lookup=True)
        if r is None:
            yield None
            return
        try:
            assert r.worker is not None
            yield r.worker
        finally:
            self._release(r)

    def workers(self) -> list[tuple[str, Worker, int]]:
        """`(key, worker, leases held)` for every ready worker."""
        with self._cond:
            return [(r.key, r.worker, r.busy) for r in self._live if r.worker is not None]

    def close(self) -> None:
        with self._cond:
            self._closed = True
            ws = [r.worker for r in (*self._live, *self._draining) if r.worker is not None]
            for r in self._live:
                r.retired = True
            self._live.clear()
            self._draining.clear()
            self._affinity.clear()
            self._cond.notify_all()
        for w in ws:
            w.close()

    def _claim(
        self, key: str, file: str, start: Callable[[], Worker], restart: bool
    ) -> tuple[_Replica, bool, bool]:
        arrived = time.monotonic()
        with self._cond:
            _add(self._waiting_files, (key, file), 1)
            req = _Request(key, file, arrived, self._failures.get(key, (0, None))[0])
        try:
            while True:
                closing: list[Worker] = []
                try:
                    with self._cond:
                        if restart:
                            for r in self._of(key):
                                closing += self._retire(r)
                            restart = False
                        patience = self._patience(req)
                        if req.hungry != (patience == 0):
                            req.hungry = not req.hungry
                            _add(self._hungry, key, 1 if req.hungry else -1)
                        claimed, starting = self._step(req, closing)
                        if claimed is None and starting is None and not closing:
                            self._cond.wait(patience or None)
                finally:
                    # Closed outside the lock, and before a start, so the memory they free is there for it;
                    # closed also when the step raised, or they would stay open with nothing to close them.
                    for w in closing:
                        w.close()
                if starting is not None:
                    threading.Thread(target=self._start, args=(starting, start), daemon=True,
                                     name=f"leanboost-start-{key[:8]}").start()
                if claimed is not None:
                    return claimed
        finally:
            with self._cond:
                if req.hungry:
                    _add(self._hungry, key, -1)
                _add(self._waiting_files, (key, file), -1)

    def _patience(self, req: _Request) -> float:
        """With the lock held: how much longer `req` waits for its file's busy worker before it takes another; 0
        if it takes any free worker now."""
        kf = (req.key, req.file)
        bound = self._affinity.get(kf)
        if bound is None or self._takes_more(bound):
            return 0.0
        # With no finished check of the file there is no cost to weigh the wait against: it does not wait.
        return max(0.0, req.arrived + self._full_s.get(kf, 0.0) - time.monotonic())

    def _step(
        self, req: _Request, closing: list[Worker]
    ) -> tuple[tuple[_Replica, bool, bool] | None, _Replica | None]:
        """With the lock held: the replica `req` takes, if one can take it now, whether its file is new to it,
        and a replica to start. A request that is not hungry takes only its file's worker."""
        key, file = req.key, req.file
        if self._closed:
            raise RuntimeError("the worker pool is closed")
        for x in self._of(key):
            # A fresh worker gets its first request even if it died: the request reports the crash, and
            # restarts stay at one per request.
            if x.worker is not None and x.served and not x.worker.alive():
                closing += self._retire(x)
        bound = self._affinity.get((key, file))
        r: _Replica | None
        if bound is not None and self._takes_more(bound):
            r = bound
        elif not req.hungry:
            return None, None
        else:
            free = [x for x in self._of(key) if x.worker is not None and self._takes_more(x) and not self._awaited(x)]
            r = min(free, key=lambda x: (x.busy, x.files, x.used), default=None)
        if r is not None:
            closing += self._fit_budget(r)
            if not r.retired:
                self._bind(key, file, r)
                return (r, self._take(r), r is not bound), None
        count, error = self._failures.get(key, (0, None))
        if count > req.failures:  # a start failed after the request came
            if self._of(key):
                req.settled, req.settled_failures = True, count
                return None, None  # wait for the workers there are
            if not req.settled or count > req.settled_failures:
                # No start of its key worked, or the one it waited for failed as well: it reports the failure.
                raise RuntimeError(str(error)) from error
            # The workers it waited for are gone as well, but none of them failed to start. The failure is an
            # old one by now, and not of a start it still depends on: it starts a worker, as a request that came
            # now would.
            req.failures, req.settled = count, False
        return None, self._new_replica(key, closing)

    def _new_replica(self, key: str, closing: list[Worker]) -> _Replica | None:
        """With the lock held: a placeholder for another worker of `key`, if one is wanted and fits."""
        mine = self._of(key)
        starting = sum(r.worker is None for r in mine)
        if len(mine) >= self.replicas or starting >= self._hungry[key]:
            return None
        if mine:
            if self.memory_budget_kib > 0:
                sizes = [r.worker.parent_dirty_kib() for r in mine if r.worker is not None]
                if not sizes:
                    return None  # the first worker is still starting: no size to go by yet
                if self._total_kib() + (starting + 1) * max(sizes) > self.memory_budget_kib:
                    return None
        else:
            closing += self._evict_past_max_open()
        r = _Replica(key)
        self._live.append(r)
        return r

    def _start(self, r: _Replica, start: Callable[[], Worker]) -> None:
        try:
            w = start()
        except Exception as exc:  # noqa: BLE001 - reported to every request waiting on the key
            with self._cond:
                if not r.retired:  # a start the pool still wanted
                    self._retire(r)
                    count = self._failures.get(r.key, (0, None))[0]
                    self._failures[r.key] = (count + 1, exc)
                self._cond.notify_all()
            return
        with self._cond:
            unwanted = r.retired or self._closed
            if not unwanted:
                r.worker = w
            self._cond.notify_all()
        if unwanted:
            w.close()

    def _release(
        self, r: _Replica, file: tuple[str, str] | None = None, fresh: bool = False, took: float = 0.0
    ) -> None:
        """`file`: the file of a lease whose check of the whole file finished, `took` seconds after the lease began;
        `fresh`: the lease was the file's first on `r`."""
        with self._cond:
            r.busy -= 1
            if file is not None:
                known = self._full_s.pop(file, None)
                self._full_s[file] = took if fresh or known is None else max(known, took)
                while len(self._full_s) > AFFINITY_LIMIT:
                    self._full_s.popitem(last=False)
            done = r.retired and r.busy == 0 and r in self._draining
            if done:
                self._draining.remove(r)
            self._cond.notify_all()
        if done and r.worker is not None:
            r.worker.close()

    def _of(self, key: str) -> list[_Replica]:
        return [r for r in self._live if r.key == key]

    def _takes_more(self, r: _Replica) -> bool:
        return r.busy == 0 or self.concurrent

    def _awaited(self, r: _Replica) -> bool:
        """With the lock held: whether a request waits for a file of `r`, which `r` keeps checkpoints of."""
        return not self.concurrent and any(self._affinity.get(kf) is r for kf in self._waiting_files)

    def _wanted(self) -> set[str]:
        """With the lock held: the keys that requests wait for a worker of."""
        return {k for k, _ in self._waiting_files}

    def _take(self, r: _Replica, lookup: bool = False) -> bool:
        """With the lock held: lease `r`; whether the lease is its first on a file. A `lookup` (`lease_matching`)
        does not count: the first request on a file reports the worker's start, whatever looked things up before."""
        r.busy += 1
        self._clock += 1
        r.used = self._clock
        if lookup:
            return False
        r.served += 1
        return r.served == 1

    def _bind(self, key: str, file: str, r: _Replica) -> None:
        old = self._affinity.pop((key, file), None)
        if old is not None:
            old.files -= 1
        self._affinity[(key, file)] = r
        r.files += 1
        if r.files > MAX_FILES:  # the worker keeps checkpoints for its last MAX_FILES files only
            oldest = next(kf for kf, x in self._affinity.items() if x is r)
            del self._affinity[oldest]
            r.files -= 1
        while len(self._affinity) > AFFINITY_LIMIT:
            _, old = self._affinity.popitem(last=False)
            old.files -= 1

    def _retire(self, r: _Replica) -> list[Worker]:
        """With the lock held: take `r` out of the pool; its worker, if no lease holds it, for the caller to close."""
        if r.retired:
            return []
        r.retired = True
        self._live.remove(r)
        for k in [k for k, x in self._affinity.items() if x is r]:
            del self._affinity[k]
        r.files = 0
        if r.worker is None:
            return []
        if r.busy:
            self._draining.append(r)
            return []
        return [r.worker]

    def _total_kib(self) -> int:
        return sum(r.worker.parent_dirty_kib() for r in self._live if r.worker is not None)

    def _fit_budget(self, keep: _Replica) -> list[Worker]:
        """With the lock held: retire idle workers other than `keep`, least recently used first, until the pool
        fits its memory budget; retire `keep` too if it alone is over the budget and has served a request (a
        fresh worker over the budget would only be replaced by another). A worker that has served no request
        stays while requests wait for its key: one of them asked for it, and would start another in its place."""
        if self.memory_budget_kib <= 0:
            return []
        sizes = {r: r.worker.parent_dirty_kib() for r in self._live if r.worker is not None}
        total = sum(sizes.values())
        wanted = self._wanted()
        closing: list[Worker] = []
        for r in sorted(sizes, key=lambda x: x.used):
            if total <= self.memory_budget_kib:
                break
            if r is not keep and not r.busy and (r.served or r.key not in wanted):
                closing += self._retire(r)
                total -= sizes[r]
        if keep.served and sizes.get(keep, 0) > self.memory_budget_kib:
            closing += self._retire(keep)
        return closing

    def _evict_past_max_open(self) -> list[Worker]:
        """With the lock held: retire the least recently used keys that no request uses until a new key fits
        under `max_open`. A key is in use while a worker of it is leased or starting, or a request waits for
        one: a worker that just started has yet to be taken by the request that asked for it. Keys in use stay,
        so the pool can exceed `max_open` while they are."""
        wanted = self._wanted()
        closing: list[Worker] = []
        while True:
            last_use: dict[str, int] = {}
            for r in self._live:
                last_use[r.key] = max(last_use.get(r.key, 0), r.used)
            idle = [
                k for k in last_use
                if k not in wanted and all(r.worker is not None and not r.busy for r in self._of(k))
            ]
            if len(last_use) < self.max_open or not idle:
                return closing
            victim = min(idle, key=lambda k: last_use[k])
            for r in self._of(victim):
                closing += self._retire(r)
