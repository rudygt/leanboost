"""Where session workers run: the interface between the session pool and an execution engine.

A worker is one warm Lean process (`worker/Session.lean`) that has elaborated a file header (its imports and
options) and answers requests against it: `check` a file command by command, `goals` at a position, `try` a
tactic, `lookup` a statement's key. The session (`session.FileSessionPool`) decides which header a request
needs; the pool (`pool.WorkerPool`) keeps workers for up to `max_open` headers, several per header for
concurrent requests, and replaces one that died or grew too large. An engine decides how and where a worker
runs:

- `local` (`local_engine.LocalForkEngine`): a child process of this one; each request runs in a `fork()` of
  the warm parent, so the parent never changes and a runaway request is killed without losing it.

Another engine (a pool of VM clones restored from a snapshot of a warm worker, say) implements the same two
protocols. Requests name files by local path (`file_path`); an engine that runs elsewhere makes them readable
there, as it does the toolchain and the `.olean` files on `spec.lean_path`.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from pathlib import Path
from typing import Any, Protocol


@dataclass(frozen=True)
class WorkerSpec:
    """What a worker elaborates before its first request."""

    sysroot: Path  # the Lean toolchain
    lean_path: tuple[str, ...]  # module search path, the toolchain's own library excluded
    header_src: str  # the file header: `module`, imports, nothing else
    init_rel_path: str  # the file name Lean reports for the header
    module_name: str  # the module being checked ("" for a lookup worker)
    package_name: str
    lean_options: dict[str, str] = field(default_factory=dict)
    project_dir: Path | None = None  # the Lake checkout, if any
    imports_sig: str = ""  # fingerprint of the imports' files: equal signatures share a lookup worker


class Worker(Protocol):
    spec: WorkerSpec
    ready_info: dict[str, Any]  # the worker's READY report: `pid`, `is_module`, `header_errors`, ...
    startup_s: float  # seconds from start to READY
    native: bool  # whether Mathlib's tactics run as native code in this worker

    def execute(self, payload: dict[str, Any], *, timeout: float = 60.0) -> dict[str, Any]:
        """Run one request (`{"op": "check" | "goals" | "try" | "lookup", ...}`) and return its result.

        Never raises for a request that fails, times out or crashes: the result says so (`ok: false`,
        `status: "timeout" | "crash"`). `header_changed: true` means the file no longer has this
        worker's header, and the pool starts another worker.

        A worker whose class sets `streams = True` also takes `on_event` and `cancel` (a
        `threading.Event`): it hands a `try_many`'s `{"event": "start" | "result", ...}` lines to
        `on_event` as the tactics finish, and stops the tactics still running once `cancel` is set
        (`local_engine.LocalForkWorker`). The pool hands over a batch's results at its end otherwise.
        """
        ...

    def alive(self) -> bool: ...

    def parent_dirty_kib(self) -> int:
        """Memory the warm parent has written since it started (KiB); the pool restarts a worker past a limit."""
        ...

    def close(self) -> None: ...


class Engine(Protocol):
    name: str
    concurrent: bool  # its workers take several requests at once: the pool then shares one worker per header

    def start(self, spec: WorkerSpec) -> Worker:
        """A ready worker for `spec`, or `RuntimeError` saying why the header did not load."""
        ...


def default_engine() -> Engine:
    """The engine `LEANBOOST_ENGINE` (or the config file's `engine`) names (default `local`)."""
    from .config import setting

    name = setting("LEANBOOST_ENGINE", "local") or "local"
    if name == "local":
        from .local_engine import LocalForkEngine

        return LocalForkEngine()
    if name == "firecracker":
        from .firecracker_engine import FirecrackerEngine

        return FirecrackerEngine()
    if name == "unix_socket":
        from .firecracker_engine import UnixSocketEngine

        return UnixSocketEngine()
    if name == "remote":
        from .remote_engine import RemoteEngine

        return RemoteEngine()
    raise RuntimeError(f"unknown LEANBOOST_ENGINE {name!r}; available: local, firecracker, unix_socket, remote")
