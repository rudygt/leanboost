"""The `local` engine: session workers as child processes, each request in a `fork()` of the warm parent.

On macOS requests run in the warm parent itself (`LEANBOOST_NO_FORK=1`, the default there): `fork()` of a process
that has imported Mathlib takes a second or more on macOS, because Lean maps every `.olean` file at its own
fixed address and the kernel's fork cost grows with how widely those mappings are spread. A request that runs
past its timeout then costs the warm parent, which the pool replaces.

The worker binary links `worker/Session.lean`, `scan/NormScan.lean` (the statement key, shared with the lemma
store's scanner) and `worker/runtime.c` with the Lean REPL's compiled objects against the toolchain's
`libleanshared`. It is built once per toolchain under `~/.cache/leanboost`.
"""

from __future__ import annotations

import contextlib
import fcntl
import hashlib
import json
import os
import re
import shutil
import signal
import subprocess
import sys
import tempfile
import threading
import time
from collections.abc import Callable, Iterator
from pathlib import Path
from typing import Any

from . import procinfo
from .engine import WorkerSpec
from .pack import PACK_C, find_pack
from .toolchain import (
    CACHE_ROOT,
    PRELOAD_VAR,
    compile_module,
    discover_native_preload,
    find_lean_sysroot,
    lean_version,
    link_lean_dynamic,
    prepend_library_path,
    resolve_project_env,
)

WORKER_DIR = Path(__file__).resolve().parent / "worker"
SESSION_LEAN = WORKER_DIR / "Session.lean"
NORM_SCAN_LEAN = WORKER_DIR.parent / "scan" / "NormScan.lean"
RUNTIME_C = WORKER_DIR / "runtime.c"
REPL_URL = "https://github.com/leanprover-community/repl"


def repl_tags(version: str) -> list[str]:
    """The REPL tags to build for a Lean version: its own, then for a patch release (`4.34.1`), which the REPL
    may not tag, the first release of the same minor version (`v4.34.0`)."""
    tags = [f"v{version}"]
    if (m := re.fullmatch(r"(\d+)\.(\d+)\.(\d+)", version)) and int(m[3]) > 0:
        tags.append(f"v{m[1]}.{m[2]}.0")
    return tags


@contextlib.contextmanager
def _build_lock(path: Path) -> Iterator[None]:
    """Hold the lock file `path`: of several clients that need the same build, one makes it and the others wait."""
    path.parent.mkdir(parents=True, exist_ok=True)
    with open(path, "w") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        yield


def _repl_built(repl_dir: Path) -> bool:
    """Whether `lake build` finished in `repl_dir`. It links the `repl` executable last; the directory of the object
    files is there from the start of the build, with only some of them in it."""
    return (repl_dir / ".lake" / "build" / "bin" / "repl").is_file()


def ensure_repl(sysroot: Path, *, cache_dir: Path | None = None) -> Path:
    """A build of the Lean REPL for this toolchain: `LEANBOOST_REPL_DIR`, or the REPL's tag for the toolchain's
    Lean version (`v4.37.0-rc1`, see `repl_tags`), cloned and built with the toolchain once under the cache."""
    if explicit := os.environ.get("LEANBOOST_REPL_DIR"):
        return Path(explicit)
    tags = repl_tags(lean_version(sysroot))
    repl_dir = (cache_dir or CACHE_ROOT / "repl") / tags[0]
    if _repl_built(repl_dir):
        return repl_dir
    with _build_lock(repl_dir.parent / f"{tags[0]}.lock"):
        if _repl_built(repl_dir):  # by the client that held the lock before
            return repl_dir
        if not (repl_dir / "lakefile.toml").is_file() and not (repl_dir / "lakefile.lean").is_file():
            if shutil.which("git") is None:
                raise RuntimeError("building the Lean REPL needs git, which is not on PATH")
            errors = []
            for tag in tags:
                shutil.rmtree(repl_dir, ignore_errors=True)
                clone = subprocess.run(["git", "clone", "-q", "--depth", "1", "--branch", tag, REPL_URL,
                                        str(repl_dir)], capture_output=True, text=True)
                if clone.returncode == 0:
                    break
                errors.append(clone.stderr.strip())
            else:
                if not all("not found in upstream" in e for e in errors):
                    # git itself failed (no network, or the macOS stub `git` without the Command Line Tools).
                    raise RuntimeError(f"cannot clone the Lean REPL from {REPL_URL} ({'; '.join(errors)})")
                raise RuntimeError(
                    f"the Lean REPL has no tag {' or '.join(tags)} for this toolchain ({'; '.join(errors)}); "
                    "build a matching REPL and point LEANBOOST_REPL_DIR at it"
                )
        _, env = resolve_project_env(project_dir=None, sysroot=sysroot)
        env["ELAN_TOOLCHAIN"] = str(sysroot)
        subprocess.run([str(sysroot / "bin" / "lake"), "build"], cwd=repl_dir, env=env, check=True)
    return repl_dir


def ensure_session_binary(*, sysroot: Path | None = None, cache_dir: Path | None = None) -> Path:
    """Compile `worker/Session.lean`, the `scan/NormScan.lean` it imports and `worker/runtime.c`, link them with
    the REPL's objects against `libleanshared`, and keep the result under a key of every input."""
    resolved_sysroot = sysroot or find_lean_sysroot()
    cache_dir = cache_dir or CACHE_ROOT / "bin"
    repl_dir = ensure_repl(resolved_sysroot)
    repl_build = repl_dir / ".lake" / "build"
    repl_lib = repl_build / "lib" / "lean"
    repl_ir = repl_build / "ir" / "REPL"
    if not repl_lib.is_dir() or not repl_ir.is_dir():
        raise RuntimeError(f"REPL build artifacts not found under {repl_build}; run `lake build` in {repl_dir}")

    repl_objs = sorted(p for p in repl_ir.rglob("*.c.o.export") if p.name != "Main.c.o.export")
    if not repl_objs:
        raise RuntimeError(f"No REPL .c.o.export objects found under {repl_ir}")

    h = hashlib.sha256(b"leanboost-session-v1\0")
    h.update(SESSION_LEAN.read_bytes())
    h.update(NORM_SCAN_LEAN.read_bytes())
    h.update(RUNTIME_C.read_bytes())
    h.update(PACK_C.read_bytes())
    h.update(str(resolved_sysroot).encode("utf-8"))
    for obj in repl_objs:
        st = obj.stat()
        h.update(f"{obj.name}:{st.st_size}:{st.st_mtime_ns}".encode())
    key = h.hexdigest()[:16]

    bin_path = cache_dir / f"leanboost_session-{key}"
    if bin_path.is_file():
        return bin_path

    build_dir = cache_dir / f"build-session-{key}"
    with _build_lock(cache_dir / f"{build_dir.name}.lock"):
        if not bin_path.is_file():  # else built by the client that held the lock before
            _build_session_binary(resolved_sysroot, build_dir, repl_lib, repl_objs, bin_path)
    return bin_path


def _build_session_binary(sysroot: Path, build_dir: Path, repl_lib: Path, repl_objs: list[Path],
                          bin_path: Path) -> None:
    """Compile and link the worker in `build_dir`, which the caller has locked, and move it to `bin_path`."""
    build_dir.mkdir(parents=True, exist_ok=True)
    _, env = resolve_project_env(project_dir=None, sysroot=sysroot)
    env["LEAN_PATH"] = f"{build_dir}:{repl_lib}:{sysroot / 'lib' / 'lean'}"
    lean_copy = build_dir / "Session.lean"
    c_path = build_dir / "Session.c"
    o_path = build_dir / "Session.o"
    runtime_o, pack_o = build_dir / "runtime.o", build_dir / "pack.o"
    tmp_bin = build_dir / f"leanboost_session.{os.getpid()}"

    norm_scan_o = compile_module(sysroot, NORM_SCAN_LEAN, build_dir, env)
    shutil.copy2(SESSION_LEAN, lean_copy)
    cc = shutil.which("cc") or shutil.which("gcc") or str(sysroot / "bin" / "leanc")
    cc_cmd = [cc, "-O2", "-c", "-fPIC"]
    if Path(cc).name != "leanc":
        cc_cmd.append(f"-I{sysroot / 'include'}")
    for source, obj in ((RUNTIME_C, runtime_o), (PACK_C, pack_o)):
        subprocess.run([*cc_cmd, str(source), "-o", str(obj)], cwd=build_dir, env=env, check=True)
    subprocess.run(
        [str(sysroot / "bin" / "lean"), "-c", str(c_path), "Session.lean"],
        cwd=build_dir,
        env=env,
        check=True,
    )
    subprocess.run(
        [str(sysroot / "bin" / "leanc"), "-c", "-O2", str(c_path), "-o", str(o_path)],
        cwd=build_dir,
        env=env,
        check=True,
    )
    link_lean_dynamic(sysroot, [o_path, norm_scan_o, *repl_objs, runtime_o, pack_o], tmp_bin, env=env)
    os.replace(tmp_bin, bin_path)


class ParentTimeout(RuntimeError):
    pass


class _StreamFollower:
    """Reads the JSON lines a request appends to `path` while it runs, and hands each to `on_event`.

    A thread polls the file, since the worker's reply comes only at the end in no-fork mode. When `cancel`
    is set, it creates `cancel_path`, which the request checks for and stops at."""

    def __init__(
        self, path: Path, cancel_path: Path, on_event: Callable[[dict[str, Any]], None] | None,
        cancel: threading.Event | None,
    ) -> None:
        self.path, self.cancel_path, self.on_event, self.cancel = path, cancel_path, on_event, cancel
        self._done = threading.Event()
        self._offset = 0
        self._partial = b""
        self._cancel_sent = False
        self._thread = threading.Thread(target=self._run, name="leanboost-stream", daemon=True)
        self._thread.start()

    def _poll(self) -> None:
        if self.cancel is not None and self.cancel.is_set() and not self._cancel_sent:
            self._cancel_sent = True
            with contextlib.suppress(OSError):
                self.cancel_path.touch()
        try:
            with self.path.open("rb") as fp:
                fp.seek(self._offset)
                chunk = fp.read()
        except FileNotFoundError:
            return
        if not chunk:
            return
        self._offset += len(chunk)
        *lines, self._partial = (self._partial + chunk).split(b"\n")
        for line in lines:
            if not line.strip():
                continue
            try:
                event = json.loads(line)
            except ValueError:
                continue
            if self.on_event is not None and isinstance(event, dict):
                self.on_event(event)

    def _run(self) -> None:
        while not self._done.wait(0.002):
            self._poll()

    def finish(self) -> None:
        """Stop polling, after handing over every complete line the request wrote."""
        self._done.set()
        self._thread.join()
        self._poll()


class LocalForkWorker:
    """A warm session worker in a child process; each request runs in a fork of it."""

    streams = True  # `execute` hands over `try_many` results as they finish (`on_event`)

    def __init__(self, spec: WorkerSpec, session_bin: Path) -> None:
        self.spec = spec
        sysroot, lean_path, project_dir = spec.sysroot, spec.lean_path, spec.project_dir
        self.lock = threading.Lock()
        self.tmp_dir = Path(tempfile.mkdtemp(prefix="leanboost-fsw-"))
        self._req_seq = 0
        self._wait_pending = False  # a `WAIT` was sent and its reply not read yet

        hdr_file = self.tmp_dir / "header.lean"
        hdr_file.write_text(spec.header_src, encoding="utf-8")

        lib_lean = str(sysroot / "lib" / "lean")
        full_lp = ":".join([*lean_path, lib_lean])
        env = dict(os.environ)
        env["LEAN_SYSROOT"] = str(sysroot)
        env["LEAN_PATH"] = full_lp
        prepend_library_path(env, lib_lean)
        env["LEANBOOST_HEADER_FILE"] = str(hdr_file)
        env["LEANBOOST_FILE_NAME"] = spec.init_rel_path
        env["LEANBOOST_MODULE_NAME"] = spec.module_name
        env["LEANBOOST_PACKAGE"] = spec.package_name
        env["LEANBOOST_OPTIONS"] = json.dumps(spec.lean_options)
        env["MIMALLOC_ALLOW_THP"] = "0"
        env.setdefault("LEANBOOST_NO_FORK", "1" if sys.platform == "darwin" else "0")
        self.in_process = env["LEANBOOST_NO_FORK"] == "1"
        if PRELOAD_VAR not in env:
            if preload := discover_native_preload(project_dir=project_dir, lean_path=full_lp, env=env):
                env[PRELOAD_VAR] = preload

        if pack := find_pack(sysroot, lean_path, project_dir):
            env["LEANBOOST_PACK_FILE"] = str(pack)
        self.native = bool(env.get(PRELOAD_VAR))
        self._stderr_path = self.tmp_dir / "stderr.log"
        self._stderr_fp = self._stderr_path.open("wb")
        t0 = time.monotonic()
        self.proc = subprocess.Popen(
            [str(session_bin)],
            cwd=str(project_dir or self.tmp_dir),
            env=env,
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            stderr=self._stderr_fp,
            text=True,
            bufsize=1,
        )
        assert self.proc.stdout is not None
        ready = self.proc.stdout.readline().strip()
        if not ready.startswith("READY "):
            err_tail = self._stderr_path.read_text(encoding="utf-8", errors="replace")[-1200:]
            self.close()
            raise RuntimeError(f"session worker failed to start: {ready!r}\n{err_tail}")
        self.ready_info = json.loads(ready[6:])
        self.pid = int(self.ready_info.get("pid") or self.proc.pid)
        self.startup_s = round(time.monotonic() - t0, 3)

    def alive(self) -> bool:
        return self.proc.poll() is None

    def parent_dirty_kib(self) -> int:
        return procinfo.anon_kib(self.pid)

    def _send_line(self, line: str, timeout: float | None = None) -> dict[str, Any]:
        """One request line, one reply line. The parent elaborates a file's unchanged prefix before
        it forks, so a slow command there would block the reply; past `timeout` the parent is killed
        and the pool starts a fresh one on the next request."""
        self._collect_wait()
        return self._exchange(line, timeout)

    def _wait_later(self, cpid: int) -> None:
        """Send `WAIT` for a child whose response is in, without waiting for the reply.

        Reaping waits for the child to exit, which takes tens of milliseconds for one that loaded Mathlib
        (the kernel unmaps its memory); the result does not depend on it. The parent reaps it and does its
        bookkeeping after a request while the caller goes on, and the reply is read before the next line."""
        assert self.proc.stdin is not None
        try:
            self.proc.stdin.write(f"WAIT {cpid}\n")
            self.proc.stdin.flush()
            self._wait_pending = True
        except (BrokenPipeError, OSError):
            pass  # the parent is gone: the next request finds out

    def _collect_wait(self) -> None:
        if self._wait_pending:
            self._wait_pending = False
            self._exchange(None, 60.0)

    def _exchange(self, line: str | None, timeout: float | None) -> dict[str, Any]:
        """Write `line` (unless None) and read one reply line."""
        assert self.proc.stdin is not None and self.proc.stdout is not None
        fired = threading.Event()

        def expire() -> None:
            fired.set()
            self.proc.kill()

        watchdog = threading.Timer(timeout, expire) if timeout else None
        if watchdog:
            watchdog.start()
        try:
            if line is not None:
                self.proc.stdin.write(line + "\n")
                self.proc.stdin.flush()
            resp = self.proc.stdout.readline().strip()
        except (BrokenPipeError, OSError):
            resp = ""
        finally:
            if watchdog:
                watchdog.cancel()
        if not resp:
            with contextlib.suppress(subprocess.TimeoutExpired):
                self.proc.wait(timeout=10.0)
            if fired.is_set():
                raise ParentTimeout(f"session worker parent did not answer within {timeout:.1f}s")
            err_tail = self._stderr_path.read_text(encoding="utf-8", errors="replace")[-1200:]
            raise RuntimeError(f"session worker closed stdout unexpectedly.\n{err_tail}")
        return json.loads(resp)

    def execute(
        self,
        payload: dict[str, Any],
        *,
        timeout: float = 60.0,
        on_event: Callable[[dict[str, Any]], None] | None = None,
        cancel: threading.Event | None = None,
    ) -> dict[str, Any]:
        """Run one request. With `on_event`, a `try_many` hands each tactic's result to it as it finishes
        (`{"event": "start" | "result", ...}`), from another thread, before this returns; setting `cancel`
        stops the tactics still running."""
        with self.lock:
            self._req_seq += 1
            req_path = self.tmp_dir / f"req_{self._req_seq}.json"
            resp_path = self.tmp_dir / f"resp_{self._req_seq}.json"
            stream_path = Path(f"{resp_path}.stream")
            cancel_path = Path(f"{resp_path}.cancel")
            full_payload = {**payload, "resp_path": str(resp_path), "timeout": timeout}
            follower = None
            if on_event is not None or cancel is not None:
                full_payload["stream"] = True
                follower = _StreamFollower(stream_path, cancel_path, on_event, cancel)
            req_path.write_text(json.dumps(full_payload, ensure_ascii=False), encoding="utf-8")
            try:
                t0 = time.monotonic()
                # A request that runs in the parent stops itself at `timeout` where Lean checks for interruption;
                # the parent is killed only if it has not answered a grace period later (a `sleep`, a native loop).
                parent_timeout = timeout + max(10.0, 0.25 * timeout) if self.in_process else timeout
                try:
                    ack = self._send_line(f"CMD {req_path}", timeout=parent_timeout)
                except ParentTimeout as exc:
                    return {"ok": False, "status": "timeout", "error": str(exc), "wall_ms": round((time.monotonic() - t0) * 1000.0, 2)}
                except RuntimeError as exc:
                    if not self.in_process:
                        raise
                    # The request ran in the parent, and took it down: the pool replaces a dead worker.
                    return {"ok": False, "status": "crash", "error": str(exc),
                            "wall_ms": round((time.monotonic() - t0) * 1000.0, 2)}
                if not ack.get("forked"):
                    if ack.get("header_changed"):
                        return {"ok": False, "header_changed": True}
                    if resp_path.is_file():
                        data = json.loads(resp_path.read_text(encoding="utf-8"))
                        data["wall_ms"] = round((time.monotonic() - t0) * 1000.0, 2)
                        for k in ("cached_cmds", "added_cmds", "reused_cmds", "target_cached", "sync_ms"):
                            if k in ack:
                                data[k] = ack[k]
                        return data
                    return {"ok": False, "error": ack.get("error", "request rejected")}

                cpid = int(ack["pid"])
                deadline = max(t0 + timeout, time.monotonic() + 1.0)
                timed_out = False
                while not resp_path.is_file():
                    if time.monotonic() >= deadline:
                        timed_out = True
                        with contextlib.suppress(ProcessLookupError, PermissionError, OSError):
                            os.killpg(cpid, signal.SIGKILL)
                        with contextlib.suppress(ProcessLookupError):
                            os.kill(cpid, signal.SIGKILL)
                        break
                    # The child exited without writing resp_path (crash / OOM).
                    if not procinfo.running(cpid):
                        break
                    time.sleep(0.004)

                if not timed_out and resp_path.is_file():
                    data = json.loads(resp_path.read_text(encoding="utf-8"))
                    self._wait_later(cpid)
                    data["wall_ms"] = round((time.monotonic() - t0) * 1000.0, 2)
                    for k in ("cached_cmds", "added_cmds", "reused_cmds", "target_cached", "sync_ms"):
                        if k in ack:
                            data[k] = ack[k]
                    return data
                wait_info = self._send_line(f"WAIT {cpid}")
                wall_ms = round((time.monotonic() - t0) * 1000.0, 2)
                if timed_out:
                    return {
                        "ok": False,
                        "status": "timeout",
                        "error": f"Timed out after {timeout:.1f}s",
                        "wall_ms": wall_ms,
                    }
                if not resp_path.is_file():
                    return {
                        "ok": False,
                        "status": "crash",
                        "error": f"Worker child exited without response (wait={wait_info.get('status')})",
                        "wall_ms": wall_ms,
                    }
                data = json.loads(resp_path.read_text(encoding="utf-8"))
                data["wall_ms"] = wall_ms
                for k in ("cached_cmds", "added_cmds", "reused_cmds", "target_cached", "sync_ms"):
                    if k in ack:
                        data[k] = ack[k]
                return data
            finally:
                if follower is not None:
                    follower.finish()
                req_path.unlink(missing_ok=True)
                resp_path.unlink(missing_ok=True)
                stream_path.unlink(missing_ok=True)
                cancel_path.unlink(missing_ok=True)

    def close(self) -> None:
        with self.lock:
            if self.proc.poll() is None:
                with contextlib.suppress(Exception):
                    if self.proc.stdin:
                        self.proc.stdin.write("QUIT\n")
                        self.proc.stdin.flush()
                    self.proc.wait(timeout=5.0)
                if self.proc.poll() is None:
                    self.proc.kill()
                    self.proc.wait()
            for stream in (self.proc.stdin, self.proc.stdout):
                if stream is not None:
                    with contextlib.suppress(OSError):
                        stream.close()
            with contextlib.suppress(OSError):
                self._stderr_fp.close()
            shutil.rmtree(self.tmp_dir, ignore_errors=True)


class LocalForkEngine:
    name = "local"
    concurrent = False

    def __init__(self, session_bin: Path | None = None) -> None:
        """`session_bin` overrides the worker binary built for each toolchain."""
        self._session_bin = session_bin
        self._built: dict[Path, Path] = {}

    def start(self, spec: WorkerSpec) -> LocalForkWorker:
        session_bin = self._session_bin or self._built.get(spec.sysroot)
        if session_bin is None:
            session_bin = self._built[spec.sysroot] = ensure_session_binary(sysroot=spec.sysroot)
        return LocalForkWorker(spec, session_bin)
