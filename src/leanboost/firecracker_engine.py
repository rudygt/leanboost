"""Firecracker microVM snapshot-clone engine (`LEANBOOST_ENGINE=firecracker`) and framed socket client.

Each warm import header is captured once as an XFS-reflinked Firecracker memory snapshot:

1. A `preimport` snapshot boots a networkless 5 GiB guest (`vda` read-only worker rootfs, optional `vdb`
   read-only Lake dependency/native-Mathlib image at `/mnt/deps`, and a 1 GiB `/mnt/project` tmpfs) with
   `Session.lean` waiting on `AF_VSOCK` before `importModules`.
2. For each `(toolchain, deps_image, project_oleans, header_src, lean_options)`, a short-lived builder
   clone restores `preimport`, streams the transitive project `.olean*` files into `/mnt/project/lib/lean`
   over `vsock` without touching Lean's heap, runs `init_header` (import + tactic warmup + `markDeep` +
   `sealHeap`), captures a `Diff` snapshot, and merges its sparse extents onto a `cp --reflink=always`
   copy of `preimport/mem`.
3. `FirecrackerWorker` restores a `File`-backed (`MAP_PRIVATE`) clone in ~2.6 ms (~20-150 MiB private
   dirty memory) and drives `Session.lean` over `AF_VSOCK`. `UnixSocketEngine` speaks the identical framed
   protocol over `AF_UNIX` so tests and non-KVM hosts exercise the full deferred-header worker path.

On a miss, `FirecrackerEngine.start` returns a `LazyFirecrackerWorker`: the builder answers the first
request before step 2's snapshot, which then runs in the background and hands the worker over to a clone.
"""

from __future__ import annotations

import contextlib
import ctypes
import fcntl
import hashlib
import http.client
import json
import os
import queue
import shutil
import socket
import struct
import subprocess
import tempfile
import threading
import time
import weakref
from collections.abc import Callable
from pathlib import Path
from typing import Any, NamedTuple

from .engine import WorkerSpec
from .local_engine import ensure_session_binary
from .procinfo import anon_kib as _anon_kib
from .header import scan_header
from .toolchain import CACHE_ROOT, discover_native_preload, file_imports, lean_version

DEFAULT_VSOCK_PORT = 5001
DEFAULT_VCPUS = int(os.environ.get("LEANBOOST_FC_VCPUS", str(min(4, max(2, os.cpu_count() or 2)))))
DEFAULT_MEM_MIB = int(os.environ.get("LEANBOOST_FC_MEM_MIB", "5120"))
DEFAULT_MAX_CTX_SNAPS = int(os.environ.get("LEANBOOST_FC_MAX_SNAPS", "20"))
# A context snapshot takes 1 to 5 GB, so their number alone does not keep them from filling a disk.
DEFAULT_MIN_FREE_PERCENT = float(os.environ.get("LEANBOOST_FC_MIN_FREE_PERCENT", "15"))
DEFAULT_MAX_IMAGES = int(os.environ.get("LEANBOOST_FC_MAX_IMAGES", "3"))
DEFAULT_FC_MAX_BUILDS = int(os.environ.get("LEANBOOST_FC_MAX_BUILDS", "2"))
DEFAULT_FC_WORK = Path(os.environ.get("LEANBOOST_FC_DIR") or CACHE_ROOT / "firecracker")

try:
    _LIBC = ctypes.CDLL(None)
except OSError:
    _LIBC = None


def _preexec_pdeathsig() -> None:
    """Deliver SIGKILL to child if the spawning parent thread dies (Linux PR_SET_PDEATHSIG)."""
    if _LIBC is not None:
        _LIBC.prctl(1, 9, 0, 0, 0)


_SPAWN_LOCK = threading.Lock()
_SPAWN_PID: int | None = None
_SPAWN_QUEUE: queue.Queue[tuple[list[str], dict[str, Any], queue.Queue[tuple[subprocess.Popen[Any] | None, BaseException | None]]]] | None = None


def _spawn_pinned(cmd: list[str], **popen_kwargs: Any) -> subprocess.Popen[Any]:
    """Run `subprocess.Popen` on a permanent daemon thread so `PR_SET_PDEATHSIG` tracks process death,
    not the exit of a transient HTTP request thread."""
    global _SPAWN_PID, _SPAWN_QUEUE
    pid = os.getpid()
    with _SPAWN_LOCK:
        if _SPAWN_QUEUE is None or _SPAWN_PID != pid:
            q: queue.Queue[tuple[list[str], dict[str, Any], queue.Queue[tuple[subprocess.Popen[Any] | None, BaseException | None]]]] = queue.Queue()

            def _loop(my_q: Any = q) -> None:
                while True:
                    c, kw, reply = my_q.get()
                    try:
                        reply.put((subprocess.Popen(c, **kw), None))
                    except BaseException as exc:  # noqa: BLE001
                        reply.put((None, exc))

            threading.Thread(target=_loop, name="leanboost-spawner", daemon=True).start()
            _SPAWN_QUEUE = q
            _SPAWN_PID = pid
        target_q = _SPAWN_QUEUE
    reply: queue.Queue[tuple[subprocess.Popen[Any] | None, BaseException | None]] = queue.Queue(maxsize=1)
    target_q.put((cmd, popen_kwargs, reply))
    proc, exc = reply.get()
    if exc is not None:
        raise exc
    assert proc is not None
    return proc


def _collect_local_cone(root_build: Path, project_dir: Path | None, header_src: str) -> list[tuple[str, Path]]:
    """Collect only the transitive `.olean*`/`.ir*` artifacts under `root_build` reachable from `header_src`."""
    root_imports = list(scan_header(header_src).names)

    src_roots: list[Path] = []
    if project_dir is not None and project_dir.is_dir():
        src_roots.append(project_dir)
        for sub in ("src",):
            sp = project_dir / sub
            if sp.is_dir():
                src_roots.append(sp)

    visited: set[str] = set()
    stack = list(root_imports)
    out: list[tuple[str, Path]] = []
    seen_rel: set[str] = set()
    extra_suffixes = (".olean", ".olean.server", ".olean.private", ".ir", ".ir.sig")

    while stack:
        mod = stack.pop()
        if mod in visited:
            continue
        visited.add(mod)
        rel_base = Path(*mod.split("."))
        olean = root_build / rel_base.with_suffix(".olean")
        if not olean.is_file():
            continue
        for suf in extra_suffixes:
            cand = root_build / Path(str(rel_base) + suf)
            if cand.is_file():
                rel_str = cand.relative_to(root_build).as_posix()
                if rel_str not in seen_rel:
                    seen_rel.add(rel_str)
                    out.append((rel_str, cand))
        rel_lean = rel_base.with_suffix(".lean")
        for sroot in src_roots:
            src_f = sroot / rel_lean
            if src_f.is_file():
                with contextlib.suppress(OSError):
                    for imp in file_imports(src_f):
                        if imp not in visited:
                            stack.append(imp)
                break
    out.sort(key=lambda item: item[0])
    return out

FC_INIT_SCRIPT = """\
#!/bin/sh
set -e
export PATH=/usr/local/sbin:/usr/local/bin:/usr/sbin:/usr/bin:/sbin:/bin
mount -t proc proc /proc
mount -t sysfs sysfs /sys
mount -t devtmpfs devtmpfs /dev 2>/dev/null || true
mkdir -p /dev/pts /dev/shm /tmp /run
echo 262144 > /proc/sys/vm/max_map_count 2>/dev/null || true

mount -t tmpfs -o size=1024m tmpfs /mnt/project
mount -t tmpfs -o size=256m tmpfs /tmp
mkdir -p /mnt/project/lib/lean

if [ -b /dev/vdb ]; then
    mount -o ro /dev/vdb /mnt/deps
fi

export LEAN_SYSROOT=/opt/lean
export LEAN_PATH=/mnt/project/lib/lean:/mnt/deps/lib/lean:/opt/lean/lib/lean
export LD_LIBRARY_PATH=/mnt/deps/lib/lean:/opt/lean/lib/lean
export MIMALLOC_ALLOW_THP=0
export LEANBOOST_DEFER_HEADER=1
export LEANBOOST_VSOCK_PORT=5001

if [ -f /mnt/deps/lib/native-libs.txt ]; then
    export LD_PRELOAD="$(cat /mnt/deps/lib/native-libs.txt)"
fi

exec /opt/leanboost/worker
"""


def _recv_exact(sock: socket.socket, n: int) -> bytes:
    buf = bytearray()
    while len(buf) < n:
        chunk = sock.recv(n - len(buf))
        if not chunk:
            raise EOFError(f"socket closed after {len(buf)}/{n} bytes")
        buf.extend(chunk)
    return bytes(buf)


class SocketSessionClient:
    """Length-prefixed JSON + binary-bundle client over `AF_UNIX` or Firecracker's `AF_VSOCK` UDS mux."""

    def __init__(
        self,
        uds_path: Path,
        *,
        vsock_port: int | None = None,
        connect_timeout: float = 15.0,
        proc: subprocess.Popen[Any] | None = None,
    ) -> None:
        self.uds_path = uds_path
        self.vsock_port = vsock_port
        self.connect_timeout = connect_timeout
        self._proc = proc
        self._sock: socket.socket | None = None
        self._lock = threading.Lock()

    def _connect(self, timeout: float) -> socket.socket:
        if self._sock is not None:
            self._sock.settimeout(timeout)
            return self._sock
        deadline = time.monotonic() + self.connect_timeout
        last_err: Exception | None = None
        while time.monotonic() < deadline:
            if self._proc is not None and self._proc.poll() is not None:
                raise ConnectionError(f"worker process exited with code {self._proc.returncode}")
            s = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
            s.settimeout(min(5.0, max(0.5, deadline - time.monotonic())))
            try:
                s.connect(str(self.uds_path))
                if self.vsock_port is not None:
                    s.sendall(f"CONNECT {self.vsock_port}\n".encode("ascii"))
                    line = bytearray()
                    while not line.endswith(b"\n"):
                        ch = s.recv(1)
                        if not ch:
                            raise EOFError("vsock closed before OK")
                        line.extend(ch)
                        if len(line) > 256:
                            raise RuntimeError(f"invalid vsock handshake: {bytes(line)!r}")
                    if not line.startswith(b"OK "):
                        raise RuntimeError(f"vsock handshake rejected: {bytes(line)!r}")
                s.settimeout(timeout)
                self._sock = s
                return s
            except (OSError, EOFError, RuntimeError) as exc:
                s.close()
                last_err = exc
                time.sleep(0.004)
        raise ConnectionError(f"failed to connect to worker socket {self.uds_path}: {last_err}")

    def _reset(self) -> None:
        if self._sock is not None:
            with contextlib.suppress(OSError):
                self._sock.close()
            self._sock = None

    def _send_frame(self, sock: socket.socket, payload: dict[str, Any]) -> None:
        raw = json.dumps(payload, ensure_ascii=False).encode("utf-8")
        sock.sendall(struct.pack("!I", len(raw)) + raw)

    def _recv_frame(self, sock: socket.socket) -> dict[str, Any]:
        header = _recv_exact(sock, 4)
        (length,) = struct.unpack("!I", header)
        body = _recv_exact(sock, length)
        return json.loads(body.decode("utf-8"))

    def rpc(self, payload: dict[str, Any], *, timeout: float = 60.0) -> dict[str, Any]:
        with self._lock:
            for attempt in range(2):
                try:
                    sock = self._connect(timeout)
                    self._send_frame(sock, payload)
                    return self._recv_frame(sock)
                except (BrokenPipeError, ConnectionResetError, EOFError) as exc:
                    self._reset()
                    if attempt == 1:
                        raise ConnectionError(str(exc)) from exc
                except BaseException:
                    # A timeout or a half-read frame leaves a late reply on the stream: never reuse it.
                    self._reset()
                    raise
            raise ConnectionError("worker RPC failed")

    def upload_bundle(
        self,
        dest_dir: str,
        files: list[tuple[str, Path | bytes]],
        *,
        timeout: float = 120.0,
    ) -> dict[str, Any]:
        """Stream `(rel_path, source_path_or_bytes)` records directly into `dest_dir` in the worker."""
        if not files:
            return {"ok": True, "written_bytes": 0}
        with self._lock:
            sock = self._connect(timeout)
            try:
                self._send_frame(sock, {"op": "upload_bundle", "dest_dir": dest_dir, "count": len(files)})
                for rel_path, src in files:
                    rel_bytes = rel_path.encode("utf-8")
                    if isinstance(src, (bytes, bytearray)):
                        sock.sendall(struct.pack("!I", len(rel_bytes)) + rel_bytes + struct.pack("!Q", len(src)))
                        if src:
                            sock.sendall(src)
                    else:
                        p = Path(src)
                        size = p.stat().st_size
                        sock.sendall(struct.pack("!I", len(rel_bytes)) + rel_bytes + struct.pack("!Q", size))
                        with p.open("rb") as fp:
                            while chunk := fp.read(65536):
                                sock.sendall(chunk)
                return self._recv_frame(sock)
            except Exception:
                self._reset()
                raise

    def close(self) -> None:
        with self._lock:
            self._reset()


# ---------------------------------------------------------------------------
# UnixSocketEngine: exercises the exact deferred-header socket worker on any Linux/WSL2 host
# ---------------------------------------------------------------------------


class UnixSocketWorker:
    """A `Session.lean` worker running in deferred-header `AF_UNIX` socket mode."""

    def __init__(
        self,
        spec: WorkerSpec,
        session_bin: Path,
        *,
        bundle_files: list[tuple[str, Path | bytes]] | None = None,
    ) -> None:
        self.spec = spec
        self.tmp_dir = Path(tempfile.mkdtemp(prefix="leanboost-usw-"))
        self.sock_path = self.tmp_dir / "worker.sock"
        bundle_dir = self.tmp_dir / "bundle" / "lib" / "lean"
        bundle_dir.mkdir(parents=True, exist_ok=True)
        self._stderr_path = self.tmp_dir / "stderr.log"
        self._stderr_fp = self._stderr_path.open("wb")
        self.proc: subprocess.Popen[Any] | None = None

        sysroot = spec.sysroot
        lib_lean = str(sysroot / "lib" / "lean")
        full_lp = ":".join([*spec.lean_path, lib_lean])
        env = dict(os.environ)
        env["LEAN_SYSROOT"] = str(sysroot)
        env["LEAN_PATH"] = full_lp
        env["LD_LIBRARY_PATH"] = f"{lib_lean}:{env['LD_LIBRARY_PATH']}" if env.get("LD_LIBRARY_PATH") else lib_lean
        env["MIMALLOC_ALLOW_THP"] = "0"
        env["LEANBOOST_UNIX_SOCK"] = str(self.sock_path)
        env["LEANBOOST_DEFER_HEADER"] = "1"
        env["LEANBOOST_PARENT_DEATHSIG"] = "1"
        env["LEANBOOST_BUNDLE_DIR"] = str(bundle_dir)
        if "LD_PRELOAD" not in env:
            if preload := discover_native_preload(project_dir=spec.project_dir, lean_path=full_lp, env=env):
                env["LD_PRELOAD"] = preload
        self.native = bool(env.get("LD_PRELOAD"))

        t0 = time.monotonic()
        try:
            self.proc = _spawn_pinned(
                [str(session_bin)],
                cwd=str(spec.project_dir or self.tmp_dir),
                env=env,
                stdin=subprocess.DEVNULL,
                stdout=subprocess.PIPE,
                stderr=self._stderr_fp,
                text=True,
                bufsize=1,
            )
            assert self.proc.stdout is not None
            banner = self.proc.stdout.readline().strip()
            if not banner.startswith("LISTENING "):
                err_tail = self._stderr_path.read_text(encoding="utf-8", errors="replace")[-1200:]
                raise RuntimeError(f"socket worker failed to listen: {banner!r}\n{err_tail}")

            self.client = SocketSessionClient(self.sock_path, proc=self.proc)
            lean_paths = list(spec.lean_path)
            if bundle_files:
                up = self.client.upload_bundle(str(bundle_dir), bundle_files)
                if not up.get("ok"):
                    raise RuntimeError(f"bundle upload failed: {up}")
                lean_paths = [str(bundle_dir), *lean_paths]
            ready = self.client.rpc(
                {
                    "op": "init_header",
                    "lean_path": lean_paths,
                    "header_src": spec.header_src,
                    "file_name": spec.init_rel_path,
                    "module_name": spec.module_name,
                    "package_name": spec.package_name,
                    "lean_options": spec.lean_options,
                },
                timeout=300.0,
            )
            if not ready.get("ready"):
                raise RuntimeError(f"init_header failed: {ready.get('error', ready)}")
            self.ready_info = ready
            self.pid = int(ready.get("pid") or self.proc.pid)
            self.startup_s = round(time.monotonic() - t0, 3)
        except Exception:
            self.close()
            raise

    def alive(self) -> bool:
        return self.proc is not None and self.proc.poll() is None

    def parent_dirty_kib(self) -> int:
        return _anon_kib(self.pid)

    def execute(self, payload: dict[str, Any], *, timeout: float = 60.0) -> dict[str, Any]:
        req = dict(payload, timeout=timeout)
        if "text" not in req and req.get("file_path"):
            try:
                req["text"] = Path(req["file_path"]).read_text(encoding="utf-8")
            except OSError as exc:
                return {"ok": False, "error": str(exc)}
        t0 = time.monotonic()
        try:
            return self.client.rpc(req, timeout=timeout + 10.0)
        except TimeoutError:
            # Parent hung while elaborating prefix; kill the worker so the pool starts a fresh one.
            if self.proc is not None:
                self.proc.kill()
                with contextlib.suppress(OSError, subprocess.TimeoutExpired):
                    self.proc.wait(timeout=2.0)
            self.client.close()
            return {
                "ok": False,
                "status": "timeout",
                "error": f"Socket worker did not answer within {timeout:.1f}s",
                "wall_ms": round((time.monotonic() - t0) * 1000.0, 2),
            }
        except (ConnectionError, OSError) as exc:
            return {
                "ok": False,
                "status": "crash",
                "error": f"Socket worker disconnected: {exc}",
                "wall_ms": round((time.monotonic() - t0) * 1000.0, 2),
            }

    def close(self) -> None:
        if hasattr(self, "client"):
            with contextlib.suppress(Exception):
                if self.proc is not None and self.proc.poll() is None:
                    self.client.rpc({"op": "quit"}, timeout=2.0)
            self.client.close()
        if self.proc is not None:
            if self.proc.poll() is None:
                with contextlib.suppress(subprocess.TimeoutExpired):
                    self.proc.wait(timeout=3.0)
                if self.proc.poll() is None:
                    self.proc.kill()
                    self.proc.wait()
            if self.proc.stdout is not None:
                with contextlib.suppress(OSError):
                    self.proc.stdout.close()
        with contextlib.suppress(OSError):
            self._stderr_fp.close()
        shutil.rmtree(self.tmp_dir, ignore_errors=True)


class UnixSocketEngine:
    name = "unix_socket"
    concurrent = False

    def __init__(self, session_bin: Path | None = None) -> None:
        self._session_bin = session_bin
        self._built: dict[Path, Path] = {}

    def start(
        self,
        spec: WorkerSpec,
        *,
        bundle_files: list[tuple[str, Path | bytes]] | None = None,
    ) -> UnixSocketWorker:
        session_bin = self._session_bin or self._built.get(spec.sysroot)
        if session_bin is None:
            session_bin = self._built[spec.sysroot] = ensure_session_binary(sysroot=spec.sysroot)
        return UnixSocketWorker(spec, session_bin, bundle_files=bundle_files)


# ---------------------------------------------------------------------------
# Firecracker REST API, XFS reflink helpers, and FirecrackerEngine
# ---------------------------------------------------------------------------


class UnixHTTPConnection(http.client.HTTPConnection):
    """`http.client.HTTPConnection` dialed over a local `AF_UNIX` socket."""

    def __init__(self, uds_path: str | Path, timeout: float = 60.0) -> None:
        super().__init__("localhost", timeout=timeout)
        self.uds_path = str(uds_path)

    def connect(self) -> None:
        sock = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
        sock.settimeout(self.timeout)
        sock.connect(self.uds_path)
        self.sock = sock


def fc_api(
    api_sock: Path,
    method: str,
    path: str,
    body: dict[str, Any] | None = None,
    *,
    timeout: float = 120.0,
) -> tuple[int, str]:
    conn = UnixHTTPConnection(api_sock, timeout=timeout)
    raw = json.dumps(body).encode("utf-8") if body is not None else b""
    headers = {"Accept": "application/json"}
    if body is not None:
        headers["Content-Type"] = "application/json"
    try:
        conn.request(method, path, body=raw, headers=headers)
        resp = conn.getresponse()
        data = resp.read().decode("utf-8", errors="replace")
    finally:
        conn.close()
    if resp.status >= 300:
        raise RuntimeError(f"Firecracker API {method} {path} -> {resp.status}: {data}")
    return resp.status, data


def wait_for_file(path: Path, timeout: float = 15.0) -> None:
    deadline = time.monotonic() + timeout
    while time.monotonic() < deadline:
        if path.exists():
            return
        time.sleep(0.003)
    raise TimeoutError(f"timed out waiting for {path}")


def check_reflink_support(directory: Path) -> bool:
    """Whether `cp --reflink=always` succeeds on `directory` (XFS `reflink=1` or Btrfs)."""
    directory.mkdir(parents=True, exist_ok=True)
    src = directory / f".reflink_src_{os.getpid()}"
    dst = directory / f".reflink_dst_{os.getpid()}"
    src.write_bytes(b"leanboost-reflink-probe" * 256)
    try:
        res = subprocess.run(["cp", "--reflink=always", str(src), str(dst)], capture_output=True, check=False)
        return res.returncode == 0
    finally:
        src.unlink(missing_ok=True)
        dst.unlink(missing_ok=True)


def merge_diff_sparse(target_mem: Path, diff_mem: Path) -> dict[str, Any]:
    """Merge Firecracker's sparse `Diff` memory file onto a reflinked `target_mem` via `SEEK_DATA`/`SEEK_HOLE`."""
    t0 = time.monotonic()
    size = diff_mem.stat().st_size
    dirty_bytes = 0
    extents = 0
    chunk_limit = 4 * 1024 * 1024
    with diff_mem.open("rb") as df, target_mem.open("r+b") as tf:
        dfd, tfd = df.fileno(), tf.fileno()
        off = 0
        while off < size:
            try:
                data_off = os.lseek(dfd, off, os.SEEK_DATA)
            except OSError:
                break
            try:
                hole_off = os.lseek(dfd, data_off, os.SEEK_HOLE)
            except OSError:
                hole_off = size
            if hole_off <= data_off:
                break
            extents += 1
            dirty_bytes += hole_off - data_off
            pos = data_off
            while pos < hole_off:
                n = min(chunk_limit, hole_off - pos)
                copied = 0
                if hasattr(os, "copy_file_range"):
                    with contextlib.suppress(OSError):
                        copied = os.copy_file_range(dfd, tfd, n, offset_src=pos, offset_dst=pos)
                if copied == 0:
                    buf = os.pread(dfd, n, pos)
                    os.pwrite(tfd, buf, pos)
                    copied = len(buf)
                pos += copied
            off = hole_off
    return {
        "dirty_mib": round(dirty_bytes / (1 << 20), 2),
        "extents": extents,
        "merge_ms": round((time.monotonic() - t0) * 1000.0, 2),
    }


def _copy_elf_and_interp(binary: Path, stage: Path) -> None:
    """Copy minimal shared-library dependencies (`ldd`) of `binary` and `/bin/sh` into `stage`."""
    out = subprocess.run(["ldd", str(binary)], capture_output=True, text=True, check=True).stdout
    for line in out.splitlines():
        for tok in line.split():
            if tok.startswith("/") and Path(tok).is_file():
                rel = tok.lstrip("/")
                dst = stage / rel
                if not dst.exists():
                    dst.parent.mkdir(parents=True, exist_ok=True)
                    shutil.copy2(tok, dst)


def _punch_holes(path: Path, *, fsync: bool = False) -> None:
    """Punch zero-page holes on XFS/ext4 (`fallocate -d`) and optionally fsync so XFS reflinks stay millisecond-fast."""
    if falloc := shutil.which("fallocate"):
        subprocess.run([falloc, "-d", str(path)], capture_output=True, check=False)
    if fsync:
        with contextlib.suppress(OSError):
            with path.open("r+b") as fp:
                os.fsync(fp.fileno())


def build_worker_rootfs(
    out_img: Path,
    *,
    sysroot: Path,
    session_bin: Path,
    base_rootfs_dir: Path | None = None,
    base_squashfs: Path | None = None,
) -> Path:
    """Build the read-only guest rootfs (`vda`) carrying `/sbin/fc-init`, `session_bin`, and the Lean toolchain."""
    out_img.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="leanboost-fc-rootfs-", dir=str(out_img.parent)) as td:
        stage = Path(td) / "stage"
        if base_rootfs_dir and base_rootfs_dir.is_dir():
            subprocess.run(["cp", "-a", str(base_rootfs_dir), str(stage)], check=True)
        elif base_squashfs and base_squashfs.is_file() and shutil.which("unsquashfs"):
            subprocess.run(["unsquashfs", "-q", "-f", "-d", str(stage), str(base_squashfs)], check=True)
        else:
            stage.mkdir(parents=True)
            for d in ("bin", "sbin", "lib", "lib64", "usr/bin", "proc", "sys", "dev", "tmp", "run", "mnt"):
                (stage / d).mkdir(parents=True, exist_ok=True)
            sh_bin = Path(shutil.which("dash") or shutil.which("sh") or "/bin/sh").resolve()
            shutil.copy2(sh_bin, stage / "bin/sh")
            (stage / "bin/sh").chmod(0o755)
            _copy_elf_and_interp(sh_bin, stage)
            for tool in ("mount", "mkdir", "cat", "echo"):
                tp = shutil.which(tool)
                if tp and not (stage / "bin" / tool).exists():
                    rp = Path(tp).resolve()
                    shutil.copy2(rp, stage / "bin" / tool)
                    (stage / "bin" / tool).chmod(0o755)
                    _copy_elf_and_interp(rp, stage)

        # The root drive is read-only in the guest, so every mount point must exist in the image.
        for mount_point in ("mnt/deps", "mnt/project", "tmp", "run", "proc", "sys", "dev"):
            (stage / mount_point).mkdir(parents=True, exist_ok=True)
        (stage / "opt/leanboost").mkdir(parents=True, exist_ok=True)
        shutil.copy2(session_bin, stage / "opt/leanboost/worker")
        (stage / "opt/leanboost/worker").chmod(0o755)
        _copy_elf_and_interp(session_bin, stage)

        lean_dst = stage / "opt/lean/lib/lean"
        lean_dst.mkdir(parents=True, exist_ok=True)
        shutil.copytree(sysroot / "lib" / "lean", lean_dst, dirs_exist_ok=True)

        init_path = stage / "sbin/fc-init"
        init_path.parent.mkdir(parents=True, exist_ok=True)
        init_path.unlink(missing_ok=True)
        init_path.write_text(FC_INIT_SCRIPT, encoding="utf-8")
        init_path.chmod(0o755)

        tree_bytes = sum(p.stat().st_size for p in stage.rglob("*") if p.is_file() and not p.is_symlink())
        size_mib = max(512, int((tree_bytes / (1 << 20)) * 1.25) + 128)
        out_img.parent.mkdir(parents=True, exist_ok=True)
        tmp_img = out_img.with_suffix(f".tmp.{os.getpid()}")
        subprocess.run(
            ["mkfs.ext4", "-F", "-q", "-d", str(stage), "-L", "leanboost-root", str(tmp_img), f"{size_mib}M"],
            check=True,
        )
        os.replace(tmp_img, out_img)
    return out_img


def build_deps_ext4(
    out_img: Path,
    *,
    dep_lean_dirs: list[Path],
    native_preload: str | None = None,
) -> Path:
    """Build a read-only ext4 drive (`vdb`, mounted at `/mnt/deps`) for shared Lake dependencies (e.g. Mathlib)."""
    out_img.parent.mkdir(parents=True, exist_ok=True)
    _keep_suffixes = (".olean", ".olean.server", ".olean.private", ".ir", ".ir.sig", ".so")
    with tempfile.TemporaryDirectory(prefix="leanboost-fc-deps-", dir=str(out_img.parent)) as td:
        stage = Path(td) / "deps"
        lib_lean = stage / "lib/lean"
        lib_lean.mkdir(parents=True, exist_ok=True)
        for d in dep_lean_dirs:
            if d.is_dir():
                for src in d.rglob("*"):
                    if src.is_file() and src.name.endswith(_keep_suffixes):
                        rel = src.relative_to(d)
                        dst = lib_lean / rel
                        if not dst.exists():
                            dst.parent.mkdir(parents=True, exist_ok=True)
                            try:
                                os.link(src, dst)
                            except OSError:
                                shutil.copy2(src, dst)
        if native_preload:
            guest_paths = []
            for p_str in native_preload.split(":"):
                p = Path(p_str)
                if p.is_file():
                    dst = lib_lean / p.name
                    if not dst.exists():
                        try:
                            os.link(p, dst)
                        except OSError:
                            shutil.copy2(p, dst)
                    guest_paths.append(f"/mnt/deps/lib/lean/{p.name}")
            if guest_paths:
                (stage / "lib/native-libs.txt").write_text(":".join(guest_paths), encoding="utf-8")

        tree_bytes = sum(p.stat().st_size for p in stage.rglob("*") if p.is_file() and not p.is_symlink())
        size_mib = max(256, int((tree_bytes / (1 << 20)) * 1.15) + 128)
        out_img.parent.mkdir(parents=True, exist_ok=True)
        tmp_img = out_img.with_suffix(f".tmp.{os.getpid()}")
        subprocess.run(
            ["mkfs.ext4", "-F", "-q", "-d", str(stage), "-L", "leanboost-deps", str(tmp_img), f"{size_mib}M"],
            check=True,
        )
        os.replace(tmp_img, out_img)
    return out_img


class FirecrackerWorker:
    """One live Firecracker microVM clone restored `MAP_PRIVATE` from an XFS context snapshot."""

    def __init__(
        self,
        *,
        spec: WorkerSpec,
        fc_bin: Path,
        snap_dir: Path,
        clones_root: Path,
        ready_info: dict[str, Any],
        native: bool,
    ) -> None:
        if not fc_bin.is_file():
            raise RuntimeError(f"firecracker binary does not exist: {fc_bin}")
        self.spec = spec
        self.ready_info = ready_info
        self.native = native
        self.clone_dir = Path(tempfile.mkdtemp(prefix=f"clone-{os.getpid()}-", dir=str(clones_root)))
        self.api_sock = self.clone_dir / "api.sock"
        self.vsock_uds = self.clone_dir / "vsock.sock"
        self._log_fp: Any = None
        self.proc: subprocess.Popen[Any] | None = None
        self._lock = threading.Lock()
        self._closed = False

        t0 = time.monotonic()
        try:
            self._log_fp = (self.clone_dir / "fc.log").open("wb")
            self.proc = _spawn_pinned(
                [str(fc_bin), "--api-sock", str(self.api_sock)],
                cwd=str(self.clone_dir),
                stdin=subprocess.DEVNULL,
                stdout=self._log_fp,
                stderr=subprocess.STDOUT,
                preexec_fn=_preexec_pdeathsig,
            )
            wait_for_file(self.api_sock, timeout=10.0)
            fc_api(
                self.api_sock,
                "PUT",
                "/snapshot/load",
                {
                    "snapshot_path": str(snap_dir / "vmstate"),
                    "mem_backend": {"backend_type": "File", "backend_path": str(snap_dir / "mem")},
                    "track_dirty_pages": False,
                    "resume_vm": True,
                },
                timeout=30.0,
            )
            self.startup_s = round(time.monotonic() - t0, 4)
            self.client = SocketSessionClient(self.vsock_uds, vsock_port=DEFAULT_VSOCK_PORT, proc=self.proc)
        except Exception:
            self.close()
            raise

    def alive(self) -> bool:
        return not self._closed and self.proc is not None and self.proc.poll() is None

    def parent_dirty_kib(self) -> int:
        if not self.alive() or self.proc is None:
            return 0
        return _anon_kib(self.proc.pid)

    def execute(self, payload: dict[str, Any], *, timeout: float = 60.0) -> dict[str, Any]:
        with self._lock:
            if not self.alive():
                return {"ok": False, "status": "crash", "error": "Firecracker clone is not running"}
            return _vm_execute(self.client, payload, timeout, self.close)

    def close(self) -> None:
        if self._closed:
            return
        self._closed = True
        if hasattr(self, "client"):
            self.client.close()
        if self.proc is not None and self.proc.poll() is None:
            self.proc.kill()
            with contextlib.suppress(OSError, subprocess.TimeoutExpired):
                self.proc.wait(timeout=5.0)
        if self._log_fp is not None:
            with contextlib.suppress(OSError):
                self._log_fp.close()
        shutil.rmtree(self.clone_dir, ignore_errors=True)


def _vm_execute(
    client: SocketSessionClient, payload: dict[str, Any], timeout: float, on_failure: Callable[[], None]
) -> dict[str, Any]:
    """Send one request to a VM's worker; `on_failure` runs when the VM times out or drops the connection."""
    req = dict(payload, timeout=timeout)
    if "text" not in req and req.get("file_path"):
        try:
            req["text"] = Path(req["file_path"]).read_text(encoding="utf-8")
        except OSError as exc:
            return {"ok": False, "error": str(exc)}
    t0 = time.monotonic()
    try:
        return client.rpc(req, timeout=timeout + 10.0)
    except TimeoutError:
        on_failure()
        return {
            "ok": False,
            "status": "timeout",
            "error": f"Firecracker clone timed out after {timeout:.1f}s",
            "wall_ms": round((time.monotonic() - t0) * 1000.0, 2),
        }
    except (ConnectionError, OSError) as exc:
        on_failure()
        return {
            "ok": False,
            "status": "crash",
            "error": f"Firecracker clone failed: {exc}",
            "wall_ms": round((time.monotonic() - t0) * 1000.0, 2),
        }


class _Context(NamedTuple):
    """Where the context snapshot for one `WorkerSpec` lives, and what building it needs."""

    key: str
    dir: Path
    pre_dir: Path
    deps_img: Path | None
    native: bool
    bundle_files: list[tuple[str, Path | bytes]]


class _Builder:
    """A VM restored from `preimport` that has run `init_header`: the source of a context snapshot."""

    def __init__(self, tmp_dir: Path, pre_dir: Path, native: bool) -> None:
        self.tmp_dir = tmp_dir
        self.pre_dir = pre_dir
        self.native = native
        self.api_sock = tmp_dir / "api.sock"
        self.log_fp: Any = None
        self.proc: subprocess.Popen[Any] | None = None
        self.client: SocketSessionClient | None = None
        self.ready_info: dict[str, Any] = {}
        self.timing: dict[str, Any] = {}

    def alive(self) -> bool:
        return self.proc is not None and self.proc.poll() is None

    def kill(self) -> None:
        if self.client is not None:
            self.client.close()
        if self.proc is not None and self.proc.poll() is None:
            self.proc.kill()
            with contextlib.suppress(OSError, subprocess.TimeoutExpired):
                self.proc.wait(timeout=5.0)
        if self.log_fp is not None:
            with contextlib.suppress(OSError):
                self.log_fp.close()
        shutil.rmtree(self.tmp_dir, ignore_errors=True)


class LazyFirecrackerWorker:
    """The worker for a header that has no context snapshot yet.

    The VM that ran `init_header` can answer a regular request while the snapshot is still pending.
    Overlay requests wait to move to a clone so the shared snapshot stays free of candidate text.
    """

    def __init__(self, *, engine: FirecrackerEngine, spec: WorkerSpec, builder: _Builder, ctx: _Context) -> None:
        self.spec = spec
        self.ready_info = builder.ready_info
        self.native = builder.native
        self.startup_s = round(float(builder.timing.get("boot_ms", 0.0)) / 1000.0, 3)
        self._engine = engine
        self._ctx = ctx
        self._builder: _Builder | None = builder
        self._clone: FirecrackerWorker | None = None
        self._lock = threading.Lock()
        self._closed = False
        self._snapshot_started = False
        self._snapshot_failed = False

    def alive(self) -> bool:
        if self._closed:
            return False
        if self._clone is not None:
            return self._clone.alive()
        return self._builder is not None and self._builder.alive()

    def parent_dirty_kib(self) -> int:
        clone, builder = self._clone, self._builder
        if clone is not None:
            return clone.parent_dirty_kib()
        if builder is not None and builder.alive() and builder.proc is not None:
            return _anon_kib(builder.proc.pid)
        return 0

    def execute(self, payload: dict[str, Any], *, timeout: float = 60.0) -> dict[str, Any]:
        if payload.get("overlay") is True and self.may_snapshot():
            self.snapshot_now()
        with self._lock:
            if self._clone is not None:
                return self._clone.execute(payload, timeout=timeout)
            builder = self._builder
            if not self.alive() or builder is None or builder.client is None:
                return {"ok": False, "status": "crash", "error": "Firecracker clone is not running"}
            res = _vm_execute(builder.client, payload, timeout, self.close)
            if not self._snapshot_started and self.alive():
                self._snapshot_started = True
                threading.Thread(target=self._move_to_clone, name="leanboost-fc-snapshot", daemon=True).start()
            return res

    def may_snapshot(self) -> bool:
        """Whether the builder may still write the context's snapshot: it runs, and has not failed to."""
        builder = self._builder
        return not self._closed and not self._snapshot_failed and builder is not None and builder.alive()

    def snapshot_now(self) -> None:
        """Snapshot the builder once its request in progress, if any, ends, so that another worker of this
        context can clone it; nothing if that already happened or failed."""
        self._snapshot_started = True
        self._move_to_clone()

    def _move_to_clone(self) -> None:
        engine = self._engine
        with self._lock:
            builder = self._builder
            if self._closed or self._snapshot_failed or builder is None or not builder.alive():
                return
            try:
                engine._snapshot_lazy(builder, self._ctx)
                clone = FirecrackerWorker(
                    spec=self.spec,
                    fc_bin=engine.firecracker_bin(),
                    snap_dir=self._ctx.dir,
                    clones_root=engine.clones_dir,
                    ready_info=self.ready_info,
                    native=self.native,
                )
            except Exception as exc:  # noqa: BLE001 - the builder still works: keep answering from it
                if self._closed:
                    return  # close() killed the builder mid-snapshot: a shutdown, not a snapshot failure
                self._snapshot_failed = True
                engine._record_snapshot_error(exc)
                with contextlib.suppress(Exception):
                    fc_api(builder.api_sock, "PATCH", "/vm", {"state": "Resumed"})
                return
            self._clone = clone
            self._builder = None
            builder.kill()
            if self._closed:
                clone.close()

    def close(self) -> None:
        self._closed = True
        builder, clone = self._builder, self._clone
        if builder is not None:
            builder.kill()
        if clone is not None:
            clone.close()


class FirecrackerEngine:
    """Snapshot-clone engine over Firecracker + XFS `reflink=1`."""

    name = "firecracker"
    concurrent = False

    def __init__(
        self,
        *,
        work_dir: Path | None = None,
        snaps_dir: Path | None = None,
        fc_bin: Path | None = None,
        kernel_path: Path | None = None,
        vcpu_count: int = DEFAULT_VCPUS,
        mem_size_mib: int = DEFAULT_MEM_MIB,
        max_ctx_snaps: int = DEFAULT_MAX_CTX_SNAPS,
        max_images: int = DEFAULT_MAX_IMAGES,
    ) -> None:
        self.work_dir = (work_dir or DEFAULT_FC_WORK).resolve()
        self.snaps_dir = (snaps_dir or self.work_dir / "snaps").resolve()
        self.images_dir = self.work_dir / "images"
        self.clones_dir = self.work_dir / "clones"
        for d in (self.work_dir, self.snaps_dir, self.images_dir, self.clones_dir):
            d.mkdir(parents=True, exist_ok=True)
        self._fc_bin = fc_bin
        self._kernel_path = kernel_path
        self.vcpu_count = vcpu_count
        self.mem_size_mib = mem_size_mib
        self.max_ctx_snaps = max_ctx_snaps
        self.max_images = max_images
        self._build_lock = threading.Lock()
        self._ctx_locks_guard = threading.Lock()
        self._ctx_locks: dict[str, threading.Lock] = {}
        self._ctx_build_sem = threading.Semaphore(max(1, DEFAULT_FC_MAX_BUILDS))
        # Per context key, the builder that has yet to write the context's snapshot (guarded by its `_ctx_lock`).
        self._building: weakref.WeakValueDictionary[str, LazyFirecrackerWorker] = weakref.WeakValueDictionary()
        self._stats_lock = threading.Lock()
        self._snap_hits = 0
        self._snap_misses = 0
        self._snap_evictions = 0
        self._booting: set[_Builder] = set()
        self._closing = False
        self._image_evictions = 0
        self._snapshot_errors = 0
        self._last_snapshot_error: str | None = None
        self._last_build_timing: dict[str, Any] | None = None
        self._session_bins: dict[Path, Path] = {}
        self._fc_ver_cache: dict[tuple[str, int, int], str] = {}
        self._cpu_sig: str | None = None
        self._sweep_stale_dirs()

    @contextlib.contextmanager
    def _work_lock(self):
        lock_path = self.work_dir / ".fc.lock"
        with lock_path.open("a+") as fp:
            fcntl.flock(fp.fileno(), fcntl.LOCK_EX)
            try:
                yield
            finally:
                fcntl.flock(fp.fileno(), fcntl.LOCK_UN)

    @staticmethod
    def _pid_alive(pid: int) -> bool:
        return pid > 0 and Path(f"/proc/{pid}").exists()

    @staticmethod
    def _sock_listening(sock_path: Path) -> bool:
        if not sock_path.exists():
            return False
        s = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
        s.settimeout(0.2)
        try:
            s.connect(str(sock_path))
            return True
        except OSError:
            return False
        finally:
            s.close()

    def _sweep_stale_dirs(self) -> None:
        """Remove leftover temp snapshot/clone directories left behind by crashed processes."""
        now = time.time()
        with contextlib.suppress(OSError):
            for p in self.snaps_dir.glob(".tmp-*"):
                if not p.is_dir():
                    continue
                parts = p.name.split("-")
                pid_dead = False
                if len(parts) >= 4 and parts[2].isdigit():
                    pid_dead = not self._pid_alive(int(parts[2]))
                age = now - p.stat().st_mtime
                if pid_dead or age > 3600.0:
                    shutil.rmtree(p, ignore_errors=True)
        with contextlib.suppress(OSError):
            for d in self.clones_dir.iterdir():
                if not d.is_dir() or not d.name.startswith(("clone-", "prebuild-", "ctxbuild-")):
                    continue
                api = d / "api.sock"
                if api.exists():
                    if not self._sock_listening(api):
                        shutil.rmtree(d, ignore_errors=True)
                    continue
                parts = d.name.split("-")
                pid_dead = len(parts) >= 3 and parts[1].isdigit() and not self._pid_alive(int(parts[1]))
                age = now - d.stat().st_mtime
                if pid_dead or age > 300.0:
                    shutil.rmtree(d, ignore_errors=True)

    def _fc_version_sig(self, fc_bin: Path) -> str:
        st = fc_bin.stat()
        key = (str(fc_bin), st.st_size, st.st_mtime_ns)
        if hit := self._fc_ver_cache.get(key):
            return hit
        ver = ""
        with contextlib.suppress(OSError, subprocess.SubprocessError):
            res = subprocess.run([str(fc_bin), "--version"], capture_output=True, text=True, timeout=5.0, check=False)
            ver = (res.stdout or res.stderr or "").strip().splitlines()[0] if (res.stdout or res.stderr) else ""
        sig = f"{ver}:{st.st_size}:{st.st_mtime_ns}"
        self._fc_ver_cache[key] = sig
        return sig

    def _cpu_model_sig(self) -> str:
        if self._cpu_sig is not None:
            return self._cpu_sig
        model = os.uname().machine
        with contextlib.suppress(OSError):
            for line in Path("/proc/cpuinfo").read_text(encoding="utf-8", errors="replace").splitlines():
                if line.lower().startswith(("model name", "flags", "features")):
                    model += "|" + line.split(":", 1)[-1].strip()
                    if "flags" in line.lower() or "features" in line.lower():
                        break
        self._cpu_sig = hashlib.sha256(model.encode("utf-8")).hexdigest()[:16]
        return self._cpu_sig

    def context_snapshot_count(self) -> int:
        return sum(1 for p in self.snaps_dir.glob("ctx-*") if p.is_dir())

    def snapshot_stats(self) -> dict[str, Any]:
        with self._stats_lock:
            out: dict[str, Any] = {
                "context_snapshots": self.context_snapshot_count(),
                "max_context_snapshots": self.max_ctx_snaps,
                "hits": self._snap_hits,
                "misses": self._snap_misses,
                "evictions": self._snap_evictions,
                "image_evictions": self._image_evictions,
                "errors": self._snapshot_errors,
            }
            if self._last_snapshot_error is not None:
                out["last_error"] = self._last_snapshot_error
            if self._last_build_timing is not None:
                out["last_build"] = dict(self._last_build_timing)
            return out

    def prune_images(
        self,
        *,
        keep_rootfs: Path | None = None,
        keep_deps: Path | None = None,
        keep_preimport: Path | None = None,
    ) -> dict[str, int]:
        """LRU-evict oldest `preimport-*`, `rootfs-*.ext4`, and `deps-*.ext4` past `self.max_images`,
        along with any `ctx-*` snapshots whose parent `preimport-*` was evicted."""
        removed = {"preimports": 0, "rootfs": 0, "deps": 0, "ctx": 0}
        if self.max_images <= 0:
            return removed

        def _prune_entries(entries: list[tuple[int, Path]], keep_set: set[Path], is_dir: bool) -> int:
            if len(entries) <= self.max_images:
                return 0
            entries.sort(key=lambda item: item[0], reverse=True)
            count = 0
            kept = 0
            for _, p in entries:
                rp = p.resolve()
                if rp in keep_set or kept < self.max_images:
                    kept += 1
                    continue
                if is_dir:
                    shutil.rmtree(p, ignore_errors=True)
                else:
                    p.unlink(missing_ok=True)
                count += 1
            return count

        with self._work_lock():
            # 1. Prune oldest preimport-* snapshots first
            pre_entries: list[tuple[int, Path]] = []
            for p in self.snaps_dir.glob("preimport-*"):
                if p.is_dir():
                    mf = p / "meta.json"
                    with contextlib.suppress(OSError):
                        pre_entries.append(((mf if mf.is_file() else p).stat().st_mtime_ns, p))
            keep_pre = {keep_preimport.resolve()} if keep_preimport else set()
            removed["preimports"] = _prune_entries(pre_entries, keep_pre, is_dir=True)

            # 2. Delete any ctx-* snapshot referencing a preimport-* that no longer exists
            surviving_pre = {p.name for p in self.snaps_dir.glob("preimport-*") if p.is_dir()}
            for ctx_p in self.snaps_dir.glob("ctx-*"):
                if not ctx_p.is_dir():
                    continue
                rf = ctx_p / "ready.json"
                if rf.is_file():
                    with contextlib.suppress(OSError, ValueError):
                        cmeta = json.loads(rf.read_text(encoding="utf-8"))
                        parent_pre = cmeta.get("preimport")
                        if parent_pre and parent_pre not in surviving_pre:
                            shutil.rmtree(ctx_p, ignore_errors=True)
                            removed["ctx"] += 1

            # 3. Protect any rootfs/deps images still referenced by surviving preimport snapshots
            pinned_rootfs: set[Path] = {keep_rootfs.resolve()} if keep_rootfs else set()
            pinned_deps: set[Path] = {keep_deps.resolve()} if keep_deps else set()
            for p in self.snaps_dir.glob("preimport-*"):
                mf = p / "meta.json"
                if mf.is_file():
                    with contextlib.suppress(OSError, ValueError):
                        meta = json.loads(mf.read_text(encoding="utf-8"))
                        if meta.get("rootfs"):
                            pinned_rootfs.add(Path(meta["rootfs"]).resolve())
                        if meta.get("deps"):
                            pinned_deps.add(Path(meta["deps"]).resolve())

            for kind, pattern, pinned in (
                ("rootfs", "rootfs-*.ext4", pinned_rootfs),
                ("deps", "deps-*.ext4", pinned_deps),
            ):
                img_entries: list[tuple[int, Path]] = []
                for p in self.images_dir.glob(pattern):
                    if p.is_file():
                        with contextlib.suppress(OSError):
                            img_entries.append((p.stat().st_mtime_ns, p))
                removed[kind] = _prune_entries(img_entries, pinned, is_dir=False)

        total_evicted = sum(removed.values())
        if total_evicted:
            with self._stats_lock:
                self._image_evictions += total_evicted
                self._snap_evictions += removed["ctx"]
        return removed

    def prune_context_snapshots(self, *, keep: Path | None = None) -> int:
        """LRU-evict oldest `ctx-*` snapshot directories past `self.max_ctx_snaps`, and then while less than
        `DEFAULT_MIN_FREE_PERCENT` of the disk is free (keeps `preimport-*` and `keep`)."""
        if self.max_ctx_snaps <= 0:
            return 0

        def disk_low() -> bool:
            usage = shutil.disk_usage(self.snaps_dir)
            return usage.free * 100 < usage.total * DEFAULT_MIN_FREE_PERCENT

        keep_resolved = keep.resolve() if keep is not None else None
        with self._work_lock():
            snaps: list[tuple[int, Path]] = []
            for p in self.snaps_dir.glob("ctx-*"):
                if not p.is_dir():
                    continue
                stamp_file = p / "ready.json"
                try:
                    mtime_ns = (stamp_file if stamp_file.is_file() else p).stat().st_mtime_ns
                except OSError:
                    continue
                snaps.append((mtime_ns, p))
            snaps.sort(key=lambda item: item[0], reverse=True)
            removed = 0
            surviving: list[Path] = []
            kept = 0
            for _, p in snaps:
                if keep_resolved is not None and p.resolve() == keep_resolved:
                    kept += 1
                    continue
                if kept < self.max_ctx_snaps:
                    kept += 1
                    surviving.append(p)
                    continue
                shutil.rmtree(p, ignore_errors=True)
                removed += 1
            while surviving and disk_low():
                shutil.rmtree(surviving.pop(), ignore_errors=True)  # the oldest
                removed += 1
        if removed:
            with self._stats_lock:
                self._snap_evictions += removed
        return removed

    def firecracker_bin(self) -> Path:
        if self._fc_bin and self._fc_bin.is_file():
            return self._fc_bin
        if env_fc := os.environ.get("LEANBOOST_FC_BIN"):
            return Path(env_fc)
        if which_fc := shutil.which("firecracker"):
            return Path(which_fc)
        arch = os.uname().machine
        cands = sorted(self.work_dir.glob(f"**/firecracker-v*-{arch}"))
        if cands:
            return cands[-1]
        raise RuntimeError(f"firecracker binary not found under {self.work_dir} or PATH")

    def kernel_image(self) -> Path:
        if self._kernel_path and self._kernel_path.is_file():
            return self._kernel_path
        if env_k := os.environ.get("LEANBOOST_FC_KERNEL"):
            return Path(env_k)
        search_roots = [self.work_dir, Path.home() / "fc"]
        for root in search_roots:
            if root.is_dir():
                cands = sorted(root.glob("**/vmlinux*"))
                if cands:
                    return cands[-1]
        raise RuntimeError(f"Firecracker guest kernel (vmlinux*) not found under {self.work_dir} or ~/fc")

    def _find_base_squashfs(self) -> Path | None:
        if env_sq := os.environ.get("LEANBOOST_FC_SQUASHFS"):
            p = Path(env_sq)
            return p if p.is_file() else None
        for root in (self.work_dir, Path.home() / "fc"):
            if root.is_dir():
                cands = sorted(root.glob("*squashfs*"))
                if cands:
                    return cands[-1]
        return None

    def _ensure_rootfs(self, sysroot: Path, session_bin: Path) -> Path:
        base_dir = Path(os.environ["LEANBOOST_FC_BASE_ROOTFS"]) if os.environ.get("LEANBOOST_FC_BASE_ROOTFS") else None
        base_sq = self._find_base_squashfs()
        h = hashlib.sha256(f"rootfs-v2\0{lean_version(sysroot)}\0".encode())
        st = session_bin.stat()
        h.update(f"{session_bin.name}:{st.st_size}:{st.st_mtime_ns}\0".encode())
        h.update(hashlib.sha256(FC_INIT_SCRIPT.encode("utf-8")).digest())
        if base_dir is not None:
            h.update(f"basedir:{base_dir}\0".encode())
        elif base_sq is not None and base_sq.is_file():
            sqst = base_sq.stat()
            h.update(f"squashfs:{base_sq.name}:{sqst.st_size}:{sqst.st_mtime_ns}\0".encode())
        key = h.hexdigest()[:16]
        img = self.images_dir / f"rootfs-{key}.ext4"
        with self._work_lock():
            if img.is_file():
                with contextlib.suppress(OSError):
                    os.utime(img, None)
                return img
            built = build_worker_rootfs(
                img,
                sysroot=sysroot,
                session_bin=session_bin,
                base_rootfs_dir=base_dir,
                base_squashfs=base_sq,
            )
        self.prune_images(keep_rootfs=built)
        return built

    def _deps_key(self, dep_dirs: list[Path], native_preload: str | None) -> str:
        """Fingerprint every `.olean` under `dep_dirs` plus `native_preload` `.so` files."""
        h = hashlib.sha256(b"deps-v2\0")
        for d in dep_dirs:
            h.update(str(d).encode() + b"\0")
            if d.is_dir():
                records: list[tuple[str, int, int]] = []
                d_str = str(d)
                for root_s, dirs, files in os.walk(d_str):
                    dirs.sort()
                    rel_root = os.path.relpath(root_s, d_str)
                    for fn in files:
                        if fn.endswith(".olean"):
                            full = os.path.join(root_s, fn)
                            with contextlib.suppress(OSError):
                                pst = os.stat(full)
                                rel = fn if rel_root == "." else f"{rel_root}/{fn}"
                                records.append((rel, pst.st_size, pst.st_mtime_ns))
                records.sort()
                for rel, sz, mtime_ns in records:
                    h.update(f"{rel}:{sz}:{mtime_ns}\0".encode())
        if native_preload:
            for p_str in native_preload.split(":"):
                p = Path(p_str)
                if p.is_file():
                    pst = p.stat()
                    h.update(f"SO:{p.name}:{pst.st_size}:{pst.st_mtime_ns}\0".encode())
        return h.hexdigest()[:16]

    def _ensure_deps_image(self, spec: WorkerSpec, dep_dirs: list[Path], native_preload: str | None) -> tuple[Path | None, str, bool]:
        if not dep_dirs and not native_preload:
            return None, "nodeps", False
        key = self._deps_key(dep_dirs, native_preload)
        img = self.images_dir / f"deps-{key}.ext4"
        built_new = False
        with self._work_lock():
            if img.is_file():
                with contextlib.suppress(OSError):
                    os.utime(img, None)
            else:
                build_deps_ext4(img, dep_lean_dirs=dep_dirs, native_preload=native_preload)
                built_new = True
        if built_new:
            self.prune_images(keep_deps=img)
        return img, key, bool(native_preload)

    def _ensure_preimport_snapshot(self, rootfs_img: Path, deps_img: Path | None, deps_key: str) -> Path:
        fc_bin = self.firecracker_bin()
        if not fc_bin.is_file():
            raise RuntimeError(f"firecracker binary does not exist: {fc_bin}")
        kernel = self.kernel_image()
        if not kernel.is_file():
            raise RuntimeError(f"Firecracker guest kernel does not exist: {kernel}")

        # Images are identified by inode, not mtime: every cache hit touches them for the LRU, while a
        # rebuilt image is renamed into place under a new inode.
        rst = rootfs_img.stat()
        kst = kernel.stat()
        h = hashlib.sha256(
            f"preimport-v3\0{rootfs_img.name}:{rst.st_ino}:{rst.st_size}\0{deps_key}\0"
            f"{self.vcpu_count}\0{self.mem_size_mib}\0{self._fc_version_sig(fc_bin)}\0"
            f"{kernel.name}:{kst.st_size}:{kst.st_mtime_ns}\0{self._cpu_model_sig()}".encode()
        )
        if deps_img is not None and deps_img.is_file():
            dst = deps_img.stat()
            h.update(f"\0{deps_img.name}:{dst.st_ino}:{dst.st_size}".encode())
        pre_dir = self.snaps_dir / f"preimport-{h.hexdigest()[:16]}"

        with self._work_lock():
            if (pre_dir / "meta.json").is_file() and (pre_dir / "mem").is_file() and (pre_dir / "vmstate").is_file():
                with contextlib.suppress(OSError):
                    os.utime(pre_dir / "meta.json", None)
                return pre_dir

            tmp_build = Path(tempfile.mkdtemp(prefix=f"prebuild-{os.getpid()}-", dir=str(self.clones_dir)))
            tmp_snap = self.snaps_dir / f".tmp-pre-{os.getpid()}-{time.monotonic_ns()}"
            tmp_snap.mkdir(parents=True, exist_ok=True)
            api_sock = tmp_build / "api.sock"
            vsock_uds = tmp_build / "vsock.sock"
            console_path = tmp_build / "console.log"
            log_fp: Any = None
            proc: subprocess.Popen[Any] | None = None
            try:
                log_fp = console_path.open("wb")
                proc = _spawn_pinned(
                    [str(fc_bin), "--api-sock", str(api_sock)],
                    cwd=str(tmp_build),
                    stdin=subprocess.DEVNULL,
                    stdout=log_fp,
                    stderr=subprocess.STDOUT,
                    preexec_fn=_preexec_pdeathsig,
                )
                wait_for_file(api_sock, timeout=10.0)
                fc_api(api_sock, "PUT", "/machine-config", {
                    "vcpu_count": self.vcpu_count,
                    "mem_size_mib": self.mem_size_mib,
                    "smt": False,
                    "track_dirty_pages": True,
                })
                arch = os.uname().machine
                boot_args = ("keep_bootcon " if arch == "aarch64" else "") + "console=ttyS0 reboot=k panic=1 pci=off init=/sbin/fc-init"
                fc_api(api_sock, "PUT", "/boot-source", {
                    "kernel_image_path": str(kernel),
                    "boot_args": boot_args,
                })
                fc_api(api_sock, "PUT", "/drives/rootfs", {
                    "drive_id": "rootfs",
                    "path_on_host": str(rootfs_img),
                    "is_root_device": True,
                    "is_read_only": True,
                })
                if deps_img is not None:
                    fc_api(api_sock, "PUT", "/drives/deps", {
                        "drive_id": "deps",
                        "path_on_host": str(deps_img),
                        "is_root_device": False,
                        "is_read_only": True,
                    })
                fc_api(api_sock, "PUT", "/vsock", {"guest_cid": 3, "uds_path": "vsock.sock"})
                fc_api(api_sock, "PUT", "/actions", {"action_type": "InstanceStart"})

                # Wait until guest worker answers preimport ping over vsock
                client = SocketSessionClient(vsock_uds, vsock_port=DEFAULT_VSOCK_PORT, connect_timeout=60.0, proc=proc)
                try:
                    pong = client.rpc({"op": "ping"}, timeout=15.0)
                    if pong.get("state") != "preimport":
                        raise RuntimeError(f"unexpected preimport worker state: {pong}")
                finally:
                    client.close()
                time.sleep(0.05)

                fc_api(api_sock, "PATCH", "/vm", {"state": "Paused"})
                fc_api(
                    api_sock,
                    "PUT",
                    "/snapshot/create",
                    {
                        "snapshot_type": "Full",
                        "snapshot_path": str(tmp_snap / "vmstate"),
                        "mem_file_path": str(tmp_snap / "mem"),
                    },
                    timeout=180.0,
                )
                _punch_holes(tmp_snap / "mem", fsync=True)
                (tmp_snap / "meta.json").write_text(
                    json.dumps({"rootfs": str(rootfs_img), "deps": str(deps_img) if deps_img else None, "mem_mib": self.mem_size_mib}),
                    encoding="utf-8",
                )
                if pre_dir.exists():
                    shutil.rmtree(tmp_snap, ignore_errors=True)
                else:
                    tmp_snap.rename(pre_dir)
            except Exception:
                shutil.rmtree(tmp_snap, ignore_errors=True)
                raise
            finally:
                if proc is not None and proc.poll() is None:
                    proc.kill()
                    with contextlib.suppress(OSError, subprocess.TimeoutExpired):
                        proc.wait(timeout=5.0)
                if log_fp is not None:
                    with contextlib.suppress(OSError):
                        log_fp.close()
                shutil.rmtree(tmp_build, ignore_errors=True)
        self.prune_images(keep_rootfs=rootfs_img, keep_deps=deps_img, keep_preimport=pre_dir)
        return pre_dir

    def _ctx_lock(self, key: str) -> threading.Lock:
        with self._ctx_locks_guard:
            return self._ctx_locks.setdefault(key, threading.Lock())

    @staticmethod
    def _snapshot_ready(ctx_dir: Path) -> bool:
        return (ctx_dir / "ready.json").is_file() and (ctx_dir / "mem").is_file() and (ctx_dir / "vmstate").is_file()

    def _context_hit(self, ctx: _Context) -> tuple[Path, dict[str, Any], bool] | None:
        if not self._snapshot_ready(ctx.dir):
            return None
        ready_file = ctx.dir / "ready.json"
        with contextlib.suppress(OSError):
            os.utime(ready_file, None)
        with self._stats_lock:
            self._snap_hits += 1
        meta = json.loads(ready_file.read_text(encoding="utf-8"))
        return ctx.dir, meta["ready_info"], bool(meta.get("native", ctx.native))

    def _resolve_context(
        self,
        spec: WorkerSpec,
        bundle_files: list[tuple[str, Path | bytes]] | None,
        bundle_digest: str,
        dep_dirs: list[Path] | None,
        native_preload: str | None,
    ) -> _Context:
        """Find or build the images and the pre-import snapshot for `spec`, and key its context snapshot."""
        with self._build_lock:
            session_bin = self._session_bins.get(spec.sysroot)
            if session_bin is None:
                session_bin = self._session_bins[spec.sysroot] = ensure_session_binary(sysroot=spec.sysroot)

            if dep_dirs is None and bundle_files is None:
                # Local Firecracker invocation: stream only the transitive local cone from `root_build`
                root_build = (spec.project_dir / ".lake/build/lib/lean").resolve() if spec.project_dir else None
                dep_dirs = []
                bundle_files = []
                for lp_str in spec.lean_path:
                    lp = Path(lp_str).resolve()
                    if root_build and lp == root_build and lp.is_dir():
                        bundle_files.extend(_collect_local_cone(lp, spec.project_dir, spec.header_src))
                    elif lp.is_dir():
                        dep_dirs.append(lp)
                full_lp = ":".join([*spec.lean_path, str(spec.sysroot / "lib/lean")])
                native_preload = discover_native_preload(project_dir=spec.project_dir, lean_path=full_lp)

            if not bundle_digest and bundle_files:
                bh = hashlib.sha256()
                for rel, src in sorted(bundle_files, key=lambda it: it[0]):
                    if isinstance(src, (bytes, bytearray)):
                        bh.update(f"{rel}:{len(src)}:".encode() + hashlib.sha256(src).digest())
                    else:
                        st = Path(src).stat()
                        bh.update(f"{rel}:{st.st_size}:{st.st_mtime_ns}\0".encode())
                bundle_digest = bh.hexdigest()[:16]

            rootfs_img = self._ensure_rootfs(spec.sysroot, session_bin)
            deps_img, deps_key, native = self._ensure_deps_image(spec, dep_dirs or [], native_preload)
            pre_dir = self._ensure_preimport_snapshot(rootfs_img, deps_img, deps_key)

        pre_meta_bytes = b""
        with contextlib.suppress(OSError):
            pre_meta_bytes = (pre_dir / "meta.json").read_bytes()
        ctx_key = hashlib.sha256(
            f"ctx-v2\0{pre_dir.name}\0{hashlib.sha256(pre_meta_bytes).hexdigest()[:16]}\0{bundle_digest}\0{spec.header_src}\0"
            f"{json.dumps(spec.lean_options, sort_keys=True)}".encode()
        ).hexdigest()[:16]
        return _Context(ctx_key, self.snaps_dir / f"ctx-{ctx_key}", pre_dir, deps_img, native, list(bundle_files or []))

    def _boot_builder(self, spec: WorkerSpec, ctx: _Context) -> _Builder:
        """Restore `preimport` with dirty-page tracking, upload the project bundle and run `init_header`."""
        fc_bin = self.firecracker_bin()
        if not fc_bin.is_file():
            raise RuntimeError(f"firecracker binary does not exist: {fc_bin}")
        t0 = time.monotonic()
        tmp_dir = Path(tempfile.mkdtemp(prefix=f"ctxbuild-{os.getpid()}-", dir=str(self.clones_dir)))
        b = _Builder(tmp_dir, ctx.pre_dir, ctx.native)
        self._booting.add(b)
        try:
            if self._closing:
                raise RuntimeError("the engine is shutting down")
            b.log_fp = (tmp_dir / "fc.log").open("wb")
            b.proc = _spawn_pinned(
                [str(fc_bin), "--api-sock", str(b.api_sock)],
                cwd=str(tmp_dir),
                stdin=subprocess.DEVNULL,
                stdout=b.log_fp,
                stderr=subprocess.STDOUT,
                preexec_fn=_preexec_pdeathsig,
            )
            if self._closing:  # `interrupt` may have looked just before there was a process to kill
                raise RuntimeError("the engine is shutting down")
            wait_for_file(b.api_sock, timeout=10.0)
            fc_api(
                b.api_sock,
                "PUT",
                "/snapshot/load",
                {
                    "snapshot_path": str(ctx.pre_dir / "vmstate"),
                    "mem_backend": {"backend_type": "File", "backend_path": str(ctx.pre_dir / "mem")},
                    "track_dirty_pages": True,
                    "resume_vm": True,
                },
                timeout=30.0,
            )
            b.client = SocketSessionClient(tmp_dir / "vsock.sock", vsock_port=DEFAULT_VSOCK_PORT, proc=b.proc)
            t_up0 = time.monotonic()
            if ctx.bundle_files:
                up = b.client.upload_bundle("/mnt/project/lib/lean", ctx.bundle_files, timeout=180.0)
                if not up.get("ok"):
                    raise RuntimeError(f"guest bundle upload failed: {up}")
            upload_ms = round((time.monotonic() - t_up0) * 1000.0, 2)
            guest_lp = ["/mnt/project/lib/lean"]
            if ctx.deps_img is not None:
                guest_lp.append("/mnt/deps/lib/lean")
            t_init0 = time.monotonic()
            b.ready_info = b.client.rpc(
                {
                    "op": "init_header",
                    "lean_path": guest_lp,
                    "header_src": spec.header_src,
                    "file_name": spec.init_rel_path,
                    "module_name": spec.module_name,
                    "package_name": spec.package_name,
                    "lean_options": spec.lean_options,
                },
                timeout=300.0,
            )
            init_ms = round((time.monotonic() - t_init0) * 1000.0, 2)
            if not b.ready_info.get("ready"):
                raise RuntimeError(f"guest init_header failed: {b.ready_info}")
            b.timing = {
                "upload_ms": upload_ms,
                "init_ms": init_ms,
                "boot_ms": round((time.monotonic() - t0) * 1000.0, 2),
            }
            return b
        except BaseException:
            b.kill()
            raise
        finally:
            self._booting.discard(b)

    def interrupt(self) -> None:
        """Kill the VMs that are still loading imports, which can take minutes, and start no more: the engine is
        shutting down, and closing the pool waits for the starts in progress."""
        self._closing = True
        for b in list(self._booting):
            if b.proc is not None and b.proc.poll() is None:
                b.proc.kill()

    def _snapshot_builder(self, b: _Builder, ctx_dir: Path) -> None:
        """Publish `b`'s memory as `ctx_dir`: its `Diff` merged onto a reflink copy of `preimport/mem`.

        The caller holds the context lock and a build slot, and kills `b` afterwards."""
        if b.client is not None:
            b.client.close()
        time.sleep(0.05)
        tmp_ctx = self.snaps_dir / f".tmp-ctx-{os.getpid()}-{time.monotonic_ns()}"
        tmp_ctx.mkdir(parents=True, exist_ok=True)
        try:
            t_diff0 = time.monotonic()
            fc_api(b.api_sock, "PATCH", "/vm", {"state": "Paused"})
            diff_mem = tmp_ctx / "diff.mem"
            fc_api(
                b.api_sock,
                "PUT",
                "/snapshot/create",
                {
                    "snapshot_type": "Diff",
                    "snapshot_path": str(tmp_ctx / "vmstate"),
                    "mem_file_path": str(diff_mem),
                },
                timeout=180.0,
            )
            diff_ms = round((time.monotonic() - t_diff0) * 1000.0, 2)

            t_ref0 = time.monotonic()
            target_mem = tmp_ctx / "mem"
            cp_res = subprocess.run(
                ["cp", "--reflink=auto", "--sparse=always", str(b.pre_dir / "mem"), str(target_mem)],
                capture_output=True,
                text=True,
                check=False,
            )
            if cp_res.returncode != 0:
                shutil.copyfile(b.pre_dir / "mem", target_mem)
            reflink_ms = round((time.monotonic() - t_ref0) * 1000.0, 2)

            # preimport/mem is already hole-punched and merge_diff_sparse copies only SEEK_DATA extents,
            # so avoid scanning all 5 GiB of target_mem again with `fallocate -d`.
            merge_stats = merge_diff_sparse(target_mem, diff_mem)
            diff_mem.unlink(missing_ok=True)
            snapshot_ms = round((time.monotonic() - t_diff0) * 1000.0, 2)
            timing = {
                **b.timing,
                "diff_ms": diff_ms,
                "reflink_ms": reflink_ms,
                "merge_ms": merge_stats["merge_ms"],
                "dirty_mib": merge_stats["dirty_mib"],
                "snapshot_ms": snapshot_ms,
                "total_ms": round(float(b.timing.get("boot_ms", 0.0)) + snapshot_ms, 2),
            }
            (tmp_ctx / "ready.json").write_text(
                json.dumps(
                    {
                        "preimport": b.pre_dir.name,
                        "ready_info": b.ready_info,
                        "native": b.native,
                        "merge": merge_stats,
                        "timing": timing,
                    },
                    indent=2,
                ),
                encoding="utf-8",
            )
            if ctx_dir.exists():
                shutil.rmtree(tmp_ctx, ignore_errors=True)
            else:
                tmp_ctx.rename(ctx_dir)
        except BaseException:
            shutil.rmtree(tmp_ctx, ignore_errors=True)
            raise
        with self._stats_lock:
            self._snap_misses += 1
            self._last_build_timing = timing
        with self._build_lock:
            self.prune_context_snapshots(keep=ctx_dir)

    def _snapshot_lazy(self, b: _Builder, ctx: _Context) -> None:
        """Snapshot a builder that has been answering requests, unless another builder already wrote `ctx`."""
        with self._ctx_lock(ctx.key):
            if self._snapshot_ready(ctx.dir):
                return
            with self._ctx_build_sem:
                self._snapshot_builder(b, ctx.dir)

    def _record_snapshot_error(self, exc: BaseException) -> None:
        with self._stats_lock:
            self._snapshot_errors += 1
            self._last_snapshot_error = f"{type(exc).__name__}: {exc}"[:500]

    def ensure_context_snapshot(
        self,
        spec: WorkerSpec,
        *,
        bundle_files: list[tuple[str, Path | bytes]] | None = None,
        bundle_digest: str = "",
        dep_dirs: list[Path] | None = None,
        native_preload: str | None = None,
    ) -> tuple[Path, dict[str, Any], bool]:
        """Ensure an XFS-reflinked context snapshot for `spec` exists, building it via `Diff` on miss."""
        ctx = self._resolve_context(spec, bundle_files, bundle_digest, dep_dirs, native_preload)
        with self._ctx_lock(ctx.key):
            if (hit := self._context_hit(ctx)) is not None:
                return hit
            with self._ctx_build_sem:
                if (hit := self._context_hit(ctx)) is not None:
                    return hit
                b = self._boot_builder(spec, ctx)
                try:
                    self._snapshot_builder(b, ctx.dir)
                finally:
                    b.kill()
                return ctx.dir, b.ready_info, ctx.native

    def start(
        self,
        spec: WorkerSpec,
        *,
        bundle_files: list[tuple[str, Path | bytes]] | None = None,
        bundle_digest: str = "",
        dep_dirs: list[Path] | None = None,
        native_preload: str | None = None,
    ) -> FirecrackerWorker | LazyFirecrackerWorker:
        """A clone of `spec`'s context snapshot; on a miss, the VM that builds it (`LazyFirecrackerWorker`).

        While another start's builder for the context may still write the snapshot, this start has it write
        the snapshot now and clones that, rather than boot a second builder."""
        for attempt in range(2):
            ctx = self._resolve_context(spec, bundle_files, bundle_digest, dep_dirs, native_preload)
            while True:
                with self._ctx_lock(ctx.key):
                    hit = self._context_hit(ctx)
                    if hit is not None:
                        break
                    building = self._building.get(ctx.key)
                    if building is None or not building.may_snapshot():
                        with self._ctx_build_sem:
                            hit = self._context_hit(ctx)
                            if hit is not None:
                                break
                            builder = self._boot_builder(spec, ctx)
                            lazy = LazyFirecrackerWorker(engine=self, spec=spec, builder=builder, ctx=ctx)
                            self._building[ctx.key] = lazy
                            return lazy
                # Outside the context lock, which the snapshot takes. Afterwards the snapshot is there, or
                # `building` may no longer write it, so the loop ends.
                building.snapshot_now()
            snap_dir, ready_info, native = hit
            try:
                return FirecrackerWorker(
                    spec=spec,
                    fc_bin=self.firecracker_bin(),
                    snap_dir=snap_dir,
                    clones_root=self.clones_dir,
                    ready_info=ready_info,
                    native=native,
                )
            except (RuntimeError, ConnectionError, OSError):
                if attempt == 0 and snap_dir.is_dir():
                    # Snapshot may be corrupt or incompatible after an upgrade; drop it and rebuild once.
                    with self._work_lock():
                        shutil.rmtree(snap_dir, ignore_errors=True)
                    continue
                raise
        raise RuntimeError("failed to start FirecrackerWorker")
