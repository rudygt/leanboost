"""SSH-tunneled `RemoteEngine` (`LEANBOOST_ENGINE=remote`) and `leanboost-session remote` CLI.

Connects to a remote `leanboost.remote_server` Unix domain socket over OpenSSH local socket forwarding
(`ssh -N -L local.sock:remote.sock <target>`), exposing zero TCP ports on the remote machine. Also
accepts `LEANBOOST_REMOTE=unix:///path/to/server.sock` for pre-forwarded or local shared sockets.
"""

from __future__ import annotations

import argparse
import base64
import contextlib
import hashlib
import http.client
import io
import json
import os
import shlex
import shutil
import socket
import struct
import subprocess
import sys
import tarfile
import tempfile
import threading
import time
import zlib
from pathlib import Path
from typing import Any

from . import artifacts, progress
from .config import config_path, setting
from .engine import WorkerSpec
from .firecracker_engine import UnixHTTPConnection
from .header import scan_header
from .remote_server import OVERLAY_EXECUTE_PATH, extract_snippet_header
from .session import BUILD_ID, _resolve_root, read_lakefile
from .toolchain import CACHE_ROOT, dependency_dirs, file_imports, lean_version

_HASH_CACHE_LOCK = threading.Lock()
_FILE_SHA_CACHE: dict[tuple[int, int, int, int], str] = {}
_SOURCE_IMPORTS_CACHE: dict[tuple[str, int, int], tuple[str, ...]] = {}


# Run with `python3 -` on the server by `remote stop` when its socket is not forwarded. It signals the PID in
# `remote.pid` only if that process is still the server: after a crash or reboot the PID may be another process.
REMOTE_STOP_SCRIPT = (
    "import http.client,json,os,signal,socket,sys,time\n"
    "from pathlib import Path\n"
    "sdir=Path(os.environ.get('LEANBOOST_REMOTE_DIR') or Path.home()/'.cache/leanboost/remote')\n"
    "sock=sdir/'server.sock'\n"
    "if sock.exists():\n"
    "  class U(http.client.HTTPConnection):\n"
    "    def connect(self): s=socket.socket(socket.AF_UNIX,socket.SOCK_STREAM); s.settimeout(5); s.connect(str(sock)); self.sock=s\n"
    "  try:\n"
    "    c=U('localhost'); hdrs={'Content-Type':'application/json'}\n"
    "    tok=os.environ.get('LEANBOOST_REMOTE_TOKEN') or os.environ.get('LEAN_SERVER_API_KEY')\n"
    "    if tok: hdrs['Authorization']=f'Bearer {tok.strip()}'\n"
    "    c.request('POST','/api/v1/quit',body=b'{}',headers=hdrs); c.getresponse().read()\n"
    "  except Exception: pass\n"
    "stopped=True\n"
    "pidf=sdir/'remote.pid'\n"
    "if pidf.is_file():\n"
    "  try:\n"
    "    pid=int(pidf.read_text().strip())\n"
    "    cmd=Path(f'/proc/{pid}/cmdline').read_bytes().split(bytes(1))\n"
    "    if b'leanboost.remote_server' in cmd and b'serve' in cmd:\n"
    "      def gone(seconds):\n"
    "        end=time.monotonic()+seconds\n"
    "        while time.monotonic()<end:\n"
    "          try: state=Path(f'/proc/{pid}/stat').read_text().rsplit(')',1)[1].split()[0]\n"
    "          except OSError: return True\n"
    "          if state=='Z': return True\n"
    "          time.sleep(0.05)\n"
    "        return False\n"
    "      stopped=gone(5)\n"
    "      for sig in (signal.SIGTERM, signal.SIGKILL):\n"
    "        if not stopped: os.kill(pid, sig); stopped=gone(3)\n"
    "  except ProcessLookupError: pass\n"
    "  except Exception: pass\n"
    "print(json.dumps({'ok':stopped,'stopped':stopped}))\n"
    "sys.exit(0 if stopped else 'the server is still running')\n"
)


def _sha256_file_cached(path: Path) -> str:
    st = path.stat()
    key = (st.st_dev, st.st_ino, st.st_mtime_ns, st.st_size)
    with _HASH_CACHE_LOCK:
        hit = _FILE_SHA_CACHE.get(key)
    if hit is not None:
        return hit
    h = hashlib.sha256()
    with path.open("rb") as fp:
        while chunk := fp.read(1 << 18):
            h.update(chunk)
    digest = h.hexdigest()
    with _HASH_CACHE_LOCK:
        if len(_FILE_SHA_CACHE) > 65536:
            _FILE_SHA_CACHE.clear()
        _FILE_SHA_CACHE[key] = digest
    return digest


def _cached_file_imports(source: Path) -> tuple[str, ...]:
    st = source.stat()
    key = (str(source), st.st_mtime_ns, st.st_size)
    with _HASH_CACHE_LOCK:
        hit = _SOURCE_IMPORTS_CACHE.get(key)
    if hit is not None:
        return hit
    imps = file_imports(source)
    with _HASH_CACHE_LOCK:
        if len(_SOURCE_IMPORTS_CACHE) > 65536:
            _SOURCE_IMPORTS_CACHE.clear()
        _SOURCE_IMPORTS_CACHE[key] = imps
    return imps


def _package_tar_gz() -> bytes:
    """Pack `src/leanboost` sources (`.py`, `.lean`, `.c`) into an in-memory `.tar.gz` for SSH bootstrap."""
    pkg_dir = Path(__file__).resolve().parent
    buf = io.BytesIO()
    with tarfile.open(fileobj=buf, mode="w:gz") as tf:
        for p in sorted(pkg_dir.rglob("*")):
            if p.is_file() and p.suffix in (".py", ".lean", ".c") and "__pycache__" not in p.parts:
                arc = "leanboost/" + p.relative_to(pkg_dir).as_posix()
                ti = tarfile.TarInfo(arc)
                data = p.read_bytes()
                ti.size = len(data)
                ti.mode = 0o644
                tf.addfile(ti, io.BytesIO(data))
    return buf.getvalue()


def _ssh_base_cmd(ssh_override: str | None = None) -> list[str]:
    raw = ssh_override or setting("LEANBOOST_REMOTE_SSH") or "ssh"
    return shlex.split(raw)


_REMOTE_BOOTSTRAP_PY = """\
import base64, io, json, os, subprocess, sys, tarfile
from pathlib import Path

build_id, engine_mode, b64_tar = sys.argv[1], sys.argv[2], sys.stdin.read().strip()
home = Path.home()
elan_bin = home / ".elan" / "bin"
if elan_bin.is_dir():
    os.environ["PATH"] = f"{elan_bin}:{os.environ.get('PATH', '')}"
tmp_dir = home / "tmp"
if tmp_dir.is_dir():
    os.environ.setdefault("TMPDIR", str(tmp_dir))

cache = Path(os.environ.get("LEANBOOST_CACHE") or (home / ".cache" / "leanboost"))
pkg_root = cache / "remote-pkg" / build_id
ready = pkg_root / ".ready"
if not ready.is_file():
    if not b64_tar:
        print(json.dumps({"ok": False, "need_pkg": True}))
        sys.exit(0)
    tmp_pkg = cache / "remote-pkg" / f".tmp-{build_id}-{os.getpid()}"
    tmp_pkg.mkdir(parents=True, exist_ok=True)
    with tarfile.open(fileobj=io.BytesIO(base64.b64decode(b64_tar)), mode="r:gz") as tf:
        tf.extractall(tmp_pkg)
    (tmp_pkg / ".ready").write_text("ok\\n")
    if not pkg_root.exists():
        tmp_pkg.rename(pkg_root)

sys.path.insert(0, str(pkg_root))
from leanboost.remote_server import _remote_http, ensure_remote_daemon, DEFAULT_REMOTE_DIR

try:
    sock = ensure_remote_daemon(DEFAULT_REMOTE_DIR, engine_mode=engine_mode)
    health = _remote_http(sock, "GET", "/health", timeout=5.0)
except Exception as exc:
    print(json.dumps({"ok": False, "error": f"{type(exc).__name__}: {exc}"}))
    sys.exit(0)
print(json.dumps({"ok": True, "sock": str(sock), "build": build_id, "health": health}))
"""


def _end_with_this_process(pid: int) -> subprocess.Popen[bytes] | None:
    """Stop the child `pid` when this process ends, also when it is killed. A shell waits on a pipe that only this
    process holds open. Left behind, an SSH tunnel would keep its connection and hold the project's directory in use.

    To call it off, kill the shell before `pid` is reaped."""
    try:
        return subprocess.Popen(["/bin/sh", "-c", 'read -r _; kill "$1"', "sh", str(pid)], cwd="/", stdin=subprocess.PIPE,
                                stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    except OSError:  # the tunnel works without it
        return None


class RemoteTransport:
    """Persistent HTTP/1.1 client over a direct or SSH-forwarded Unix domain socket."""

    def __init__(
        self,
        target: str,
        *,
        ssh_cmd: str | None = None,
        remote_engine_mode: str = "auto",
    ) -> None:
        self.target = target.strip()
        self.ssh_cmd = ssh_cmd
        self.remote_engine_mode = remote_engine_mode
        self._lock = threading.Lock()
        self._local_sock: Path | None = None
        self._remote_sock_str: str | None = None
        self._tunnel_dir: Path | None = None
        self._ssh_proc: subprocess.Popen[bytes] | None = None
        self._tunnel_guard: subprocess.Popen[bytes] | None = None
        self._closed = False
        self.remote_health: dict[str, Any] = {}  # the daemon's `/health`, as the last bootstrap read it

    @property
    def is_direct_unix(self) -> bool:
        return self.target.startswith(("unix://", "/"))

    @property
    def ssh_host(self) -> str:
        host, _ = self._ssh_host_port()
        return host

    def _ssh_host_port(self) -> tuple[str, int | None]:
        raw = self.target
        if raw.startswith("ssh://"):
            body = raw[6:].rstrip("/")
            if ":" in body:
                host_part, port_str = body.rsplit(":", 1)
                if port_str.isdigit():
                    return host_part, int(port_str)
            return body, None
        return raw, None

    def _ssh_cmd_prefix(self) -> list[str]:
        base = _ssh_base_cmd(self.ssh_cmd)
        _, port = self._ssh_host_port()
        if port is not None:
            base = [*base, "-p", str(port)]
        return base

    def _ensure_remote_deployed(self) -> str:
        base = self._ssh_cmd_prefix()
        host = self.ssh_host
        # First probe without uploading tarball in case BUILD_ID is already deployed
        # The script travels as a base64 argument, so stdin stays free for the package tarball.
        script_b64 = base64.b64encode(_REMOTE_BOOTSTRAP_PY.encode("utf-8")).decode("ascii")
        loader = "import sys,base64;exec(base64.b64decode(sys.argv[3]))"
        remote_cmd = shlex.join(["python3", "-c", loader, BUILD_ID, self.remote_engine_mode, script_b64])
        progress.note(f"remote {host}: connecting over SSH")
        for send_tar in (False, True):
            if send_tar:
                progress.note(f"remote {host}: deploying leanboost {BUILD_ID} and starting its server")
            payload = base64.b64encode(_package_tar_gz()).decode("ascii") if send_tar else ""
            proc = subprocess.run(
                [*base, "-o", "BatchMode=yes", host, remote_cmd],
                input=payload,
                text=True,
                capture_output=True,
                timeout=90.0,
                check=False,
            )
            if proc.returncode != 0:
                err = (proc.stderr or proc.stdout).strip()[-800:]
                raise RuntimeError(f"SSH connection to {host!r} failed ({proc.returncode}): {err}")
            lines = [ln.strip() for ln in proc.stdout.splitlines() if ln.strip().startswith("{")]
            if not lines:
                raise RuntimeError(f"unexpected remote bootstrap output from {host!r}: {proc.stdout!r}")
            info = json.loads(lines[-1])
            if info.get("need_pkg") and not send_tar:
                continue
            if not info.get("ok"):
                raise RuntimeError(f"remote daemon bootstrap failed on {host!r}: {info.get('error') or info}")
            self.remote_health = info.get("health") if isinstance(info.get("health"), dict) else {}
            return str(info["sock"])
        raise RuntimeError(f"failed to deploy leanboost {BUILD_ID} to {host!r}")

    def ensure_connected(self) -> Path:
        if self.is_direct_unix:
            p = Path(self.target[7:] if self.target.startswith("unix://") else self.target)
            if not p.exists():
                raise RuntimeError(f"remote unix socket does not exist: {p}")
            return p

        with self._lock:
            if (
                self._local_sock is not None
                and self._local_sock.exists()
                and self._ssh_proc is not None
                and self._ssh_proc.poll() is None
            ):
                return self._local_sock

            self._stop_tunnel_locked()
            remote_sock = self._ensure_remote_deployed()
            self._remote_sock_str = remote_sock
            tdir = Path(tempfile.mkdtemp(prefix="leanboost-ssh-"))
            os.chmod(tdir, 0o700)
            local_sock = tdir / "remote.sock"
            base = self._ssh_cmd_prefix()
            cmd = [
                *base,
                "-N",
                "-o",
                "BatchMode=yes",
                "-o",
                "ExitOnForwardFailure=yes",
                "-o",
                "StreamLocalBindUnlink=yes",
                "-o",
                "ServerAliveInterval=15",
                "-o",
                "ServerAliveCountMax=3",
                "-L",
                f"{local_sock}:{remote_sock}",
                self.ssh_host,
            ]
            proc = subprocess.Popen(
                cmd,
                stdin=subprocess.DEVNULL,
                stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT,
            )
            self._tunnel_guard = _end_with_this_process(proc.pid)
            deadline = time.monotonic() + 20.0
            while time.monotonic() < deadline:
                if proc.poll() is not None:
                    self._stop_guard()
                    out = proc.stdout.read().decode("utf-8", "replace") if proc.stdout else ""
                    if proc.stdout:
                        proc.stdout.close()
                    shutil.rmtree(tdir, ignore_errors=True)
                    raise RuntimeError(f"SSH socket forward to {self.ssh_host!r} exited ({proc.returncode}): {out.strip()}")
                if local_sock.exists():
                    with contextlib.suppress(OSError, ValueError, http.client.HTTPException):
                        conn = UnixHTTPConnection(local_sock, timeout=3.0)
                        try:
                            hdrs = {"Accept": "application/json"}
                            if tok := (os.environ.get("LEANBOOST_REMOTE_TOKEN") or os.environ.get("LEAN_SERVER_API_KEY")):
                                hdrs["Authorization"] = f"Bearer {tok.strip()}"
                            conn.request("GET", "/health", headers=hdrs)
                            resp = conn.getresponse()
                            data = json.loads(resp.read().decode("utf-8"))
                            if data.get("ok"):
                                self._tunnel_dir = tdir
                                self._local_sock = local_sock
                                self._ssh_proc = proc
                                return local_sock
                        finally:
                            conn.close()
                time.sleep(0.03)
            self._stop_guard()
            proc.kill()
            proc.wait()
            shutil.rmtree(tdir, ignore_errors=True)
            raise RuntimeError(f"SSH socket forward to {self.ssh_host!r} timed out waiting for /health")

    def request_json(
        self,
        method: str,
        path: str,
        body: dict[str, Any] | None = None,
        *,
        timeout: float = 60.0,
    ) -> tuple[int, dict[str, Any]]:
        raw = json.dumps(body, ensure_ascii=False).encode("utf-8") if body is not None else None
        return self.request_raw(method, path, raw, content_type="application/json" if raw is not None else None, timeout=timeout)

    def request_raw(
        self,
        method: str,
        path: str,
        raw: bytes | None = None,
        *,
        content_type: str | None = None,
        timeout: float = 60.0,
    ) -> tuple[int, dict[str, Any]]:
        status, data = self._request(method, path, raw, content_type=content_type, timeout=timeout)
        return status, json.loads(data.decode("utf-8"))

    def request_bytes(self, method: str, path: str, body: dict[str, Any], *, timeout: float = 60.0) -> tuple[int, bytes]:
        """A JSON request whose reply is not JSON."""
        return self._request(method, path, json.dumps(body).encode("utf-8"), content_type="application/json", timeout=timeout)

    def send_bytes(self, path: str, data: bytes, *, timeout: float = 60.0) -> tuple[int, bytes]:
        return self._request("POST", path, data, content_type="application/octet-stream", timeout=timeout)

    def _request(
        self, method: str, path: str, raw: bytes | None, *, content_type: str | None, timeout: float
    ) -> tuple[int, bytes]:
        last_exc: Exception | None = None
        for attempt in range(2):
            sock_path = self.ensure_connected()
            conn = UnixHTTPConnection(sock_path, timeout=timeout)
            headers: dict[str, str] = {"Accept": "application/json"}
            if content_type:
                headers["Content-Type"] = content_type
            if tok := (os.environ.get("LEANBOOST_REMOTE_TOKEN") or os.environ.get("LEAN_SERVER_API_KEY")):
                headers["Authorization"] = f"Bearer {tok.strip()}"
            try:
                conn.request(method, path, body=raw, headers=headers)
                resp = conn.getresponse()
                return resp.status, resp.read()
            except TimeoutError:
                # Never retry or tear down the shared SSH tunnel on a slow request timeout.
                raise
            except (ConnectionError, FileNotFoundError, EOFError, http.client.HTTPException) as exc:
                last_exc = exc
                if not self.is_direct_unix and attempt == 0:
                    with self._lock:
                        self._stop_tunnel_locked()
                    continue
                raise
            finally:
                conn.close()
        raise ConnectionError(f"remote request {method} {path} failed: {last_exc}")

    def _stop_guard(self) -> None:
        if self._tunnel_guard is not None:
            self._tunnel_guard.kill()
            self._tunnel_guard.wait()
            if self._tunnel_guard.stdin:
                self._tunnel_guard.stdin.close()
            self._tunnel_guard = None

    def _stop_tunnel_locked(self) -> None:
        self._stop_guard()  # first: it knows the tunnel by a process id that is free once the tunnel is gone
        if self._ssh_proc is not None:
            if self._ssh_proc.poll() is None:
                self._ssh_proc.terminate()
                with contextlib.suppress(subprocess.TimeoutExpired):
                    self._ssh_proc.wait(timeout=3.0)
                if self._ssh_proc.poll() is None:
                    self._ssh_proc.kill()
                    self._ssh_proc.wait()
            if self._ssh_proc.stdout:
                with contextlib.suppress(OSError):
                    self._ssh_proc.stdout.close()
            self._ssh_proc = None
        if self._tunnel_dir is not None:
            shutil.rmtree(self._tunnel_dir, ignore_errors=True)
            self._tunnel_dir = None
        self._local_sock = None

    def close(self) -> None:
        self._closed = True
        with self._lock:
            self._stop_tunnel_locked()


def _project_src_roots(project_dir: Path | None) -> list[Path]:
    if project_dir is None:
        return []
    roots = [project_dir]
    with contextlib.suppress(Exception):
        lf = read_lakefile(project_dir)
        if pkg_src := lf.get("srcDir"):
            p = (project_dir / str(pkg_src)).resolve()
            if p.is_dir() and p not in roots:
                roots.append(p)
        for lib in lf.get("lean_lib") or []:
            if lsrc := lib.get("srcDir"):
                p = (project_dir / str(lsrc)).resolve()
                if p.is_dir() and p not in roots:
                    roots.append(p)
    return roots


def collect_project_cone(spec: WorkerSpec) -> tuple[str, dict[str, Any] | None, list[tuple[str, Path, str]]]:
    """Return `(toolchain_str, lake_manifest, [(rel_path, local_path, sha256), ...])` for `spec`.

    Pinned git dependencies in `lake-manifest.json` are excluded from the uploaded `.olean` cone (the
    remote server resolves them from its shared manifest store); only local checkout and `path`-dependency
    `.olean*` artifacts reachable from `spec.header_src` are synced.
    """
    toolchain = ""
    lake_manifest: dict[str, Any] | None = None
    git_dep_lib_dirs: set[Path] = set()

    if spec.project_dir is not None:
        tc_file = spec.project_dir / "lean-toolchain"
        if tc_file.is_file():
            toolchain = tc_file.read_text(encoding="utf-8").strip()
        man_file = spec.project_dir / "lake-manifest.json"
        if man_file.is_file():
            with contextlib.suppress(OSError, ValueError):
                lake_manifest = json.loads(man_file.read_text(encoding="utf-8"))
                git_names = {
                    str(p.get("name"))
                    for p in (lake_manifest.get("packages") or [])
                    if p.get("type") != "path"
                }
                for name, d in dependency_dirs(spec.project_dir):
                    if name in git_names:
                        lib_d = (d / ".lake" / "build" / "lib" / "lean").resolve()
                        git_dep_lib_dirs.add(lib_d)

    if not toolchain and (spec.sysroot / "bin" / "lean").is_file():
        toolchain = f"leanprover/lean4:v{lean_version(spec.sysroot)}"

    local_lib_dirs: list[Path] = []
    sys_lib = (spec.sysroot / "lib" / "lean").resolve()
    for lp_str in spec.lean_path:
        lp = Path(lp_str).resolve()
        if lp.is_dir() and lp != sys_lib and lp not in git_dep_lib_dirs:
            local_lib_dirs.append(lp)

    if not local_lib_dirs:
        return toolchain, lake_manifest, []

    src_roots = _project_src_roots(spec.project_dir)
    for lp in local_lib_dirs:
        # Also include parent checkout of any local `path` dependency (`<pkg>/.lake/build/lib/lean` -> `<pkg>`)
        if lp.parts[-4:] == (".lake", "build", "lib", "lean"):
            dep_root = lp.parents[3]
            for r in _project_src_roots(dep_root):
                if r not in src_roots:
                    src_roots.append(r)

    _, _, root_imports = extract_snippet_header(spec.header_src)
    visited: set[str] = set()
    queue = list(root_imports)
    local_modules: list[tuple[str, Path, Path]] = []  # (mod, lib_dir, olean_path)

    while queue:
        mod = queue.pop()
        if mod in visited:
            continue
        visited.add(mod)
        rel_olean = Path(*mod.split(".")).with_suffix(".olean")
        found_olean: tuple[Path, Path] | None = None
        for lib_d in local_lib_dirs:
            cand = lib_d / rel_olean
            if cand.is_file():
                found_olean = (lib_d, cand)
                break
        if found_olean is None:
            continue
        local_modules.append((mod, found_olean[0], found_olean[1]))

        rel_lean = Path(*mod.split(".")).with_suffix(".lean")
        for sroot in src_roots:
            src_file = sroot / rel_lean
            if src_file.is_file():
                for child_imp in _cached_file_imports(src_file):
                    if child_imp not in visited:
                        queue.append(child_imp)
                break

    artifacts: dict[str, Path] = {}
    for _, lib_d, olean_path in local_modules:
        rel_base = olean_path.relative_to(lib_d).as_posix()
        for suf in ("", ".server", ".private"):
            p = Path(str(olean_path) + suf)
            if p.is_file():
                artifacts.setdefault(rel_base + suf, p)
        for ir_suf in (".ir", ".ir.sig"):
            p = olean_path.with_suffix(ir_suf)
            if p.is_file():
                artifacts.setdefault(Path(rel_base).with_suffix(ir_suf).as_posix(), p)

    cone = [(rel, p, _sha256_file_cached(p)) for rel, p in sorted(artifacts.items())]
    return toolchain, lake_manifest, cone


def _pack_cas_upload(entries: list[tuple[str, Path]]) -> bytes:
    parts = [struct.pack("!I", len(entries))]
    for digest, path in entries:
        compressed = zlib.compress(path.read_bytes(), level=1)
        parts.append(digest.encode("ascii"))
        parts.append(struct.pack("!I", len(compressed)))
        parts.append(compressed)
    return b"".join(parts)


class RemoteWorker:
    """Client-side `Worker` forwarding requests to `RemoteSessionHub` over SSH."""

    def __init__(
        self,
        spec: WorkerSpec,
        transport: RemoteTransport,
        *,
        toolchain: str,
        lake_manifest: dict[str, Any] | None,
        cone: list[tuple[str, Path, str]],
    ) -> None:
        self.spec = spec
        self.transport = transport
        self.toolchain = toolchain
        self.lake_manifest = lake_manifest
        self._cone_by_sha: dict[str, Path] = {sha: p for _, p, sha in cone}
        self._env_files = [{"path": rel, "sha256": sha} for rel, _, sha in cone]
        # A large project has thousands of files: the list goes once, then only its digest.
        self._env_key = hashlib.sha256(json.dumps(self._env_files).encode("utf-8")).hexdigest() if cone else ""
        self._env_known = False
        ws_seed = str(spec.project_dir or os.getcwd())
        self.workspace_id = hashlib.sha256(ws_seed.encode("utf-8")).hexdigest()[:12]
        self._sent_shas: set[str] = set()
        self._alive = True
        self._dirty_kib = 0
        self.startup_s = 0.0
        self.native = False
        self.ready_info: dict[str, Any] = {"pid": 0, "is_module": scan_header(spec.header_src).is_module}
        self._first_request = True

        t0 = time.monotonic()
        self._sync_missing_cas([sha for _, _, sha in cone])
        self.startup_s = round(time.monotonic() - t0, 3)

    def _sync_missing_cas(self, digests: list[str]) -> None:
        if not digests:
            return
        code, res = self.transport.request_json("POST", "/api/v1/cas/missing", {"digests": digests}, timeout=60.0)
        if code != 200 or not res.get("ok"):
            raise RuntimeError(f"remote CAS missing check failed ({code}): {res}")
        missing = [str(d) for d in res.get("missing") or []]
        if not missing:
            return
        wanted = {d: self._cone_by_sha[d] for d in missing if d in self._cone_by_sha}
        for d in self._fetch_on_server(wanted):
            wanted.pop(d, None)
        to_send = list(wanted.items())
        if to_send:
            progress.note(f"remote {getattr(self.transport, 'target', 'server')}: uploading {len(to_send)} built file(s) of this project")
        # Upload in bounded batches of up to 64 files so frames stay crisp
        for i in range(0, len(to_send), 64):
            batch = _pack_cas_upload(to_send[i : i + 64])
            ucode, ures = self.transport.request_raw(
                "POST",
                "/api/v1/cas/upload",
                batch,
                content_type="application/octet-stream",
                timeout=180.0,
            )
            if ucode != 200 or not ures.get("ok"):
                raise RuntimeError(f"remote CAS upload failed ({ucode}): {ures}")

    def _fetch_on_server(self, wanted: dict[str, Path]) -> set[str]:
        """Have the server take what it can from the project's public Lake cache; the digests it then has."""
        url = setting("LEANBOOST_REMOTE_ARTIFACTS")
        if not url or not wanted:
            return set()
        archives = artifacts.archives_for(wanted, artifacts.revision_dirs(self.spec.sysroot))
        stored: set[str] = set()
        if archives:
            progress.note(f"remote {self.transport.target}: fetching {len(archives)} built module(s) from the project's cache")
        for i in range(0, len(archives), artifacts.MAX_ARCHIVES):
            try:
                code, res = self.transport.request_json(
                    "POST", "/api/v1/cas/fetch",
                    {"url": url, "toolchain": self.toolchain, "archives": archives[i : i + artifacts.MAX_ARCHIVES]},
                    timeout=300.0)
            except (OSError, http.client.HTTPException) as exc:
                code, res = 0, {"error": str(exc)}
            if code != 200 or not res.get("ok"):  # an older server has no such route: upload instead
                progress.note(f"remote {self.transport.target}: no files from the project's cache ({res.get('error') or code})")
                break
            stored.update(str(d) for d in res.get("stored") or [])
        return stored

    def alive(self) -> bool:
        return self._alive

    def parent_dirty_kib(self) -> int:
        # Remote server enforces its own memory budget; returning 0 prevents local machine RAM from evicting remote workers.
        return 0

    def execute(self, payload: dict[str, Any], *, timeout: float = 60.0) -> dict[str, Any]:
        op = str(payload.get("op") or "")
        overlay = payload.get("overlay") is True
        endpoint = OVERLAY_EXECUTE_PATH if overlay else "/api/v1/session/execute"
        file_path_str = str(payload.get("file_path") or "")
        file_text: str | None = payload.get("text")
        file_sha = ""
        if file_text is None and file_path_str:
            try:
                file_text = Path(file_path_str).read_text(encoding="utf-8")
            except OSError as exc:
                return {"ok": False, "error": str(exc)}
        if file_text is not None:
            file_sha = hashlib.sha256(file_text.encode("utf-8")).hexdigest()

        req: dict[str, Any] = {
            "op": op,
            "toolchain": self.toolchain,
            "lake_manifest": self.lake_manifest,
            "env_key": self._env_key,
            "workspace_id": self.workspace_id,
            "rel_path": str(payload.get("rel_path") or file_path_str or "<lookup>"),
            "module_name": str(payload.get("module_name") or self.spec.module_name),
            "package_name": self.spec.package_name,
            "lean_options": self.spec.lean_options,
            "header_src": self.spec.header_src,
            "timeout": timeout,
        }
        for extra_k in (
            "line",
            "col",
            "decl",
            "tactic",
            "tactics",
            "tactic_timeout_ms",
            "stop_on_proved",
            "max_parallel",
            "src",
            "fresh",
        ):
            if payload.get(extra_k) is not None:
                req[extra_k] = payload[extra_k]

        if file_text is not None:
            req["file_sha256"] = file_sha
            if file_sha not in self._sent_shas:
                req["file_text"] = file_text

        if self._first_request:
            self._first_request = False
            imports = progress.imports_summary(scan_header(self.spec.header_src).names)
            progress.note(
                f"remote {getattr(self.transport, 'target', 'server')}: first request for {imports}; the server may "
                f"be installing {self.toolchain or 'the toolchain'}, fetching dependencies and starting a worker, "
                "which can take a minute or more the first time"
            )
        if not self._env_known:
            req["env_files"] = self._env_files
        t0 = time.monotonic()
        try:
            for _ in range(4):
                code, res = self.transport.request_json(
                    "POST", endpoint, req, timeout=timeout + 30.0
                )
                if code == 409 and res.get("need_text") and file_text is not None:
                    req["file_text"] = file_text
                    continue
                if code == 409 and res.get("need_env"):
                    req["env_files"] = self._env_files
                    continue
                if code == 409 and res.get("missing_digests"):
                    self._sync_missing_cas([str(d) for d in res["missing_digests"]])
                    continue
                if code == 404 and overlay:
                    return {"ok": False, "error": "Remote server does not support dry-run overlays. "
                            "Restart it with a build that supports overlays"}
                if code != 200:
                    return {"ok": False, "error": str(res.get("error") or f"remote status {code}")}
                if file_sha:
                    self._sent_shas.add(file_sha)
                self._env_known = bool(self._env_key) and res.get("env_key") == self._env_key
                self.native = bool(res.get("native_preloaded", self.native))
                self._dirty_kib = int(res.get("dirty_kib") or 0)
                if res.get("cold_parent") and res.get("parent_startup_s"):
                    self.startup_s = float(res["parent_startup_s"])
                if hdr_errs := res.get("header_errors"):
                    self.ready_info["header_errors"] = hdr_errs
                return res
            return {"ok": False, "error": "remote execution exceeded sync retries"}
        except TimeoutError:
            return {
                "ok": False,
                "status": "timeout",
                "error": f"Remote request timed out after {timeout:.1f}s",
                "wall_ms": round((time.monotonic() - t0) * 1000.0, 2),
            }
        except Exception as exc:
            return {"ok": False, "error": f"remote execution failed: {exc}"}

    def close(self) -> None:
        self._alive = False


class RemoteEngine:
    """`Engine` forwarding worker execution over SSH (or a Unix domain socket) to `remote_server`."""

    name = "remote"
    concurrent = True  # the server queues requests

    def __init__(self, target: str | None = None, *, ssh_cmd: str | None = None) -> None:
        resolved = (target or setting("LEANBOOST_REMOTE") or "").strip()
        if not resolved:
            raise RuntimeError("the remote engine needs a target: set LEANBOOST_REMOTE=<ssh-host> (or "
                               "unix:///path/to/sock), or run `leanboost-session remote use <ssh-host>`")
        self.transport = RemoteTransport(
            resolved,
            ssh_cmd=ssh_cmd,
            remote_engine_mode=setting("LEANBOOST_REMOTE_BACKEND", "auto") or "auto",
        )

    def start(self, spec: WorkerSpec) -> RemoteWorker:
        toolchain, lake_manifest, cone = collect_project_cone(spec)
        return RemoteWorker(
            spec,
            self.transport,
            toolchain=toolchain,
            lake_manifest=lake_manifest,
            cone=cone,
        )

    def close(self) -> None:
        self.transport.close()


_REMOTE_SETUP_PY = """\
import json, os, shutil, subprocess, sys
from pathlib import Path

toolchain_req = sys.argv[1]
home = Path.home()
elan_bin = home / ".elan" / "bin" / "elan"
if not elan_bin.is_file():
    installer = home / "tmp" / "elan-init.sh"
    installer.parent.mkdir(parents=True, exist_ok=True)
    subprocess.run(["curl", "-sSf", "https://elan.lean-lang.org/elan-init.sh", "-o", str(installer)], check=True)
    subprocess.run(["sh", str(installer), "-y", "--default-toolchain", "none"], check=True)
    installer.unlink(missing_ok=True)

if toolchain_req:
    subprocess.run([str(elan_bin), "toolchain", "install", toolchain_req], check=True)

kvm = os.access("/dev/kvm", os.R_OK | os.W_OK)
fc = shutil.which("firecracker")
print(json.dumps({"ok": True, "elan": str(elan_bin), "toolchain": toolchain_req, "kvm": kvm, "firecracker": fc}))
"""


def format_remote_stats(health: dict[str, Any], target: str) -> str:
    """Format a compact human-readable dashboard from a remote `/health` payload."""
    stats = health.get("stats") or {}
    host = stats.get("host") or {}
    cas = stats.get("cas") or {}
    snaps = stats.get("snapshots") or {}
    workers = health.get("workers") or []

    uptime = float(stats.get("uptime_s") or 0.0)
    up_str = f"{uptime / 3600:.1f}h" if uptime >= 3600 else f"{uptime / 60:.1f}m" if uptime >= 60 else f"{uptime:.0f}s"
    # `max_open` limits the sets of imports with warm workers, and each set has up to `replicas` workers.
    import_sets = len({w.get("key") for w in workers})
    each = f", up to {health['replicas']} each" if health.get("replicas") else ""
    lines = [
        f"remote: {target}  engine={health.get('engine')}  build={health.get('build')}  pid={health.get('pid')}  uptime={up_str}",
        (
            f"workers: {len(workers)} warm ({import_sets}/{health.get('max_open')} import sets{each})  "
            f"inflight={health.get('inflight')}/{health.get('max_inflight')}  "
            f"budget={health.get('memory_budget_mib')} MiB"
        ),
    ]
    if host:
        parts = []
        if "cgroup_anon_mib" in host:
            parts.append(f"anon={host['cgroup_anon_mib']:.0f} MiB")
        if "cgroup_file_mib" in host:
            parts.append(f"cache={host['cgroup_file_mib']:.0f} MiB")
        if "cgroup_oom_kills" in host:
            parts.append(f"oom_kills={host['cgroup_oom_kills']}")
        if "disk_free_gib" in host and "disk_total_gib" in host:
            parts.append(f"disk_free={host['disk_free_gib']:.1f}/{host['disk_total_gib']:.1f} GiB")
        if parts:
            lines.append("host:    " + "  ".join(parts))
    if cas:
        hr = f"{cas['hit_rate'] * 100:.1f}%" if cas.get("hit_rate") is not None else "n/a"
        lines.append(
            f"cas:     objects={cas.get('objects', 0)}  hit_rate={hr}  "
            f"uploads={cas.get('uploads', 0)} ({cas.get('uploaded_mib', 0):.1f} MiB)  "
            f"evicted={cas.get('evicted_blobs', 0)}"
        )
    if snaps:
        last_b = snaps.get("last_build")
        last_str = f"  last_build={last_b['total_ms'] / 1000:.2f}s (init={last_b['init_ms'] / 1000:.2f}s)" if last_b else ""
        lines.append(
            f"snaps:   {snaps.get('context_snapshots', 0)}/{snaps.get('max_context_snapshots', '?')} ctx  "
            f"hits={snaps.get('hits', 0)}  misses={snaps.get('misses', 0)}  "
            f"evicted={snaps.get('evictions', 0)} (imgs={snaps.get('image_evictions', 0)}){last_str}"
        )
    ops = stats.get("ops") or {}
    if ops:
        lines.append("ops:")
        for k, v in sorted(ops.items()):
            lines.append(
                f"  {k:20s}  n={v.get('count', 0):4d}  err={v.get('errors', 0):3d}  "
                f"p50={v.get('p50_ms', 0):7.1f}ms  p90={v.get('p90_ms', 0):7.1f}ms  max={v.get('max_ms', 0):7.1f}ms"
            )
    return "\n".join(lines)


def cli_use(args: argparse.Namespace) -> int:
    """`remote use`: save a remote (and the remote engine) to the config file, show what is saved, or `--off`."""
    from .config import load, save

    data = load()
    path = config_path()
    if args.off:
        data.pop("engine", None)
        save(data, path)
        print(f"checks run locally again ({path}); `remote` commands still default to the saved remote")
        return 0
    if args.target:
        remote = {"target": args.target.strip()}
        if args.ssh:
            remote["ssh"] = args.ssh
        if args.engine:
            remote["backend"] = args.engine
        data["engine"] = "remote"
        data["remote"] = remote
        save(data, path)
    shown = {name: (setting(name), "environment" if (os.environ.get(name) or "").strip() else str(path))
             for name in ("LEANBOOST_ENGINE", "LEANBOOST_REMOTE", "LEANBOOST_REMOTE_SSH", "LEANBOOST_REMOTE_BACKEND")}
    if args.json:
        print(json.dumps({"config": str(path), **{k: v for k, (v, _) in shown.items()}}))
        return 0
    if args.target:
        print(f"saved to {path}: checks now run on {args.target.strip()}")
    for name, (value, source) in shown.items():
        print(f"{name}={value if value is not None else ''}" + (f"  (from {source})" if value is not None else ""))
    return 0


def cli_remote(args: argparse.Namespace) -> int:
    if args.remote_cmd == "use":
        return cli_use(args)
    target = (args.target or setting("LEANBOOST_REMOTE") or "").strip()
    if not target:
        print("leanboost-remote: specify an SSH target, set LEANBOOST_REMOTE, or save one with "
              "`leanboost-session remote use <ssh-host>`", file=sys.stderr)
        return 2

    root = _resolve_root(args.root)
    cmd = args.remote_cmd
    backend = args.engine or setting("LEANBOOST_REMOTE_BACKEND", "auto") or "auto"
    transport = RemoteTransport(target, ssh_cmd=args.ssh, remote_engine_mode=backend)
    try:
        if cmd == "setup":
            toolchain = ""
            lake_manifest = None
            if root is not None:
                if (root / "lean-toolchain").is_file():
                    toolchain = (root / "lean-toolchain").read_text(encoding="utf-8").strip()
                if (root / "lake-manifest.json").is_file():
                    lake_manifest = json.loads((root / "lake-manifest.json").read_text(encoding="utf-8"))

            if not transport.is_direct_unix:
                base = transport._ssh_cmd_prefix()
                setup_cmd = shlex.join(["python3", "-", toolchain])
                proc = subprocess.run(
                    [*base, "-o", "BatchMode=yes", transport.ssh_host, setup_cmd],
                    input=_REMOTE_SETUP_PY,
                    text=True,
                    capture_output=True,
                    check=False,
                )
                if proc.returncode != 0:
                    print(f"leanboost-remote setup failed:\n{proc.stderr or proc.stdout}", file=sys.stderr)
                    return 1

            _, health = transport.request_json("GET", "/health", timeout=30.0)
            manifest_res = None
            if toolchain and lake_manifest:
                mcode, manifest_res = transport.request_json(
                    "POST",
                    "/api/v1/manifests/ensure",
                    {
                        "toolchain": toolchain,
                        "lake_manifest": lake_manifest,
                        "bootstrap": True,
                        "native": not bool(getattr(args, "no_native", False)),
                        "warm": not bool(getattr(args, "no_warm", False)),
                    },
                    timeout=3600.0,
                )
                if mcode != 200 or not manifest_res.get("ok"):
                    print(
                        f"leanboost-remote setup manifest failed ({mcode}): {manifest_res.get('error', manifest_res)}",
                        file=sys.stderr,
                    )
                    return 1
            out = {"ok": True, "target": target, "health": health, "manifest": manifest_res}
            if manifest_res is None:
                print("leanboost-remote setup: no project here with a lean-toolchain and a lake-manifest.json, so only "
                      "the server was set up; run it inside the project, or pass --root, to fetch its dependencies",
                      file=sys.stderr)
            if args.json:
                print(json.dumps(out))
            else:
                print(
                    f"remote ready ({target}): engine={health.get('engine')}, "
                    f"budget={health.get('memory_budget_mib')} MiB, max_open={health.get('max_open')}"
                )
                if manifest_res:
                    warm = manifest_res.get("warm") or {}
                    warm_str = (
                        f", warmed `{warm.get('header')}` in {warm.get('wall_s')}s"
                        if warm.get("warmed")
                        else ""
                    )
                    print(
                        f"manifest {manifest_res.get('manifest_id')}: {manifest_res.get('status')} "
                        f"(native={manifest_res.get('native')}{warm_str})"
                    )
            return 0

        if cmd == "status":
            if transport.is_direct_unix:
                _, health = transport.request_json("GET", "/health", timeout=15.0)
            else:
                # Query an already-running remote server without auto-starting or deploying a new one.
                probe_py = (
                    "import http.client,json,os,socket,sys\n"
                    "from pathlib import Path\n"
                    "sock=Path(os.environ.get('LEANBOOST_REMOTE_DIR') or Path.home()/'.cache/leanboost/remote')/'server.sock'\n"
                    "if not sock.exists(): print(json.dumps({'ok':False,'running':False})); sys.exit(0)\n"
                    "class U(http.client.HTTPConnection):\n"
                    "  def connect(self): s=socket.socket(socket.AF_UNIX,socket.SOCK_STREAM); s.settimeout(5); s.connect(str(sock)); self.sock=s\n"
                    "try:\n"
                    "  c=U('localhost'); hdrs={}\n"
                    "  tok=os.environ.get('LEANBOOST_REMOTE_TOKEN') or os.environ.get('LEAN_SERVER_API_KEY')\n"
                    "  if tok: hdrs['Authorization']=f'Bearer {tok.strip()}'\n"
                    "  c.request('GET','/health',headers=hdrs); r=c.getresponse(); print(r.read().decode())\n"
                    "except Exception as e: print(json.dumps({'ok':False,'running':False,'error':str(e)}))\n"
                )
                proc = subprocess.run(
                    [*transport._ssh_cmd_prefix(), "-o", "BatchMode=yes", transport.ssh_host, "python3", "-"],
                    input=probe_py,
                    text=True,
                    capture_output=True,
                    timeout=20.0,
                    check=False,
                )
                if proc.returncode != 0:
                    print(f"leanboost-remote status failed:\n{proc.stderr or proc.stdout}", file=sys.stderr)
                    return 1
                lines = [ln.strip() for ln in proc.stdout.splitlines() if ln.strip().startswith("{")]
                health = json.loads(lines[-1]) if lines else {"ok": False, "running": False}
            if args.json:
                print(json.dumps(health))
            elif not health.get("ok"):
                print(f"remote server not running on {target}", file=sys.stderr)
            elif getattr(args, "stats", False):
                print(format_remote_stats(health, target))
            else:
                print(json.dumps(health, indent=2))
            return 0 if health.get("ok") else 1

        if cmd == "stop":
            if transport.is_direct_unix:
                try:
                    transport.request_json("POST", "/api/v1/quit", {}, timeout=10.0)
                except Exception as exc:
                    print(f"leanboost-remote stop failed: {exc}", file=sys.stderr)
                    return 1
            else:
                stop_py = REMOTE_STOP_SCRIPT
                proc = subprocess.run(
                    [*transport._ssh_cmd_prefix(), "-o", "BatchMode=yes", transport.ssh_host, "python3", "-"],
                    input=stop_py,
                    text=True,
                    capture_output=True,
                    timeout=20.0,
                    check=False,
                )
                if proc.returncode != 0:
                    print(f"leanboost-remote stop failed:\n{proc.stderr or proc.stdout}", file=sys.stderr)
                    return 1
            if args.json:
                print(json.dumps({"ok": True, "stopped": True}))
            else:
                print(f"stopped remote server on {target}")
            return 0

        if cmd == "tunnel":
            if transport.is_direct_unix:
                print("leanboost-remote tunnel requires an SSH target", file=sys.stderr)
                return 2
            local_sock_arg = getattr(args, "sock", None)
            tok = (os.environ.get("LEANBOOST_REMOTE_TOKEN") or os.environ.get("LEAN_SERVER_API_KEY") or "").strip()
            if not local_sock_arg and not tok and not getattr(args, "allow_unauthenticated", False):
                print(
                    "leanboost-remote tunnel: refusing to bind TCP 127.0.0.1 without LEANBOOST_REMOTE_TOKEN / "
                    "LEAN_SERVER_API_KEY (any local user could reach the remote host). Set a bearer token, "
                    "forward to a private Unix socket with --sock /path/to/remote.sock, or pass --allow-unauthenticated.",
                    file=sys.stderr,
                )
                return 2
            remote_sock = transport._ensure_remote_deployed()
            # The client's token says nothing about the server's: a server started without one accepts anybody.
            if (not local_sock_arg and not getattr(args, "allow_unauthenticated", False)
                    and transport.remote_health.get("auth_required") is not True):
                print(
                    "leanboost-remote tunnel: refusing to bind TCP 127.0.0.1: the remote server does not require a "
                    "token (start it with LEANBOOST_REMOTE_TOKEN set in its environment), so any local user could "
                    "reach it. Forward to a private Unix socket with --sock /path/to/remote.sock, or pass "
                    "--allow-unauthenticated.",
                    file=sys.stderr,
                )
                return 2
            base = transport._ssh_cmd_prefix()
            if local_sock_arg:
                lp = Path(local_sock_arg).expanduser().resolve()
                lp.parent.mkdir(parents=True, exist_ok=True, mode=0o700)
                bind_spec = f"{lp}:{remote_sock}"
                extra_opts = ["-o", "StreamLocalBindUnlink=yes", "-o", "StreamLocalBindMask=0177"]
                print(f"forwarding unix://{lp} -> {transport.ssh_host}:{remote_sock} (Ctrl+C to stop)", file=sys.stderr)
            else:
                bind_spec = f"127.0.0.1:{args.port}:{remote_sock}"
                extra_opts = []
                print(f"forwarding http://127.0.0.1:{args.port} -> {transport.ssh_host}:{remote_sock} (Ctrl+C to stop)", file=sys.stderr)
            return subprocess.call(
                [
                    *base,
                    "-N",
                    "-o",
                    "ExitOnForwardFailure=yes",
                    "-o",
                    "ServerAliveInterval=15",
                    *extra_opts,
                    "-L",
                    bind_spec,
                    transport.ssh_host,
                ]
            )
    finally:
        transport.close()
    return 2
