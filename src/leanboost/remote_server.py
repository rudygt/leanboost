"""Zero-public-port Unix-socket remote execution server for leanboost (and Kimina API clients).

Binds strictly to a local `0700` Unix domain socket (`~/.cache/leanboost/remote/server.sock` by default),
reached over SSH socket forwarding (`ssh -L local.sock:remote.sock host`) so the server exposes zero TCP
ports. Serves two HTTP/1.1 layers over that socket:

1. Kimina-compatible routes: `GET /health`, `POST /api/check`, `POST /verify`.
2. leanboost routes: `POST /api/v1/manifests/ensure`, `POST /api/v1/cas/missing`,
   `POST /api/v1/cas/upload`, `POST /api/v1/session/execute`, and `POST /api/v1/session/execute-overlay`.
"""

from __future__ import annotations

import argparse
import concurrent.futures
import contextlib
import ctypes
import fcntl
import hashlib
import hmac
import http.client
import http.server
import json
import math
import os
import posixpath
import re
import resource
import shutil
import signal
import socketserver
import struct
import subprocess
import sys
import threading
import time
import zlib
from collections import OrderedDict, deque
from pathlib import Path
from typing import Any

from . import artifacts, remote_build
from .config import setting
from .engine import Engine, Worker, WorkerSpec
from .firecracker_engine import DEFAULT_FC_WORK, FirecrackerEngine, UnixHTTPConnection, UnixSocketEngine
from .local_engine import LocalForkEngine
from .pool import DEFAULT_REPLICAS, MAX_FILES, Lease, WorkerPool
from .header import scan_header
from .session import BUILD_ID, _cgroup_dirs, machine_memory_kib
from .toolchain import (
    CACHE_ROOT,
    dependency_dirs,
    discover_native_preload,
    elan_home,
    find_lean_sysroot,
    toolchain_slug,
)

DEFAULT_REMOTE_DIR = Path(os.environ.get("LEANBOOST_REMOTE_DIR") or CACHE_ROOT / "remote")
DEFAULT_REMOTE_IDLE = float(setting("LEANBOOST_REMOTE_IDLE", "3600") or 3600)
DEFAULT_REMOTE_MEM_PCT = float(os.environ.get("LEANBOOST_REMOTE_MEMORY_PERCENT", "65"))
DEFAULT_REMOTE_CAS_MAX_MIB = int(setting("LEANBOOST_REMOTE_CAS_MAX_MIB", "4096") or 4096)
DEFAULT_REMOTE_MAX_ENVS = int(os.environ.get("LEANBOOST_REMOTE_MAX_ENVS", "32"))
MAX_JSON_BODY_BYTES = 16 << 20
MAX_REQUEST_TIMEOUT_S = 86400.0
MAX_CAS_UPLOAD_BYTES = 128 << 20
MAX_CAS_ENTRY_BYTES = 64 << 20
MAX_CAS_TOTAL_DECOMPRESSED_BYTES = 256 << 20
CAS_PRUNE_MIN_AGE_S = 60.0
OVERLAY_EXECUTE_PATH = "/api/v1/session/execute-overlay"
_HEX64_RE = re.compile(r"^[0-9a-f]{64}$")


class _HTTPError(Exception):
    def __init__(self, status: int, message: str) -> None:
        super().__init__(message)
        self.status = status
        self.message = message


def _host_metrics(state_dir: Path) -> dict[str, Any]:
    """Read cgroup v2 memory/OOM stats and filesystem disk usage for `state_dir`."""
    out: dict[str, Any] = {}
    for cg in _cgroup_dirs():
        stat_p = cg / "memory.stat"
        if stat_p.is_file():
            with contextlib.suppress(OSError, ValueError):
                kv = {}
                for line in stat_p.read_text(encoding="utf-8").splitlines():
                    parts = line.split()
                    if len(parts) == 2 and parts[0] in ("anon", "file"):
                        kv[parts[0]] = int(parts[1])
                if kv:
                    out["cgroup_anon_mib"] = round(kv.get("anon", 0) / (1 << 20), 1)
                    out["cgroup_file_mib"] = round(kv.get("file", 0) / (1 << 20), 1)
                    break
    for cg in _cgroup_dirs():
        ev_p = cg / "memory.events"
        if ev_p.is_file():
            with contextlib.suppress(OSError, ValueError):
                for line in ev_p.read_text(encoding="utf-8").splitlines():
                    parts = line.split()
                    if len(parts) == 2 and parts[0] == "oom_kill":
                        out["cgroup_oom_kills"] = int(parts[1])
                        break
                if "cgroup_oom_kills" in out:
                    break
    with contextlib.suppress(OSError):
        du = shutil.disk_usage(state_dir)
        out["disk_used_gib"] = round(du.used / (1 << 30), 2)
        out["disk_free_gib"] = round(du.free / (1 << 30), 2)
        out["disk_total_gib"] = round(du.total / (1 << 30), 2)
    return out


class RemoteMetrics:
    """Thread-safe bounded ring-buffer latency and call-count metrics for `RemoteSessionHub`."""

    def __init__(self, *, window: int = 256) -> None:
        self._started = time.monotonic()
        self._lock = threading.Lock()
        self._window = window
        self._counts: dict[str, int] = {}
        self._errors: dict[str, int] = {}
        self._lat_ms: dict[str, deque[float]] = {}

    def record(self, op: str, *, cold: bool, wall_ms: float, ok: bool) -> None:
        key = f"{op or 'unknown'}.{'cold' if cold else 'warm'}"
        with self._lock:
            self._counts[key] = self._counts.get(key, 0) + 1
            if not ok:
                self._errors[key] = self._errors.get(key, 0) + 1
            buf = self._lat_ms.get(key)
            if buf is None:
                buf = self._lat_ms[key] = deque(maxlen=self._window)
            buf.append(wall_ms)

    def snapshot(self) -> dict[str, Any]:
        with self._lock:
            ops: dict[str, dict[str, Any]] = {}
            for key in sorted(self._counts):
                vals = sorted(self._lat_ms.get(key) or [])
                entry: dict[str, Any] = {
                    "count": self._counts[key],
                    "errors": self._errors.get(key, 0),
                }
                if vals:
                    n = len(vals)
                    entry["p50_ms"] = round(vals[n // 2], 1)
                    entry["p90_ms"] = round(vals[min(n - 1, int(0.9 * n))], 1)
                    entry["max_ms"] = round(vals[-1], 1)
                ops[key] = entry
            return {
                "uptime_s": round(time.monotonic() - self._started, 1),
                "ops": ops,
            }


def extract_snippet_header(code: str) -> tuple[str, bool, tuple[str, ...]]:
    """Extract `(header_src, is_module, imports)` from a raw Lean code string."""
    hdr = scan_header(code)
    return code[: hdr.end], hdr.is_module, hdr.names


class CASStore:
    """Content-addressed store for uploaded project `.olean`, `.server`, `.private`, and `.ir` files."""

    def __init__(
        self,
        root: Path,
        *,
        max_bytes: int = DEFAULT_REMOTE_CAS_MAX_MIB * (1 << 20),
        max_envs: int = DEFAULT_REMOTE_MAX_ENVS,
    ) -> None:
        self.objs_dir = root / "cas"
        self.envs_dir = root / "envs"
        self.objs_dir.mkdir(parents=True, exist_ok=True)
        self.envs_dir.mkdir(parents=True, exist_ok=True)
        self.max_bytes = max_bytes
        self.max_envs = max_envs
        self._env_lock = threading.Lock()
        self._prune_lock = threading.Lock()
        self._stats_lock = threading.Lock()
        self._missing_checks = 0
        self._digests_requested = 0
        self._digests_hit = 0
        self._uploads = 0
        self._bytes_uploaded = 0
        self._fetched = 0
        self._bytes_fetched = 0
        self._evicted_blobs = 0
        self._evicted_envs = 0
        self._since_prune_uploads = 0
        self._last_prune_at = 0.0

    @staticmethod
    def _touch_throttled(path: Path) -> None:
        with contextlib.suppress(OSError):
            if time.time() - path.stat().st_mtime > 30.0:
                os.utime(path, None)

    def path_for(self, digest: str) -> Path:
        if not _HEX64_RE.match(digest):
            raise ValueError(f"invalid sha256 digest: {digest!r}")
        return self.objs_dir / digest[:2] / digest

    def has(self, digest: str) -> bool:
        return _HEX64_RE.match(digest) is not None and self.path_for(digest).is_file()

    def missing(self, digests: list[str], *, count_stats: bool = True) -> list[str]:
        seen: set[str] = set()
        out: list[str] = []
        hits = 0
        for d in digests:
            if not _HEX64_RE.match(d):
                raise ValueError(f"invalid sha256 digest: {d!r}")
            if d not in seen:
                seen.add(d)
                p = self.path_for(d)
                if p.is_file():
                    hits += 1
                    self._touch_throttled(p)
                else:
                    out.append(d)
        if count_stats and seen:
            with self._stats_lock:
                self._missing_checks += 1
                self._digests_requested += len(seen)
                self._digests_hit += hits
        return out

    def put_bytes(self, digest: str, data: bytes) -> Path:
        actual = hashlib.sha256(data).hexdigest()
        if actual != digest:
            raise ValueError(f"CAS digest mismatch: expected {digest}, got {actual}")
        dst = self.path_for(digest)
        if dst.is_file():
            self._touch_throttled(dst)
            return dst
        dst.parent.mkdir(parents=True, exist_ok=True)
        tmp = dst.with_suffix(f".tmp.{os.getpid()}.{threading.get_ident()}")
        tmp.write_bytes(data)
        os.replace(tmp, dst)
        return dst

    def ingest_framed(self, payload: bytes) -> int:
        """Unpack `[u32 count]([64B hex][u32 zlen][zlib_bytes])*` and store verified blobs."""
        if len(payload) < 4:
            raise ValueError("truncated CAS upload header")
        (count,) = struct.unpack_from("!I", payload, 0)
        if count > (len(payload) - 4) // 68:
            raise ValueError("invalid CAS upload entry count")
        off = 4
        stored = 0
        total_raw = 0
        for _ in range(count):
            if off + 68 > len(payload):
                raise ValueError("truncated CAS entry header")
            digest = payload[off : off + 64].decode("ascii")
            (zlen,) = struct.unpack_from("!I", payload, off + 64)
            off += 68
            if off + zlen > len(payload):
                raise ValueError("truncated CAS entry body")
            try:
                decomp = zlib.decompressobj()
                raw = decomp.decompress(payload[off : off + zlen], MAX_CAS_ENTRY_BYTES)
                if decomp.unconsumed_tail or not decomp.eof:
                    raise ValueError(f"CAS entry exceeds decompressed size cap ({MAX_CAS_ENTRY_BYTES} bytes)")
            except zlib.error as exc:
                raise ValueError(f"corrupt zlib payload in CAS upload: {exc}") from exc
            off += zlen
            total_raw += len(raw)
            if total_raw > MAX_CAS_TOTAL_DECOMPRESSED_BYTES:
                raise ValueError(f"CAS upload exceeds total decompressed size cap ({MAX_CAS_TOTAL_DECOMPRESSED_BYTES} bytes)")
            self.put_bytes(digest, raw)
            stored += 1
        with self._stats_lock:
            self._uploads += stored
            self._bytes_uploaded += total_raw
        self._prune_if_due(stored)
        return stored

    def fetch(self, url: str, archives: list[dict[str, Any]], leantar: Path) -> list[str]:
        """Store the files of these Lake cache archives that the client asked for; the digests stored."""
        stored: list[str] = []
        size = 0
        for digest, path in artifacts.fetch(url, archives, leantar=leantar, work=self.objs_dir):
            dst = self.path_for(digest)
            dst.parent.mkdir(parents=True, exist_ok=True)
            size += path.stat().st_size
            os.replace(path, dst)
            os.utime(dst, None)  # unpacked with an old date, which would make it the first to be evicted
            stored.append(digest)
        with self._stats_lock:
            self._fetched += len(stored)
            self._bytes_fetched += size
        self._prune_if_due(len(stored))
        return stored

    def _prune_if_due(self, stored: int) -> None:
        should_prune = False
        with self._stats_lock:
            self._since_prune_uploads += stored
            now = time.monotonic()
            if self.max_bytes > 0 and (self._since_prune_uploads >= 256 or now - self._last_prune_at >= 300.0):
                self._since_prune_uploads = 0
                self._last_prune_at = now
                should_prune = True
        if should_prune:
            self.prune(min_age_s=CAS_PRUNE_MIN_AGE_S)

    def prune(
        self,
        *,
        max_bytes: int | None = None,
        max_envs: int | None = None,
        min_age_s: float = 0.0,
    ) -> dict[str, int]:
        """LRU-evict oldest materialized envs past `max_envs`, then oldest CAS blobs past `max_bytes` (down to 85%)."""
        lim_bytes = self.max_bytes if max_bytes is None else max_bytes
        lim_envs = self.max_envs if max_envs is None else max_envs
        ev_blobs = 0
        ev_envs = 0
        with self._prune_lock:
            # Evict old materialized envs FIRST so their hard links do not pin evicted CAS blobs on disk.
            if lim_envs > 0:
                envs: list[tuple[int, Path]] = []
                for d in self.envs_dir.iterdir():
                    if not d.is_dir() or d.name.startswith(".tmp-"):
                        continue
                    marker = d / ".ready"
                    with contextlib.suppress(OSError):
                        mtime = (marker if marker.is_file() else d).stat().st_mtime_ns
                        envs.append((mtime, d))
                if len(envs) > lim_envs:
                    envs.sort(key=lambda item: item[0], reverse=True)
                    for _, d in envs[lim_envs:]:
                        shutil.rmtree(d, ignore_errors=True)
                        ev_envs += 1
            if lim_bytes > 0:
                cutoff_ns = int((time.time() - min_age_s) * 1e9) if min_age_s > 0 else None
                entries: list[tuple[int, int, Path]] = []
                total = 0
                for p in self.objs_dir.glob("*/*"):
                    if not p.is_file() or ".tmp." in p.name:
                        continue
                    with contextlib.suppress(OSError):
                        st = p.stat()
                        entries.append((st.st_mtime_ns, st.st_size, p))
                        total += st.st_size
                if total > lim_bytes:
                    target = int(lim_bytes * 0.85)
                    entries.sort(key=lambda item: item[0])  # oldest first
                    for mtime_ns, sz, p in entries:
                        if total <= target:
                            break
                        if cutoff_ns is not None and mtime_ns >= cutoff_ns:
                            continue
                        with contextlib.suppress(OSError):
                            p.unlink()
                            total -= sz
                            ev_blobs += 1
        if ev_blobs or ev_envs:
            with self._stats_lock:
                self._evicted_blobs += ev_blobs
                self._evicted_envs += ev_envs
        return {"blobs": ev_blobs, "envs": ev_envs}

    def stats(self) -> dict[str, Any]:
        with self._stats_lock:
            req = self._digests_requested
            hit_rate = round(self._digests_hit / req, 4) if req > 0 else None
            return {
                "objects": self.object_count(),
                "missing_checks": self._missing_checks,
                "digests_requested": req,
                "digests_hit": self._digests_hit,
                "hit_rate": hit_rate,
                "uploads": self._uploads,
                "uploaded_mib": round(self._bytes_uploaded / (1 << 20), 2),
                "fetched": self._fetched,
                "fetched_mib": round(self._bytes_fetched / (1 << 20), 2),
                "evicted_blobs": self._evicted_blobs,
                "evicted_envs": self._evicted_envs,
            }

    def object_count(self) -> int:
        return sum(1 for p in self.objs_dir.glob("*/*") if p.is_file() and ".tmp." not in p.name)

    def resolve_env_files(
        self,
        env_files: list[dict[str, str]],
        *,
        materialize_dir: bool,
    ) -> tuple[str, list[str], Path | None, list[tuple[str, Path]]]:
        """Validate `env_files` (`[{path, sha256}]`), returning `(env_id, missing, lib_lean_dir, bundle_files)`."""
        if not env_files:
            return "empty", [], None, []
        if not isinstance(env_files, list):
            raise ValueError("env_files must be a list of {path, sha256} objects")
        normalized: list[tuple[str, str]] = []
        seen_paths: set[str] = set()
        for entry in env_files:
            if not isinstance(entry, dict) or "path" not in entry or "sha256" not in entry:
                raise ValueError("each env_file must be an object with 'path' and 'sha256'")
            raw_rel = entry["path"]
            sha = entry["sha256"]
            if not isinstance(raw_rel, str) or not isinstance(sha, str):
                raise ValueError("env_file 'path' and 'sha256' must be strings")
            if not raw_rel or raw_rel.startswith("/") or "\\" in raw_rel:
                raise ValueError(f"unsafe env_file relative path: {raw_rel!r}")
            rel = posixpath.normpath(raw_rel)
            if rel in ("", ".", "..") or rel.startswith("../") or rel.startswith("/"):
                raise ValueError(f"unsafe env_file relative path: {raw_rel!r}")
            if rel in seen_paths:
                raise ValueError(f"duplicate env_file path: {rel!r}")
            seen_paths.add(rel)
            normalized.append((rel, sha))

        items = sorted(normalized)
        missing = self.missing([sha for _, sha in items], count_stats=False)
        if missing:
            return "", missing, None, []

        h = hashlib.sha256(b"env-v1\0")
        bundle: list[tuple[str, Path]] = []
        for rel, sha in items:
            h.update(f"{rel}:{sha}\0".encode("utf-8"))
            bundle.append((rel, self.path_for(sha)))
        env_id = h.hexdigest()[:16]
        if not materialize_dir:
            return env_id, [], None, bundle

        env_root = self.envs_dir / env_id
        lib_lean = env_root / "lib" / "lean"
        marker = env_root / ".ready"
        if marker.is_file():
            self._touch_throttled(marker)
            return env_id, [], lib_lean, bundle
        with self._env_lock:
            if marker.is_file():
                self._touch_throttled(marker)
                return env_id, [], lib_lean, bundle
            tmp_env = self.envs_dir / f".tmp-{env_id}-{os.getpid()}-{threading.get_ident()}"
            shutil.rmtree(tmp_env, ignore_errors=True)
            tmp_lib = tmp_env / "lib" / "lean"
            tmp_lib.mkdir(parents=True, exist_ok=True)
            for rel, src_path in bundle:
                dst = tmp_lib / rel
                dst.parent.mkdir(parents=True, exist_ok=True)
                try:
                    os.link(src_path, dst)
                except OSError:
                    tmp_dst = dst.with_name(f".{dst.name}.tmp")
                    shutil.copy2(src_path, tmp_dst)
                    os.replace(tmp_dst, dst)
            (tmp_env / ".ready").write_text("ok\n", encoding="utf-8")
            if env_root.exists():
                shutil.rmtree(tmp_env, ignore_errors=True)
            else:
                tmp_env.rename(env_root)
        self.prune(max_bytes=0)
        return env_id, [], lib_lean, bundle


class ManifestStore:
    """Resolves toolchains and shared Lake dependency checkouts (e.g. Mathlib + `Mathlib:shared`)."""

    RETRY_SECONDS = 1800.0

    def __init__(self, root: Path, *, default_project: Path | None = None, auto_toolchain: bool = True) -> None:
        self.manifests_dir = root / "manifests"
        self.manifests_dir.mkdir(parents=True, exist_ok=True)
        self.default_project = default_project.resolve() if default_project else None
        self.auto_toolchain = auto_toolchain
        self._lock = threading.Lock()
        self._state_lock = threading.Lock()
        self._building: set[str] = set()
        self._failed: dict[str, tuple[float, str]] = {}

    def building_ids(self) -> list[str]:
        with self._state_lock:
            return sorted(self._building)

    @staticmethod
    def _run_lake(cmd: list[str], *, cwd: Path, env: dict[str, str], label: str) -> None:
        res = subprocess.run(cmd, cwd=cwd, env=env, capture_output=True, text=True, check=False)
        if res.returncode != 0:
            tail = "\n".join((res.stderr or res.stdout or "").strip().splitlines()[-20:])
            raise RuntimeError(f"{label} failed (exit {res.returncode}): {tail}")

    def start_background_bootstrap(
        self,
        toolchain: str,
        lake_manifest: dict[str, Any] | None,
        *,
        build_native: bool = True,
    ) -> str:
        """Kick off an asynchronous manifest fetch/build; returns `'ready'`, `'building'`, or `'failed'`."""
        mid = self.manifest_id_of(toolchain, lake_manifest)
        if mid == "none":
            return "ready"
        ready_marker = self.manifests_dir / mid / ".leanboost_ready.json"
        if ready_marker.is_file():
            return "ready"
        now = time.monotonic()
        with self._state_lock:
            if mid in self._building:
                return "building"
            if fail := self._failed.get(mid):
                if now - fail[0] < self.RETRY_SECONDS:
                    return "failed"
            self._building.add(mid)

        def _worker() -> None:
            try:
                self.resolve_manifest(toolchain, lake_manifest, bootstrap=True, build_native=build_native)
                with self._state_lock:
                    self._failed.pop(mid, None)
            except Exception as exc:
                with self._state_lock:
                    self._failed[mid] = (time.monotonic(), str(exc))
            finally:
                with self._state_lock:
                    self._building.discard(mid)

        threading.Thread(target=_worker, name=f"manifest-bootstrap-{mid}", daemon=True).start()
        return "building"

    def resolve_sysroot(self, toolchain: str) -> Path:
        if not toolchain:
            return find_lean_sysroot(self.default_project)
        slug = toolchain_slug(toolchain)
        sysroot = elan_home() / "toolchains" / slug
        if (sysroot / "bin" / "lean").is_file():
            return sysroot
        if self.auto_toolchain and (elan_bin := shutil.which("elan") or str(elan_home() / "bin" / "elan")):
            if Path(elan_bin).is_file():
                subprocess.run([elan_bin, "toolchain", "install", toolchain.strip()], check=True)
                if (sysroot / "bin" / "lean").is_file():
                    return sysroot
        raise RuntimeError(f"Lean toolchain {toolchain!r} is not installed on remote host")

    @staticmethod
    def manifest_id_of(toolchain: str, lake_manifest: dict[str, Any] | None) -> str:
        if not lake_manifest or not lake_manifest.get("packages"):
            return "none"
        pkgs = sorted(
            (str(p.get("name", "")), str(p.get("rev", "")), str(p.get("subDir") or ""))
            for p in lake_manifest.get("packages") or []
            if p.get("type") != "path"
        )
        if not pkgs:
            return "none"
        raw = json.dumps({"toolchain": toolchain.strip(), "packages": pkgs}, sort_keys=True).encode("utf-8")
        return hashlib.sha256(raw).hexdigest()[:16]

    def _checkout_deps(self, checkout: Path) -> tuple[list[Path], str | None]:
        dep_dirs = [
            d / ".lake" / "build" / "lib" / "lean"
            for _, d in dependency_dirs(checkout)
            if (d / ".lake" / "build" / "lib" / "lean").is_dir()
        ]
        preload = discover_native_preload(project_dir=checkout)
        return dep_dirs, preload

    def resolve_manifest(
        self,
        toolchain: str,
        lake_manifest: dict[str, Any] | None,
        *,
        bootstrap: bool = False,
        build_native: bool = True,
    ) -> dict[str, Any]:
        mid = self.manifest_id_of(toolchain, lake_manifest)
        if mid == "none":
            if self.default_project and (self.default_project / "lake-manifest.json").is_file():
                dep_dirs, preload = self._checkout_deps(self.default_project)
                return {"ok": True, "manifest_id": "default", "status": "ready", "dep_dirs": dep_dirs, "native_preload": preload}
            return {"ok": True, "manifest_id": "none", "status": "ready", "dep_dirs": [], "native_preload": None}

        if self.default_project and (self.default_project / "lake-manifest.json").is_file():
            try:
                def_man = json.loads((self.default_project / "lake-manifest.json").read_text(encoding="utf-8"))
                if self.manifest_id_of(toolchain, def_man) == mid:
                    dep_dirs, preload = self._checkout_deps(self.default_project)
                    return {
                        "ok": True,
                        "manifest_id": mid,
                        "status": "ready",
                        "dep_dirs": dep_dirs,
                        "native_preload": preload,
                    }
            except (OSError, ValueError):
                pass

        mdir = self.manifests_dir / mid
        ready_marker = mdir / ".leanboost_ready.json"
        git_pkgs = [p for p in (lake_manifest or {}).get("packages", []) if p.get("type") != "path"]
        has_mathlib = any(p.get("name") == "mathlib" for p in git_pkgs)
        if ready_marker.is_file():
            dep_dirs, preload = self._checkout_deps(mdir)
            if not (bootstrap and build_native and has_mathlib and not preload):
                return {"ok": True, "manifest_id": mid, "status": "ready", "dep_dirs": dep_dirs, "native_preload": preload}

        if not bootstrap:
            with self._state_lock:
                building = mid in self._building
            return {
                "ok": True,
                "manifest_id": mid,
                "status": "building" if building else "missing",
                "dep_dirs": [],
                "native_preload": None,
            }

        with self._lock:
            sysroot = self.resolve_sysroot(toolchain)
            lake = str(sysroot / "bin" / "lake")
            env = {**remote_build.child_env(), "ELAN_TOOLCHAIN": str(sysroot), "PATH": f"{sysroot / 'bin'}:{os.environ.get('PATH', '')}"}
            if ready_marker.is_file():
                dep_dirs, preload = self._checkout_deps(mdir)
                if build_native and has_mathlib and not preload:
                    self._run_lake([lake, "build", "Mathlib:shared"], cwd=mdir, env=env, label="lake build Mathlib:shared")
                    dep_dirs, preload = self._checkout_deps(mdir)
                    ready_marker.write_text(
                        json.dumps({"manifest_id": mid, "native": bool(preload)}) + "\n", encoding="utf-8"
                    )
                return {"ok": True, "manifest_id": mid, "status": "ready", "dep_dirs": dep_dirs, "native_preload": preload}

            mdir.mkdir(parents=True, exist_ok=True)
            (mdir / "lean-toolchain").write_text(toolchain.strip() + "\n", encoding="utf-8")
            # Synthesize minimal lakefile.toml requiring top-level (non-inherited) git dependencies
            top_pkgs = [p for p in git_pkgs if not p.get("inherited")] or git_pkgs
            lines = ['name = "leanboost_deps"', 'defaultTargets = []', ""]
            for p in top_pkgs:
                lines += [
                    "[[require]]",
                    f"name = {json.dumps(str(p['name']))}",
                    f"git = {json.dumps(str(p['url']))}",
                    f"rev = {json.dumps(str(p['rev']))}",
                ]
                if p.get("subDir"):
                    lines.append(f"subDir = {json.dumps(str(p['subDir']))}")
                lines.append("")
            (mdir / "lakefile.toml").write_text("\n".join(lines), encoding="utf-8")
            clean_manifest = dict(lake_manifest or {}, packages=git_pkgs, packagesDir=".lake/packages", name="leanboost_deps")
            (mdir / "lake-manifest.json").write_text(json.dumps(clean_manifest, indent=2) + "\n", encoding="utf-8")

            # Materialize packages according to the locked manifest without modifying revisions
            self._run_lake([lake, "env", "true"], cwd=mdir, env=env, label="lake env true")
            if has_mathlib:
                self._run_lake([lake, "exe", "cache", "get"], cwd=mdir, env=env, label="lake exe cache get")
                if build_native:
                    self._run_lake([lake, "build", "Mathlib:shared"], cwd=mdir, env=env, label="lake build Mathlib:shared")
            else:
                for p in top_pkgs:
                    self._run_lake([lake, "build", str(p["name"])], cwd=mdir, env=env, label=f"lake build {p['name']}")

            dep_dirs, preload = self._checkout_deps(mdir)
            ready_marker.write_text(json.dumps({"manifest_id": mid, "native": bool(preload)}) + "\n", encoding="utf-8")
            return {"ok": True, "manifest_id": mid, "status": "ready", "dep_dirs": dep_dirs, "native_preload": preload}


def select_backend_engine(mode: str, fc_dir: Path | None = None) -> Engine:
    fc_work = fc_dir or DEFAULT_FC_WORK
    if mode == "local":
        return LocalForkEngine()
    if mode == "unix_socket":
        return UnixSocketEngine()
    if mode == "firecracker":
        return FirecrackerEngine(work_dir=fc_work)
    if mode == "auto":
        kvm_ok = os.access("/dev/kvm", os.R_OK | os.W_OK)
        fc = FirecrackerEngine(work_dir=fc_work)
        try:
            if kvm_ok and fc.firecracker_bin().is_file() and fc.kernel_image().is_file():
                return fc
        except RuntimeError:
            pass
        return LocalForkEngine()
    raise ValueError(f"unknown remote backend engine mode: {mode!r}")


class RemoteSessionHub:
    """Server-side memory-governed worker pool, CAS store, and Kimina/leanboost request dispatcher."""

    def __init__(
        self,
        state_dir: Path,
        *,
        engine: Engine | None = None,
        engine_mode: str = "auto",
        default_project: Path | None = None,
        max_open: int | None = None,
        memory_percent: float = DEFAULT_REMOTE_MEM_PCT,
        max_inflight: int | None = None,
        replicas: int | None = None,
    ) -> None:
        self.state_dir = state_dir.resolve()
        self.state_dir.mkdir(parents=True, exist_ok=True, mode=0o700)
        self.engine = engine or select_backend_engine(engine_mode, fc_dir=self.state_dir / "firecracker")
        self.cas = CASStore(self.state_dir)
        self.manifests = ManifestStore(self.state_dir, default_project=default_project)
        self.builds = remote_build.Builds(self.state_dir / "builds", self.manifests)
        self._pool = WorkerPool(
            max_open=max_open or (6 if self.engine.name == "firecracker" else 2),
            replicas=replicas or DEFAULT_REPLICAS,
            memory_budget_kib=int(machine_memory_kib() * memory_percent / 100.0),
            concurrent=self.engine.concurrent,
        )
        # At least one request per replica, or extra replicas of a header would never all be busy.
        self.max_inflight = max_inflight or max(min(max(1, os.cpu_count() or 4), 4), self._pool.replicas)
        self._inflight_sem = threading.Semaphore(self.max_inflight)
        self._inflight_active = 0
        self._manifest_ops = 0
        self._inflight_lock = threading.Lock()
        self._texts_lock = threading.Lock()
        self._texts: OrderedDict[str, str] = OrderedDict()
        self._env_lists: OrderedDict[str, list[dict[str, str]]] = OrderedDict()
        self._metrics = RemoteMetrics()
        self._executor = concurrent.futures.ThreadPoolExecutor(max_workers=max(4, self.max_inflight * 2))

    @contextlib.contextmanager
    def track_manifest_op(self):
        with self._inflight_lock:
            self._manifest_ops += 1
        try:
            yield
        finally:
            with self._inflight_lock:
                self._manifest_ops -= 1

    def is_busy(self) -> bool:
        with self._inflight_lock:
            busy = self._inflight_active > 0 or self._manifest_ops > 0
        return busy or bool(self.manifests.building_ids()) or self.builds.busy()

    def remember_text(self, text: str) -> str:
        sha = hashlib.sha256(text.encode("utf-8")).hexdigest()
        with self._texts_lock:
            self._texts[sha] = text
            self._texts.move_to_end(sha)
            while len(self._texts) > 128:
                self._texts.popitem(last=False)
        return sha

    def lookup_text(self, sha: str) -> str | None:
        with self._texts_lock:
            txt = self._texts.get(sha)
            if txt is not None:
                self._texts.move_to_end(sha)
            return txt

    def _env_files(self, req: dict[str, Any]) -> list[dict[str, str]] | None:
        """The request's list of built files, or the one sent before under its `env_key`; None when that is gone."""
        key = str(req.get("env_key") or "")
        files = req.get("env_files")
        if files is not None and key and hashlib.sha256(json.dumps(files).encode("utf-8")).hexdigest() != key:
            raise ValueError("env_key is not the digest of env_files")  # other clients may ask for this key
        with self._texts_lock:
            if files is None and key:
                files = self._env_lists.get(key)
                if files is None:
                    return None
            files = list(files or [])
            if key:
                self._env_lists[key] = files
                self._env_lists.move_to_end(key)
                while len(self._env_lists) > 128:
                    self._env_lists.popitem(last=False)
        return files

    def _worker_key(
        self, sysroot: Path, manifest_id: str, env_id: str, header_src: str, lean_options: dict[str, str]
    ) -> str:
        """The pool's key for the workers of a header."""
        return hashlib.sha256(
            f"{self.engine.name}\0{sysroot}\0{manifest_id}\0{env_id}\0{header_src}\0"
            f"{json.dumps(lean_options, sort_keys=True)}".encode("utf-8")
        ).hexdigest()[:16]

    def _lease_worker(
        self,
        *,
        sysroot: Path,
        manifest_id: str,
        dep_dirs: list[Path],
        native_preload: str | None,
        env_id: str,
        env_lib_dir: Path | None,
        bundle_files: list[tuple[str, Path]],
        header_src: str,
        init_rel_path: str,
        module_name: str,
        package_name: str,
        lean_options: dict[str, str],
        file_key: str,
        restart: bool = False,
    ) -> contextlib.AbstractContextManager[Lease]:
        """A lease on a worker for this header, the one holding `file_key`'s checkpoints if there is one."""
        kh = self._worker_key(sysroot, manifest_id, env_id, header_src, lean_options)

        def start() -> Worker:
            lean_path_list: list[str] = []
            if env_lib_dir is not None:
                lean_path_list.append(str(env_lib_dir))
            lean_path_list.extend(str(d) for d in dep_dirs)
            spec = WorkerSpec(
                sysroot=sysroot,
                lean_path=tuple(lean_path_list),
                header_src=header_src,
                init_rel_path=init_rel_path,
                module_name=module_name,
                package_name=package_name,
                lean_options=lean_options,
                project_dir=self.manifests.default_project,
                imports_sig=f"{manifest_id}:{env_id}",
            )
            if isinstance(self.engine, FirecrackerEngine):
                return self.engine.start(spec, bundle_files=list(bundle_files), bundle_digest=env_id,
                                         dep_dirs=dep_dirs, native_preload=native_preload)
            if isinstance(self.engine, UnixSocketEngine):
                return self.engine.start(spec, bundle_files=list(bundle_files))
            return self.engine.start(spec)

        return self._pool.lease(kh, file_key, start, restart=restart)

    def execute_session(self, req: dict[str, Any]) -> tuple[int, dict[str, Any]]:
        op = str(req.get("op") or "")
        toolchain = str(req.get("toolchain") or "")
        lake_manifest = req.get("lake_manifest")
        env_files = self._env_files(req)
        if env_files is None:
            return 409, {"ok": False, "need_env": True}
        workspace_id = str(req.get("workspace_id") or "default")
        rel_path = str(req.get("rel_path") or "<remote>")
        module_name = str(req.get("module_name") or "")
        package_name = str(req.get("package_name") or "")
        lean_options = {str(k): str(v) for k, v in (req.get("lean_options") or {}).items()}
        header_src = str(req.get("header_src") or "")
        try:
            timeout = _request_timeout(req.get("timeout"))
        except ValueError as exc:
            return 400, {"ok": False, "error": str(exc)}

        # Resolve inline or cached file text (except bare-imports lookup)
        file_text: str | None = req.get("file_text")
        file_sha = str(req.get("file_sha256") or "")
        if file_text is not None:
            actual_sha = self.remember_text(file_text)
            if file_sha and actual_sha != file_sha:
                return 400, {"ok": False, "error": f"file_sha256 mismatch ({actual_sha} != {file_sha})"}
            file_sha = actual_sha
        elif file_sha:
            file_text = self.lookup_text(file_sha)
            if file_text is None:
                return 409, {"ok": False, "need_text": True, "file_sha256": file_sha}

        if file_text is None and (op != "lookup" or req.get("overlay") is True):
            return 400, {"ok": False, "error": "file_text or cached file_sha256 is required"}
        if file_text is not None and not header_src:
            header_src, _, _ = extract_snippet_header(file_text)

        materialize = not isinstance(self.engine, (FirecrackerEngine, UnixSocketEngine))
        try:
            env_id, missing_digests, env_lib_dir, bundle_files = self.cas.resolve_env_files(
                env_files, materialize_dir=materialize
            )
        except ValueError as exc:
            return 400, {"ok": False, "error": str(exc)}
        if missing_digests:
            return 409, {"ok": False, "missing_digests": missing_digests}

        try:
            sysroot = self.manifests.resolve_sysroot(toolchain)
            minfo = self.manifests.resolve_manifest(toolchain, lake_manifest, bootstrap=False)
        except Exception as exc:
            return 500, {"ok": False, "error": str(exc)}

        if minfo["status"] != "ready":
            status = str(minfo["status"])
            if status == "missing" and os.environ.get("LEANBOOST_REMOTE_AUTO_MANIFEST", "1") != "0":
                status = self.manifests.start_background_bootstrap(toolchain, lake_manifest)
            return 503, {
                "ok": False,
                "status": f"manifest_{status}",
                "manifest_id": str(minfo["manifest_id"]),
                "error": (
                    f"remote manifest {minfo['manifest_id']} is {status}; "
                    "run `leanboost-session remote setup` or retry once ready"
                ),
            }

        with self._inflight_sem:
            with self._inflight_lock:
                self._inflight_active += 1
            t_exec0 = time.monotonic()
            cold = False
            try:
                cache_key = f"{workspace_id}:{rel_path}"
                lease_args: dict[str, Any] = {
                    "sysroot": sysroot,
                    "manifest_id": str(minfo["manifest_id"]),
                    "dep_dirs": list(minfo["dep_dirs"]),
                    "native_preload": minfo["native_preload"],
                    "env_id": env_id,
                    "env_lib_dir": env_lib_dir,
                    "bundle_files": bundle_files,
                    "init_rel_path": rel_path,
                    "module_name": module_name,
                    "package_name": package_name,
                    "lean_options": lean_options,
                    "file_key": cache_key,
                }
                payload: dict[str, Any] = {
                    "op": op,
                    "rel_path": rel_path,
                    "cache_key": cache_key,
                    "module_name": module_name,
                    "max_files": MAX_FILES,
                }
                if file_text is not None:
                    payload["text"] = file_text
                    if isinstance(self.engine, LocalForkEngine):
                        # LocalForkWorker expects `file_path` on disk unless `text` is handled; Session.lean reads `text` directly!
                        payload["file_path"] = ""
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
                    "overlay",
                    "infotree",
                    "allow_empty_header",
                ):
                    if req.get(extra_k) is not None:
                        payload[extra_k] = req[extra_k]

                restart = bool(req.get("force_restart", False))
                with self._lease_worker(**lease_args, header_src=header_src, restart=restart) as lease:
                    w, cold = lease.worker, lease.cold
                    res = w.execute(payload, timeout=timeout)
                    lease.checked = op == "check" and "diagnostics" in res
                    dirty_kib, alive = w.parent_dirty_kib(), w.alive()  # while no other request can close it
                if res.get("header_changed") and file_text is not None:
                    hdr2, _, _ = extract_snippet_header(file_text)
                    with self._lease_worker(**lease_args, header_src=hdr2, restart=True) as lease:
                        w, cold = lease.worker, lease.cold
                        res = w.execute(payload, timeout=timeout)
                        lease.checked = op == "check" and "diagnostics" in res
                        dirty_kib, alive = w.parent_dirty_kib(), w.alive()

                self._metrics.record(
                    op,
                    cold=cold,
                    wall_ms=(time.monotonic() - t_exec0) * 1000.0,
                    ok=bool(res.get("ok", True)) or "diagnostics" in res or "response" in res,
                )
                out = dict(
                    res,
                    cold_parent=cold,
                    parent_startup_s=w.startup_s if cold else 0.0,
                    native_preloaded=w.native,
                    dirty_kib=dirty_kib,
                    alive=alive,
                    remote_engine=self.engine.name,
                )
                if header_errors := w.ready_info.get("header_errors"):
                    out.setdefault("header_errors", header_errors)
                if env_key := req.get("env_key"):
                    out["env_key"] = env_key
                return 200, out
            except Exception as exc:
                self._metrics.record(op, cold=cold, wall_ms=(time.monotonic() - t_exec0) * 1000.0, ok=False)
                return 500, {"ok": False, "error": str(exc)}
            finally:
                with self._inflight_lock:
                    self._inflight_active -= 1

    def warm_manifest(
        self,
        toolchain: str,
        minfo: dict[str, Any],
        *,
        header_src: str = "import Mathlib\n",
    ) -> dict[str, Any]:
        """Pre-warm `deps.ext4`, `preimport`, and a base context snapshot (e.g. `import Mathlib`) for `minfo`."""
        t0 = time.monotonic()
        dep_dirs = list(minfo.get("dep_dirs") or [])
        has_mathlib = any((d / "Mathlib.olean").is_file() for d in dep_dirs)
        if not has_mathlib:
            return {"warmed": False, "reason": "no Mathlib.olean in manifest"}
        sysroot = self.manifests.resolve_sysroot(toolchain)
        spec = WorkerSpec(
            sysroot=sysroot,
            lean_path=tuple(str(d) for d in dep_dirs),
            header_src=header_src,
            init_rel_path="<warm>",
            module_name="",
            package_name="",
            lean_options={},
            project_dir=self.manifests.default_project,
            imports_sig=f"{minfo['manifest_id']}:empty",
        )
        if isinstance(self.engine, FirecrackerEngine):
            ctx_dir, ready_info, native = self.engine.ensure_context_snapshot(
                spec,
                bundle_files=[],
                bundle_digest="empty",
                dep_dirs=dep_dirs,
                native_preload=minfo.get("native_preload"),
            )
            return {
                "warmed": True,
                "header": header_src.strip(),
                "snapshot": ctx_dir.name,
                "native": native,
                "import_ms": ready_info.get("import_ms"),
                "wall_s": round(time.monotonic() - t0, 2),
            }
        # A header that has a worker is warm, busy or not: a lease would wait for the worker, or start another.
        key = self._worker_key(sysroot, str(minfo["manifest_id"]), "empty", header_src, {})
        if warm := next((w for k, w, _ in self._pool.workers() if k == key and w.alive()), None):
            return {
                "warmed": True,
                "header": header_src.strip(),
                "cold": False,
                "native": warm.native,
                "wall_s": round(time.monotonic() - t0, 2),
            }
        with self._lease_worker(
            sysroot=sysroot,
            manifest_id=str(minfo["manifest_id"]),
            dep_dirs=dep_dirs,
            native_preload=minfo.get("native_preload"),
            env_id="empty",
            env_lib_dir=None,
            bundle_files=[],
            header_src=header_src,
            init_rel_path="<warm>",
            module_name="",
            package_name="",
            lean_options={},
            file_key="<warm>",
        ) as lease:
            return {
                "warmed": True,
                "header": header_src.strip(),
                "cold": lease.cold,
                "native": lease.worker.native,
                "wall_s": round(time.monotonic() - t0, 2),
            }

    def _check_one_kimina(
        self,
        item_id: str,
        code: str,
        *,
        timeout: float,
        infotree: str,
        id_field: str,
    ) -> dict[str, Any]:
        t0 = time.monotonic()
        hdr_src, _, imports = extract_snippet_header(code)
        allow_empty = len(imports) == 0
        if allow_empty and not hdr_src:
            minfo = self.manifests.resolve_manifest("", None, bootstrap=False)
            has_mathlib = any((d / "Mathlib.olean").is_file() for d in minfo["dep_dirs"])
            hdr_src = "import Mathlib\n" if has_mathlib else ""

        status_code, res = self.execute_session(
            {
                "op": "kimina_check",
                "workspace_id": "kimina",
                "rel_path": f"<snippet:{item_id}>",
                "header_src": hdr_src,
                "file_text": code,
                "infotree": infotree,
                "allow_empty_header": allow_empty,
                "timeout": timeout,
            }
        )
        elapsed = round(time.monotonic() - t0, 4)
        if status_code == 200 and "response" in res:
            return {id_field: item_id, "time": elapsed, "error": None, "response": res["response"]}
        err_msg = str(res.get("error") or f"verification failed (status {status_code})")
        return {id_field: item_id, "time": elapsed, "error": err_msg, "response": None}

    def execute_kimina_batch(self, body: dict[str, Any], *, legacy_verify: bool = False) -> dict[str, Any]:
        raw_timeout = body.get("timeout")
        # Kimina clients send 0 for the default.
        timeout = _request_timeout(None if type(raw_timeout) in (int, float) and raw_timeout == 0 else raw_timeout)
        infotree = str(body.get("infotree_type" if legacy_verify else "infotree") or "")
        raw_items = body.get("codes" if legacy_verify else "snippets")
        if raw_items is None:
            items: list[Any] = []
        elif isinstance(raw_items, list):
            items = raw_items
        else:
            raise ValueError("snippets/codes must be a JSON list")
        id_field = "custom_id" if legacy_verify else "id"
        code_field = "proof" if legacy_verify else "code"
        alt_field = "code" if legacy_verify else "proof"

        slots: list[dict[str, Any] | concurrent.futures.Future[dict[str, Any]]] = []
        for idx, it in enumerate(items):
            if not isinstance(it, dict):
                raise ValueError("each snippet/code item must be a JSON object")
            item_id = str(it.get(id_field, idx))
            raw_code = it[code_field] if code_field in it else it.get(alt_field)
            if not isinstance(raw_code, str) or not raw_code.strip():
                slots.append(
                    {
                        id_field: item_id,
                        "time": 0.0,
                        "error": f"missing or empty {code_field}",
                        "response": None,
                    }
                )
                continue
            slots.append(
                self._executor.submit(
                    self._check_one_kimina,
                    item_id,
                    raw_code,
                    timeout=timeout,
                    infotree=infotree,
                    id_field=id_field,
                )
            )
        return {"results": [s.result() if isinstance(s, concurrent.futures.Future) else s for s in slots]}

    def health(self) -> dict[str, Any]:
        workers = [
            {
                "key": k,
                "engine": self.engine.name,
                "pid": w.ready_info.get("pid"),
                "alive": w.alive(),
                "busy": busy,
                "dirty_mib": round(w.parent_dirty_kib() / 1024.0, 1),
                "native": w.native,
                "startup_s": w.startup_s,
            }
            for k, w, busy in self._pool.workers()
        ]
        stats: dict[str, Any] = {
            **self._metrics.snapshot(),
            "cas": self.cas.stats(),
            "host": _host_metrics(self.state_dir),
        }
        if isinstance(self.engine, FirecrackerEngine):
            stats["snapshots"] = self.engine.snapshot_stats()
        return {
            "ok": True,
            "status": "ok",
            "build": BUILD_ID,
            "pid": os.getpid(),
            "engine": self.engine.name,
            "max_open": self._pool.max_open,
            "replicas": self._pool.replicas,
            "max_files": MAX_FILES,
            "max_inflight": self.max_inflight,
            "inflight": self._inflight_active,
            "memory_budget_mib": self._pool.memory_budget_kib // 1024,
            "cas_objects": stats["cas"]["objects"],
            "manifests_building": self.manifests.building_ids(),
            **(
                {"context_snapshots": stats["snapshots"]["context_snapshots"]}
                if "snapshots" in stats
                else {}
            ),
            "stats": stats,
            "workers": workers,
        }

    def close(self) -> None:
        self._executor.shutdown(wait=False)
        self.builds.close()
        if interrupt := getattr(self.engine, "interrupt", None):
            interrupt()
        self._pool.close()
        if close_engine := getattr(self.engine, "close", None):
            close_engine()


class ThreadingUnixHTTPServer(socketserver.ThreadingMixIn, socketserver.UnixStreamServer):
    daemon_threads = True


def _expected_token() -> str | None:
    tok = os.environ.get("LEANBOOST_REMOTE_TOKEN") or os.environ.get("LEAN_SERVER_API_KEY")
    return tok.strip() if tok and tok.strip() else None


def _hide_token() -> None:
    """Take the server's token out of its environment, once `make_handler` has read it: the Lean workers would inherit
    it, and the code of a checked file could print it, or read it in /proc of this process."""
    if _expected_token() is None:
        return
    for name in ("LEANBOOST_REMOTE_TOKEN", "LEAN_SERVER_API_KEY"):
        os.environ.pop(name, None)
    if sys.platform == "linux":
        with contextlib.suppress(OSError, AttributeError):
            ctypes.CDLL(None).prctl(4, 0, 0, 0, 0)  # PR_SET_DUMPABLE


def _request_timeout(value: Any, default: float = 60.0) -> float:
    """A request's `timeout` in seconds: positive and finite (a day at most), or `default` when it is absent."""
    if value is None:
        return default
    try:
        if isinstance(value, bool) or not isinstance(value, (int, float, str)):
            raise TypeError
        t = float(value)
    except (TypeError, ValueError):
        raise ValueError(f"timeout must be a number of seconds, not {value!r}") from None
    if not (math.isfinite(t) and 0 < t <= MAX_REQUEST_TIMEOUT_S):
        raise ValueError(f"timeout must be more than 0 and at most {MAX_REQUEST_TIMEOUT_S:g} seconds, not {value!r}")
    return t


class RemoteAuthError(RuntimeError):
    """A daemon answers on the socket but refuses this process's token: it is running, so it is not replaced."""


def make_handler(hub: RemoteSessionHub, last_activity: list[float], stop_event: threading.Event) -> type:
    expected_tok = _expected_token()

    class Handler(http.server.BaseHTTPRequestHandler):
        protocol_version = "HTTP/1.1"

        def address_string(self) -> str:
            return "unix"

        def log_message(self, fmt: str, *args: Any) -> None:
            return

        def _check_auth(self) -> bool:
            if expected_tok is None:
                return True
            hdr = self.headers.get("Authorization") or ""
            if hdr.startswith("Bearer ") and hmac.compare_digest(hdr[7:].strip(), expected_tok):
                return True
            self._send_json(401, {"ok": False, "error": "unauthorized"})
            return False

        def _read_body(self, max_bytes: int) -> bytes:
            if self.headers.get("Transfer-Encoding"):
                raise _HTTPError(411, "chunked transfer encoding is not supported; send Content-Length")
            cl = self.headers.get("Content-Length")
            if cl is None:
                return b""
            try:
                length = int(cl)
            except ValueError as exc:
                raise _HTTPError(400, f"invalid Content-Length: {cl!r}") from exc
            if length < 0:
                raise _HTTPError(400, f"invalid Content-Length: {length}")
            if length > max_bytes:
                raise _HTTPError(413, f"request body exceeds limit ({max_bytes} bytes)")
            if length == 0:
                return b""
            chunks: list[bytes] = []
            remaining = length
            while remaining > 0:
                chunk = self.rfile.read(remaining)
                if not chunk:
                    raise _HTTPError(400, "truncated request body")
                chunks.append(chunk)
                remaining -= len(chunk)
            return b"".join(chunks)

        def _send_json(self, code: int, payload: dict[str, Any]) -> None:
            raw = (json.dumps(payload, ensure_ascii=False) + "\n").encode("utf-8")
            self.send_response(code)
            self.send_header("Content-Type", "application/json; charset=utf-8")
            self.send_header("Content-Length", str(len(raw)))
            if code in (401, 403, 411, 413, 415):
                self.close_connection = True
                self.send_header("Connection", "close")
            self.end_headers()
            self.wfile.write(raw)

        def _norm_path(self) -> str:
            return self.path.split("?", 1)[0].rstrip("/") or "/"

        def do_GET(self) -> None:
            last_activity[0] = time.monotonic()
            try:
                if not self._check_auth():
                    return
                path = self._norm_path()
                if path in ("/health", "/api/health", "/api/v1/health"):
                    # Clients check `auth_required` before exposing the server on a TCP port.
                    self._send_json(200, {**hub.health(), "auth_required": expected_tok is not None})
                    return
                self._send_json(404, {"ok": False, "error": f"not found: {self.path}"})
            finally:
                last_activity[0] = time.monotonic()

        def do_POST(self) -> None:
            last_activity[0] = time.monotonic()
            try:
                if not self._check_auth():
                    return
                if self.headers.get("Origin"):
                    self._send_json(403, {"ok": False, "error": "cross-origin requests are not allowed"})
                    return
                path = self._norm_path()
                ctype = (self.headers.get("Content-Type") or "").split(";", 1)[0].strip().lower()
                if path == "/api/v1/cas/upload":
                    if ctype != "application/octet-stream":
                        self._send_json(415, {"ok": False, "error": "Content-Type must be application/octet-stream"})
                        return
                    raw = self._read_body(MAX_CAS_UPLOAD_BYTES)
                    stored = hub.cas.ingest_framed(raw)
                    self._send_json(200, {"ok": True, "stored": stored})
                    return

                if path == remote_build.COMPILED_PATH:
                    self._send_json(200, hub.builds.compiled(self._read_body(remote_build.MAX_COMPILED_BYTES)))
                    return

                if ctype != "application/json":
                    self._send_json(415, {"ok": False, "error": "Content-Type must be application/json"})
                    return
                raw = self._read_body(MAX_JSON_BODY_BYTES)
                body = json.loads(raw.decode("utf-8")) if raw else {}
                if not isinstance(body, dict):
                    raise ValueError("JSON request body must be an object")
                if path == "/api/v1/quit":
                    self._send_json(200, {"ok": True, "stopped": True})
                    stop_event.set()
                    return
                if path == "/api/v1/cas/missing":
                    missing = hub.cas.missing([str(d) for d in body.get("digests") or []])
                    self._send_json(200, {"ok": True, "missing": missing})
                    return
                if path == "/api/v1/cas/fetch":
                    sysroot = hub.manifests.resolve_sysroot(str(body.get("toolchain") or ""))
                    got = hub.cas.fetch(str(body.get("url") or ""), list(body.get("archives") or []),
                                        sysroot / "bin" / "leantar")
                    self._send_json(200, {"ok": True, "stored": got})
                    return
                if path == remote_build.START_PATH:
                    code, res = hub.builds.start(body)
                    self._send_json(code, res)
                    return
                if path == remote_build.STATUS_PATH:
                    self._send_json(200, hub.builds.status(str(body.get("id")), float(body.get("wait") or 0.0)))
                    return
                if path == remote_build.CANCEL_PATH:
                    self._send_json(200, hub.builds.cancel(str(body.get("id"))))
                    return
                if path == remote_build.OUTPUTS_PATH:
                    data = hub.builds.outputs(str(body.get("id")))
                    self.send_response(200)
                    self.send_header("Content-Type", "application/octet-stream")
                    self.send_header("Content-Length", str(len(data)))
                    self.end_headers()
                    self.wfile.write(data)
                    return
                if path == "/api/v1/manifests/ensure":
                    with hub.track_manifest_op():
                        tc = str(body.get("toolchain") or "")
                        info = hub.manifests.resolve_manifest(
                            tc,
                            body.get("lake_manifest"),
                            bootstrap=bool(body.get("bootstrap", False)),
                            build_native=bool(body.get("native", True)),
                        )
                        warm_info = None
                        if info["status"] == "ready" and bool(body.get("warm", False)):
                            warm_info = hub.warm_manifest(tc, info)
                    self._send_json(
                        200,
                        {
                            "ok": True,
                            "manifest_id": info["manifest_id"],
                            "status": info["status"],
                            "native": bool(info["native_preload"]),
                            **({"warm": warm_info} if warm_info is not None else {}),
                        },
                    )
                    return
                if path in ("/api/v1/session/execute", OVERLAY_EXECUTE_PATH):
                    if path == OVERLAY_EXECUTE_PATH:
                        body["overlay"] = True
                    code, res = hub.execute_session(body)
                    self._send_json(code, res)
                    return
                if path == "/api/check":
                    res = hub.execute_kimina_batch(body, legacy_verify=False)
                    self._send_json(200, res)
                    return
                if path == "/verify":
                    res = hub.execute_kimina_batch(body, legacy_verify=True)
                    self._send_json(200, res)
                    return
                self._send_json(404, {"ok": False, "error": f"not found: {self.path}"})
            except _HTTPError as exc:
                self._send_json(exc.status, {"ok": False, "error": exc.message})
            except ValueError as exc:
                self._send_json(400, {"ok": False, "error": str(exc)})
            except Exception as exc:
                self._send_json(500, {"ok": False, "error": str(exc)})
            finally:
                last_activity[0] = time.monotonic()

    return Handler


def _remote_http(sock_path: Path, method: str, path: str, body: dict[str, Any] | None = None, timeout: float = 5.0) -> dict[str, Any]:
    conn = UnixHTTPConnection(sock_path, timeout=timeout)
    raw = json.dumps(body).encode("utf-8") if body is not None else None
    headers: dict[str, str] = {"Accept": "application/json"}
    if raw is not None:
        headers["Content-Type"] = "application/json"
    if tok := _expected_token():
        headers["Authorization"] = f"Bearer {tok}"
    try:
        conn.request(method, path, body=raw, headers=headers)
        resp = conn.getresponse()
        data = resp.read()
        if resp.status == 401:
            raise RemoteAuthError(
                f"the leanboost remote daemon on {sock_path} refused "
                + ("this process's token" if tok else "a request without a token")
                + ": set LEANBOOST_REMOTE_TOKEN to the token it was started with, or stop it"
            )
        return json.loads(data.decode("utf-8"))
    finally:
        conn.close()


def _remote_daemon_build(sock_path: Path, engine_mode: str = "auto") -> str | None:
    """The build of the daemon answering on `sock_path`, or None. A daemon running another backend engine than
    the one asked for (`auto` accepts any) reports a build that matches nothing, so it is replaced. A daemon that
    refuses this process's token raises `RemoteAuthError`: it is running, and replacing it would orphan it."""
    with contextlib.suppress(OSError, ValueError, http.client.HTTPException):
        res = _remote_http(sock_path, "GET", "/health", timeout=3.0)
        if res.get("ok"):
            if engine_mode not in ("auto", str(res.get("engine"))):
                return f"{res.get('build', '')}+engine={res.get('engine')}"
            return str(res.get("build", ""))
    return None


def serve_remote_daemon(
    state_dir: Path,
    *,
    sock_path: Path | None = None,
    engine_mode: str = "auto",
    default_project: Path | None = None,
    max_open: int | None = None,
    memory_percent: float = DEFAULT_REMOTE_MEM_PCT,
    max_inflight: int | None = None,
    idle_seconds: float = DEFAULT_REMOTE_IDLE,
    replicas: int | None = None,
) -> int:
    with contextlib.suppress(ValueError, OSError):
        soft, hard = resource.getrlimit(resource.RLIMIT_NOFILE)
        if soft < 65536 and hard >= 4096:
            resource.setrlimit(resource.RLIMIT_NOFILE, (min(65536, hard), hard))
    state_dir = state_dir.resolve()
    state_dir.mkdir(parents=True, exist_ok=True, mode=0o700)
    os.chmod(state_dir, 0o700)
    sock = (sock_path or state_dir / "server.sock").resolve()
    sock.parent.mkdir(parents=True, exist_ok=True, mode=0o700)
    staging = sock.parent / f".server.sock.{os.getpid()}"
    staging.unlink(missing_ok=True)

    hub = RemoteSessionHub(
        state_dir,
        engine_mode=engine_mode,
        default_project=default_project,
        max_open=max_open,
        memory_percent=memory_percent,
        max_inflight=max_inflight,
        replicas=replicas,
    )
    stop_event = threading.Event()
    last_activity = [time.monotonic()]
    srv = ThreadingUnixHTTPServer(str(staging), make_handler(hub, last_activity, stop_event))
    _hide_token()
    os.chmod(staging, 0o600)
    os.replace(staging, sock)
    inode = sock.stat().st_ino
    pid_file = state_dir / "remote.pid"
    pid_file.write_text(f"{os.getpid()}\n", encoding="utf-8")

    def on_sig(*_: Any) -> None:
        stop_event.set()

    if threading.current_thread() is threading.main_thread():
        signal.signal(signal.SIGTERM, on_sig)
        signal.signal(signal.SIGINT, on_sig)
    srv.timeout = min(1.0, max(0.05, idle_seconds / 2.0)) if idle_seconds > 0 else 1.0
    print(json.dumps({"state": "running", "pid": os.getpid(), "sock": str(sock), "engine": hub.engine.name}), flush=True)

    try:
        while not stop_event.is_set():
            if idle_seconds > 0 and not hub.is_busy() and (time.monotonic() - last_activity[0]) >= idle_seconds:
                break
            srv.handle_request()
    finally:
        with contextlib.suppress(OSError):
            srv.server_close()
        with contextlib.suppress(OSError):
            if sock.exists() and sock.stat().st_ino == inode:
                sock.unlink()
        with contextlib.suppress(OSError, ValueError):
            if int(pid_file.read_text(encoding="utf-8")) == os.getpid():
                pid_file.unlink()
        hub.close()
        print(json.dumps({"state": "stopped", "pid": os.getpid()}), flush=True)
    return 0


def stop_remote_daemon(state_dir: Path, *, sock_path: Path | None = None, timeout: float = 15.0) -> bool:
    state_dir = state_dir.resolve()
    sock = (sock_path or state_dir / "server.sock").resolve()
    pid_file = state_dir / "remote.pid"
    pid: int | None = None
    with contextlib.suppress(OSError, ValueError):
        cand = int(pid_file.read_text(encoding="utf-8").strip())
        cmdline = Path(f"/proc/{cand}/cmdline").read_bytes().decode("utf-8", "replace").split("\0")
        if "leanboost.remote_server" in cmdline and "serve" in cmdline:
            pid = cand
        else:
            pid_file.unlink(missing_ok=True)

    with contextlib.suppress(OSError, ValueError, http.client.HTTPException, RemoteAuthError):
        _remote_http(sock, "POST", "/api/v1/quit", {}, timeout=4.0)

    if pid is not None:
        deadline = time.monotonic() + timeout
        while time.monotonic() < deadline:
            if not Path(f"/proc/{pid}").exists():
                break
            st = ""
            with contextlib.suppress(OSError):
                st = Path(f"/proc/{pid}/stat").read_text()
            if not st or ") Z " in st:
                break
            time.sleep(0.03)
        else:
            for sig in (signal.SIGTERM, signal.SIGKILL):
                with contextlib.suppress(ProcessLookupError):
                    os.kill(pid, sig)
                time.sleep(0.15)
    return True


def ensure_remote_daemon(
    state_dir: Path,
    *,
    sock_path: Path | None = None,
    engine_mode: str = "auto",
    default_project: Path | None = None,
    idle_seconds: float = DEFAULT_REMOTE_IDLE,
    max_open: int | None = None,
    memory_percent: float | None = None,
    max_inflight: int | None = None,
    replicas: int | None = None,
) -> Path:
    """Start or reuse a `remote_server` daemon matching `BUILD_ID`, returning its absolute socket path.

    The limits (`max_open`, `memory_percent`, `max_inflight`, `replicas`) go to a server this starts; a server
    that already runs keeps its own."""
    state_dir = state_dir.resolve()
    state_dir.mkdir(parents=True, exist_ok=True, mode=0o700)
    sock = (sock_path or state_dir / "server.sock").resolve()
    if _remote_daemon_build(sock, engine_mode) == BUILD_ID:
        return sock

    lock_path = state_dir / "remote.lock"
    with lock_path.open("a+") as lock_fp:
        fcntl.flock(lock_fp.fileno(), fcntl.LOCK_EX)
        cur = _remote_daemon_build(sock, engine_mode)
        if cur == BUILD_ID:
            return sock
        if cur is not None:
            stop_remote_daemon(state_dir, sock_path=sock)
        sock.unlink(missing_ok=True)
        log_path = state_dir / "remote.log"
        cmd = [
            sys.executable,
            "-m",
            "leanboost.remote_server",
            "serve",
            "--state-dir",
            str(state_dir),
            "--sock",
            str(sock),
            "--engine",
            engine_mode,
            "--idle",
            str(idle_seconds),
        ]
        if default_project is not None:
            cmd += ["--project", str(default_project)]
        limits = {"--max-open": max_open, "--memory-percent": memory_percent, "--max-inflight": max_inflight,
                  "--replicas": replicas}
        for flag, value in limits.items():
            if value is not None:
                cmd += [flag, str(value)]
        env = {**os.environ, "PYTHONPATH": str(Path(__file__).resolve().parents[1])}
        with log_path.open("ab") as log_fp:
            proc = subprocess.Popen(
                cmd,
                stdin=subprocess.DEVNULL,
                stdout=log_fp,
                stderr=subprocess.STDOUT,
                env=env,
                start_new_session=True,
            )
        deadline = time.monotonic() + 60.0
        while time.monotonic() < deadline:
            if proc.poll() is not None:
                tail = log_path.read_text(encoding="utf-8", errors="replace")[-1500:]
                raise RuntimeError(f"leanboost remote server exited ({proc.returncode}):\n{tail}")
            if _remote_daemon_build(sock, engine_mode) == BUILD_ID:
                proc.returncode = 0
                return sock
            time.sleep(0.03)
        proc.kill()
        raise RuntimeError(f"leanboost remote server failed to start within 60s; see {log_path}")


def build_parser() -> argparse.ArgumentParser:
    ap = argparse.ArgumentParser(prog="python -m leanboost.remote_server")
    sub = ap.add_subparsers(dest="cmd", required=True)

    for name in ("serve", "ensure"):
        p = sub.add_parser(name)
        p.add_argument("--state-dir", default=str(DEFAULT_REMOTE_DIR))
        p.add_argument("--sock", default=None)
        p.add_argument("--engine", choices=("auto", "firecracker", "local", "unix_socket"), default="auto")
        p.add_argument("--project", default=None)
        p.add_argument("--max-open", type=int, default=None)
        p.add_argument("--memory-percent", type=float, default=DEFAULT_REMOTE_MEM_PCT)
        p.add_argument("--max-inflight", type=int, default=None,
                       help="requests run at once, over all headers (default: the CPUs, at most 4, or --replicas if more)")
        p.add_argument("--replicas", type=int, default=None,
                       help=f"workers per import header, started while requests wait (default {DEFAULT_REPLICAS})")
        p.add_argument("--idle", type=float, default=DEFAULT_REMOTE_IDLE)
        p.add_argument("--json", action="store_true")

    p_stop = sub.add_parser("stop")
    p_stop.add_argument("--state-dir", default=str(DEFAULT_REMOTE_DIR))
    p_stop.add_argument("--sock", default=None)

    p_stat = sub.add_parser("status")
    p_stat.add_argument("--state-dir", default=str(DEFAULT_REMOTE_DIR))
    p_stat.add_argument("--sock", default=None)
    return ap


def main(argv: list[str] | None = None) -> int:
    args = build_parser().parse_args(argv)
    try:
        return _cli(args)
    except RemoteAuthError as exc:
        print(f"leanboost-remote: {exc}", file=sys.stderr)
        return 1


def _cli(args: argparse.Namespace) -> int:
    sdir = Path(args.state_dir).expanduser().resolve()
    sock = Path(args.sock).expanduser().resolve() if args.sock else None

    if args.cmd == "serve":
        return serve_remote_daemon(
            sdir,
            sock_path=sock,
            engine_mode=args.engine,
            default_project=Path(args.project).expanduser().resolve() if args.project else None,
            max_open=args.max_open,
            memory_percent=args.memory_percent,
            max_inflight=args.max_inflight,
            idle_seconds=args.idle,
            replicas=args.replicas,
        )
    if args.cmd == "ensure":
        ensured = ensure_remote_daemon(
            sdir,
            sock_path=sock,
            engine_mode=args.engine,
            default_project=Path(args.project).expanduser().resolve() if args.project else None,
            idle_seconds=args.idle,
            max_open=args.max_open,
            memory_percent=args.memory_percent,
            max_inflight=args.max_inflight,
            replicas=args.replicas,
        )
        health = _remote_http(ensured, "GET", "/health", timeout=5.0)
        print(json.dumps({"ok": True, "sock": str(ensured), "build": BUILD_ID, "engine": health.get("engine")}))
        return 0
    if args.cmd == "stop":
        stop_remote_daemon(sdir, sock_path=sock)
        print(json.dumps({"ok": True, "stopped": True}))
        return 0
    if args.cmd == "status":
        target = sock or (sdir / "server.sock")
        if not target.exists():
            print(json.dumps({"ok": False, "running": False}))
            return 1
        print(json.dumps(_remote_http(target, "GET", "/health", timeout=5.0), indent=2))
        return 0
    return 2


if __name__ == "__main__":
    sys.exit(main())
