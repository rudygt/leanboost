"""Command-incremental Lean session engine (`check`, `goals`, `try`, statement keys for `lookup`).

A bounded LRU pool (`MAX_OPEN = 2` import headers by default) of warm session worker processes
(`worker/Session.lean`):
  - Dynamically linked against `libleanshared` with automatic `LD_PRELOAD` of native `Mathlib` `.so`s
  - `LEANBOOST_LEAK_ENV=1`, `MIMALLOC_ALLOW_THP=0`, tactic warmup, `markDeep`, and `sealHeap`
  - Incremental per-command `Command.State` checkpoints in the parent (`infoState.enabled := false`)
  - Ephemeral `fork()` child execution for the active tail command, mid-file `goals`, mid-file `try`
    (with hard timeout `SIGKILL`), and `NormStmtExpr` `lookup` — zero parent memory drift.
"""

from __future__ import annotations

import argparse
import contextlib
import fcntl
import hashlib
import json
import os
import pwd
import re
import shutil
import signal
import socket
import subprocess
import sys
import tempfile
import threading
import time
import tomllib
from collections import OrderedDict
from pathlib import Path
from typing import Any

from .statements import QUERY_NAME, statement_sources, strip_covered_imports
from .toolchain import (
    checkout_context,
    discover_native_preload,
    find_checkout,
    find_lean_sysroot,
    lean_version,
    link_lean_dynamic,
    resolve_project_env,
)

WORKER_DIR = Path(__file__).resolve().parent / "worker"
SESSION_LEAN = WORKER_DIR / "Session.lean"
RUNTIME_C = WORKER_DIR / "runtime.c"
REPL_URL = "https://github.com/leanprover-community/repl"
LOGIN_HOME = Path(pwd.getpwuid(os.getuid()).pw_dir)
CACHE_ROOT = Path(os.environ.get("LEANBOOST_CACHE") or LOGIN_HOME / ".cache" / "leanboost")
DEFAULT_SESSIONS_ROOT = CACHE_ROOT / "sessions"
DEFAULT_MAX_OPEN = int(os.environ.get("LEANBOOST_MAX_OPEN", "2"))
DEFAULT_IDLE_SECONDS = float(os.environ.get("LEANBOOST_SESSION_IDLE", "900"))
MAX_PARENT_DIRTY_KIB = int(os.environ.get("LEANBOOST_MAX_PARENT_DIRTY_MIB", "900")) * 1024

_IMPORT_RE = re.compile(r"^(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?([^\s-]+)")
# Lean's header error for an import whose `.olean` is missing (`importModules`).
_MISSING_OLEAN_RE = re.compile(r"object file '([^']+)' of module (\S+) does not exist")
_UNKNOWN_PREFIX_RE = re.compile(r"unknown module prefix '([^']+)'")


def ensure_repl(sysroot: Path, *, cache_dir: Path | None = None) -> Path:
    """A build of the Lean REPL for this toolchain: `LEANBOOST_REPL_DIR`, or the REPL's tag for the toolchain's
    Lean version (`v4.37.0-rc1`), cloned and built once under the cache."""
    if explicit := os.environ.get("LEANBOOST_REPL_DIR"):
        return Path(explicit)
    tag = f"v{lean_version(sysroot)}"
    repl_dir = (cache_dir or CACHE_ROOT / "repl") / tag
    if (repl_dir / ".lake" / "build" / "ir" / "REPL").is_dir():
        return repl_dir
    repl_dir.parent.mkdir(parents=True, exist_ok=True)
    with open(repl_dir.parent / f"{tag}.lock", "w") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        if not (repl_dir / "lakefile.toml").is_file() and not (repl_dir / "lakefile.lean").is_file():
            shutil.rmtree(repl_dir, ignore_errors=True)
            clone = subprocess.run(["git", "clone", "-q", "--depth", "1", "--branch", tag, REPL_URL, str(repl_dir)],
                                   capture_output=True, text=True)
            if clone.returncode != 0:
                raise RuntimeError(
                    f"the Lean REPL has no tag {tag} for this toolchain ({clone.stderr.strip()}); "
                    "build a matching REPL and point LEANBOOST_REPL_DIR at it"
                )
        _, env = resolve_project_env(project_dir=None, sysroot=sysroot)
        env["ELAN_TOOLCHAIN"] = str(sysroot)
        subprocess.run([str(sysroot / "bin" / "lake"), "build"], cwd=repl_dir, env=env, check=True)
    return repl_dir


def ensure_session_binary(*, sysroot: Path | None = None, cache_dir: Path | None = None) -> Path:
    """Compile `worker/Session.lean` and `worker/runtime.c`, link them with the REPL's objects against
    `libleanshared`, and keep the result under a key of every input."""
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

    cache_dir.mkdir(parents=True, exist_ok=True)
    h = hashlib.sha256(b"leanboost-session-v1\0")
    h.update(SESSION_LEAN.read_bytes())
    h.update(RUNTIME_C.read_bytes())
    h.update(str(resolved_sysroot).encode("utf-8"))
    for obj in repl_objs:
        st = obj.stat()
        h.update(f"{obj.name}:{st.st_size}:{st.st_mtime_ns}".encode())
    key = h.hexdigest()[:16]

    bin_path = cache_dir / f"leanboost_session-{key}"
    if bin_path.is_file():
        return bin_path

    _, env = resolve_project_env(project_dir=None, sysroot=resolved_sysroot)
    env["LEAN_PATH"] = f"{repl_lib}:{resolved_sysroot / 'lib' / 'lean'}"

    build_dir = cache_dir / f"build-session-{key}"
    build_dir.mkdir(parents=True, exist_ok=True)
    lean_copy = build_dir / "Session.lean"
    c_path = build_dir / "Session.c"
    o_path = build_dir / "Session.o"
    runtime_o = build_dir / "runtime.o"
    tmp_bin = build_dir / f"leanboost_session.{os.getpid()}"

    shutil.copy2(SESSION_LEAN, lean_copy)
    cc = shutil.which("cc") or shutil.which("gcc") or "cc"
    subprocess.run(
        [cc, "-O2", "-c", "-fPIC", f"-I{resolved_sysroot / 'include'}", str(RUNTIME_C), "-o", str(runtime_o)],
        cwd=build_dir,
        env=env,
        check=True,
    )
    subprocess.run(
        [str(resolved_sysroot / "bin" / "lean"), "-c", str(c_path), "Session.lean"],
        cwd=build_dir,
        env=env,
        check=True,
    )
    subprocess.run(
        [str(resolved_sysroot / "bin" / "leanc"), "-c", "-O2", str(c_path), "-o", str(o_path)],
        cwd=build_dir,
        env=env,
        check=True,
    )
    link_lean_dynamic(resolved_sysroot, [o_path, *repl_objs, runtime_o], tmp_bin, env=env)
    os.replace(tmp_bin, bin_path)
    return bin_path


def _flatten_options(table: dict[str, Any], prefix: str = "") -> dict[str, str]:
    out: dict[str, str] = {}
    for k, v in table.items():
        name = f"{prefix}{k}"
        if isinstance(v, dict):
            out.update(_flatten_options(v, f"{name}."))
        else:
            out[name] = ("true" if v else "false") if isinstance(v, bool) else str(v)
    return out


def read_lakefile(root: Path | None) -> dict[str, Any]:
    if root is None or not (root / "lakefile.toml").is_file():
        return {}
    return tomllib.loads((root / "lakefile.toml").read_text(encoding="utf-8"))


def lean_options_for(lakefile: dict[str, Any], module_name: str) -> dict[str, str]:
    """The `-D` options Lake passes when compiling `module_name`: the package's `leanOptions`,
    overridden by those of the `lean_lib` whose roots or globs own the module.
    Only `lakefile.toml` is read; a `lakefile.lean` project gets Lean's defaults."""
    opts = _flatten_options(lakefile.get("leanOptions") or {})
    top = module_name.split(".", 1)[0]
    for lib in lakefile.get("lean_lib") or []:
        roots = lib.get("roots") or [lib.get("name")]
        globs = [g.split(".", 1)[0] for g in lib.get("globs") or []]
        if top in roots or top in globs:
            opts.update(_flatten_options(lib.get("leanOptions") or {}))
            break
    return opts


def extract_header_info(file_path: Path, root: Path | None = None) -> dict[str, Any]:
    """Extract exact header source through the last `import` line, module name, and header key."""
    text = file_path.read_text(encoding="utf-8")
    lines = text.splitlines(keepends=True)
    imports: list[str] = []
    last_header_idx = -1
    is_module = False
    block_depth = 0

    for idx, raw in enumerate(lines):
        s = raw.strip()
        if block_depth > 0 or (s.startswith("/-") and not s.startswith("/-!")):
            block_depth += s.count("/-") - s.count("-/")
            continue
        if not s or s.startswith("--"):
            continue
        if s in ("module", "prelude"):
            if s == "module":
                is_module = True
            last_header_idx = idx
            continue
        if m := _IMPORT_RE.match(s):
            imports.append(m.group(1))
            last_header_idx = idx
            continue
        break

    header_src = "".join(lines[: last_header_idx + 1]) if last_header_idx >= 0 else ""
    rel_path = file_path.name
    mod_name = file_path.stem
    if root is not None:
        try:
            rel = file_path.resolve().relative_to(root.resolve())
            rel_path = rel.as_posix()
            mod_name = ".".join(rel.with_suffix("").parts)
        except ValueError:
            rel_path = str(file_path)
    return {
        "header_src": header_src,
        "is_module": is_module,
        "imports": tuple(imports) if imports else ("Init",),
        "has_explicit_imports": bool(imports),
        "rel_path": rel_path,
        "module_name": mod_name,
    }


def _private_dirty_kib(pid: int) -> int:
    try:
        txt = Path(f"/proc/{pid}/smaps_rollup").read_text(encoding="utf-8")
        m = re.search(r"^Private_Dirty:\s+(\d+) kB", txt, re.MULTILINE)
        return int(m.group(1)) if m else 0
    except OSError:
        return 0


class ParentTimeout(RuntimeError):
    pass


class HeaderSessionWorker:
    """One warm session worker parent serving a specific `(sysroot, lean_path, header_sig)`."""

    def __init__(
        self,
        *,
        session_bin: Path,
        sysroot: Path,
        lean_path: tuple[str, ...],
        header_src: str,
        init_rel_path: str,
        module_name: str,
        package_name: str,
        lean_options: dict[str, str],
        project_dir: Path | None = None,
        imports_sig: str = "",
    ) -> None:
        self.sysroot = sysroot
        self.lean_path = lean_path
        self.header_src = header_src
        self.imports_sig = imports_sig
        self.lock = threading.Lock()
        self.tmp_dir = Path(tempfile.mkdtemp(prefix="leanboost-fsw-"))
        self._req_seq = 0

        hdr_file = self.tmp_dir / "header.lean"
        hdr_file.write_text(header_src, encoding="utf-8")

        lib_lean = str(sysroot / "lib" / "lean")
        full_lp = ":".join([*lean_path, lib_lean])
        env = dict(os.environ)
        env["LEAN_SYSROOT"] = str(sysroot)
        env["LEAN_PATH"] = full_lp
        env["LD_LIBRARY_PATH"] = f"{lib_lean}:{env['LD_LIBRARY_PATH']}" if env.get("LD_LIBRARY_PATH") else lib_lean
        env["LEANBOOST_HEADER_FILE"] = str(hdr_file)
        env["LEANBOOST_FILE_NAME"] = init_rel_path
        env["LEANBOOST_MODULE_NAME"] = module_name
        env["LEANBOOST_PACKAGE"] = package_name
        env["LEANBOOST_OPTIONS"] = json.dumps(lean_options)
        env["LEANBOOST_LEAK_ENV"] = "1"
        env["MIMALLOC_ALLOW_THP"] = "0"
        if "LD_PRELOAD" not in env:
            if preload := discover_native_preload(project_dir=project_dir, lean_path=full_lp, env=env):
                env["LD_PRELOAD"] = preload

        self.native_preloaded = bool(env.get("LD_PRELOAD"))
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

    def dirty_kib(self) -> int:
        return _private_dirty_kib(self.pid)

    def _send_line(self, line: str, timeout: float | None = None) -> dict[str, Any]:
        """One request line, one reply line. The parent elaborates a file's unchanged prefix before
        it forks, so a slow command there would block the reply; past `timeout` the parent is killed
        and the pool starts a fresh one on the next request."""
        assert self.proc.stdin is not None and self.proc.stdout is not None
        fired = threading.Event()

        def expire() -> None:
            fired.set()
            self.proc.kill()

        watchdog = threading.Timer(timeout, expire) if timeout else None
        if watchdog:
            watchdog.start()
        try:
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

    def execute(self, payload: dict[str, Any], *, timeout: float = 60.0) -> dict[str, Any]:
        with self.lock:
            self._req_seq += 1
            req_path = self.tmp_dir / f"req_{self._req_seq}.json"
            resp_path = self.tmp_dir / f"resp_{self._req_seq}.json"
            full_payload = {**payload, "resp_path": str(resp_path)}
            req_path.write_text(json.dumps(full_payload, ensure_ascii=False), encoding="utf-8")
            try:
                t0 = time.monotonic()
                try:
                    ack = self._send_line(f"CMD {req_path}", timeout=timeout)
                except ParentTimeout as exc:
                    return {"ok": False, "status": "timeout", "error": str(exc), "wall_ms": round((time.monotonic() - t0) * 1000.0, 2)}
                if not ack.get("forked"):
                    if ack.get("header_changed"):
                        return {"ok": False, "header_changed": True}
                    if resp_path.is_file():
                        data = json.loads(resp_path.read_text(encoding="utf-8"))
                        data["wall_ms"] = round((time.monotonic() - t0) * 1000.0, 2)
                        return data
                    return {"ok": False, "error": ack.get("error", "request rejected")}

                cpid = int(ack["pid"])
                deadline = max(t0 + timeout, time.monotonic() + 1.0)
                timed_out = False
                while not resp_path.is_file():
                    if time.monotonic() >= deadline:
                        timed_out = True
                        with contextlib.suppress(ProcessLookupError):
                            os.kill(cpid, signal.SIGKILL)
                        break
                    # Check if child already exited without writing resp_path (crash / OOM)
                    st_txt = ""
                    with contextlib.suppress(OSError):
                        st_txt = Path(f"/proc/{cpid}/stat").read_text(encoding="utf-8")
                    if not st_txt or ") Z " in st_txt:
                        break
                    time.sleep(0.004)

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
                req_path.unlink(missing_ok=True)
                resp_path.unlink(missing_ok=True)

    def check_file(self, file_path: Path, rel_path: str, module_name: str, *, timeout: float = 300.0) -> dict[str, Any]:
        return self.execute(
            {"op": "check", "file_path": str(file_path), "rel_path": rel_path, "module_name": module_name},
            timeout=timeout,
        )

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


class FileSessionPool:
    """Bounded LRU pool (`max_open` warm import headers) serving `check`, `goals`, `try`, and `lookup`."""

    def __init__(
        self,
        *,
        root: Path | None = None,
        max_open: int = DEFAULT_MAX_OPEN,
        lean_options: dict[str, str] | None = None,
        session_bin: Path | None = None,
    ) -> None:
        self.root = root.resolve() if root is not None else find_checkout(Path.cwd())
        self.max_open = max(1, max_open)
        self._lakefile = read_lakefile(self.root)
        self.package_name = str(self._lakefile.get("name") or "")
        self._lean_options_override = lean_options
        self._sysroot: Path | None = None
        self._session_bin = session_bin
        self._pool_lock = threading.Lock()
        self._workers: OrderedDict[str, HeaderSessionWorker] = OrderedDict()
        self._source_imports: dict[Path, tuple[tuple[int, int], tuple[str, ...]]] = {}
        self._confirmed: dict[str, tuple[Any, ...]] = {}
        self._reflog_cache: tuple[tuple[int, int] | None, int] | None = None

    def _resolve_context(self, imports: tuple[str, ...]) -> tuple[Path, tuple[str, ...]]:
        if self.root is not None and (self.root / "lean-toolchain").is_file() and (self.root / ".lake").is_dir():
            ctx = checkout_context(self.root, imports)
            return ctx.sysroot, ctx.lean_path
        has_lake = self.root is not None and (
            (self.root / "lakefile.toml").is_file() or (self.root / "lakefile.lean").is_file()
        )
        sysroot, env = resolve_project_env(project_dir=self.root if has_lake else None, sysroot=self._sysroot)
        lp = tuple(p for p in env.get("LEAN_PATH", "").split(":") if p and p != str(sysroot / "lib" / "lean"))
        return sysroot, lp

    def lean_options(self, module_name: str) -> dict[str, str]:
        if self._lean_options_override is not None:
            return dict(self._lean_options_override)
        return lean_options_for(self._lakefile, module_name)

    def _imports_sig(self, sysroot: Path, lean_path: tuple[str, ...], imports: tuple[str, ...]) -> str:
        """Order-independent fingerprint of `(sysroot, lean_path, imports)` and their `.olean` mtimes/sizes."""
        h = hashlib.sha256(str(sysroot).encode("utf-8"))
        for d in lean_path:
            h.update(f"\0LP:{d}".encode())
        for imp in sorted(set(imports)):
            rel = Path(*imp.split(".")).with_suffix(".olean")
            mtime_sz = "missing"
            for d in (*lean_path, str(sysroot / "lib" / "lean")):
                p = Path(d) / rel
                if p.is_file():
                    st = p.stat()
                    mtime_sz = f"{p}:{st.st_mtime_ns}:{st.st_size}"
                    break
            h.update(f"\0IMP:{imp}:{mtime_sz}".encode())
        return h.hexdigest()[:16]

    def _header_key(
        self, sysroot: Path, lean_path: tuple[str, ...], is_module: bool, imports: tuple[str, ...], options: dict[str, str]
    ) -> str:
        h = hashlib.sha256(f"{sysroot}\0{is_module}\0{json.dumps(options, sort_keys=True)}".encode())
        h.update(f"\0SIG:{self._imports_sig(sysroot, lean_path, imports)}".encode())
        for imp in imports:
            h.update(f"\0ORD:{imp}".encode())
        return h.hexdigest()[:16]

    def _find_reusable_lookup_worker(self, imports_sig: str) -> HeaderSessionWorker | None:
        """Reuse any live warm worker whose exact import `.olean` set matches `imports_sig`."""
        with self._pool_lock:
            for key, w in reversed(self._workers.items()):
                if w.imports_sig == imports_sig and w.alive() and w.dirty_kib() <= MAX_PARENT_DIRTY_KIB:
                    self._workers.move_to_end(key)
                    return w
        return None

    def _get_worker_for_header(
        self,
        *,
        header_src: str,
        is_module: bool,
        imports: tuple[str, ...],
        rel_path: str,
        module_name: str,
        force_restart: bool = False,
    ) -> tuple[HeaderSessionWorker, bool]:
        sysroot, lean_path = self._resolve_context(imports)
        if self._session_bin is None:
            self._session_bin = ensure_session_binary(sysroot=sysroot)
        options = self.lean_options(module_name)
        imports_sig = self._imports_sig(sysroot, lean_path, imports)
        key = self._header_key(sysroot, lean_path, is_module, imports, options)

        evicted: list[HeaderSessionWorker] = []
        with self._pool_lock:
            existing = self._workers.get(key)
            if existing is not None:
                if force_restart or not existing.alive() or existing.dirty_kib() > MAX_PARENT_DIRTY_KIB:
                    self._workers.pop(key, None)
                    evicted.append(existing)
                else:
                    self._workers.move_to_end(key)
                    return existing, False

            while len(self._workers) >= self.max_open:
                _, old_w = self._workers.popitem(last=False)
                evicted.append(old_w)

        for w in evicted:
            w.close()

        new_w = HeaderSessionWorker(
            session_bin=self._session_bin,
            sysroot=sysroot,
            lean_path=lean_path,
            header_src=header_src,
            init_rel_path=rel_path,
            module_name=module_name,
            package_name=self.package_name,
            lean_options=options,
            project_dir=self.root,
            imports_sig=imports_sig,
        )
        with self._pool_lock:
            # Handle race if another thread inserted the same key concurrently
            if race_w := self._workers.get(key):
                new_w.close()
                self._workers.move_to_end(key)
                return race_w, False
            while len(self._workers) >= self.max_open:
                _, old_w = self._workers.popitem(last=False)
                old_w.close()
            self._workers[key] = new_w
            return new_w, True

    def _get_worker_for_file(self, file_path: Path, *, force_restart: bool = False) -> tuple[HeaderSessionWorker, dict[str, Any], bool]:
        info = extract_header_info(file_path, self.root)
        w, cold = self._get_worker_for_header(
            header_src=info["header_src"],
            is_module=info["is_module"],
            imports=info["imports"],
            rel_path=info["rel_path"],
            module_name=info["module_name"],
            force_restart=force_restart,
        )
        return w, info, cold

    def _unbuilt_imports(self, res: dict[str, Any], own: list[str]) -> list[str]:
        """This package's modules that the file's imports need but that have no `.olean` in the checkout.

        Lake copies a module's outputs into `.lake/build` from its artifact cache only when a build asks
        for them, so a checkout whose cache is fully installed can still lack an import's `.olean`. Lean
        then reports it once at the header and every later line fails with a follow-on error. When the
        build directory has no outputs under a module prefix at all, Lean names the prefix ("unknown module
        prefix 'TauCeti'") rather than a module; the file's own imports under it stand in for it, since
        building the prefix's root module would build the whole library. Only the root package's build
        directory counts: dependencies are not this checkout's to build."""
        if self.root is None:
            return []
        build = str(self.root / ".lake" / "build") + os.sep
        texts = [str(d.get("message", "")) for d in res.get("diagnostics") or []] + [str(res.get("error") or "")]
        texts += [str(m) for m in res.get("header_errors") or []]
        missing = {m.group(2) for t in texts for m in _MISSING_OLEAN_RE.finditer(t) if m.group(1).startswith(build)}
        prefixes = {m.group(1) for t in texts for m in _UNKNOWN_PREFIX_RE.finditer(t)}
        return sorted(missing | {m for m in own if m.split(".", 1)[0] in prefixes})

    def _own_source(self, module: str) -> Path | None:
        source = self.root / (module.replace(".", "/") + ".lean") if self.root is not None else None
        return source if source is not None and source.is_file() else None

    def _imports_of(self, source: Path) -> tuple[str, ...]:
        st = source.stat()
        stamp = (st.st_mtime_ns, st.st_size)
        cached = self._source_imports.get(source)
        if cached is None or cached[0] != stamp:
            info = extract_header_info(source)
            cached = (stamp, info["imports"] if info["has_explicit_imports"] else ())
            self._source_imports[source] = cached
        return cached[1]

    def _reflog_head_path(self) -> Path | None:
        if self.root is None:
            return None
        dot_git = self.root / ".git"
        if dot_git.is_dir():
            return dot_git / "logs" / "HEAD"
        if dot_git.is_file():
            try:
                first = dot_git.read_text(encoding="utf-8", errors="ignore").splitlines()[0]
                if first.startswith("gitdir:"):
                    gitdir = Path(first.split(":", 1)[1].strip())
                    if not gitdir.is_absolute():
                        gitdir = (self.root / gitdir).resolve()
                    return gitdir / "logs" / "HEAD"
            except (OSError, IndexError):
                return None
        return None

    def _checked_out_ns(self) -> int:
        """When the checkout last moved to another commit, from Git's reflog; 0 when there is no reflog.

        Git writes the files it checks out, so their sources are newer than `.olean`s the build cache
        restores with their own, older times; only a source written after this counts as edited.
        Cached by `.git/logs/HEAD`'s `(mtime_ns, size)` so repeated `goals`/`try` calls avoid spawning `git`."""
        reflog = self._reflog_head_path()
        stamp: tuple[int, int] | None = None
        if reflog is not None:
            try:
                st = reflog.stat()
                stamp = (st.st_mtime_ns, st.st_size)
            except OSError:
                stamp = None
            if self._reflog_cache is not None and self._reflog_cache[0] == stamp:
                return self._reflog_cache[1]
        try:
            out = subprocess.run(
                ["git", "log", "-g", "-n", "200", "--date=unix", "--format=%H %gd %gs", "HEAD"],
                cwd=self.root, capture_output=True, text=True, timeout=30,
            ).stdout
        except (OSError, subprocess.TimeoutExpired):
            return 0
        ns = 0
        entries = [line.split(" ", 2) for line in out.splitlines() if line.count(" ") >= 2]
        for i, (commit, selector, subject) in enumerate(entries):
            moved = i + 1 == len(entries) or entries[i + 1][0] != commit
            if moved and subject.startswith(("checkout:", "reset:")) and (m := re.search(r"\{(\d+)\}", selector)):
                ns = (int(m.group(1)) + 1) * 1_000_000_000  # the reflog keeps whole seconds
                break
        if reflog is not None:
            self._reflog_cache = (stamp, ns)
        return ns

    def _stale_imports(self, p: Path) -> tuple[list[str], dict[str, tuple[Any, ...]]]:
        """This package's modules that `p` imports, directly or not, whose `.olean` predates an edit.

        Lean loads an import's `.olean` without comparing it with the source, so after an edit to an
        imported module every check of an importer would run against the old declarations. A module is
        affected when its source was edited since the checkout last moved, or when one of its imports is
        affected; an affected module is stale when its `.olean` is missing (Lake deletes a module's outputs
        when its build fails) or older than its edited source or than an affected import's `.olean`. Lake
        restores cached outputs with old times, so a module Lake has confirmed up to date is not stale
        again until one of those files changes. Unaffected modules without an `.olean` are left to the
        restore that follows Lean's own error. Returns the stale modules and the fingerprint of every
        affected module."""
        if self.root is None:
            return [], {}
        since = self._checked_out_ns()
        lib = self.root / ".lake" / "build" / "lib" / "lean"

        def stamp(path: Path) -> tuple[int, int] | None:
            try:
                st = path.stat()
            except OSError:
                return None
            return st.st_mtime_ns, st.st_size

        def olean(module: str) -> Path:
            return lib / (module.replace(".", "/") + ".olean")

        affected: dict[str, bool] = {}
        visiting: set[str] = set()
        stale: list[str] = []
        fingerprints: dict[str, tuple[Any, ...]] = {}

        def visit(module: str) -> bool:
            if module in affected:
                return affected[module]
            if module in visiting:
                return False  # a cycle back here is Lake's to report
            source = self._own_source(module)
            if source is None:
                affected[module] = False
                return False
            visiting.add(module)
            try:
                imports = [m for m in self._imports_of(source) if self._own_source(m) is not None]
                dirty = [m for m in imports if visit(m)]
            finally:
                visiting.discard(module)
            src = stamp(source)
            out = stamp(olean(module))
            edited = src is not None and src[0] > since
            is_affected = edited or bool(dirty)
            affected[module] = is_affected
            if is_affected and src is not None:
                inputs = [src[0] if edited else 0] + [(stamp(olean(m)) or (0, 0))[0] for m in dirty]
                fingerprints[module] = (src, out, tuple(stamp(olean(m)) for m in dirty))
                if out is None or (max(inputs) > out[0] and self._confirmed.get(module) != fingerprints[module]):
                    stale.append(module)
            return is_affected

        for m in self._imports_of(p):
            if self._own_source(m) is not None:
                visit(m)
        return sorted(stale), fingerprints

    def _lake_build(self, modules: list[str], timeout: float) -> tuple[bool, str]:
        lake = shutil.which("lake") or str(find_lean_sysroot() / "bin" / "lake")
        env = dict(os.environ)
        # Keep Lake's artifact cache readable (restores/unpacks CI caches) without writing back:
        # leaving LAKE_ARTIFACT_CACHE unset avoids chmod/copy-up of read-only shared Mathlib
        # overlays and avoids duplicating unpacked CI archives into LAKE_CACHE_DIR/artifacts/.
        if env.get("LEANBOOST_LAKE_CACHE_WRITABLE", "").strip().lower() not in ("1", "true", "yes", "on"):
            val = env.get("LAKE_ARTIFACT_CACHE")
            if val is not None and val.strip().lower() not in ("0", "false", "no", "off", ""):
                env.pop("LAKE_ARTIFACT_CACHE", None)
        try:
            built = subprocess.run(
                [lake, "build", *modules], cwd=self.root, env=env, capture_output=True, text=True, timeout=timeout
            )
            return built.returncode == 0, (built.stdout or "") + (built.stderr or "")
        except subprocess.TimeoutExpired:
            return False, f"timed out after {timeout:.0f}s"
        except OSError as exc:
            return False, str(exc)

    def _restoring_imports(self, p: Path, run: Any, timeout: float, *, diagnostics: bool = False) -> dict[str, Any]:
        """Run `run(force_restart)` against up-to-date imports, or say plainly that they could not be built.

        Imports of this package whose `.olean` predates an edit are rebuilt before the run. Imports that
        lack their `.olean` show up as Lean's error at the header: they are built (Lake restores them from
        its cache) and the run is repeated. Either build takes every import of `p` whose source is in this
        checkout, since Lean names only the first `.olean` it cannot load, and Lake restores or rebuilds the
        outputs of those imports and of their own imports in one pass."""
        own = [m for m in self._imports_of(p) if self._own_source(m) is not None]
        built: list[str] = []
        took = 0.0

        def build(modules: list[str], outdated: list[str], unbuilt: list[str], res: dict[str, Any]) -> dict | None:
            nonlocal took
            started = time.monotonic()
            ok, output = self._lake_build(modules, timeout)
            took += time.monotonic() - started
            built.extend(modules)
            if ok:
                return None
            reasons = []
            if outdated:
                reasons.append(f"imported module {', '.join(outdated)} changed since its `.olean` was built")
            if unbuilt:
                reasons.append(f"imported module {', '.join(unbuilt)} has no build outputs in this checkout")
            tail = "\n".join(output.strip().splitlines()[-15:])
            message = f"{'; '.join(reasons)}, and `lake build {' '.join(modules)}` failed:\n{tail}"
            failed = dict(res, ok=False, error=message)
            if diagnostics or "diagnostics" in res:
                failed["diagnostics"] = [
                    {"severity": "error", "message": message, "line": 1, "col": 0, "end_line": 1, "end_col": 0}
                ]
            return failed

        stale, before = self._stale_imports(p)
        force_restart = False
        if stale:
            unbuilt = [m for m in stale if before[m][1] is None]
            outdated = [m for m in stale if before[m][1] is not None]
            rel = {"rel_path": extract_header_info(p, self.root)["rel_path"]}
            if failed := build(sorted({*stale, *own}), outdated, unbuilt, rel):
                return failed
            _, after = self._stale_imports(p)
            self._confirmed.update(after)
            # A rebuilt `.olean` may be a transitive import, which the warm header's key does not see.
            force_restart = after != before
        res = run(force_restart)
        if missing := self._unbuilt_imports(res, own):
            if failed := build(sorted({*missing, *own}), [], missing, res):
                return failed
            res = run(True)
        if built:
            res["built_imports"] = sorted(set(built))
            res["build_s"] = round(took, 2)
        return res

    def check(self, file_path: Path, *, timeout: float = 300.0) -> dict[str, Any]:
        p = file_path.resolve()

        def run(force_restart: bool) -> dict[str, Any]:
            w, info, cold = self._get_worker_for_file(p, force_restart=force_restart)
            args = (p, info["rel_path"], info["module_name"])
            res = w.check_file(*args, timeout=timeout)
            if res.get("header_changed"):
                w, info, cold = self._get_worker_for_file(p, force_restart=True)
                res = w.check_file(*args, timeout=timeout)
            res["rel_path"] = info["rel_path"]
            res["cold_parent"] = cold
            res["parent_startup_s"] = w.startup_s if cold else 0.0
            res["native_preloaded"] = w.native_preloaded
            return res

        return self._restoring_imports(p, run, timeout, diagnostics=True)

    def _execute(self, p: Path, payload: dict[str, Any], timeout: float, force_restart: bool) -> dict[str, Any]:
        w, info, cold = self._get_worker_for_file(p, force_restart=force_restart)
        payload = dict(payload, rel_path=info["rel_path"], module_name=info["module_name"])
        res = w.execute(payload, timeout=timeout)
        if res.get("header_changed"):
            w, info, cold = self._get_worker_for_file(p, force_restart=True)
            res = w.execute(payload, timeout=timeout)
        res["rel_path"] = info["rel_path"]
        res["cold_parent"] = cold
        if header_errors := w.ready_info.get("header_errors"):
            res["header_errors"] = header_errors
        return res

    def goals(self, file_path: Path, line: int, *, col: int | None = None, timeout: float = 60.0) -> dict[str, Any]:
        p = file_path.resolve()
        payload: dict[str, Any] = {
            "op": "goals",
            "file_path": str(p),
            "line": int(line),
        }
        if col is not None:
            payload["col"] = int(col)
        return self._restoring_imports(p, lambda force: self._execute(p, payload, timeout, force), timeout)

    def try_tactic(
        self,
        file_path: Path,
        line: int,
        tactic: str,
        *,
        col: int | None = None,
        timeout: float = 10.0,
    ) -> dict[str, Any]:
        p = file_path.resolve()
        payload: dict[str, Any] = {
            "op": "try",
            "file_path": str(p),
            "line": int(line),
            "tactic": tactic,
        }
        if col is not None:
            payload["col"] = int(col)
        return self._restoring_imports(p, lambda force: self._execute(p, payload, timeout, force), timeout)

    def statement_key(
        self,
        statement: str,
        *,
        imports: tuple[str, ...],
        opens: tuple[str, ...] = (),
        file_path: Path | None = None,
        timeout: float = 60.0,
    ) -> dict[str, Any]:
        """The `NormStmtExpr` key of `statement` elaborated against `imports`, in the shape of
        `ForkEngine.compute_norm_key`. Reuses any warm worker already holding the exact same import set;
        when `file_path` is a `module` file, boots a module worker so `importArts` omits `.olean.private`
        and subsequent `check` calls share the same parent. Falls back to `file_path`'s cached local
        environment if the statement mentions declarations defined in `file_path` itself."""
        p = file_path.resolve() if file_path is not None and file_path.is_file() else None
        info = extract_header_info(p, self.root) if p is not None else None
        sysroot, lean_path = self._resolve_context(imports)

        def run(force_restart: bool) -> dict[str, Any]:
            w = None if force_restart else self._find_reusable_lookup_worker(self._imports_sig(sysroot, lean_path, imports))
            if w is None:
                if p is not None and info is not None and info["is_module"] and set(imports) == set(info["imports"]):
                    w, _, _ = self._get_worker_for_file(p, force_restart=force_restart)
                elif info is not None and info["is_module"]:
                    w, _ = self._get_worker_for_header(
                        header_src="module\n" + "".join(f"public import {m}\n" for m in imports),
                        is_module=True,
                        imports=imports,
                        rel_path="<lookup>",
                        module_name="",
                        force_restart=force_restart,
                    )
                else:
                    w, _ = self._get_worker_for_header(
                        header_src="".join(f"import {m}\n" for m in imports),
                        is_module=False,
                        imports=imports,
                        rel_path="<lookup>",
                        module_name="",
                        force_restart=force_restart,
                    )
            rel_path = info["rel_path"] if info is not None else ""
            header_errors = list(w.ready_info.get("header_errors") or [])
            errors: list[str] = []
            for src in statement_sources(strip_covered_imports(statement, list(imports)), opens):
                payload: dict[str, Any] = {"op": "lookup", "src": src}
                if rel_path:
                    payload["rel_path"] = rel_path
                res = w.execute(payload, timeout=timeout)
                thms = [t for t in res.get("theorems") or [] if t.get("decl_name") == QUERY_NAME]
                if res.get("ok") and thms:
                    return {
                        "ok": True,
                        "norm_key": thms[0]["norm_key"],
                        "norm_keys_any_level_order": thms[0].get("norm_keys") or [thms[0]["norm_key"]],
                        "decl_name": thms[0]["decl_name"],
                        "level_params": thms[0].get("level_params", []),
                        "source": src,
                        "used_file_env": bool(res.get("used_file_env")),
                    }
                diags = res.get("diagnostics") or []
                errors.append(diags[0]["message"] if diags else str(res.get("error") or res))
            informative = [e for e in errors if not e.startswith(("unexpected token", "expected"))]
            out: dict[str, Any] = {
                "ok": False,
                "error": f"could not elaborate statement: {(informative or errors or ['unknown'])[0]}",
            }
            if header_errors:
                out["header_errors"] = header_errors
            return out

        if p is not None:
            return self._restoring_imports(p, run, timeout)
        return run(False)

    def status(self) -> dict[str, Any]:
        with self._pool_lock:
            workers = [
                {
                    "key": k,
                    "pid": w.pid,
                    "alive": w.alive(),
                    "dirty_mib": round(w.dirty_kib() / 1024.0, 1),
                    "native": w.native_preloaded,
                    "startup_s": w.startup_s,
                }
                for k, w in self._workers.items()
            ]
        return {"ok": True, "root": str(self.root) if self.root else None, "max_open": self.max_open, "workers": workers}

    def close(self) -> None:
        with self._pool_lock:
            ws = list(self._workers.values())
            self._workers.clear()
        for w in ws:
            w.close()


# ---------------------------------------------------------------------------
# Unix-socket daemon & client helpers
# ---------------------------------------------------------------------------


def default_session_dir(root: Path | None) -> Path:
    if explicit := os.environ.get("LEANBOOST_SESSION_DIR"):
        return Path(explicit)
    tag = hashlib.sha256(str(root or Path.cwd()).encode("utf-8")).hexdigest()[:16]
    return DEFAULT_SESSIONS_ROOT / tag


def _read_sock_line(conn: socket.socket) -> bytes:
    chunks: list[bytes] = []
    while True:
        chunk = conn.recv(1 << 16)
        if not chunk:
            break
        chunks.append(chunk)
        if b"\n" in chunk:
            break
    return b"".join(chunks)


def _rpc(sock_path: Path, req: dict[str, Any], timeout: float) -> dict[str, Any]:
    with socket.socket(socket.AF_UNIX, socket.SOCK_STREAM) as s:
        s.settimeout(timeout)
        s.connect(str(sock_path))
        s.sendall(json.dumps(req, ensure_ascii=False).encode("utf-8") + b"\n")
        raw = _read_sock_line(s)
    if not raw:
        raise ConnectionError(f"Session daemon {sock_path} closed connection without reply")
    return json.loads(raw.decode("utf-8"))


def session_rpc(session_dir: Path, req: dict[str, Any], timeout: float) -> dict[str, Any]:
    """A request to the session daemon serving `session_dir`, which must already be running."""
    return _rpc(session_dir / "session.sock", req, timeout)


def ensure_daemon(session_dir: Path, root: Path | None, *, max_open: int = DEFAULT_MAX_OPEN) -> Path:
    session_dir.mkdir(parents=True, exist_ok=True, mode=0o700)
    sock_path = session_dir / "session.sock"
    with contextlib.suppress(FileNotFoundError, ConnectionRefusedError, OSError):
        if _rpc(sock_path, {"op": "ping"}, 3.0).get("ok"):
            return sock_path

    lock_path = session_dir / "session.lock"
    with lock_path.open("a+") as lock_fp:
        fcntl.flock(lock_fp.fileno(), fcntl.LOCK_EX)
        with contextlib.suppress(FileNotFoundError, ConnectionRefusedError, OSError):
            if _rpc(sock_path, {"op": "ping"}, 3.0).get("ok"):
                return sock_path

        sock_path.unlink(missing_ok=True)
        log_path = session_dir / "daemon.log"
        cmd = [
            sys.executable,
            "-m",
            "leanboost.session",
            "serve",
            "--session-dir",
            str(session_dir),
            "--max-open",
            str(max_open),
        ]
        if root is not None:
            cmd += ["--root", str(root)]
        env = {**os.environ, "PYTHONPATH": str(Path(__file__).resolve().parents[1])}
        with log_path.open("ab") as log_fp:
            proc = subprocess.Popen(
                cmd,
                stdin=subprocess.DEVNULL,
                stdout=log_fp,
                stderr=subprocess.STDOUT,
                env=env,
                cwd=str(root or Path.cwd()),
                start_new_session=True,
            )
        deadline = time.monotonic() + 300.0
        while time.monotonic() < deadline:
            if proc.poll() is not None:
                tail = log_path.read_text(encoding="utf-8", errors="replace")[-1500:]
                raise RuntimeError(f"leanboost session daemon exited ({proc.returncode}):\n{tail}")
            with contextlib.suppress(FileNotFoundError, ConnectionRefusedError, OSError):
                if _rpc(sock_path, {"op": "ping"}, 2.0).get("ok"):
                    proc.returncode = 0  # detached daemon; prevent Popen.__del__ ResourceWarning
                    return sock_path
            time.sleep(0.02)
        proc.kill()
        with contextlib.suppress(OSError, subprocess.TimeoutExpired):
            proc.wait(timeout=2.0)
        raise RuntimeError(f"leanboost session daemon failed to start within 300s; see {log_path}")


def serve_daemon(
    session_dir: Path,
    *,
    root: Path | None = None,
    max_open: int = DEFAULT_MAX_OPEN,
    idle_seconds: float = DEFAULT_IDLE_SECONDS,
) -> int:
    session_dir.mkdir(parents=True, exist_ok=True, mode=0o700)
    sock_path = session_dir / "session.sock"
    staging = session_dir / f".session.sock.{os.getpid()}"
    staging.unlink(missing_ok=True)

    pool = FileSessionPool(root=root, max_open=max_open)
    srv = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
    srv.bind(str(staging))
    srv.listen(64)
    os.replace(staging, sock_path)
    inode = sock_path.stat().st_ino
    (session_dir / "daemon.pid").write_text(f"{os.getpid()}\n", encoding="utf-8")

    stop_event = threading.Event()
    last_activity = [time.monotonic()]

    def handle_conn(conn: socket.socket) -> None:
        with conn:
            try:
                raw = _read_sock_line(conn)
                if not raw:
                    return
                last_activity[0] = time.monotonic()
                req = json.loads(raw.decode("utf-8"))
                op = req.get("op")
                if op == "ping":
                    res: dict[str, Any] = {"ok": True, "pid": os.getpid()}
                elif op == "status":
                    res = pool.status()
                elif op == "quit":
                    res = {"ok": True, "stopped": True}
                    conn.sendall(json.dumps(res).encode("utf-8") + b"\n")
                    stop_event.set()
                    return
                elif op == "check":
                    res = pool.check(Path(req["file_path"]), timeout=float(req.get("timeout", 300.0)))
                elif op == "goals":
                    res = pool.goals(
                        Path(req["file_path"]),
                        int(req["line"]),
                        col=int(req["col"]) if req.get("col") is not None else None,
                        timeout=float(req.get("timeout", 60.0)),
                    )
                elif op == "try":
                    res = pool.try_tactic(
                        Path(req["file_path"]),
                        int(req["line"]),
                        str(req["tactic"]),
                        col=int(req["col"]) if req.get("col") is not None else None,
                        timeout=float(req.get("timeout", 10.0)),
                    )
                elif op == "statement_key":
                    fp = Path(req["file_path"]) if req.get("file_path") else None
                    res = pool.statement_key(
                        str(req["statement"]),
                        imports=tuple(req["imports"]),
                        opens=tuple(req.get("opens") or ()),
                        file_path=fp,
                        timeout=float(req.get("timeout", 60.0)),
                    )
                else:
                    res = {"ok": False, "error": f"Unknown op: {op!r}"}
                last_activity[0] = time.monotonic()
                conn.sendall(json.dumps(res, ensure_ascii=False).encode("utf-8") + b"\n")
            except Exception as exc:
                with contextlib.suppress(OSError):
                    conn.sendall(json.dumps({"ok": False, "error": str(exc)}).encode("utf-8") + b"\n")

    def on_sigterm(*_: Any) -> None:
        stop_event.set()

    signal.signal(signal.SIGTERM, on_sigterm)
    signal.signal(signal.SIGINT, on_sigterm)
    srv.settimeout(1.0)
    print(
        json.dumps({"state": "running", "pid": os.getpid(), "root": str(pool.root), "sock": str(sock_path)}),
        flush=True,
    )

    try:
        while not stop_event.is_set():
            if idle_seconds > 0 and (time.monotonic() - last_activity[0]) >= idle_seconds:
                break
            try:
                conn, _ = srv.accept()
            except TimeoutError:
                continue
            except OSError:
                break
            threading.Thread(target=handle_conn, args=(conn,), daemon=True).start()
    finally:
        with contextlib.suppress(OSError):
            srv.close()
        with contextlib.suppress(OSError):
            if sock_path.exists() and sock_path.stat().st_ino == inode:
                sock_path.unlink()
        pool.close()
        print(json.dumps({"state": "stopped", "pid": os.getpid()}), flush=True)
    return 0


def stop_daemon(session_dir: Path, *, timeout: float = 15.0) -> bool:
    sock_path = session_dir / "session.sock"
    pid_file = session_dir / "daemon.pid"
    pid: int | None = None
    if pid_file.is_file():
        with contextlib.suppress(OSError, ValueError):
            pid = int(pid_file.read_text(encoding="utf-8").strip())

    with contextlib.suppress(OSError, ValueError, ConnectionError):
        _rpc(sock_path, {"op": "quit"}, timeout=5.0)

    if pid is not None:
        deadline = time.monotonic() + timeout
        while time.monotonic() < deadline:
            try:
                os.kill(pid, 0)
            except ProcessLookupError:
                return True
            time.sleep(0.02)
        with contextlib.suppress(ProcessLookupError):
            os.kill(pid, signal.SIGTERM)
            time.sleep(0.2)
            os.kill(pid, signal.SIGKILL)
    return True


# ---------------------------------------------------------------------------
# CLI Entrypoints (`check`, `goals`, `try`, `lookup`, `serve`, `stop`)
# ---------------------------------------------------------------------------


def _resolve_root(explicit_root: str | None, target_file: Path | None = None) -> Path | None:
    if explicit_root:
        return Path(explicit_root).resolve()
    if env_root := os.environ.get("LEANBOOST_ROOT"):
        return Path(env_root).resolve()
    return find_checkout(target_file.resolve().parent if target_file else Path.cwd())


def cli_check(args: argparse.Namespace) -> int:
    files = [Path(f).resolve() for f in args.files]
    missing = [str(f) for f in files if not f.is_file()]
    if missing:
        print(f"leanboost-check: no such file: {', '.join(missing)}", file=sys.stderr)
        return 2
    root = _resolve_root(args.root, files[0])
    sdir = Path(args.session_dir) if args.session_dir else default_session_dir(root)
    sock = ensure_daemon(sdir, root)

    any_failed = False
    for f in files:
        res = _rpc(sock, {"op": "check", "file_path": str(f), "timeout": args.timeout}, timeout=args.timeout + 30.0)
        if args.json:
            print(json.dumps(res, ensure_ascii=False))
        else:
            rel = res.get("rel_path") or str(f)
            for d in res.get("diagnostics") or []:
                print(f"{rel}:{d['line']}:{d['col']}: {d['severity']}: {d['message']}")
            if not res.get("ok") and not res.get("diagnostics"):
                print(f"leanboost-check: {rel}: {res.get('error', 'check failed')}", file=sys.stderr)
        if not res.get("ok"):
            any_failed = True
    return 1 if any_failed else 0


def cli_goals(args: argparse.Namespace) -> int:
    f = Path(args.file).resolve()
    if not f.is_file():
        print(f"leanboost-goals: no such file: {args.file}", file=sys.stderr)
        return 2
    root = _resolve_root(args.root, f)
    sdir = Path(args.session_dir) if args.session_dir else default_session_dir(root)
    sock = ensure_daemon(sdir, root)
    res = _rpc(
        sock,
        {"op": "goals", "file_path": str(f), "line": args.line, "col": args.col, "timeout": args.timeout},
        timeout=args.timeout + 30.0,
    )
    if args.json:
        print(json.dumps(res, ensure_ascii=False))
        return 0 if res.get("ok") else 1
    if not res.get("ok"):
        print(f"leanboost-goals: {res.get('error', 'no goals found')}", file=sys.stderr)
        for d in res.get("diagnostics") or []:
            print(f"{res.get('rel_path', f)}:{d['line']}:{d['col']}: {d['severity']}: {d['message']}", file=sys.stderr)
        return 1

    gb = res.get("goals_before") or []
    ga = res.get("goals_after") or []
    print(f"# {res.get('rel_path')}:{res.get('line')}:{res.get('col')} ({res.get('elab_ms', 0):.0f} ms) — tactic: {res.get('tactic', '').splitlines()[0] if res.get('tactic') else '?'}")
    for i, g in enumerate(gb, 1):
        if len(gb) > 1:
            print(f"--- goal {i}/{len(gb)} ---")
        print(g)
    if not res.get("is_sorry") and ga != gb:
        print(f"\n# after tactic ({len(ga)} goal(s)):")
        if not ga:
            print("no goals")
        for g in ga:
            print(g)
    return 0


def cli_try(args: argparse.Namespace) -> int:
    f = Path(args.file).resolve()
    if not f.is_file():
        print(f"leanboost-try: no such file: {args.file}", file=sys.stderr)
        return 2
    root = _resolve_root(args.root, f)
    sdir = Path(args.session_dir) if args.session_dir else default_session_dir(root)
    sock = ensure_daemon(sdir, root)
    res = _rpc(
        sock,
        {
            "op": "try",
            "file_path": str(f),
            "line": args.line,
            "col": args.col,
            "tactic": args.tactic,
            "timeout": args.timeout,
        },
        timeout=args.timeout + 30.0,
    )
    if args.json:
        print(json.dumps(res, ensure_ascii=False))
        return 0 if res.get("ok") else 1

    status = res.get("status", "error")
    ms = res.get("elab_ms") or res.get("wall_ms") or 0.0
    if status == "proved":
        print(f"PROVED ({ms:.0f} ms): no goals remaining")
        return 0
    if status == "ok":
        ga = res.get("goals_after") or []
        print(f"OK ({ms:.0f} ms): {len(ga)} goal(s) remaining:")
        for i, g in enumerate(ga, 1):
            if len(ga) > 1:
                print(f"--- goal {i}/{len(ga)} ---")
            print(g)
        return 0
    if status == "timeout":
        print(f"TIMEOUT ({res.get('wall_ms', 0):.0f} ms): {res.get('error')}", file=sys.stderr)
        return 1

    if err := res.get("error"):
        print(f"ERROR ({ms:.0f} ms): {err}", file=sys.stderr)
    for d in res.get("diagnostics") or []:
        print(f"{d['severity']}: {d['message']}", file=sys.stderr)
    return 1


def build_parser() -> argparse.ArgumentParser:
    ap = argparse.ArgumentParser(
        prog="leanboost-session", description="Incremental Lean file sessions: check, goals, try, statement lookup."
    )
    sub = ap.add_subparsers(dest="cmd", required=True)

    p_serve = sub.add_parser("serve", help="Run the session daemon on a Unix socket")
    p_serve.add_argument("--session-dir", required=True)
    p_serve.add_argument("--root", default=None)
    p_serve.add_argument("--max-open", type=int, default=DEFAULT_MAX_OPEN)
    p_serve.add_argument("--idle", type=float, default=DEFAULT_IDLE_SECONDS)

    p_stop = sub.add_parser("stop", help="Stop a running session daemon")
    p_stop.add_argument("--session-dir", default=None)
    p_stop.add_argument("--root", default=None)

    p_status = sub.add_parser("status", help="Show warm workers in the session daemon")
    p_status.add_argument("--session-dir", default=None)
    p_status.add_argument("--root", default=None)

    p_check = sub.add_parser("check", help="Incrementally check one or more Lean files")
    p_check.add_argument("files", nargs="+")
    p_check.add_argument("--root", default=None)
    p_check.add_argument("--session-dir", default=None)
    p_check.add_argument("--timeout", type=float, default=300.0)
    p_check.add_argument("--json", action="store_true")

    p_goals = sub.add_parser("goals", help="Show open proof goals at <file> <line> [col]")
    p_goals.add_argument("file")
    p_goals.add_argument("line", type=int)
    p_goals.add_argument("--col", type=int, default=None)
    p_goals.add_argument("--root", default=None)
    p_goals.add_argument("--session-dir", default=None)
    p_goals.add_argument("--timeout", type=float, default=60.0)
    p_goals.add_argument("--json", action="store_true")

    p_try = sub.add_parser("try", help="Try a tactic at <file> <line> in an isolated forked child without editing <file>")
    p_try.add_argument("file")
    p_try.add_argument("line", type=int)
    p_try.add_argument("tactic")
    p_try.add_argument("--col", type=int, default=None)
    p_try.add_argument("--timeout", type=float, default=10.0)
    p_try.add_argument("--root", default=None)
    p_try.add_argument("--session-dir", default=None)
    p_try.add_argument("--json", action="store_true")

    return ap


def main(argv: list[str] | None = None) -> int:
    args = build_parser().parse_args(argv)
    if args.cmd == "serve":
        return serve_daemon(
            Path(args.session_dir),
            root=Path(args.root).resolve() if args.root else None,
            max_open=args.max_open,
            idle_seconds=args.idle,
        )
    if args.cmd == "stop":
        root = _resolve_root(args.root)
        sdir = Path(args.session_dir) if args.session_dir else default_session_dir(root)
        stop_daemon(sdir)
        return 0
    if args.cmd == "status":
        root = _resolve_root(args.root)
        sdir = Path(args.session_dir) if args.session_dir else default_session_dir(root)
        sock = sdir / "session.sock"
        if not sock.exists():
            print(json.dumps({"ok": False, "running": False}))
            return 1
        print(json.dumps(_rpc(sock, {"op": "status"}, 5.0), indent=2))
        return 0
    if args.cmd == "check":
        return cli_check(args)
    if args.cmd == "goals":
        return cli_goals(args)
    if args.cmd == "try":
        return cli_try(args)
    return 2


if __name__ == "__main__":
    sys.exit(main())
