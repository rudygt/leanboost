"""Command-incremental Lean session engine (`check`, `goals`, `try`, statement keys for `lookup`).

A bounded LRU pool (`MAX_OPEN = 2` import headers by default) of warm session worker processes
(`worker/Session.lean`):
  - Dynamically linked against `libleanshared` with automatic preloading of native `Mathlib` libraries (`LD_PRELOAD`, `DYLD_INSERT_LIBRARIES` on macOS)
  - imports leaked as persistent (`leakEnv`), `MIMALLOC_ALLOW_THP=0`, tactic warmup, `markDeep`, and `sealHeap`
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
import re
import select
import shutil
import signal
import socket
import stat
import subprocess
import sys
import tempfile
import textwrap
import threading
import time
import tomllib
from collections.abc import Callable
from pathlib import Path
from typing import Any

from . import places, procinfo, progress
from .config import setting
from .engine import Engine, Worker, WorkerSpec, default_engine
from .header import scan_header
from .pool import DEFAULT_REPLICAS, MAX_FILES, Lease, WorkerPool
from .statements import QUERY_NAME, statement_sources, strip_covered_imports
from .toolchain import (
    CACHE_ROOT,
    DYLIB_SUFFIX,
    checkout_context,
    dependency_dir,
    discover_native_preload,
    find_checkout,
    project_lake,
    resolve_project_env,
)

DEFAULT_SESSIONS_ROOT = CACHE_ROOT / "sessions"
DEFAULT_MAX_OPEN = int(os.environ.get("LEANBOOST_MAX_OPEN", "2"))
DEFAULT_IDLE_SECONDS = float(os.environ.get("LEANBOOST_SESSION_IDLE", "900"))
# The share of the machine's memory a project's warm workers may hold together (their parents' private memory;
# the mapped `.olean` files are shared and reclaimable, so they do not count).
DEFAULT_MEMORY_PERCENT = float(os.environ.get("LEANBOOST_MEMORY_PERCENT", "50"))


def _build_id() -> str:
    pkg = Path(__file__).resolve().parent
    h = hashlib.sha256()
    for p in sorted(pkg.rglob("*")):
        if p.suffix in (".py", ".lean", ".c") and "__pycache__" not in p.parts:
            h.update(p.relative_to(pkg).as_posix().encode() + b"\0" + p.read_bytes() + b"\0")
    return h.hexdigest()[:16]


# Taken at import, so a daemon reports the code it runs even after the files change under it.
BUILD_ID = _build_id()


def _cgroup_dirs() -> list[Path]:
    """The process's cgroup v2 directory and every ancestor up to `/sys/fs/cgroup`."""
    root = Path("/sys/fs/cgroup")
    dirs: list[Path] = []
    with contextlib.suppress(OSError):
        for line in Path("/proc/self/cgroup").read_text(encoding="utf-8").splitlines():
            parts = line.split(":", 2)
            if len(parts) == 3 and parts[0] == "0":
                rel = parts[2].strip().lstrip("/")
                cur = (root / rel) if rel else root
                while True:
                    if cur not in dirs:
                        dirs.append(cur)
                    if cur == root or cur.parent == cur:
                        break
                    cur = cur.parent
    if root not in dirs:
        dirs.append(root)
    return dirs


def machine_memory_kib() -> int:
    """Physical memory (`MemTotal`), bounded by the tightest cgroup v2 `memory.max` in the process's hierarchy."""
    total = procinfo.physical_memory_kib()
    for cg in _cgroup_dirs():
        with contextlib.suppress(OSError, ValueError):
            limit = (cg / "memory.max").read_text().strip()
            if limit and limit != "max":
                lim_kib = int(limit) // 1024
                total = min(total, lim_kib) if total else lim_kib
    return total

# Lean's header error for an import whose `.olean` is missing (`importModules`).
_MISSING_OLEAN_RE = re.compile(r"object file '([^']+)' of module (\S+) does not exist")
_UNKNOWN_PREFIX_RE = re.compile(r"unknown module prefix '([^']+)'")
# Reflog subjects of HEAD moves that write no files.
_RECORDS_ONLY = ("commit:", "commit (amend):", "commit (initial):")
# Why an imported module of the package is built before a check, as `_stale_imports` reports it.
_UNBUILT = "has no build outputs in this checkout"
_EDITED = "changed since its `.olean` was built"
_MOVED = "was built before the checkout last moved"


def _flatten_options(table: dict[str, Any], prefix: str = "") -> dict[str, str]:
    out: dict[str, str] = {}
    for k, v in table.items():
        name = f"{prefix}{k}"
        if isinstance(v, dict):
            out.update(_flatten_options(v, f"{name}."))
        else:
            out[name] = ("true" if v else "false") if isinstance(v, bool) else str(v)
    return out


class LakefileError(RuntimeError):
    def __init__(self, message: str, *, source: str = "lakefile.lean") -> None:
        super().__init__(message)
        self.source = source


def _config_entry_present(path: Path) -> bool:
    """Return True if `path` exists as a directory entry (including dangling symlinks); False only when absent."""
    try:
        os.lstat(path)
    except FileNotFoundError:
        return False
    except OSError as exc:
        raise LakefileError(str(exc), source=path.name) from exc
    return True


def read_lakefile(root: Path | None) -> dict[str, Any]:
    """The project's Lake configuration as `lakefile.toml` would hold it.

    A `lakefile.lean` is Lean code: Lake evaluates it and translates the result (`lake translate-config
    toml`, about 3 s for Mathlib's), kept under the cache by the file's content.
    """
    if root is None:
        return {}
    toml = root / "lakefile.toml"
    if _config_entry_present(toml):
        try:
            return tomllib.loads(toml.read_bytes().decode("utf-8"))
        except (OSError, UnicodeDecodeError, tomllib.TOMLDecodeError) as exc:
            raise LakefileError(str(exc), source=toml.name) from exc
    lean = root / "lakefile.lean"
    if not _config_entry_present(lean):
        return {}
    try:
        raw = lean.read_bytes()
        raw.decode("utf-8")
    except (OSError, UnicodeDecodeError) as exc:
        raise LakefileError(str(exc), source=lean.name) from exc
    key = hashlib.sha256(str(root).encode() + b"\0" + raw).hexdigest()[:16]
    cached = CACHE_ROOT / "lakefiles" / f"{key}.toml"
    if not cached.is_file():
        try:
            lake = project_lake(root)
        except RuntimeError as exc:
            raise LakefileError(str(exc), source=lean.name) from exc
        with tempfile.TemporaryDirectory(prefix="leanboost-lakefile-") as tmp:
            out = Path(tmp) / "lakefile.toml"
            try:
                done = subprocess.run([lake, "translate-config", "toml", str(out)], cwd=root, capture_output=True,
                                      text=True, timeout=600, check=False)
            except (OSError, subprocess.TimeoutExpired) as exc:
                raise LakefileError(str(exc), source=lean.name) from exc
            if done.returncode != 0 or not out.is_file():
                raise LakefileError(
                    (done.stderr or done.stdout).strip()[-600:] or f"exit {done.returncode}",
                    source=lean.name,
                )
            try:
                cached.parent.mkdir(parents=True, exist_ok=True)
                tmp_cached = cached.with_suffix(f".tmp{os.getpid()}")
                shutil.copyfile(out, tmp_cached)
                os.replace(tmp_cached, cached)
            except OSError as exc:
                raise LakefileError(str(exc), source=lean.name) from exc
    try:
        return tomllib.loads(cached.read_bytes().decode("utf-8"))
    except (OSError, UnicodeDecodeError, tomllib.TOMLDecodeError) as exc:
        raise LakefileError(str(exc), source=lean.name) from exc


def lean_options_for(lakefile: dict[str, Any], module_name: str) -> dict[str, str]:
    """The options Lean runs `module_name` with in the editor: the package's `leanOptions`, overridden by
    those of the `lean_lib` whose roots or globs own the module. Command-line-only arguments
    (`moreLeanArgs`, such as `-Dwarn.sorry=false`) are left out, as the editor leaves them out."""
    opts = _flatten_options(lakefile.get("leanOptions") or {})
    top = module_name.split(".", 1)[0]
    for lib in lakefile.get("lean_lib") or []:
        roots = lib.get("roots") or [lib.get("name")]
        globs = [g.split(".", 1)[0] for g in lib.get("globs") or []]
        if top in roots or top in globs:
            opts.update(_flatten_options(lib.get("leanOptions") or {}))
            break
    return opts


# What a worker holds a header to (`HeaderSpec` in `Session.lean`): whether it is a `module`, whether it is a
# `prelude`, and each import as `import_spec` gives it. A worker answers `header_changed` to a request whose
# header differs in any of these, so workers that share requests must agree on all of them.
HeaderSpec = tuple[bool, bool, tuple[tuple[str, bool, bool, bool], ...]]


def import_spec(
    name: str, is_module: bool, *, public: bool = False, meta: bool = False, all_: bool = False
) -> tuple[str, bool, bool, bool]:
    """An import as Lean reads it (`Lean.Import`): its module, `import all`, whether it is exported (every
    import of a file that is not a `module` is), and `meta import`."""
    return name, all_, public or not is_module, meta


def extract_header_info(
    file_path: Path, root: Path | None = None, *, text: str | None = None
) -> dict[str, Any]:
    """Extract exact header source through the last `import` line, module name, and header key."""
    if text is None:
        text = file_path.read_text(encoding="utf-8")
    hdr = scan_header(text)
    imports = list(hdr.names)
    import_specs = [import_spec(i.name, hdr.is_module, public=i.public, meta=i.meta, all_=i.all)
                    for i in hdr.imports]
    is_module, prelude = hdr.is_module, hdr.prelude
    header_src = text[: hdr.end]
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
        "header_spec": (is_module, prelude, tuple(import_specs)),
        "imports": tuple(imports) if imports else ("Init",),
        "has_explicit_imports": bool(imports),
        "rel_path": rel_path,
        "module_name": mod_name,
    }


def apply_edits(
    base_text: str,
    edits: list[dict[str, Any]],
    *,
    target: Path | None = None,
    root: Path | None = None,
) -> str:
    """Apply exact-match search/replace edits to `base_text` in memory.

    Each entry is ``{"old": str, "new": str}`` with an optional ``"file"`` path. When ``"file"`` and
    ``target`` are given, the entry must resolve to ``target``: in-memory overlays apply to one file
    (cross-file edits require building the imported module on disk). Every ``old`` string must be
    non-empty and occur exactly once in the text at its step in the sequence."""
    target_resolved = target.resolve() if target is not None else None
    text = base_text
    for idx, edit in enumerate(edits, 1):
        if not isinstance(edit, dict):
            raise ValueError(f"edit #{idx} must be an object with 'old' and 'new' strings")
        raw_file = edit.get("file")
        if raw_file is not None:
            if not isinstance(raw_file, str) or not raw_file:
                raise ValueError(f"edit #{idx}: 'file' must be a non-empty string")
            if target_resolved is not None:
                ef = Path(raw_file)
                candidates = [ef.resolve()] if ef.is_absolute() else [
                    *([(root / ef).resolve()] if root is not None else []),
                    (Path.cwd() / ef).resolve(),
                ]
                if target_resolved not in candidates:
                    raise ValueError(
                        f"edit #{idx} targets {raw_file!r}, not {target}; "
                        "in-memory --edits supports one target file (cross-file edits require building on disk)"
                    )
        old, new = edit.get("old"), edit.get("new")
        if not isinstance(old, str) or not isinstance(new, str):
            raise ValueError(f"edit #{idx} must have string 'old' and 'new' fields")
        if not old:
            raise ValueError(f"edit #{idx}: 'old' must be non-empty")
        start = text.find(old)
        if start < 0:
            raise ValueError(f"edit #{idx}: 'old' text not found in {target or 'input'}")
        if text.find(old, start + 1) != -1:
            raise ValueError(f"edit #{idx}: 'old' text matched more than once in {target or 'input'} (must be unique)")
        text = text[:start] + new + text[start + len(old):]
    return text


def load_overlay_text(
    target: Path,
    *,
    content_path: str | None = None,
    edits_path: str | None = None,
    root: Path | None = None,
    base_text: str | None = None,
) -> str | None:
    """Resolve dry-run overlay text from `--content PATH` or `--edits PATH` (`-` reads stdin).

    Returns ``None`` when neither option is set. Raises ``OSError`` or ``ValueError`` on bad input."""
    if content_path is not None and edits_path is not None:
        raise ValueError("--content and --edits cannot be used together")
    if content_path is not None:
        if content_path == "-":
            return sys.stdin.read()
        return Path(content_path).read_bytes().decode("utf-8")
    if edits_path is not None:
        if not target.is_file():
            raise FileNotFoundError(f"no such file: {target}")
        raw = sys.stdin.read() if edits_path == "-" else Path(edits_path).read_text(encoding="utf-8")
        try:
            parsed = json.loads(raw)
        except json.JSONDecodeError as exc:
            raise ValueError(f"invalid JSON in {edits_path}: {exc}") from exc
        if isinstance(parsed, dict):
            edits = parsed.get("edits")
        elif isinstance(parsed, list):
            edits = parsed
        else:
            edits = None
        if not isinstance(edits, list):
            raise ValueError(f"{edits_path} must be a JSON array of edits or an object with an 'edits' array")
        if base_text is None:
            base_text = target.read_bytes().decode("utf-8")
        return apply_edits(base_text, edits, target=target, root=root)
    return None


NATIVE_HINT = (
    "hint: Mathlib's tactics run interpreted in this project; `leanboost-session native` builds them as native "
    "code once (about 2 minutes on 16 cores), and workers then start several times faster"
)


def _has_mathlib(root: Path | None) -> bool:
    return root is not None and dependency_dir(root, "mathlib") is not None


def native_hint(root: Path | None, imports: tuple[str, ...], native: bool) -> str | None:
    """The hint to build native Mathlib, for a worker that imports Mathlib and runs its tactics interpreted.

    `LEANBOOST_NATIVE_HINT=0` turns it off, for setups that provide native code their own way."""
    off = os.environ.get("LEANBOOST_NO_NATIVE") == "1" or os.environ.get("LEANBOOST_NATIVE_HINT") == "0"
    if native or off or not _has_mathlib(root):
        return None
    return NATIVE_HINT if any(m == "Mathlib" or m.startswith("Mathlib.") for m in imports) else None


class FileSessionPool:
    """Warm workers for up to `max_open` import headers, `replicas` each, serving `check`, `goals`, `try`, and
    `lookup` (see `pool.WorkerPool`)."""

    def __init__(
        self,
        *,
        root: Path | None = None,
        max_open: int = DEFAULT_MAX_OPEN,
        lean_options: dict[str, str] | None = None,
        engine: Engine | None = None,
        memory_percent: float | None = None,
        replicas: int = DEFAULT_REPLICAS,
        allow_toml_fallback: bool = False,
    ) -> None:
        self.root = root.resolve() if root is not None else find_checkout(Path.cwd())
        self.lakefile_error: str | None = None
        self._lakefile_exc: Exception | None = None
        try:
            self._lakefile = read_lakefile(self.root)
        except LakefileError as exc:
            source = getattr(exc, "source", "lakefile.lean")
            if source == "lakefile.toml" and not allow_toml_fallback:
                if isinstance(exc.__cause__, BaseException):
                    raise exc.__cause__ from None
                raise
            self._lakefile = {}
            self._lakefile_exc = exc
            self.lakefile_error = (
                f"hint: could not read the project's Lean options from {source} ({exc}); "
                "checking with Lean's defaults"
            )
        self.package_name = str(self._lakefile.get("name") or "")
        self._lean_options_override = lean_options
        self._sysroot: Path | None = None
        self.engine = engine or default_engine()
        pct = DEFAULT_MEMORY_PERCENT if memory_percent is None else memory_percent
        self._pool = WorkerPool(
            max_open=max_open,
            replicas=replicas,
            memory_budget_kib=int(machine_memory_kib() * pct / 100),
            concurrent=self.engine.concurrent,
        )
        self._source_imports: dict[Path, tuple[tuple[int, int], tuple[str, ...]]] = {}
        self._own_sources: dict[str, Path] = {}  # this package's modules found by `_stale_imports`, kept between walks
        self._confirmed: dict[str, tuple[Any, ...]] = {}
        self._ran_with: dict[tuple[str, ...], dict[str, Any]] = {}  # by header: its imports' `.olean`s at the last run
        self._reflog_cache: tuple[tuple[int, int] | None, int] | None = None

    def _resolve_context(self, imports: tuple[str, ...]) -> tuple[Path, tuple[str, ...]]:
        if self.root is not None and (self.root / "lean-toolchain").is_file() and (self.root / ".lake").is_dir():
            ctx = checkout_context(self.root, imports)
            return ctx.sysroot, ctx.lean_path
        has_lake = (
            self.root is not None
            and self.lakefile_error is None
            and ((self.root / "lakefile.toml").is_file() or (self.root / "lakefile.lean").is_file())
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
        self, sysroot: Path, lean_path: tuple[str, ...], header_spec: HeaderSpec, imports: tuple[str, ...],
        options: dict[str, str],
    ) -> str:
        """The pool's key for a header. Any worker of a key takes any request for it, so the key tells apart
        every header a worker would: `header_spec` in full, with the imports in order and `public`, `meta` and
        `all` on each."""
        h = hashlib.sha256(f"{sysroot}\0{json.dumps(options, sort_keys=True)}".encode())
        h.update(f"\0SIG:{self._imports_sig(sysroot, lean_path, imports)}".encode())
        h.update(f"\0SPEC:{json.dumps(header_spec)}".encode())
        return h.hexdigest()[:16]

    def _lease(
        self,
        *,
        header_src: str,
        header_spec: HeaderSpec,
        imports: tuple[str, ...],
        rel_path: str,
        module_name: str,
        restart: bool = False,
    ) -> contextlib.AbstractContextManager[Lease]:
        """A lease on a worker for this header, `rel_path`'s own if the pool has one (see `WorkerPool.lease`)."""
        sysroot, lean_path = self._resolve_context(imports)
        options = self.lean_options(module_name)
        spec = WorkerSpec(
            sysroot=sysroot,
            lean_path=lean_path,
            header_src=header_src,
            init_rel_path=rel_path,
            module_name=module_name,
            package_name=self.package_name,
            lean_options=options,
            project_dir=self.root,
            imports_sig=self._imports_sig(sysroot, lean_path, imports),
        )
        key = self._header_key(sysroot, lean_path, header_spec, imports, options)

        def start() -> Worker:
            progress.note(f"starting a {self.engine.name} worker for {progress.imports_summary(imports)}")
            return self.engine.start(spec)

        return self._pool.lease(key, rel_path, start, restart=restart)

    def _lease_file(self, info: dict[str, Any], *, restart: bool) -> contextlib.AbstractContextManager[Lease]:
        return self._lease(header_src=info["header_src"], header_spec=info["header_spec"], imports=info["imports"],
                           rel_path=info["rel_path"], module_name=info["module_name"], restart=restart)

    def _run_on_file(
        self, p: Path, payload: dict[str, Any], timeout: float, force_restart: bool,
        stream: dict[str, Any] | None = None,
    ) -> tuple[dict[str, Any], Worker, dict[str, Any], bool]:
        """`payload` run on `p`'s worker, again on a fresh one if the file's header changed under it: the result,
        the worker, the file's header info, and whether the request was the worker's first."""
        text = payload.get("text")
        for restart in (force_restart, True):
            info = extract_header_info(p, self.root, text=text)
            with self._lease_file(info, restart=restart) as lease:
                req = dict(payload, rel_path=info["rel_path"], module_name=info["module_name"], max_files=MAX_FILES)
                if text is not None:
                    req["overlay"] = True
                # `stream`: `on_event` and `cancel` for a worker that hands over results as they finish.
                if stream and getattr(lease.worker, "streams", False):
                    res = lease.worker.execute(req, timeout=timeout, **stream)
                else:
                    res = lease.worker.execute(req, timeout=timeout)
                lease.checked = payload["op"] == "check" and "diagnostics" in res
            if not res.get("header_changed"):
                break
        return res, lease.worker, info, lease.cold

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
        missing = {
            m.group(2)
            for t in texts
            for m in _MISSING_OLEAN_RE.finditer(t)
            if m.group(1).startswith(build) or self._own_source(m.group(2)) is not None
        }
        prefixes = {m.group(1) for t in texts for m in _UNKNOWN_PREFIX_RE.finditer(t)}
        return sorted(missing | {m for m in own if m.split(".", 1)[0] in prefixes})

    def _own_source(self, module: str) -> Path | None:
        source = self.root / (module.replace(".", "/") + ".lean") if self.root is not None else None
        return source if source is not None and source.is_file() else None

    def _imports_of(self, source: Path, stamp: tuple[int, int] | None = None) -> tuple[str, ...]:
        """`source`'s imports, read again only when its `(mtime_ns, size)` `stamp` changed (`stat`ed if not given)."""
        if stamp is None:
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

        Any move counts (checkout, reset, merge, pull, rebase, cherry-pick, clone) except a plain commit
        or amend, which only records what is already on disk. Git writes the files it checks out, so
        their sources are newer than `.olean`s the build cache restores with their own, older times; only
        a source written after this counts as edited. Cached by `.git/logs/HEAD`'s `(mtime_ns, size)` so
        repeated `goals`/`try` calls avoid spawning `git`."""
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
            if moved and not subject.startswith(_RECORDS_ONLY) and (m := re.search(r"\{(\d+)\}", selector)):
                ns = (int(m.group(1)) + 1) * 1_000_000_000  # the reflog keeps whole seconds
                break
        if reflog is not None:
            self._reflog_cache = (stamp, ns)
        return ns

    def _stale_imports(
        self, p: Path, *, imports: tuple[str, ...] | None = None
    ) -> tuple[dict[str, str], dict[str, tuple[Any, ...]]]:
        """This package's modules that `p` imports, directly or not, whose `.olean` Lake must rebuild or confirm.

        Lean loads an import's `.olean` without comparing it with the source, so after an edit to an
        imported module every check of an importer would run against the old declarations. A module is
        affected when its source was edited since the checkout last moved, when its `.olean` was written
        before that move, or when one of its imports is affected. An `.olean` from before the move was
        built against other sources or another version of a dependency: a new Mathlib pin leaves the
        package's `.olean`s stale while none of its sources is edited. An affected module is stale when
        its `.olean` is missing (Lake deletes a module's outputs when its build fails), predates the move,
        or is older than its edited source or than an affected import's `.olean`. Lake restores cached
        outputs with old times, so a module Lake has confirmed up to date is not stale again until one of
        those files changes or the checkout moves. Unaffected modules without an `.olean` are left to the
        restore that follows Lean's own error. Returns why each stale module is stale and the fingerprint
        of every affected module."""
        if self.root is None:
            return {}, {}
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
        stale: dict[str, str] = {}
        fingerprints: dict[str, tuple[Any, ...]] = {}
        # Whether a module is this package's, looked up once per walk rather than once per import of it: a
        # package as large as Mathlib has some 33,000 imports among its modules. Sources found are kept
        # between walks; one deleted since is caught by the `stat` each walk makes of it anyway.
        known = self._own_sources
        absent: set[str] = set()

        def own(module: str) -> Path | None:
            if (source := known.get(module)) is not None:
                return source
            if module in absent:
                return None
            source = self._own_source(module)
            if source is None:
                absent.add(module)
            else:
                known[module] = source
            return source

        def visit(module: str) -> bool:
            if module in affected:
                return affected[module]
            if module in visiting:
                return False  # a cycle back here is Lake's to report
            source = own(module)
            src = stamp(source) if source is not None else None
            if src is None:
                known.pop(module, None)
                affected[module] = False
                return False
            visiting.add(module)
            try:
                imports = [m for m in self._imports_of(source, src) if own(m) is not None]
                dirty = [m for m in imports if visit(m)]
            finally:
                visiting.discard(module)
            out = stamp(olean(module))
            edited = src is not None and src[0] > since
            moved = out is not None and out[0] < since
            is_affected = edited or moved or bool(dirty)
            affected[module] = is_affected
            if is_affected and src is not None:
                inputs = [src[0] if edited else 0] + [(stamp(olean(m)) or (0, 0))[0] for m in dirty]
                fingerprints[module] = (since, src, out, tuple(stamp(olean(m)) for m in dirty))
                if out is None:
                    stale[module] = _UNBUILT
                elif self._confirmed.get(module) != fingerprints[module]:
                    if max(inputs) > out[0]:
                        stale[module] = _EDITED
                    elif moved:
                        stale[module] = _MOVED
            return is_affected

        for m in (self._imports_of(p) if imports is None else imports):
            if own(m) is not None:
                visit(m)
        return dict(sorted(stale.items())), fingerprints

    def _lake_build(self, modules: list[str], timeout: float) -> tuple[bool, str]:
        try:
            lake = project_lake(self.root)
        except RuntimeError as exc:
            return False, str(exc)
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

    def _restoring_imports(
        self, p: Path, run: Any, timeout: float, *, diagnostics: bool = False, text: str | None = None
    ) -> dict[str, Any]:
        """Run `run(force_restart)` against up-to-date imports, or say plainly that they could not be built.

        Imports of this package whose `.olean` predates an edit or the checkout's last move are built
        before the run: Lake rebuilds what is out of date and confirms the rest. Imports that lack their
        `.olean` show up as Lean's error at the header: they are built (Lake restores them from its cache)
        and the run is repeated. Either build takes every import of `p` whose source is in this
        checkout, since Lean names only the first `.olean` it cannot load, and Lake restores or rebuilds the
        outputs of those imports and of their own imports in one pass."""
        if text is None:
            direct = self._imports_of(p)
        else:
            hdr = extract_header_info(p, self.root, text=text)
            direct = hdr["imports"] if hdr["has_explicit_imports"] else ()
        direct = tuple(direct)
        own = [m for m in direct if self._own_source(m) is not None]
        built: list[str] = []
        took = 0.0

        def build(modules: list[str], why: dict[str, str], res: dict[str, Any]) -> dict | None:
            nonlocal took
            started = time.monotonic()
            ok, output = self._lake_build(modules, timeout)
            took += time.monotonic() - started
            built.extend(modules)
            if ok:
                return None
            reasons = [f"imported module {progress.imports_summary([m for m in sorted(why) if why[m] == reason], 8)} {reason}"
                       for reason in (_EDITED, _MOVED, _UNBUILT) if reason in why.values()]
            tail = "\n".join(output.strip().splitlines()[-15:])
            message = f"{'; '.join(reasons)}, and `lake build {progress.imports_summary(modules, 8, ' ')}` failed:\n{tail}"
            failed = dict(res, ok=False, error=message)
            if diagnostics or "diagnostics" in res:
                failed["diagnostics"] = [
                    {"severity": "error", "message": message, "line": 1, "col": 0, "end_line": 1, "end_col": 0}
                ]
            return failed

        stale, before = self._stale_imports(p, imports=direct)
        after = before
        if stale:
            rel = {"rel_path": extract_header_info(p, self.root, text=text)["rel_path"]}
            if failed := build(sorted({*stale, *own}), stale, rel):
                return failed
            _, after = self._stale_imports(p, imports=direct)
            self._confirmed.update(after)
        # A rebuilt `.olean` may be a transitive import, which the warm header's key does not see. Another file's check
        # or `build_imports` may have rebuilt it, so what counts is what this header last ran with.
        oleans = {module: fingerprint[2] for module, fingerprint in after.items()}
        res = run(after != before or self._ran_with.get(direct, oleans) != oleans)
        if missing := self._unbuilt_imports(res, own):
            if failed := build(sorted({*missing, *own}), dict.fromkeys(missing, _UNBUILT), res):
                return failed
            res = run(True)
            oleans = {module: fingerprint[2] for module, fingerprint in self._stale_imports(p, imports=direct)[1].items()}
        self._ran_with[direct] = oleans
        if built:
            res["built_imports"] = sorted(set(built))
            res["build_s"] = round(took, 2)
        return res

    def build_imports(self, files: list[Path], *, timeout: float = 300.0) -> dict[str, Any]:
        """One `lake build` of the stale imports of all these files, before they are checked one after another: else each
        check starts a build of its own. When it fails, the checks find out which files that concerns."""
        need: set[str] = set()
        stale_files = 0
        known: list[tuple[Path, tuple[str, ...]]] = []
        for p in (f.resolve() for f in files):
            with contextlib.suppress(OSError, ValueError):
                direct = tuple(self._imports_of(p))
                stale, _ = self._stale_imports(p, imports=direct)
                known.append((p, direct))
                if stale:
                    stale_files += 1
                    need.update(stale, (m for m in direct if self._own_source(m) is not None))
        if stale_files < 2:
            return {"ok": True, "built": 0}
        progress.note(f"building {progress.imports_summary(sorted(need))}")
        ok, _ = self._lake_build(sorted(need), timeout)
        if ok:
            for p, direct in known:
                self._confirmed.update(self._stale_imports(p, imports=direct)[1])
        return {"ok": ok, "built": len(need)}

    def check(self, file_path: Path, *, timeout: float = 300.0, text: str | None = None) -> dict[str, Any]:
        p = file_path.resolve()
        payload: dict[str, Any] = {"op": "check", "file_path": str(p)}
        if text is not None:
            payload["text"] = text

        def run(force_restart: bool) -> dict[str, Any]:
            res, w, info, cold = self._run_on_file(p, payload, timeout, force_restart)
            res["rel_path"] = info["rel_path"]
            res["cold_parent"] = cold
            res["parent_startup_s"] = w.startup_s if cold else 0.0
            res["native_preloaded"] = w.native
            hints = [self.lakefile_error, native_hint(self.root, info["imports"], w.native)] if cold else []
            if hints := [h for h in hints if h]:
                res["hint"] = "\n".join(hints)  # once per worker start, not on every check
            return res

        return self._restoring_imports(p, run, timeout, diagnostics=True, text=text)

    def _execute(
        self, p: Path, payload: dict[str, Any], timeout: float, force_restart: bool,
        stream: dict[str, Any] | None = None,
    ) -> dict[str, Any]:
        res, w, info, cold = self._run_on_file(p, payload, timeout, force_restart, stream)
        res["rel_path"] = info["rel_path"]
        res["cold_parent"] = cold
        if header_errors := w.ready_info.get("header_errors"):
            res["header_errors"] = header_errors
        return res

    @staticmethod
    def _place(p: Path, line: int | str, col: int | None, sorry: int | None, text: str | None) -> dict[str, Any]:
        """The request fields for a place: a line, or a declaration's name, looked up in the file as it is now."""
        if isinstance(line, str) and not line.isdecimal():
            if col is not None:
                raise places.PlaceError("a column goes with a line, not with a declaration's name")
            return places.resolve(text if text is not None else p.read_text(encoding="utf-8"), line, sorry)
        if sorry is not None:
            raise places.PlaceError("the number of a `sorry` goes with a declaration's name, not with a line")
        return {"line": int(line)} if col is None else {"line": int(line), "col": int(col)}

    @staticmethod
    def _no_place(exc: places.PlaceError) -> dict[str, Any]:
        return {"ok": False, "status": "error", "error": str(exc), "no_place": True, "diagnostics": [], "results": []}

    def goals(
        self, file_path: Path, line: int | str, *, col: int | None = None, sorry: int | None = None,
        timeout: float = 60.0, text: str | None = None,
    ) -> dict[str, Any]:
        """The goals at `line`, or in the declaration it names: at its `sorry` (the first one, or number `sorry`),
        else at its first error, else at its first tactic."""
        p = file_path.resolve()
        try:
            payload = {"op": "goals", "file_path": str(p), **self._place(p, line, col, sorry, text)}
        except places.PlaceError as exc:
            return self._no_place(exc)
        if text is not None:
            payload["text"] = text
        return self._restoring_imports(p, lambda force: self._execute(p, payload, timeout, force), timeout, text=text)

    def try_tactic(
        self,
        file_path: Path,
        line: int | str,
        tactic: str,
        *,
        col: int | None = None,
        sorry: int | None = None,
        timeout: float = 10.0,
        text: str | None = None,
    ) -> dict[str, Any]:
        p = file_path.resolve()
        try:
            payload = {"op": "try", "file_path": str(p), "tactic": tactic, **self._place(p, line, col, sorry, text)}
        except places.PlaceError as exc:
            return self._no_place(exc)
        if text is not None:
            payload["text"] = text
        return self._restoring_imports(p, lambda force: self._execute(p, payload, timeout, force), timeout, text=text)

    def refute(
        self, file_path: Path, line: int | str, *, col: int | None = None, sorry: int | None = None,
        budget: float = 1.5, automatic: bool = False, timeout: float = 30.0, text: str | None = None,
    ) -> dict[str, Any]:
        """Look for values that make the goal at `line` false, for `budget` seconds. `status` in the result is

        * `false`: the `values` satisfy the hypotheses and break the goal; `confirmed` when Lean's kernel checked it;
        * `not_enough`: the same, but they give a number to a term that could not be read (`atom`) or ignore a
          hypothesis (`unread`), so the goal only does not follow by arithmetic from the rest;
        * `none_found`; `no_values`, when nothing tried even satisfies the hypotheses; or `unreadable`.

        `hidden` lists hypotheses that `omega` and `linarith` may not see, with what they say (`reads`), and
        `proved_by` is a tactic that closes the goal once they are spelled out.

        It runs functions of the file, and one that does not end or needs too much memory stops the search. In no-fork
        mode that costs the warm worker, so there an `automatic` one, which nobody asked for, does not run them."""
        p = file_path.resolve()
        try:
            payload = {"op": "refute", "file_path": str(p), "budget_ms": max(1, int(budget * 1000)),
                       "automatic": automatic,
                       **self._place(p, line, col, sorry, text)}
        except places.PlaceError as exc:
            return self._no_place(exc)
        if text is not None:
            payload["text"] = text
        res = self._restoring_imports(p, lambda force: self._execute(p, payload, timeout, force), timeout, text=text)
        if res.get("status") == "crash":
            res["detail"] = str(res.get("error", ""))[-2000:]
            res["error"] = ("the search ended early: most likely a function of the file ran out of memory or stack on the "
                            "values tried")
        elif res.get("status") == "timeout":
            res["error"] = f"no answer after {timeout:g} s: a function of the file may not end on the values tried"
        return res

    def try_many(
        self,
        file_path: Path,
        line: int | str,
        tactics: list[str] | tuple[str, ...],
        *,
        col: int | None = None,
        sorry: int | None = None,
        timeout: float = 10.0,
        stop_on_proved: bool = True,
        max_parallel: int = 4,
        text: str | None = None,
        on_event: Callable[[dict[str, Any]], None] | None = None,
        cancel: threading.Event | None = None,
    ) -> dict[str, Any]:
        """Try multiple candidate tactics in parallel against the same goal snapshot without editing `file_path`.

        `on_event` streams the batch, from another thread and before this returns: first
        `{"event": "start", "line", "col", "goals_before"}`, then one `{"event": "result", "t_ms", ...}` per
        tactic, as it finishes, with the fields of its entry in `results`; `t_ms` is when, in milliseconds
        from the start of the batch. A worker that cannot stream (the `remote` and `firecracker` engines, for
        now) gives them all when the batch ends, without `t_ms`. Setting `cancel` stops the tactics still
        running, which are then `cancelled`. An exception from `on_event` cancels the batch and is raised
        here once it has stopped."""
        p = file_path.resolve()
        tac_list = [str(t) for t in tactics]
        par = max(1, min(8, int(max_parallel)))
        batches = max(1, (len(tac_list) + par - 1) // par)
        outer_timeout = min(300.0, float(timeout) * batches + 10.0)
        try:
            place = self._place(p, line, col, sorry, text)
        except places.PlaceError as exc:
            return self._no_place(exc)
        payload: dict[str, Any] = {
            "op": "try_many",
            "file_path": str(p),
            **place,
            "tactics": tac_list,
            "tactic_timeout_ms": max(100, int(float(timeout) * 1000.0)),
            "stop_on_proved": bool(stop_on_proved),
            "max_parallel": par,
        }
        if text is not None:
            payload["text"] = text
        if on_event is None and cancel is None:
            return self._restoring_imports(
                p, lambda force: self._execute(p, payload, outer_timeout, force), outer_timeout, text=text
            )
        stop = cancel if cancel is not None else threading.Event()
        sent: set[Any] = set()
        failure: list[BaseException] = []

        def relay(event: dict[str, Any]) -> None:
            # Once per tactic, and once for the start, however many times the request ran.
            key = "start" if event.get("event") == "start" else event.get("index")
            if failure or key in sent or on_event is None:
                return
            sent.add(key)
            try:
                on_event(event)
            except BaseException as exc:  # noqa: BLE001 - raised to the caller below
                failure.append(exc)
                stop.set()

        stream = {"on_event": relay, "cancel": stop}
        res = self._restoring_imports(
            p, lambda force: self._execute(p, payload, outer_timeout, force, stream), outer_timeout, text=text
        )
        # What the worker did not stream: all of it from an engine that cannot, the rest otherwise.
        items = [r for r in res.get("results") or [] if isinstance(r, dict)]
        if items and not failure:
            relay({"event": "start", "line": res.get("line"), "col": res.get("col"),
                   "goals_before": res.get("goals_before") or []})
            for item in items:
                relay({"event": "result", **item})
        if failure:
            raise failure[0]
        return res

    def profile(
        self, file_path: Path, *, fresh: bool = False, timeout: float = 300.0, text: str | None = None
    ) -> dict[str, Any]:
        p = file_path.resolve()
        payload: dict[str, Any] = {"op": "profile", "file_path": str(p), "fresh": bool(fresh)}
        if text is not None:
            payload["text"] = text
        return self._restoring_imports(
            p, lambda force: self._execute(p, payload, timeout, force), timeout, diagnostics=True, text=text
        )

    def interface(self, file_path: Path, *, timeout: float = 300.0, text: str | None = None) -> dict[str, Any]:
        p = file_path.resolve()
        payload: dict[str, Any] = {"op": "interface", "file_path": str(p)}
        if text is not None:
            payload["text"] = text
        return self._restoring_imports(
            p, lambda force: self._execute(p, payload, timeout, force), timeout, diagnostics=True, text=text
        )

    def statement_key(
        self,
        statement: str,
        *,
        imports: tuple[str, ...],
        opens: tuple[str, ...] = (),
        file_path: Path | None = None,
        timeout: float = 60.0,
        text: str | None = None,
    ) -> dict[str, Any]:
        """The `NormStmtExpr` key of `statement` elaborated against `imports` (`norm_key`, the key the lemma
        store gives a theorem) and its keys under every order of its universe parameters
        (`norm_keys_any_level_order`). Reuses any warm worker already holding the exact same import set;
        when `file_path` is a `module` file, boots a module worker so `importArts` omits `.olean.private`
        and subsequent `check` calls share the same parent. When the imports alone do not elaborate the
        statement, it is elaborated again after the whole of `file_path`. With `text`, `file_path` is
        required and the retry sees the overlay's declarations and notation."""
        if text is not None and file_path is None:
            raise ValueError("statement_key with text requires file_path")
        p = file_path.resolve() if file_path is not None and (text is not None or file_path.is_file()) else None
        info = extract_header_info(p, self.root, text=text) if p is not None else None
        sysroot, lean_path = self._resolve_context(imports)

        imports_sig = self._imports_sig(sysroot, lean_path, imports)

        def lease(restart: bool) -> contextlib.AbstractContextManager[Lease]:
            if p is not None and info is not None and info["is_module"] and set(imports) == set(info["imports"]):
                return self._lease_file(info, restart=restart)
            module = info is not None and info["is_module"]
            return self._lease(
                header_src="module\n" + "".join(f"public import {m}\n" for m in imports) if module
                else "".join(f"import {m}\n" for m in imports),
                header_spec=(module, False, tuple(import_spec(m, module, public=True) for m in imports)),
                imports=imports,
                rel_path="<lookup>",
                module_name="",
                restart=restart,
            )

        def lookup(src: str, restart: bool) -> tuple[dict[str, Any], Worker]:
            """One lookup on any warm worker holding exactly these imports, or on a worker for them."""
            budget = self._pool.memory_budget_kib
            with contextlib.ExitStack() as stack:
                w = None if restart else stack.enter_context(self._pool.lease_matching(
                    lambda w: w.spec.imports_sig == imports_sig and (budget <= 0 or w.parent_dirty_kib() <= budget)))
                if w is None:
                    w = stack.enter_context(lease(restart)).worker
                return w.execute({"op": "lookup", "src": src}, timeout=timeout), w

        def run(force_restart: bool) -> dict[str, Any]:
            header_errors: list[Any] | None = None
            errors: list[str] = []
            restart_lookup = restart_file = force_restart  # each worker restarts once, on its first request
            for src in statement_sources(strip_covered_imports(statement, list(imports)), opens):
                res, w = lookup(src, restart_lookup)
                restart_lookup = False
                if header_errors is None:
                    header_errors = list(w.ready_info.get("header_errors") or [])
                parse_error = any(str(d.get("message", "")).startswith(("unexpected token", "expected"))
                                  for d in res.get("diagnostics") or [])
                if not res.get("ok") and p is not None and (text is not None or not parse_error):
                    # The file's own worker, as a check uses: another with the same imports may differ in header.
                    in_file_payload: dict[str, Any] = {"op": "lookup", "src": src, "file_path": str(p)}
                    if text is not None:
                        in_file_payload["text"] = text
                    in_file = self._execute(p, in_file_payload, timeout, restart_file)
                    restart_file = False
                    if in_file.get("ok"):
                        res = in_file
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
            return self._restoring_imports(p, run, timeout, text=text)
        return run(False)

    def status(self) -> dict[str, Any]:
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
        return {
            "ok": True,
            "root": str(self.root) if self.root else None,
            "max_open": self._pool.max_open,
            "replicas": self._pool.replicas,
            "max_files": MAX_FILES,
            "memory_budget_mib": self._pool.memory_budget_kib // 1024,
            "workers": workers,
        }

    def close(self) -> None:
        self._pool.close()
        if close_engine := getattr(self.engine, "close", None):
            close_engine()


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


# Longest Unix socket path `bind` and `connect` take: `sun_path` holds 104 bytes on macOS, 108 on Linux, NUL included.
_SUN_PATH_MAX = (104 if sys.platform == "darwin" else 108) - 1


def daemon_socket(session_dir: Path) -> Path:
    """Where the daemon serving `session_dir` listens: `session.sock` in it, or, when that path is too long for a
    Unix socket (macOS's temporary directories are deep), a short alias named by a hash of the directory, in
    `LEANBOOST_SOCKET_DIR` (default `/tmp/leanboost-<uid>`), a directory only this user can use."""
    sock = session_dir / "session.sock"
    # The daemon binds `.session.sock.<pid>` first and renames it: leave room for the dot and a PID.
    if len(os.fsencode(sock)) + 1 + 1 + 10 <= _SUN_PATH_MAX:
        return sock
    short_dir = Path(os.environ.get("LEANBOOST_SOCKET_DIR") or f"/tmp/leanboost-{os.getuid()}")
    with contextlib.suppress(FileExistsError):
        short_dir.mkdir(mode=0o700, parents=True)
    st = short_dir.lstat()
    if not stat.S_ISDIR(st.st_mode) or st.st_uid != os.getuid() or st.st_mode & 0o077:
        raise OSError(f"{short_dir} must be a directory only this user can use, for the sockets of session "
                      f"directories whose paths are too long ({session_dir})")
    digest = hashlib.sha256(os.fsencode(session_dir.resolve())).hexdigest()[:16]
    return short_dir / f"{digest}.sock"


def _rpc(sock_path: Path, req: dict[str, Any], timeout: float) -> dict[str, Any]:
    with socket.socket(socket.AF_UNIX, socket.SOCK_STREAM) as s:
        s.settimeout(timeout)
        s.connect(str(sock_path))
        s.sendall(json.dumps(req, ensure_ascii=False).encode("utf-8") + b"\n")
        raw = _read_sock_line(s)
    if not raw:
        raise ConnectionError(f"Session daemon {sock_path} closed connection without reply")
    return json.loads(raw.decode("utf-8"))


def _rpc_stream(
    sock_path: Path, req: dict[str, Any], timeout: float, on_event: Callable[[dict[str, Any]], None]
) -> dict[str, Any]:
    """`_rpc` for a request the daemon answers with `{"event": ...}` lines before its reply: each goes to
    `on_event` as it arrives. A daemon that does not stream sends the reply alone."""
    with socket.socket(socket.AF_UNIX, socket.SOCK_STREAM) as s:
        s.settimeout(timeout)
        s.connect(str(sock_path))
        s.sendall(json.dumps(req, ensure_ascii=False).encode("utf-8") + b"\n")
        buf = b""
        while True:
            while b"\n" not in buf:
                chunk = s.recv(1 << 16)
                if not chunk:
                    raise ConnectionError(f"Session daemon {sock_path} closed connection without reply")
                buf += chunk
            line, buf = buf.split(b"\n", 1)
            if not line.strip():
                continue
            msg = json.loads(line.decode("utf-8"))
            if isinstance(msg, dict) and "event" in msg:
                on_event(msg)
                continue
            return msg


def session_rpc(session_dir: Path, req: dict[str, Any], timeout: float) -> dict[str, Any]:
    """A request to the session daemon serving `session_dir`, which must already be running."""
    sock = daemon_socket(session_dir)
    if req.get("text") is not None:
        sock = ensure_daemon(session_dir, None, no_start=True, require_overlay=True)
    return _rpc(sock, req, timeout)


class DaemonStartError(ConnectionError):
    """The session daemon could not be started, so nothing was checked: the CLIs exit 3, as with no daemon."""


def _start_failure(log_path: Path, offset: int) -> str:
    """The last line the daemon logged in this start attempt (its error, when it says one), or ''."""
    with contextlib.suppress(OSError):
        with log_path.open("rb") as fp:
            fp.seek(offset)
            lines = fp.read().decode("utf-8", errors="replace").strip().splitlines()
        return lines[-1].strip() if lines else ""
    return ""


def _daemon_ping(sock_path: Path) -> dict[str, Any] | None:
    """Reply of `{"op": "ping"}` from the daemon answering on `sock_path`, or None."""
    with contextlib.suppress(FileNotFoundError, ConnectionRefusedError, OSError, ValueError):
        res = _rpc(sock_path, {"op": "ping"}, 3.0)
        if res.get("ok"):
            return res
    return None


def _daemon_build(sock_path: Path) -> str | None:
    """The build of the daemon answering on `sock_path` ("" from one that predates builds), or None."""
    info = _daemon_ping(sock_path)
    return str(info.get("build", "")) if info is not None else None


def _can_reuse_daemon(info: dict[str, Any] | None, *, no_start: bool) -> bool:
    if info is None:
        return False
    if no_start:
        return True
    req_engine = (setting("LEANBOOST_ENGINE") or "").lower()
    if req_engine and info.get("engine") != req_engine:
        return False
    return str(info.get("build", "")) == BUILD_ID


def ensure_daemon(
    session_dir: Path,
    root: Path | None,
    *,
    max_open: int = DEFAULT_MAX_OPEN,
    no_start: bool = False,
    require_overlay: bool = False,
) -> Path:
    """Get a daemon socket, starting or replacing the daemon as needed unless no-start mode is enabled.

    In no-start mode, require a running daemon and check overlay support for requests that need it."""
    no_start = no_start or os.environ.get("LEANBOOST_SESSION_NO_START") == "1"
    try:
        sock_path = daemon_socket(session_dir)
    except OSError as exc:
        raise DaemonStartError(f"cannot start a session daemon in {session_dir} ({exc})") from exc
    info = _daemon_ping(sock_path)
    if info is not None and _can_reuse_daemon(info, no_start=no_start):
        if no_start and require_overlay and info.get("overlays") is not True:
            raise ConnectionError(f"session daemon at {session_dir} does not support dry-run overlays. "
                                  "Restart it with a build that supports overlays")
        return sock_path
    if no_start:
        raise ConnectionError(f"no running session at {session_dir}")

    try:
        return _start_daemon(session_dir, root, sock_path, max_open=max_open, no_start=no_start)
    except DaemonStartError:
        raise
    except OSError as exc:  # the session directory, its lock or its log cannot be made, or Python cannot be run
        raise DaemonStartError(f"cannot start a session daemon in {session_dir} ({exc}); "
                               "LEANBOOST_SESSION_DIR can name a writable directory instead") from exc


def _start_daemon(session_dir: Path, root: Path | None, sock_path: Path, *, max_open: int, no_start: bool) -> Path:
    session_dir.mkdir(parents=True, exist_ok=True, mode=0o700)
    lock_path = session_dir / "session.lock"
    with lock_path.open("a+") as lock_fp:
        fcntl.flock(lock_fp.fileno(), fcntl.LOCK_EX)
        info = _daemon_ping(sock_path)
        if _can_reuse_daemon(info, no_start=no_start):
            return sock_path
        if info is not None:
            stop_daemon(session_dir)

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
            log_start = log_fp.tell()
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
                why = _start_failure(log_path, log_start)
                raise DaemonStartError(f"the session daemon exited ({proc.returncode}) before it was ready"
                                       f"{': ' + why if why else ''}; see {log_path}")
            with contextlib.suppress(FileNotFoundError, ConnectionRefusedError, OSError):
                if _rpc(sock_path, {"op": "ping"}, 2.0).get("ok"):
                    proc.returncode = 0  # detached daemon; prevent Popen.__del__ ResourceWarning
                    return sock_path
            time.sleep(0.02)
        proc.kill()
        with contextlib.suppress(OSError, subprocess.TimeoutExpired):
            proc.wait(timeout=2.0)
        raise DaemonStartError(f"the session daemon was not ready within 300s; see {log_path}")


def serve_daemon(
    session_dir: Path,
    *,
    root: Path | None = None,
    max_open: int = DEFAULT_MAX_OPEN,
    idle_seconds: float = DEFAULT_IDLE_SECONDS,
    memory_percent: float | None = None,
    replicas: int = DEFAULT_REPLICAS,
) -> int:
    session_dir.mkdir(parents=True, exist_ok=True, mode=0o700)
    sock_path = daemon_socket(session_dir)
    staging = sock_path.with_name(f".{sock_path.name}.{os.getpid()}")
    staging.unlink(missing_ok=True)

    srv = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
    try:
        srv.bind(str(staging))
        srv.listen(64)
    except OSError as exc:
        srv.close()
        staging.unlink(missing_ok=True)
        print(f"cannot listen on a Unix socket in {session_dir} ({exc}); a sandbox may forbid binding sockets: "
              "run outside it, or allow Unix sockets there", file=sys.stderr, flush=True)
        return 1
    try:
        pool = FileSessionPool(root=root, max_open=max_open, memory_percent=memory_percent, replicas=replicas)
    except BaseException:
        srv.close()
        staging.unlink(missing_ok=True)
        raise
    os.replace(staging, sock_path)
    inode = sock_path.stat().st_ino
    pid_file = session_dir / "daemon.pid"
    pid_file.write_text(f"{os.getpid()}\n", encoding="utf-8")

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
                text = req.get("text")
                if text is not None and not isinstance(text, str):
                    raise ValueError("text must be a string")
                if op == "ping":
                    res: dict[str, Any] = {
                        "ok": True,
                        "pid": os.getpid(),
                        "build": BUILD_ID,
                        "engine": pool.engine.name,
                        "overlays": True,
                    }
                elif op == "status":
                    res = pool.status()
                elif op == "progress":
                    res = {"ok": True, "notes": progress.since(float(req.get("since", 0.0)))}
                elif op == "quit":
                    res = {"ok": True, "stopped": True}
                    conn.sendall(json.dumps(res).encode("utf-8") + b"\n")
                    stop_event.set()
                    return
                elif op == "imports":
                    res = pool.build_imports([Path(f) for f in req["files"]], timeout=float(req.get("timeout", 300.0)))
                elif op == "check":
                    res = pool.check(Path(req["file_path"]), timeout=float(req.get("timeout", 300.0)), text=text)
                elif op == "goals":
                    res = pool.goals(
                        Path(req["file_path"]),
                        req["line"] if isinstance(req["line"], str) else int(req["line"]),
                        col=int(req["col"]) if req.get("col") is not None else None,
                        sorry=int(req["sorry"]) if req.get("sorry") is not None else None,
                        timeout=float(req.get("timeout", 60.0)),
                        text=text,
                    )
                elif op == "try":
                    res = pool.try_tactic(
                        Path(req["file_path"]),
                        req["line"] if isinstance(req["line"], str) else int(req["line"]),
                        str(req["tactic"]),
                        col=int(req["col"]) if req.get("col") is not None else None,
                        sorry=int(req["sorry"]) if req.get("sorry") is not None else None,
                        timeout=float(req.get("timeout", 10.0)),
                        text=text,
                    )
                elif op == "refute":
                    res = pool.refute(
                        Path(req["file_path"]),
                        req["line"] if isinstance(req["line"], str) else int(req["line"]),
                        col=int(req["col"]) if req.get("col") is not None else None,
                        sorry=int(req["sorry"]) if req.get("sorry") is not None else None,
                        budget=float(req.get("budget", 1.5)),
                        automatic=bool(req.get("automatic")),
                        timeout=float(req.get("timeout", 30.0)),
                        text=text,
                    )
                elif op == "try_many":
                    res = pool.try_many(
                        Path(req["file_path"]),
                        req["line"] if isinstance(req["line"], str) else int(req["line"]),
                        [str(t) for t in req.get("tactics") or []],
                        col=int(req["col"]) if req.get("col") is not None else None,
                        sorry=int(req["sorry"]) if req.get("sorry") is not None else None,
                        timeout=float(req.get("timeout", 10.0)),
                        stop_on_proved=bool(req.get("stop_on_proved", True)),
                        max_parallel=int(req.get("max_parallel", 4)),
                        text=text,
                        # Each result as a line before the reply; a client that hangs up cancels the rest.
                        on_event=(lambda ev: conn.sendall(json.dumps(ev, ensure_ascii=False).encode("utf-8") + b"\n"))
                        if req.get("stream") else None,
                    )
                elif op == "profile":
                    res = pool.profile(
                        Path(req["file_path"]),
                        fresh=bool(req.get("fresh", False)),
                        timeout=float(req.get("timeout", 300.0)),
                        text=text,
                    )
                elif op == "interface":
                    res = pool.interface(
                        Path(req["file_path"]),
                        timeout=float(req.get("timeout", 300.0)),
                        text=text,
                    )
                elif op == "review":
                    from .review import review

                    res = review(
                        pool, Path(req["file_path"]), req["baseline"], text,
                        timeout=float(req.get("timeout", 300.0)),
                        require_simpler=bool(req.get("require_simpler", False)),
                    )
                elif op == "statement_key":
                    fp = Path(req["file_path"]) if req.get("file_path") else None
                    res = pool.statement_key(
                        str(req["statement"]),
                        imports=tuple(req["imports"]),
                        opens=tuple(req.get("opens") or ()),
                        file_path=fp,
                        timeout=float(req.get("timeout", 60.0)),
                        text=text,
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
        with contextlib.suppress(OSError, ValueError):
            if int(pid_file.read_text(encoding="utf-8")) == os.getpid():
                pid_file.unlink()  # a later process may get this PID; `stop_daemon` must not find it here
        pool.close()
        print(json.dumps({"state": "stopped", "pid": os.getpid()}), flush=True)
    return 0


def _serves(pid: int, session_dir: Path) -> bool:
    """Whether `pid` is a live `leanboost.session serve` for `session_dir`. A process that got the PID of a
    daemon gone since is not, and neither is a zombie, whose command line is empty: where PID 1 does not
    reap orphans (a container started without `--init`), a stopped daemon stays one."""
    args = procinfo.cmdline(pid)
    if args is None:
        return False
    if "leanboost.session" not in args or "serve" not in args or "--session-dir" not in args:
        return False
    named = args[args.index("--session-dir") + 1 :][:1]
    return bool(named) and Path(named[0]).resolve() == session_dir.resolve()


def _exited(pid: int, pidfd: int | None, session_dir: Path, seconds: float) -> bool:
    if pidfd is not None:
        poller = select.poll()
        poller.register(pidfd, select.POLLIN)  # readable once the process has exited
        return bool(poller.poll(max(0, int(seconds * 1000))))
    deadline = time.monotonic() + seconds
    while _serves(pid, session_dir):
        if time.monotonic() >= deadline:
            return False
        time.sleep(0.02)
    return True


def _signal(pid: int, pidfd: int | None, session_dir: Path, sig: int) -> None:
    with contextlib.suppress(ProcessLookupError):
        if pidfd is not None:
            signal.pidfd_send_signal(pidfd, sig)
        elif _serves(pid, session_dir):
            os.kill(pid, sig)


def stop_daemon(session_dir: Path, *, timeout: float = 15.0) -> bool:
    """Ask the session's daemon to quit, and signal it if it has not exited within `timeout`.

    Signals go only to the process `daemon.pid` names, and only if it is this session's daemon when the
    stop starts. They go through a pidfd, which stays bound to that process, so a process that gets its
    PID afterwards is never hit. Pythons without pidfd support (uv's standalone builds) check the PID
    again right before each signal instead."""
    sock_path = daemon_socket(session_dir)
    pid_file = session_dir / "daemon.pid"
    daemon: int | None = None
    pidfd: int | None = None
    with contextlib.suppress(OSError, ValueError):
        pid = int(pid_file.read_text(encoding="utf-8").strip())
        if hasattr(os, "pidfd_open") and hasattr(signal, "pidfd_send_signal"):
            pidfd = os.pidfd_open(pid)
        if _serves(pid, session_dir):
            daemon = pid
        else:
            if pidfd is not None:
                os.close(pidfd)
                pidfd = None
            pid_file.unlink(missing_ok=True)  # left by a daemon that did not shut down in order

    with contextlib.suppress(OSError, ValueError, ConnectionError):
        _rpc(sock_path, {"op": "quit"}, timeout=5.0)

    if daemon is not None:
        try:
            if not _exited(daemon, pidfd, session_dir, timeout):
                for sig in (signal.SIGTERM, signal.SIGKILL):
                    _signal(daemon, pidfd, session_dir, sig)
                    if _exited(daemon, pidfd, session_dir, 0.2):
                        break
        finally:
            if pidfd is not None:
                os.close(pidfd)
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


def cli_native(args: argparse.Namespace) -> int:
    """Build Mathlib's tactics as native code (`lake build Mathlib:shared`) for new workers to load."""
    root = _resolve_root(args.root)
    if not _has_mathlib(root):
        print("leanboost-session native: this project does not depend on Mathlib (no `mathlib` among the Lake "
              "dependencies it has on disk)", file=sys.stderr)
        return 2
    lake = project_lake(root)
    print("building Mathlib:shared (about 2 minutes on 16 cores) ...", file=sys.stderr, flush=True)
    t0 = time.monotonic()
    built = subprocess.run([lake, "build", "Mathlib:shared"], cwd=root, capture_output=True, text=True, check=False)
    if built.returncode != 0:
        tail = "\n".join((built.stdout + built.stderr).strip().splitlines()[-30:])
        print(f"leanboost-session native: `lake build Mathlib:shared` failed:\n{tail}", file=sys.stderr)
        return built.returncode
    preload = discover_native_preload(project_dir=root, env={})
    if not preload:
        print(f"leanboost-session native: the build succeeded but left no libmathlib_Mathlib{DYLIB_SUFFIX}", file=sys.stderr)
        return 1
    libs = preload.split(":")
    mb = sum(Path(p).stat().st_size for p in libs) / 1e6
    sdir = Path(args.session_dir) if args.session_dir else default_session_dir(root)
    stop_daemon(sdir)  # its workers started without the libraries
    note = "" if os.environ.get("LEANBOOST_NO_NATIVE") != "1" else " (LEANBOOST_NO_NATIVE=1 keeps them off)"
    print(f"native Mathlib built in {time.monotonic() - t0:.0f} s: {len(libs)} libraries, {mb:.0f} MB; "
          f"new workers load them{note}")
    return 0


def _cli_overlay(
    args: argparse.Namespace, f: Path, root: Path | None, prog: str, *, save_path: str | None = None
) -> tuple[bool, str | None]:
    """Load `--content` / `--edits` for a CLI command; returns `(ok, text)`."""
    content_path = getattr(args, "content", None)
    edits_path = getattr(args, "edits", None)
    if content_path is None and not f.is_file():
        print(f"{prog}: no such file: {args.file}", file=sys.stderr)
        return False, None
    try:
        text = load_overlay_text(f, content_path=content_path, edits_path=edits_path, root=root)
        if text is not None and save_path:
            output = Path(save_path).resolve()
            if output == f or (output.exists() and f.exists() and output.samefile(f)):
                raise ValueError("--save must use a separate path from the overlay target")
    except (OSError, ValueError) as exc:
        print(f"{prog}: {exc}", file=sys.stderr)
        return False, None
    return True, text


def cli_goals(args: argparse.Namespace) -> int:
    f = Path(args.file).resolve()
    root = _resolve_root(args.root, f)
    ok, text = _cli_overlay(args, f, root, "leanboost-goals")
    if not ok:
        return 2
    sdir = Path(args.session_dir) if args.session_dir else default_session_dir(root)
    try:
        sock = ensure_daemon(sdir, root, require_overlay=text is not None)
    except ConnectionError as exc:
        print(f"leanboost-goals: {exc}", file=sys.stderr)
        return 3
    req: dict[str, Any] = {
        "op": "goals",
        "file_path": str(f),
        "line": args.line,
        "col": args.col,
        "sorry": args.sorry,
        "timeout": args.timeout,
    }
    if text is not None:
        req["text"] = text
    res = _rpc(sock, req, timeout=args.timeout + 30.0)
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
    if at := places.describe(res):
        print(f"# in {at}")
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


def _try_notes(item: dict[str, Any]) -> str:
    """What to know about a tactic that worked: Lean's suggested replacement for a search tactic such as `exact?`,
    and that a proof is recursive."""
    if item.get("status") not in ("proved", "ok"):
        return ""
    return "".join(
        "\n" + textwrap.indent(d["message"], "    ")
        for d in item.get("diagnostics") or []
        if d["message"].startswith(("Try this:", "Try these:", "recursive use of "))
    )


def cli_try(args: argparse.Namespace) -> int:
    f = Path(args.file).resolve()
    root = _resolve_root(args.root, f)
    ok, text = _cli_overlay(args, f, root, "leanboost-try")
    if not ok:
        return 2
    sdir = Path(args.session_dir) if args.session_dir else default_session_dir(root)
    try:
        sock = ensure_daemon(sdir, root, require_overlay=text is not None)
    except ConnectionError as exc:
        print(f"leanboost-try: {exc}", file=sys.stderr)
        return 3
    req: dict[str, Any] = {
        "op": "try",
        "file_path": str(f),
        "line": args.line,
        "col": args.col,
        "sorry": args.sorry,
        "tactic": args.tactic,
        "timeout": args.timeout,
    }
    if text is not None:
        req["text"] = text
    res = _rpc(sock, req, timeout=args.timeout + 30.0)
    if args.json:
        print(json.dumps(res, ensure_ascii=False))
        return 0 if res.get("ok") else 1

    status = res.get("status", "error")
    ms = res.get("elab_ms") or res.get("wall_ms") or 0.0
    if at := places.describe(res):
        print(f"# {res.get('rel_path')}:{res.get('line')}:{res.get('col')} in {at}")
    if status == "proved":
        print(f"PROVED ({ms:.0f} ms): no goals remaining" + _try_notes(res))
        return 0
    if status == "ok":
        ga = res.get("goals_after") or []
        print(f"OK ({ms:.0f} ms): {len(ga)} goal(s) remaining:" + _try_notes(res))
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


def _refute_lines(res: dict[str, Any]) -> list[str]:
    """What a `refute` result says, as the CLI prints it."""
    values = res.get("values") or []
    at = ", ".join(f"{v['name']} = {v['value']}" for v in values)
    status = res.get("status")
    out: list[str] = []
    if status == "false":
        if res.get("confirmed"):
            out.append(f"FALSE{' at ' + at if at else ''} (checked by Lean)")
        else:
            out.append(f"FALSE, it seems{', at ' + at if at else ''}: {res.get('unconfirmed', 'not checked by Lean')}")
        if others := res.get("unrelated"):
            out.append("  assuming that these can hold: " + "; ".join(f"{h['name']} : {h['type']}" for h in others))
    elif status == "not_enough":
        out.append(f"NOT ENOUGH: the facts that arithmetic can use allow {at}, where the goal fails")
        if atoms := [v["name"] for v in values if v.get("atom")]:
            out.append("  taken for any number: " + "; ".join(atoms))
        out += [f"  not used: {h['name']} : {h['type']}" for h in res.get("unread") or []]
    elif res.get("proved_by"):
        pass  # Then it does not matter what the search found.
    elif status == "no_values":
        out.append(f"NO VALUES tried satisfy the hypotheses ({res.get('tried')} choices): do they contradict each other?")
    elif status == "unreadable":
        out.append("NOT READ: the goal is not about numbers, or not in a form that can be tested")
    else:
        upto = f", every value up to {n}" if (n := res.get("complete_to")) else ""
        out.append(f"NO COUNTEREXAMPLE found: {res.get('tried')} choices{upto}")
        out += [f"  not read: {h['name']} : {h['type']}" for h in res.get("unread") or []]
    if status != "false":
        out += [f"  `{h['name']} : {h['type']}` says `{h['reads']}`, which omega and linarith may not see"
                for h in res.get("hidden") or []]
    if tactic := res.get("proved_by"):
        out.append(f"PROVED by `{tactic}`")
    return out


def cli_refute(args: argparse.Namespace) -> int:
    f = Path(args.file).resolve()
    root = _resolve_root(args.root, f)
    ok, text = _cli_overlay(args, f, root, "leanboost-refute")
    if not ok:
        return 2
    sdir = Path(args.session_dir) if args.session_dir else default_session_dir(root)
    try:
        sock = ensure_daemon(sdir, root, require_overlay=text is not None)
    except ConnectionError as exc:
        print(f"leanboost-refute: {exc}", file=sys.stderr)
        return 3
    timeout = args.budget + 30.0
    req: dict[str, Any] = {"op": "refute", "file_path": str(f), "line": args.line, "col": args.col, "sorry": args.sorry,
                           "budget": args.budget, "timeout": timeout}
    if text is not None:
        req["text"] = text
    # The first request on a Lean version also builds the worker.
    res = _rpc(sock, req, timeout=timeout + 120.0)
    if args.json:
        print(json.dumps(res, ensure_ascii=False))
    elif not res.get("ok"):
        print(f"leanboost-refute: {res.get('error', 'no goal found')}", file=sys.stderr)
        for d in res.get("diagnostics") or []:
            print(f"{res.get('rel_path', f)}:{d['line']}:{d['col']}: {d['severity']}: {d['message']}", file=sys.stderr)
    else:
        at = places.describe(res)
        more = f", the first of {n} goals" if (n := res.get("goals") or 1) > 1 else ""
        print(f"# {res.get('rel_path')}:{res.get('line')}:{res.get('col')}{' in ' + at if at else ''} "
              f"({res.get('elab_ms', 0):.0f} ms{more})")
        print(f"⊢ {res.get('goal')}")
        print("\n".join(_refute_lines(res)))
    if not res.get("ok"):
        return 2
    return 1 if res.get("status") == "false" else 0


def cli_try_many(args: argparse.Namespace) -> int:
    f = Path(args.file).resolve()
    root = _resolve_root(args.root, f)
    ok, text = _cli_overlay(args, f, root, "leanboost-try-many")
    if not ok:
        return 2
    sdir = Path(args.session_dir) if args.session_dir else default_session_dir(root)
    try:
        sock = ensure_daemon(sdir, root, require_overlay=text is not None)
    except ConnectionError as exc:
        print(f"leanboost-try-many: {exc}", file=sys.stderr)
        return 3
    par = max(1, min(8, int(args.parallel)))
    batches = max(1, (len(args.tactics) + par - 1) // par)
    rpc_timeout = min(300.0, float(args.timeout) * batches + 40.0)
    req: dict[str, Any] = {
        "op": "try_many",
        "file_path": str(f),
        "line": args.line,
        "col": args.col,
        "sorry": args.sorry,
        "tactics": list(args.tactics),
        "timeout": args.timeout,
        "stop_on_proved": not bool(args.all),
        "max_parallel": par,
    }
    if text is not None:
        req["text"] = text
    if args.stream:
        req["stream"] = True

        def show(event: dict[str, Any]) -> None:
            if args.json:
                print(json.dumps(event, ensure_ascii=False), flush=True)
            elif event.get("event") == "result":
                t = event.get("t_ms")
                at = f"  @{t:.0f} ms" if isinstance(t, (int, float)) else ""
                print(_try_item_line(event, at), flush=True)

        res = _rpc_stream(sock, req, rpc_timeout, show)
    else:
        res = _rpc(sock, req, timeout=rpc_timeout)
    # Nothing worked: is the goal true at all?
    if args.refute and res.get("results") and not res.get("ok") and not res.get("error"):
        why = {k: v for k, v in req.items() if k in ("file_path", "line", "col", "sorry", "text")}
        with contextlib.suppress(ConnectionError, OSError, ValueError):
            res["refute"] = _rpc(sock, {"op": "refute", "budget": 0.7, "automatic": True, "timeout": 10.0, **why}, timeout=40.0)
    if args.json:
        print(json.dumps(res, ensure_ascii=False))
        return 0 if res.get("ok") else 1

    ms = res.get("elab_ms") or res.get("wall_ms") or 0.0
    if err := res.get("error"):
        print(f"ERROR ({ms:.0f} ms): {err}", file=sys.stderr)
        return 1
    if at := places.describe(res):
        print(f"# {res.get('rel_path')}:{res.get('line')}:{res.get('col')} in {at}")
    results = res.get("results") or []
    proved_tac = res.get("proved_tactic")
    if proved_tac is not None:
        print(f"PROVED ({ms:.0f} ms) by `{proved_tac}` (#{res.get('proved_index')})")
    else:
        print(f"{str(res.get('status', 'error')).upper()} ({ms:.0f} ms): {len(results)} candidate(s)")
    if not args.stream:
        for item in results:
            print(_try_item_line(item))
    refuted = res.get("refute") or {}
    if refuted.get("status") in ("false", "not_enough", "no_values") or refuted.get("proved_by") or refuted.get("hidden"):
        print("the goal: " + "\n".join(_refute_lines(refuted)))
    return 0 if res.get("ok") else 1


def _try_item_line(item: dict[str, Any], at: str = "") -> str:
    """One `try-many` result as the CLI prints it."""
    st = str(item.get("status", "error")).upper()
    ims = item.get("elab_ms")
    ms_part = f" ({ims:.0f} ms)" if isinstance(ims, (int, float)) else ""
    extra = ""
    if st == "OK":
        ga = item.get("goals_after") or []
        extra = f" -> {len(ga)} goal(s) left"
    elif st in ("ERROR", "TIMEOUT", "CRASH"):
        diags = item.get("diagnostics") or []
        msg = item.get("error") or (diags[0]["message"] if diags else "")
        if msg:
            extra = f": {str(msg).splitlines()[0][:100]}"
    return f"  [{item.get('index')}] {st:9s}{ms_part}  {item.get('tactic')}{extra}{at}" + _try_notes(item)


def _add_place_args(p: argparse.ArgumentParser) -> None:
    p.add_argument("line", metavar="PLACE",
                   help="a line; or a declaration's name, with or without its namespaces: its first `sorry`, else its "
                        "first error, else its first tactic; or `sorry`, for the only one in the file")
    p.add_argument("--col", type=int, default=None, help="with a line: the column, from 0")
    p.add_argument("--sorry", type=int, default=None, metavar="N", help="with a name: its N-th `sorry`, from 1")


def _add_overlay_args(p: argparse.ArgumentParser) -> argparse._MutuallyExclusiveGroup:
    g = p.add_mutually_exclusive_group()
    g.add_argument(
        "--content",
        default=None,
        help="evaluate this file's text (or `-` for stdin) in memory instead of reading the target from disk",
    )
    g.add_argument(
        "--edits",
        default=None,
        help="apply JSON search/replace edits from this file (or `-` for stdin) in memory without modifying disk",
    )
    return g


def build_parser(*, unified: bool = False) -> argparse.ArgumentParser:
    ap = argparse.ArgumentParser(
        prog="leanboost" if unified else "leanboost-session",
        description="Check Lean files, inspect goals and try tactics in warm sessions."
    )
    ap.set_defaults(run=_main)
    sub = ap.add_subparsers(dest="cmd", required=True)

    p_serve = sub.add_parser("serve", help="Run the session daemon on a Unix socket")
    p_serve.add_argument("--session-dir", required=True)
    p_serve.add_argument("--root", default=None)
    p_serve.add_argument("--max-open", type=int, default=DEFAULT_MAX_OPEN)
    p_serve.add_argument("--replicas", type=int, default=DEFAULT_REPLICAS,
                         help="workers per import header, started while requests wait for one "
                              f"(default {DEFAULT_REPLICAS}, or LEANBOOST_REPLICAS)")
    p_serve.add_argument("--idle", type=float, default=DEFAULT_IDLE_SECONDS)
    p_serve.add_argument("--memory-percent", type=float, default=None,
                         help=f"share of the machine's memory the warm workers may hold together "
                              f"(default {DEFAULT_MEMORY_PERCENT:g}, or LEANBOOST_MEMORY_PERCENT)")

    p_stop = sub.add_parser("stop", help="Stop a running session daemon")
    p_stop.add_argument("--session-dir", default=None)
    p_stop.add_argument("--root", default=None)

    p_native = sub.add_parser("native", help="Build Mathlib's tactics as native code for workers to load")
    p_native.add_argument("--root", default=None)
    p_native.add_argument("--session-dir", default=None)

    p_status = sub.add_parser("status", help="Show warm workers in the session daemon")
    p_status.add_argument("--session-dir", default=None)
    p_status.add_argument("--root", default=None)

    p_check = sub.add_parser("check", help="Incrementally check one or more Lean files")
    p_check.add_argument("files", nargs="+")
    p_check.add_argument("--root", default=None)
    p_check.add_argument("--session-dir", default=None)
    p_check.add_argument("--timeout", type=float, default=300.0)
    p_check.add_argument("--json", action="store_true")
    p_check.add_argument("--fix", dest="fix", action="store_true", default=None,
                         help="apply the edits Lean's diagnostics spell out, kept only if nothing new breaks "
                              "(default: LEANBOOST_CHECK_FIX=1)")
    p_check.add_argument("--no-fix", dest="fix", action="store_false")
    p_check.add_argument("--no-start", action="store_true",
                         help="use only a running session daemon; exit 3 if there is none")
    p_check.add_argument("--goals", action="store_true",
                         help="Show the goal at each `sorry`, and at a failed tactic whose message does not show it")
    p_check.add_argument("--warning-as-error", action="store_true",
                         help="exit 1 when a file has a warning, as `lean -DwarningAsError=true` does")
    _add_overlay_args(p_check)

    p_goals = sub.add_parser("goals", help="Show the open goals at a line, or in a declaration given by name")
    p_goals.add_argument("file")
    _add_place_args(p_goals)
    p_goals.add_argument("--root", default=None)
    p_goals.add_argument("--session-dir", default=None)
    p_goals.add_argument("--timeout", type=float, default=60.0)
    p_goals.add_argument("--json", action="store_true")
    _add_overlay_args(p_goals)

    p_try = sub.add_parser("try", help="Try a tactic at a line, or in a declaration given by name, without editing the file")
    p_try.add_argument("file")
    _add_place_args(p_try)
    p_try.add_argument("tactic")
    p_try.add_argument("--timeout", type=float, default=10.0)
    p_try.add_argument("--root", default=None)
    p_try.add_argument("--session-dir", default=None)
    p_try.add_argument("--json", action="store_true")
    _add_overlay_args(p_try)

    p_refute = sub.add_parser(
        "refute", help="Look for values that make the goal at a line, or in a declaration, false",
        description="Look for values that satisfy the hypotheses and make the goal false, and have Lean check them. "
                    "Reads arithmetic over Nat, Int, Rat, Real, Bool and Prop, and runs the file's own functions. "
                    "Exits 1 when the goal is false.")
    p_refute.add_argument("file")
    _add_place_args(p_refute)
    p_refute.add_argument("--budget", type=float, default=1.5, help="seconds to search (default 1.5)")
    p_refute.add_argument("--root", default=None)
    p_refute.add_argument("--session-dir", default=None)
    p_refute.add_argument("--json", action="store_true")
    _add_overlay_args(p_refute)

    p_try_many = sub.add_parser(
        "try-many",
        help="Try multiple candidate tactics in parallel at a line, or in a declaration, without editing the file",
    )
    p_try_many.add_argument("file")
    _add_place_args(p_try_many)
    p_try_many.add_argument("tactics", nargs="+", help="One or more candidate tactics to test in parallel")
    p_try_many.add_argument("--timeout", type=float, default=10.0, help="Per-tactic timeout in seconds (default 10)")
    p_try_many.add_argument("--all", action="store_true", help="Evaluate all tactics even after one closes all goals")
    p_try_many.add_argument("--parallel", type=int, default=4, help="Max concurrent forked tactic children (1-8)")
    p_try_many.add_argument("--no-refute", dest="refute", action="store_false",
                            help="when every tactic fails, do not look for values that make the goal false")
    p_try_many.add_argument("--root", default=None)
    p_try_many.add_argument("--session-dir", default=None)
    p_try_many.add_argument("--json", action="store_true")
    p_try_many.add_argument("--stream", action="store_true",
                            help="print each tactic's result as it finishes (with --json: one JSON line each, "
                                 "then the full result)")
    _add_overlay_args(p_try_many)

    p_review = sub.add_parser(
        "review", help="Check proof edits against Git or the file on disk and report the change in cost",
        description="Compare a working file with Git HEAD, or an overlay with the file on disk. "
                    "Both versions use the current project dependencies and must have the same imports.",
    )
    p_review.add_argument("file")
    _add_overlay_args(p_review).add_argument(
        "--base", default="HEAD", metavar="REV", help="Git revision to compare with (default HEAD)",
    )
    p_review.add_argument("--require-simpler", action="store_true",
                          help="also require fewer tactics or tokens, neither increasing, no new warnings "
                               "and at most 5%% more heartbeats")
    p_review.add_argument("--timeout", type=float, default=300.0, help="Seconds per worker operation (default 300)")
    p_review.add_argument("--root", default=None)
    p_review.add_argument("--session-dir", default=None)
    p_review.add_argument("--json", action="store_true")

    p_profile = sub.add_parser("profile", help="Per-command elaboration time and deterministic heartbeats")
    p_profile.add_argument("file")
    p_profile.add_argument("--top", type=int, default=15)
    p_profile.add_argument("--sort", choices=("heartbeats", "time", "tactics", "tokens"), default="heartbeats")
    p_profile.add_argument("--fresh", action="store_true",
                           help="re-elaborate every command from scratch in a forked child (warm imports)")
    p_profile.add_argument("--baseline", default=None, help="compare against a saved profile JSON")
    p_profile.add_argument("--save", default=None, help="write the raw profile JSON to this path")
    p_profile.add_argument("--timeout", type=float, default=300.0)
    p_profile.add_argument("--root", default=None)
    p_profile.add_argument("--session-dir", default=None)
    p_profile.add_argument("--json", action="store_true")
    _add_overlay_args(p_profile)

    p_fidelity = sub.add_parser("fidelity", help="Snapshot or verify a file's public semantic interface and axioms")
    p_fidelity.add_argument("file")
    p_fidelity.add_argument("--save", default=None, help="save the interface snapshot JSON to this path")
    p_fidelity.add_argument("--baseline", default=None, help="verify against a saved baseline interface JSON")
    p_fidelity.add_argument("--strict-binder-names", action="store_true")
    p_fidelity.add_argument("--forbid-added-public", action="store_true")
    p_fidelity.add_argument("--timeout", type=float, default=300.0)
    p_fidelity.add_argument("--root", default=None)
    p_fidelity.add_argument("--session-dir", default=None)
    p_fidelity.add_argument("--json", action="store_true")
    _add_overlay_args(p_fidelity)

    p_remote = sub.add_parser(
        "remote", help="Manage an SSH-forwarded remote execution server (use, setup, status, stop, tunnel)"
    )
    p_remote.add_argument("remote_cmd", choices=("use", "setup", "status", "stop", "tunnel"))
    p_remote.add_argument("target", nargs="?", default=None,
                          help="SSH target (or LEANBOOST_REMOTE, or the one `remote use` saved)")
    p_remote.add_argument("--ssh", default=None, help="SSH command/flags override (or LEANBOOST_REMOTE_SSH)")
    p_remote.add_argument("--engine", choices=("auto", "firecracker", "local", "unix_socket"), default=None,
                          help="How the server runs workers (or LEANBOOST_REMOTE_BACKEND; default auto)")
    p_remote.add_argument("--off", action="store_true",
                          help="`remote use --off`: check locally again, keeping the saved remote for `remote` commands")
    p_remote.add_argument("--port", type=int, default=8000, help="Local 127.0.0.1 port for `remote tunnel` (Kimina API)")
    p_remote.add_argument("--sock", default=None, help="Local Unix socket path for `remote tunnel` (0600, safer than TCP)")
    p_remote.add_argument(
        "--allow-unauthenticated",
        action="store_true",
        help="Allow `remote tunnel` to bind 127.0.0.1 TCP without LEANBOOST_REMOTE_TOKEN",
    )
    p_remote.add_argument("--no-native", action="store_true", help="Skip building native Mathlib:shared during `remote setup`")
    p_remote.add_argument("--no-warm", action="store_true", help="Skip pre-warming the `import Mathlib` snapshot during `remote setup`")
    p_remote.add_argument("--stats", action="store_true", help="Print a compact metrics summary for `remote status`")
    p_remote.add_argument("--root", default=None)
    p_remote.add_argument("--json", action="store_true")

    if unified:
        from .lemmas import add_commands

        add_commands(sub)
    return ap


def main(argv: list[str] | None = None, *, unified: bool = False) -> int:
    from .config import ConfigError

    parser = build_parser(unified=unified)
    args = parser.parse_args(argv)
    try:
        return args.run(args)
    except ConfigError as exc:
        print(f"{parser.prog}: {exc}", file=sys.stderr)
        return 2


def _main(args: argparse.Namespace) -> int:
    if args.cmd == "serve":
        return serve_daemon(
            Path(args.session_dir),
            root=Path(args.root).resolve() if args.root else None,
            max_open=args.max_open,
            memory_percent=args.memory_percent,
            idle_seconds=args.idle,
            replicas=args.replicas,
        )
    if args.cmd == "stop":
        root = _resolve_root(args.root)
        sdir = Path(args.session_dir) if args.session_dir else default_session_dir(root)
        stop_daemon(sdir)
        return 0
    if args.cmd == "native":
        return cli_native(args)
    if args.cmd == "status":
        root = _resolve_root(args.root)
        sdir = Path(args.session_dir) if args.session_dir else default_session_dir(root)
        sock = daemon_socket(sdir)
        if not sock.exists():
            print(json.dumps({"ok": False, "running": False}))
            return 1
        print(json.dumps(_rpc(sock, {"op": "status"}, 5.0), indent=2))
        return 0
    if args.cmd == "check":
        from .check import cli_check

        return cli_check(args)
    if args.cmd == "goals":
        return cli_goals(args)
    if args.cmd == "try":
        return cli_try(args)
    if args.cmd == "refute":
        return cli_refute(args)
    if args.cmd == "try-many":
        return cli_try_many(args)
    if args.cmd == "review":
        from .review import cli_review

        return cli_review(args)
    if args.cmd == "profile":
        from .fidelity import cli_profile

        return cli_profile(args)
    if args.cmd == "fidelity":
        from .fidelity import cli_fidelity

        return cli_fidelity(args)
    if args.cmd == "remote":
        from .remote_engine import cli_remote

        return cli_remote(args)
    return 2


if __name__ == "__main__":
    sys.exit(main())
