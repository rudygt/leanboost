"""Built files of a project from its Lake cache, so that a remote server downloads them and the client uploads
only what it built itself.

A project whose CI publishes to a Lake cache (`lake cache put`) has every module's outputs in one small archive
there, named by its content. `archives_for` finds the archive of a file on the client: from the module's `.trace`
and the revision maps Lake keeps. `fetch` runs on the server. The client names each file by its SHA-256, and only
files with a digest it asked for are stored, so a wrong archive costs an upload and nothing else."""

from __future__ import annotations

import concurrent.futures
import contextlib
import hashlib
import json
import os
import re
import subprocess
import tempfile
import threading
import urllib.parse
import urllib.request
from collections.abc import Iterable
from pathlib import Path
from typing import Any

MAX_ARCHIVES = 512  # per request
MAX_ARCHIVE_BYTES = 256 << 20
DOWNLOADS = 24
DOWNLOAD_TIMEOUT_S = 20.0
UNPACK_TIMEOUT_S = 120.0

_HASH = re.compile(r"[0-9a-f]{16}")
_ROW = re.compile(r'^\["([0-9a-f]{16})","([0-9a-f]{16})\.ltar"\]', re.MULTILINE)
_SUFFIXES = (".olean.server", ".olean.private", ".olean", ".ir.sig", ".ir")

_maps_lock = threading.Lock()
_maps: dict[Path, tuple[int, int]] = {}  # the revision maps read so far: mtime and size
_archives: dict[str, str] = {}  # a module's input hash -> its archive


def revision_dirs(sysroot: Path | None = None) -> list[Path]:
    """Where Lake may keep revision maps: `LAKE_CACHE_DIR`, the user's cache, the toolchain's."""
    roots = [os.environ.get("LAKE_CACHE_DIR"), Path(os.environ.get("XDG_CACHE_HOME") or Path.home() / ".cache") / "lake",
             sysroot / "lake" / "cache" if sysroot else None]
    return [Path(r) / "revisions" for r in roots if r]


def _lookup(hashes: set[str], dirs: Iterable[Path]) -> dict[str, str]:
    """The archives of these input hashes, reading maps (newest first) only while some hash is not found."""
    with _maps_lock:
        if any(h not in _archives for h in hashes):
            found = []
            for d in dirs:
                for p in d.rglob("*.jsonl") if d.is_dir() else ():
                    with contextlib.suppress(OSError):
                        st = p.stat()
                        found.append((st.st_mtime_ns, st.st_size, p))
            for mtime, size, p in sorted(found, reverse=True):
                if _maps.get(p) == (mtime, size):
                    continue
                with contextlib.suppress(OSError, UnicodeDecodeError):
                    _archives.update(_ROW.findall(p.read_text(encoding="utf-8")))
                    _maps[p] = (mtime, size)
                if all(h in _archives for h in hashes):
                    break
        return {h: _archives[h] for h in hashes if h in _archives}


def archives_for(files: dict[str, Path], dirs: Iterable[Path]) -> list[dict[str, Any]]:
    """The archives that should hold `files` (SHA-256 -> path): `{archive, dep_hash, sha256: [...]}` each."""
    modules: dict[Path, list[str]] = {}
    for sha, path in files.items():
        suffix = next((s for s in _SUFFIXES if path.name.endswith(s)), None)
        if suffix:
            modules.setdefault(path.with_name(path.name.removesuffix(suffix) + ".trace"), []).append(sha)
    known: list[tuple[str, str | None, list[str]]] = []
    for trace, shas in modules.items():
        with contextlib.suppress(OSError, ValueError):
            row = json.loads(trace.read_text(encoding="utf-8"))
            dep_hash, outputs = str(row.get("depHash")), row.get("outputs")
            if _HASH.fullmatch(dep_hash):
                direct = str(outputs.get("l") or "") if isinstance(outputs, dict) else ""
                archive = direct.removesuffix(".ltar")
                known.append((dep_hash, archive if _HASH.fullmatch(archive) else None, shas))
    by_map = _lookup({h for h, archive, _ in known if archive is None}, dirs)
    return [{"archive": a, "dep_hash": h, "sha256": shas}
            for h, archive, shas in known if (a := archive or by_map.get(h))]


def _download(url: str, dst: Path) -> bool:
    try:
        req = urllib.request.Request(url, headers={"User-Agent": "leanboost"})
        with urllib.request.urlopen(req, timeout=DOWNLOAD_TIMEOUT_S) as resp:
            data = resp.read(MAX_ARCHIVE_BYTES + 1)
    except (OSError, ValueError):
        return False
    if not data or len(data) > MAX_ARCHIVE_BYTES:
        return False
    dst.write_bytes(data)
    return True


def fetch(url: str, archives: list[dict[str, Any]], *, leantar: Path, work: Path) -> Iterable[tuple[str, Path]]:
    """Download and unpack `archives` from `url/<hash>.art`, yielding `(sha256, file)` for each file asked for.

    The files are in a temporary directory under `work` that goes when the iterator ends: move them out."""
    parts = urllib.parse.urlsplit(url)
    if parts.scheme != "https" and not (parts.scheme == "http" and parts.hostname == "127.0.0.1"):
        raise ValueError("the artifact cache must be an https:// URL")
    if len(archives) > MAX_ARCHIVES:
        raise ValueError(f"more than {MAX_ARCHIVES} archives in one request")
    wanted: set[str] = set()
    jobs: dict[str, str] = {}
    for a in archives:
        name, dep_hash = str(a.get("archive")), str(a.get("dep_hash"))
        if not _HASH.fullmatch(name) or not _HASH.fullmatch(dep_hash):
            raise ValueError("an archive and its input hash are 16 hex digits each")
        jobs[name] = dep_hash
        wanted.update(str(s) for s in a.get("sha256") or [])
    if not jobs or not leantar.is_file():  # an old Lean comes without `leantar`
        return
    with tempfile.TemporaryDirectory(dir=work, prefix=".fetch-") as tmp:
        root = Path(tmp)
        with concurrent.futures.ThreadPoolExecutor(DOWNLOADS) as pool:
            got = dict(zip(jobs, pool.map(
                lambda name: _download(f"{url.rstrip('/')}/{name}.art", root / f"{name}.ltar"), jobs), strict=True))
        records = []
        for name, dep_hash in jobs.items():
            if got[name]:
                bases = [root / name / "lib", root / name / "ir"]
                for b in bases:
                    b.mkdir(parents=True)
                records.append({"file": str(root / f"{name}.ltar"), "hash": dep_hash, "base": [str(b) for b in bases]})
        if not records:
            return
        with contextlib.suppress(OSError, subprocess.SubprocessError):  # what it did unpack is still checked below
            subprocess.run([str(leantar), "--jobs", str(min(8, os.cpu_count() or 4)), "-x", "-j", "-"],
                           input=json.dumps(records), text=True, capture_output=True, timeout=UNPACK_TIMEOUT_S, check=False)
        files = [p for p in root.glob("*/**/*") if p.name.endswith(_SUFFIXES) and p.is_file() and not p.is_symlink()]
        with concurrent.futures.ThreadPoolExecutor(8) as pool:
            for path, sha in zip(files, pool.map(lambda p: hashlib.sha256(p.read_bytes()).hexdigest(), files), strict=True):
                if sha in wanted:
                    wanted.discard(sha)
                    yield sha, path
