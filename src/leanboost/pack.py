"""The `.olean` pack (prototype): a project's dependencies in one file that a worker maps once (worker/pack.c).

`import Mathlib` maps 55,000 files, and every request's `fork()` copies those mappings. `leanboost-session pack`
writes the pack; workers of the local engine on Linux then use it. A module that was rebuilt since is loaded from its own
files, so an outdated pack costs speed and disk space, never correctness."""

from __future__ import annotations

import hashlib
import os
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path

from .toolchain import CACHE_ROOT, checkout_context

PACK_C = Path(__file__).resolve().parent / "worker" / "pack.c"
_PARTS = ((".olean", ".olean.server", ".olean.private"), (".ir.sig", ".ir"))


def _packed_dirs(sysroot: Path, lean_path: tuple[str, ...], project_dir: Path | None) -> list[str]:
    """The module directories a pack holds: the toolchain's and each dependency's, not the project's own, which change
    as one works on it."""
    own = os.path.realpath(project_dir / ".lake" / "build" / "lib" / "lean") if project_dir else None
    dirs = {os.path.realpath(d) for d in (*lean_path, str(sysroot / "lib" / "lean"))}
    return sorted(d for d in dirs if d != own)


def pack_path(sysroot: Path, lean_path: tuple[str, ...], project_dir: Path | None) -> Path:
    key = hashlib.sha256("\0".join(_packed_dirs(sysroot, lean_path, project_dir)).encode()).hexdigest()[:16]
    return CACHE_ROOT / "packs" / f"{key}.pack"


def find_pack(sysroot: Path, lean_path: tuple[str, ...], project_dir: Path | None) -> Path | None:
    """The pack for a worker with these directories, if `leanboost-session pack` made one. `LEANBOOST_NO_PACK=1` turns
    packs off."""
    if not sys.platform.startswith("linux") or os.environ.get("LEANBOOST_NO_PACK") == "1":
        return None
    path = pack_path(sysroot, lean_path, project_dir)
    return path if path.is_file() else None


def _module_files(dirs: list[str]) -> list[list[str]]:
    """The files of each module, in the order Lean writes and reads them."""
    groups = []
    for root in dirs:
        for d, _, names in os.walk(root):
            have = set(names)
            for name in names:
                for parts in _PARTS:
                    if name.endswith(parts[0]):
                        stem = name[: -len(parts[0])]
                        group = []
                        for part in parts:
                            if stem + part not in have:
                                break
                            group.append(os.path.join(d, stem + part))
                        groups.append(group)
    return groups


def build_pack(root: Path) -> tuple[Path, int, int, list[str]]:
    """Write the pack for `root`'s dependencies: its path, the files in it, its size, and the files left out."""
    from .local_engine import _build_lock

    if not sys.platform.startswith("linux"):
        raise RuntimeError("packs work on Linux only")
    ctx = checkout_context(root, ())
    out = pack_path(ctx.sysroot, ctx.lean_path, root)
    groups = _module_files(_packed_dirs(ctx.sysroot, ctx.lean_path, root))
    with _build_lock(out.with_suffix(".lock")), tempfile.TemporaryDirectory(prefix="leanboost-pack-") as tmp:
        tool = Path(tmp) / "leanboost-pack"
        cc = shutil.which("cc") or shutil.which("gcc") or str(ctx.sysroot / "bin" / "leanc")
        subprocess.run([cc, "-O2", "-DLEANBOOST_PACK_TOOL", str(PACK_C), "-o", str(tool)], check=True)
        partial = out.with_suffix(f".tmp{os.getpid()}")
        try:
            done = subprocess.run([str(tool), str(partial), str(min(8, os.cpu_count() or 1))],
                                  input="".join("\n".join(g) + "\n\n" for g in groups),
                                  capture_output=True, text=True, check=False)
            if done.returncode != 0:
                raise RuntimeError(done.stderr.strip()[-600:] or f"the pack tool exited with {done.returncode}")
            os.replace(partial, out)
        finally:
            partial.unlink(missing_ok=True)
    files, size = map(int, done.stdout.split())
    return out, files, size, [line for line in done.stderr.splitlines() if line.startswith("left out: ")]


def cli_pack(root: Path | None) -> int:
    if root is None or not (root / "lean-toolchain").is_file():
        print("leanboost-session pack: no Lake project here (a directory with lean-toolchain and .lake)", file=sys.stderr)
        return 2
    print("packing the dependencies' .olean files ...", file=sys.stderr, flush=True)
    t0 = time.monotonic()
    try:
        path, files, size, left_out = build_pack(root)
    except (RuntimeError, OSError, subprocess.CalledProcessError) as exc:
        print(f"leanboost-session pack: {exc}", file=sys.stderr)
        return 1
    for line in left_out[:10]:
        print(line, file=sys.stderr)
    print(f"packed {files} files in {time.monotonic() - t0:.0f} s: {size / 1e9:.1f} GB in {path}; new workers use it "
          "(LEANBOOST_NO_PACK=1 keeps them from it; delete the file to undo)")
    return 0
