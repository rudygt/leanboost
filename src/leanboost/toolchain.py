"""Find a Lean toolchain and a Lake project's build outputs, and link native code against the toolchain."""

from __future__ import annotations

import hashlib
import json
import os
import pwd
import re
import shutil
import subprocess
import sys
from dataclasses import dataclass
from pathlib import Path

from .config import setting
from .header import scan_header

# The login user's home, also when `HOME` points elsewhere (a sandbox): caches are per user, not per sandbox.
LOGIN_HOME = Path(pwd.getpwuid(os.getuid()).pw_dir)
CACHE_ROOT = Path(os.environ.get("LEANBOOST_CACHE") or LOGIN_HOME / ".cache" / "leanboost")


# Shared libraries: `.so` on Linux, `.dylib` on macOS, where the dynamic loader also reads its own variables.
DYLIB_SUFFIX = ".dylib" if sys.platform == "darwin" else ".so"
LIBRARY_PATH_VAR = "DYLD_LIBRARY_PATH" if sys.platform == "darwin" else "LD_LIBRARY_PATH"
PRELOAD_VAR = "DYLD_INSERT_LIBRARIES" if sys.platform == "darwin" else "LD_PRELOAD"


def prepend_library_path(env: dict[str, str], directory: str) -> None:
    """Put `directory` first on the dynamic loader's search path in `env`."""
    env[LIBRARY_PATH_VAR] = f"{directory}:{env[LIBRARY_PATH_VAR]}" if env.get(LIBRARY_PATH_VAR) else directory


def elan_home() -> Path:
    return Path(os.environ.get("ELAN_HOME") or Path.home() / ".elan")


def _is_sysroot(p: Path) -> bool:
    return (p / "bin" / "lean").is_file() and (p / "bin" / "leanc").is_file()


def toolchain_slug(name: str) -> str:
    """`leanprover/lean4:v4.37.0` -> elan's directory name `leanprover--lean4---v4.37.0`."""
    return name.strip().replace("/", "--").replace(":", "---")


def toolchain_sysroot(checkout: Path) -> Path:
    """The installed toolchain a Lake checkout's `lean-toolchain` names."""
    slug = toolchain_slug((checkout / "lean-toolchain").read_text(encoding="utf-8"))
    sysroot = elan_home() / "toolchains" / slug
    if not _is_sysroot(sysroot):
        raise RuntimeError(f"toolchain {slug} is not installed under {sysroot.parent} (run `elan toolchain install`)")
    return sysroot


def find_lean_sysroot(project_dir: Path | None = None) -> Path:
    """`LEAN_SYSROOT`, then the project's `lean-toolchain`, then `lean` on PATH, then the newest elan toolchain."""
    if env_sysroot := os.environ.get("LEAN_SYSROOT"):
        if _is_sysroot(Path(env_sysroot)):
            return Path(env_sysroot)
    if project_dir is not None and (Path(project_dir) / "lean-toolchain").is_file():
        return toolchain_sysroot(Path(project_dir))
    if lean_bin := shutil.which("lean"):
        out = subprocess.run([lean_bin, "--print-prefix"], capture_output=True, text=True, check=False)
        if out.returncode == 0 and _is_sysroot(Path(out.stdout.strip())):
            return Path(out.stdout.strip())
    toolchains = elan_home() / "toolchains"
    if toolchains.is_dir():
        for candidate in sorted(toolchains.iterdir(), reverse=True):
            if _is_sysroot(candidate):
                return candidate
    raise RuntimeError("Could not locate a Lean 4 toolchain (set LEAN_SYSROOT or install one with elan)")


def project_lake(root: Path) -> str:
    """The `lake` to build `root` with.

    `lake` on PATH (normally elan's proxy, which runs the toolchain the project's `lean-toolchain` names),
    else the project's own toolchain (`LEAN_SYSROOT`, else its `lean-toolchain`). Never the newest installed
    toolchain: a Lake from another Lean version rebuilds the project's dependencies with that version and
    breaks them, which is what happened to a daemon started without elan on PATH."""
    if on_path := shutil.which("lake"):
        return on_path
    # Not find_lean_sysroot(root): without a lean-toolchain it falls back to the newest installed toolchain.
    env_sysroot = os.environ.get("LEAN_SYSROOT")
    if env_sysroot and _is_sysroot(Path(env_sysroot)):
        sysroot = Path(env_sysroot)
    elif (root / "lean-toolchain").is_file():
        sysroot = toolchain_sysroot(root)
    else:
        raise RuntimeError(f"no `lake` for {root}: no lake on PATH, no LEAN_SYSROOT and no lean-toolchain")
    lake = sysroot / "bin" / "lake"
    if not lake.is_file():
        raise RuntimeError(f"no `lake` for {root}: put elan on PATH or install the toolchain its lean-toolchain names")
    return str(lake)


def lean_version(sysroot: Path) -> str:
    """The toolchain's Lean version, e.g. `4.37.0-rc1`."""
    out = subprocess.run([str(sysroot / "bin" / "lean"), "--version"], capture_output=True, text=True, check=True)
    m = re.search(r"version (\d+\.\d+\.\d+(?:-[0-9A-Za-z.]+)?)", out.stdout)
    if not m:
        raise RuntimeError(f"cannot read the Lean version from {out.stdout.strip()!r}")
    return m.group(1)


def is_slean(sysroot: Path) -> bool:
    """Whether a toolchain is slean (github.com/vjeux/slean), a rewrite of Lean's in Rust with the same C interface."""
    return any((sysroot / "lib" / "lean").glob("libslean*"))


def slean_sysroot(version: str) -> Path:
    """The newest installed slean for the Lean `version`: slean's release tags are `v4.36.0-slean.1.28.0`."""
    found = []
    for d in (elan_home() / "toolchains").glob(f"*{version}-slean.*"):
        m = re.search(rf"(?<![\d.]){re.escape(version)}-slean\.(\d+)\.(\d+)\.(\d+)", d.name)
        if m and _is_sysroot(d):
            found.append((tuple(int(n) for n in m.groups()), d))
    if not found:
        raise RuntimeError(f"LEANBOOST_LEAN is slean, and no slean for Lean {version} is installed: run "
                           f"`elan toolchain install vjeux/slean:v{version}-slean.<version>` with a release from "
                           "https://github.com/vjeux/slean/releases")
    return max(found)[1]


def worker_lean() -> str:
    """Which Lean runs warm workers on this machine: `official` (the project's own toolchain) or `slean`."""
    name = (setting("LEANBOOST_LEAN") or "official").lower()
    if name not in ("official", "slean"):
        raise RuntimeError(f"unknown LEANBOOST_LEAN {name!r}; available: official, slean")
    return name


def worker_sysroot(sysroot: Path) -> Path:
    """The toolchain a warm worker for a project on `sysroot` runs on. With `LEANBOOST_LEAN=slean` that is slean for the
    same Lean version. It reads the `.olean` files that the project's own toolchain built, and builds none itself."""
    if worker_lean() == "official" or is_slean(sysroot):
        return sysroot
    return slean_sysroot(lean_version(sysroot))


def resolve_project_env(
    project_dir: Path | None = None,
    sysroot: Path | None = None,
) -> tuple[Path, dict[str, str]]:
    """Subprocess environment (`LEAN_SYSROOT`, `LEAN_PATH`, the loader's library path) for a project, or the bare
    toolchain."""
    resolved_sysroot = sysroot or find_lean_sysroot(project_dir)
    env = os.environ.copy()
    env["PATH"] = f"{resolved_sysroot / 'bin'}:{env.get('PATH', '')}"
    env["LEAN_SYSROOT"] = str(resolved_sysroot)
    if project_dir is not None:
        env["LEAN_PATH"] = subprocess.run(
            [str(resolved_sysroot / "bin" / "lake"), "env", "printenv", "LEAN_PATH"],
            cwd=project_dir, env=env, check=True, capture_output=True, text=True,
        ).stdout.strip()
    else:
        env["LEAN_PATH"] = str(resolved_sysroot / "lib" / "lean")
    prepend_library_path(env, str(resolved_sysroot / "lib" / "lean"))
    return resolved_sysroot, env


def _leanshared_parts(lib_lean: Path) -> list[str]:
    """`-lleanshared_N` for each part the toolchain splits `libleanshared` into, highest first (v4.36: 2, v4.37: 3)."""
    parts = sorted((int(m.group(1)) for p in lib_lean.glob(f"libleanshared_*{DYLIB_SUFFIX}")
                    if (m := re.fullmatch(rf"libleanshared_(\d+){re.escape(DYLIB_SUFFIX)}", p.name))), reverse=True)
    return [f"-lleanshared_{n}" for n in parts]


def compile_module(sysroot: Path, source: Path, build_dir: Path, env: dict[str, str]) -> Path:
    """Compile the module `source` in `build_dir`: the `.olean` that files compiled with `build_dir` on
    `LEAN_PATH` import, and the object file to link them with, which is returned."""
    mod = source.stem
    shutil.copy2(source, build_dir / source.name)
    subprocess.run([sysroot / "bin" / "lean", "-o", f"{mod}.olean", "-c", f"{mod}.c", source.name], cwd=build_dir,
                   env=env, check=True)
    subprocess.run([sysroot / "bin" / "leanc", "-O2", "-c", f"{mod}.c", "-o", f"{mod}.o"], cwd=build_dir, env=env,
                   check=True)
    return build_dir / f"{mod}.o"


def link_lean_dynamic(
    sysroot: Path,
    objects: list[Path | str],
    out_path: Path,
    env: dict[str, str] | None = None,
) -> None:
    """Link Lean C objects against `libleanshared`, so native libraries can be preloaded into the result."""
    lib_lean = sysroot / "lib" / "lean"
    clang = sysroot / "bin" / "clang"
    if sys.platform == "darwin":
        # The system compiler knows the macOS SDK; the toolchain's clang ships glibc for Linux targets only.
        cmd = [
            shutil.which("cc") or "cc", "-rdynamic", "-o", str(out_path), *(str(o) for o in objects),
            "-L", str(lib_lean), f"-Wl,-rpath,{lib_lean}",
            "-lInit_shared", *_leanshared_parts(lib_lean), "-lleanshared", "-lc++", "-lm", "-pthread",
        ]
    elif clang.is_file():
        cmd = [
            str(clang), "--sysroot", str(sysroot), "-fuse-ld=lld", "-rdynamic", "-o", str(out_path),
            *(str(o) for o in objects),
            "-L", str(sysroot / "lib"), "-L", str(sysroot / "lib" / "glibc"),
            "-lc", "-lc_nonshared", "-Wl,--as-needed", "-l:ld.so", "-Wl,--no-as-needed", "-lpthread_nonshared",
            "-L", str(lib_lean), f"-Wl,-rpath,{lib_lean}",
            "-lInit_shared", *_leanshared_parts(lib_lean), "-lleanshared",
            "-lpthread", "-ldl", "-lrt", "-lm", "-pthread",
        ]
    else:
        cmd = [
            str(sysroot / "bin" / "leanc"), "-O2", "-rdynamic", *(str(o) for o in objects), "-o", str(out_path),
            "-lleanshared", f"-Wl,-rpath,{lib_lean}",
        ]
    subprocess.run(cmd, env=env, check=True)


# Lake's `Mathlib:shared` facet output and its dependencies' libraries, in load order: (package, library).
_MATHLIB_SHARED = (
    ("batteries", "Batteries"),
    ("Qq", "Qq"),
    ("aesop", "Aesop"),
    ("plausible", "Plausible"),
    ("proofwidgets", "ProofWidgets"),
    ("Cli", "Cli"),
    ("importGraph", "ImportGraph"),
    ("LeanSearchClient", "LeanSearchClient"),
    ("mathlib", "Mathlib"),
)


def discover_native_preload(
    project_dir: Path | None = None,
    lean_path: str | None = None,
    env: dict[str, str] | None = None,
) -> str | None:
    """The native Mathlib libraries to preload into a worker (`LD_PRELOAD`, or `DYLD_INSERT_LIBRARIES` on macOS),
    so tactics run compiled code, if built.

    `LEANBOOST_NATIVE_PRELOAD` names them explicitly (colon separated); `LEANBOOST_NO_NATIVE=1` turns this off.
    Otherwise they come from a `lake build Mathlib:shared`, which leaves each in its package's own directory.
    """
    e = os.environ if env is None else env
    if e.get("LEANBOOST_NO_NATIVE") == "1":
        return None
    if explicit := e.get("LEANBOOST_NATIVE_PRELOAD"):
        return explicit.strip() or None
    if project_dir is None:
        return None
    built = {}
    for pkg, lib in _MATHLIB_SHARED:
        d = dependency_dir(Path(project_dir), pkg)
        if d is not None and (so := d / ".lake" / "build" / "lib" / f"lib{pkg}_{lib}{DYLIB_SUFFIX}").is_file():
            built[pkg] = str(so)
    return ":".join(built.values()) if "mathlib" in built else None


@dataclass(frozen=True)
class LeanContext:
    """What a statement elaborates against: a toolchain, a module search path and the imports."""

    sysroot: Path
    lean_path: tuple[str, ...]
    imports: tuple[str, ...]

    def olean(self, module: str) -> Path:
        rel = Path(*module.split(".")).with_suffix(".olean")
        for d in (*self.lean_path, str(self.sysroot / "lib" / "lean")):
            if (p := Path(d) / rel).is_file():
                return p
        raise FileNotFoundError(f"{module} is not built on the search path of {self.lean_path[0]}")

    def key(self, worker_bin: Path) -> str:
        """Equal for two contexts whose imports resolve to the same files: they can share one warm parent."""
        h = hashlib.sha256(f"{self.sysroot}\0{worker_bin}".encode())
        for m in self.imports:
            st = (p := self.olean(m)).stat()
            h.update(f"\0{m}\0{p}\0{st.st_mtime_ns}\0{st.st_size}".encode())
        return h.hexdigest()[:16]

    def to_json(self) -> str:
        return json.dumps({"sysroot": str(self.sysroot), "lean_path": self.lean_path, "imports": self.imports})

    @classmethod
    def from_json(cls, raw: str) -> LeanContext:
        d = json.loads(raw)
        return cls(Path(d["sysroot"]), tuple(d["lean_path"]), tuple(d["imports"]))


def find_checkout(start: Path) -> Path | None:
    """The nearest enclosing Lake checkout: a directory with `lean-toolchain` and a `.lake` build directory."""
    for d in (start, *start.parents):
        if (d / "lean-toolchain").is_file() and (d / ".lake").is_dir():
            return d
    return None


def dependency_dirs(checkout: Path) -> list[tuple[str, Path]]:
    """Each Lake dependency of `checkout`, by name: the package directory its `.lake/build` is under.

    `lake-manifest.json` records them: a git dependency is cloned under the packages directory (its
    package in a subdirectory of the clone when it has a `subDir`), and a path dependency (`require foo
    from "../foo"`) stays where it is. Without a manifest Lake can read, every directory under
    `.lake/packages`."""
    try:
        manifest = json.loads((checkout / "lake-manifest.json").read_text(encoding="utf-8"))
        entries = manifest["packages"]
        packages = checkout / str(manifest.get("packagesDir") or ".lake/packages")
        out = []
        for e in entries:
            if e["type"] == "path":
                out.append((e["name"], Path(os.path.normpath(checkout / e["dir"]))))
            else:
                out.append((e["name"], packages / e["name"] / (e.get("subDir") or "")))
        return sorted(out)
    except (OSError, ValueError, KeyError, TypeError):
        return [(d.name, d) for d in sorted((checkout / ".lake" / "packages").glob("*")) if d.is_dir()]


def dependency_dir(checkout: Path, name: str) -> Path | None:
    """The directory of `checkout`'s Lake dependency `name`, if it is there: the manifest lists a dependency
    before Lake has fetched it."""
    return next((d for n, d in dependency_dirs(checkout) if n == name and d.is_dir()), None)


def checkout_context(checkout: Path, imports: tuple[str, ...]) -> LeanContext:
    """The checkout's own build outputs, then its dependencies' (no `lake env` call)."""
    path = [checkout / ".lake" / "build" / "lib" / "lean"]
    path += [d / ".lake" / "build" / "lib" / "lean" for _, d in dependency_dirs(checkout)]
    return LeanContext(toolchain_sysroot(checkout), tuple(str(p) for p in path if p.is_dir()), imports)


def file_imports(path: Path) -> tuple[str, ...]:
    """The modules a Lean file's header imports."""
    return scan_header(path.read_text(encoding="utf-8")).names or ("Init",)
