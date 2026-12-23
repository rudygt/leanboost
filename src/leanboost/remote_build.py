"""`lake build` of a client's checkout on the remote server.

The server keeps a clone of the project's public repository. For a build it checks out the client's base commit, writes
the files the client changed, and runs `lake build` with the dependencies of the project's manifest. The client gets
back the outputs its project's public Lake cache does not have, one small archive a module, and puts them in its own
Lake cache. Its own `lake build` then restores them instead of compiling. In the other direction the client first sends
the modules it has compiled itself, so that neither machine repeats the other's work. Lake finds outputs by the hash of a module's
inputs, so a file that differs between the two machines is compiled on the client, and the verdict is always the
client's.

A build can also carry `checks`, such as a project's linters: commands that run on the server once the build has
succeeded, all at the same time, with the client's own scripts. Their output and exit status are the answer then."""

from __future__ import annotations

import contextlib
import concurrent.futures
import ctypes
import hashlib
import io
import json
import os
import re
import shutil
import signal
import subprocess
import tarfile
import tempfile
import threading
import time
import urllib.parse
from collections.abc import Callable
from pathlib import Path
from typing import Any

from .config import setting

START_PATH = "/api/v1/build/start"
STATUS_PATH = "/api/v1/build/status"
OUTPUTS_PATH = "/api/v1/build/outputs"
CANCEL_PATH = "/api/v1/build/cancel"
COMPILED_PATH = "/api/v1/build/compiled"

MAX_MIB = int(setting("LEANBOOST_REMOTE_BUILD_MAX_MIB", "30720") or 30720)
CLIENT_GONE_S = 90.0  # a build whose client stopped asking for it is stopped
MEMORY_STOP = 0.9  # of the memory limit: past it the kernel would choose what to kill
MIN_FREE_DISK = 0.15
STATUS_WAIT_S = 5.0
BUSY_WAIT_S = 2.0
CACHE_SERVICE = "leanboost-project"

_URL = re.compile(r"(?:https|file)://[^\s@]+")
_COMMIT = re.compile(r"[0-9a-f]{40}")
_MODULE = re.compile(r"\+?[^\s\-+/][^\s/]*")
_ARCHIVE = re.compile(r"[0-9a-f]{16}\.ltar")
_OUTPUT = re.compile(r"[0-9a-f]{16}\.[a-z]+(?:\.[a-z]+)*")
_MAP_VERSION = '"2026-03-17"'  # the first line of Lake's input-to-output maps; another version is a warning there
MAX_CHECK_OUTPUT = 256 * 1024
MAX_COMPILED_BYTES = 128 * 1024 * 1024
_ROW = re.compile(r'^\["([0-9a-f]{16})","([0-9a-f]{16}\.ltar)"\]\s*$')
_LIBC = ctypes.CDLL(None) if os.name == "posix" else None


class BuildError(RuntimeError):
    """The build did not run to its end. A project that does not compile is not one."""


def cache_endpoints(artifacts: str) -> dict[str, str] | None:
    """Lake's names for the cache at `LEANBOOST_REMOTE_ARTIFACTS` (`<base>/artifacts/<owner>/<repo>`), whose revision
    maps are at `<base>/revisions/<owner>/<repo>`; None for a URL of another shape."""
    m = re.fullmatch(r"(https?://[^\s\"\\]+)/artifacts/([\w.-]+/[\w.-]+)/?", artifacts.strip())
    return {"artifacts": f"{m[1]}/artifacts", "revisions": f"{m[1]}/revisions", "repo": m[2]} if m else None


def _safe_path(name: str) -> str:
    parts = name.split("/")
    if not name or name.startswith("/") or "\0" in name or any(p in ("", ".", "..") for p in parts) or parts[0] in (".git", ".lake"):
        raise ValueError(f"not a source path of the project: {name!r}")
    return name


def _valid_checks(checks: Any) -> dict[str, Any] | None:
    """`{"scripts": {name: text}, "commands": [{"name", "argv", "env"}]}`; in `argv` and `env`, `{scripts}` stands for
    the directory of the scripts, `{root}` for the checkout and `{cache}` for one that is kept for later builds."""
    if not checks:
        return None
    scripts, commands = checks.get("scripts") or {}, checks.get("commands")
    for name in scripts:
        _safe_path(str(name))
    if not commands or not all(isinstance(c.get("name"), str) and c.get("argv") and all(isinstance(a, str) for a in c["argv"])
                               and all(isinstance(v, str) for v in (c.get("env") or {}).values()) for c in commands):
        raise ValueError("a check needs a name and a command")
    return {"scripts": scripts, "commands": commands}


def _output_names(outputs: Any) -> list[str]:
    """The files in a module's `outputs`, as a Lake trace or map lists them."""
    if isinstance(outputs, str):
        return [outputs]
    if isinstance(outputs, (list, dict)):
        return [n for o in (outputs.values() if isinstance(outputs, dict) else outputs) for n in _output_names(o)]
    return []


def _unpack(data: bytes, into: Path, name_ok: Callable[[str], Any]) -> None:
    with tarfile.open(fileobj=io.BytesIO(data)) as tar:
        for entry in tar:
            if not entry.isfile() or not (entry.name == "outputs.jsonl" or name_ok(entry.name)):
                raise BuildError(f"unexpected file in the build's outputs: {entry.name!r}")
            (into / entry.name).write_bytes(tar.extractfile(entry).read())  # type: ignore[union-attr]


# ---- server


def _cgroup_file(name: str) -> list[str]:
    from .session import _cgroup_dirs

    found = []
    for d in _cgroup_dirs():
        with contextlib.suppress(OSError):
            found.append((d / name).read_text(encoding="utf-8"))
    return found


def cpu_count() -> int:
    """The CPUs this process may use, a cgroup's quota included."""
    n = len(os.sched_getaffinity(0)) if hasattr(os, "sched_getaffinity") else os.cpu_count() or 1
    for text in _cgroup_file("cpu.max"):
        with contextlib.suppress(ValueError, IndexError, ZeroDivisionError):
            quota, period = text.split()[:2]
            if quota != "max":
                n = min(n, max(1, int(quota) // int(period)))
    return n


def memory_used() -> float:
    """How much of the memory this process may use is taken by programs, 0 to 1. File cache does not count."""
    from .session import _cgroup_dirs

    used = 0.0
    for d in _cgroup_dirs():
        with contextlib.suppress(OSError, ValueError):
            limit = int((d / "memory.max").read_text())
            anon = re.search(r"^anon (\d+)$", (d / "memory.stat").read_text(), re.MULTILINE)
            if anon and limit:
                used = max(used, int(anon[1]) / limit)
    with contextlib.suppress(OSError, AttributeError):
        info = dict(re.findall(r"^(MemTotal|MemAvailable):\s+(\d+)", Path("/proc/meminfo").read_text(), re.MULTILINE))
        if len(info) == 2:
            used = max(used, 1 - int(info["MemAvailable"]) / int(info["MemTotal"]))
    return used


def _own_group() -> None:
    os.setpgid(0, 0)
    if _LIBC is not None and hasattr(_LIBC, "prctl"):
        _LIBC.prctl(1, signal.SIGKILL, 0, 0, 0)  # PR_SET_PDEATHSIG


class _Job:
    def __init__(self, job_id: str, req: dict[str, Any], log: Path) -> None:
        self.id, self.req, self.log = job_id, req, log
        self.done = threading.Event()
        self.cancelled = threading.Event()
        self.seen = self.started = time.monotonic()
        self.phase = "preparing"
        self.result: dict[str, Any] = {}


class Builds:
    """One build at a time: each uses all the CPUs there are."""

    def __init__(self, root: Path, manifests: Any) -> None:
        self.root = root
        self.manifests = manifests
        self._lock = threading.Lock()
        self._job: _Job | None = None
        self._compiled: tuple[str, bytes] | None = None  # sent ahead of the build that names it

    def busy(self) -> bool:
        job = self._job
        return job is not None and not job.done.is_set()

    def compiled(self, data: bytes) -> dict[str, Any]:
        """Keep the modules a client compiled for the build it starts next."""
        key = hashlib.sha256(data).hexdigest()
        with self._lock:
            self._compiled = (key, data)
        return {"ok": True, "compiled": key}

    def start(self, req: dict[str, Any]) -> tuple[int, dict[str, Any]]:
        url, base = str(req.get("url") or ""), str(req.get("base") or "")
        targets = [str(t) for t in req.get("targets") or []]
        files = req.get("files") or {}
        if not _URL.fullmatch(url) or not _COMMIT.fullmatch(base) or not targets or not isinstance(files, dict):
            raise ValueError("a build needs the repository's URL, a commit, target modules and the changed files")
        if bad := [t for t in targets if not _MODULE.fullmatch(t)]:
            raise ValueError(f"not a module: {bad[0]!r}")
        for name in files:
            _safe_path(str(name))
        checks = _valid_checks(req.get("checks"))
        with self._lock:
            if self.busy():
                return 409, {"ok": False, "error": "another build is running"}
            self.root.mkdir(parents=True, exist_ok=True)
            job_id = hashlib.sha256(os.urandom(16)).hexdigest()[:16]
            sent, self._compiled = self._compiled, None
            compiled = sent[1] if sent and sent[0] == req.get("compiled") else None
            job = self._job = _Job(job_id, {**req, "compiled": compiled, "url": url, "base": base, "targets": targets, "files": files,
                                            "checks": checks}, self.root / "build.log")
            threading.Thread(target=self._run, args=(job,), name="remote-build", daemon=True).start()
        return 200, {"ok": True, "id": job_id}

    def _known(self, job_id: str) -> _Job:
        job = self._job
        if job is None or job.id != job_id:
            raise ValueError(f"no such build: {job_id!r}")
        job.seen = time.monotonic()
        return job

    def status(self, job_id: str, wait: float) -> dict[str, Any]:
        job = self._known(job_id)
        job.done.wait(min(max(wait, 0.0), 30.0))
        job.seen = time.monotonic()
        base = {"ok": True, "id": job.id, "seconds": round(time.monotonic() - job.started, 1)}
        return {**base, "state": "done", **job.result} if job.done.is_set() else {**base, "state": job.phase}

    def outputs(self, job_id: str) -> bytes:
        job = self._known(job_id)
        if not job.done.is_set() or not job.result.get("modules"):
            raise ValueError("this build has no outputs")
        return (self.root / "outputs.tar").read_bytes()

    def cancel(self, job_id: str) -> dict[str, Any]:
        job = self._known(job_id)
        job.cancelled.set()
        return {"ok": True, "stopped": job.done.wait(15.0)}

    def close(self) -> None:
        if (job := self._job) is not None:
            job.cancelled.set()
            job.done.wait(15.0)

    # -- the build itself

    def _run(self, job: _Job) -> None:
        try:
            job.result = self._build(job)
        except Exception as exc:
            job.result = {"error": f"{type(exc).__name__}: {exc}" if not isinstance(exc, BuildError) else str(exc)}
        finally:
            job.done.set()
        with contextlib.suppress(OSError, subprocess.SubprocessError):
            self._trim(self._workspace(job.req["url"]))

    def _workspace(self, url: str) -> Path:
        return self.root / hashlib.sha256(url.encode("utf-8")).hexdigest()[:16]

    def _command(self, job: _Job, cmd: list[str], *, cwd: Path, env: dict[str, str], check: bool = True,
                 log_path: Path | None = None) -> int:
        """Run `cmd` to its end, or stop it: when asked to, when the client is gone, or when memory runs out."""
        from .firecracker_engine import _spawn_pinned

        log_path = log_path or job.log
        with log_path.open("ab") as log:
            offset = log.tell()
            proc = _spawn_pinned(cmd, cwd=cwd, env=env, stdin=subprocess.DEVNULL, stdout=log, stderr=subprocess.STDOUT,
                                 preexec_fn=_own_group)
        why = None
        while why is None:
            with contextlib.suppress(subprocess.TimeoutExpired):
                proc.wait(timeout=0.5)
                break
            if job.cancelled.is_set():
                why = "stopped"
            elif time.monotonic() - job.seen > CLIENT_GONE_S:
                why = "stopped: the client is gone"
            elif (used := memory_used()) > MEMORY_STOP:
                why = f"stopped: {used:.0%} of the server's memory was in use"
        if why is not None:
            with contextlib.suppress(ProcessLookupError):
                os.killpg(proc.pid, signal.SIGKILL)
            proc.wait()
            raise BuildError(why)
        if check and proc.returncode:
            tail = log_path.read_bytes()[offset:].decode("utf-8", "replace").strip()[-800:]
            raise BuildError(f"{' '.join(cmd[:3])} failed ({proc.returncode}): {tail}")
        return proc.returncode

    def _build(self, job: _Job) -> dict[str, Any]:
        req, ws = job.req, self._workspace(job.req["url"])
        src, lake_dir = ws / "src", ws / "lake"
        ws.mkdir(parents=True, exist_ok=True)
        job.log.write_bytes(b"")
        toolchain = str(req.get("toolchain") or "")
        info = self.manifests.resolve_manifest(toolchain, req.get("lake_manifest"))
        if info["status"] != "ready":
            raise BuildError(f"the project's dependencies are not on the server yet ({info['status']}); run "
                             "`leanboost-session remote setup`")
        sysroot = self.manifests.resolve_sysroot(toolchain)
        env = {k: v for k, v in os.environ.items() if not k.startswith(("LAKE_", "GIT_"))}
        # By its name, not its directory: Lake looks a project's published outputs up under the toolchain's name.
        env.update(ELAN_TOOLCHAIN=toolchain or str(sysroot), PATH=f"{sysroot / 'bin'}:{env.get('PATH', '')}", LAKE_CACHE_DIR=str(lake_dir),
                   LAKE_ARTIFACT_CACHE="1", GIT_TERMINAL_PROMPT="0", LEAN_NUM_THREADS=str(max(1, cpu_count() - 1)))
        self._checkout(job, src, env)
        packages = src / ".lake" / "packages"
        if info["manifest_id"] != "none":
            deps = (self.manifests.default_project if info["manifest_id"] == "default"
                    else self.manifests.manifests_dir / info["manifest_id"])
            packages.parent.mkdir(exist_ok=True)
            if packages.is_symlink() and packages.readlink() != deps / ".lake" / "packages":
                packages.unlink()
            if not packages.is_symlink():
                packages.symlink_to(deps / ".lake" / "packages")
        lake = str(sysroot / "bin" / "lake")
        if cache := req.get("cache"):
            self._cache_maps(job, lake, cache, src, ws, env)
        sent = self._take_compiled(job, lake, src, env)
        job.phase = "building"
        mapping = ws / "outputs.jsonl"
        mapping.unlink(missing_ok=True)
        began, offset = time.monotonic(), job.log.stat().st_size
        rc = self._command(job, [lake, "build", *(["--iofail"] if req.get("iofail", True) else []), "-o", str(mapping),
                                 *req["targets"]], cwd=src, env=env, check=False)
        log = job.log.read_bytes()[offset:].decode("utf-8", "replace")
        seconds = round(time.monotonic() - began, 1)
        checks = req.get("checks")
        if checks and not rc:
            job.phase = "checking"
            checked = {"checks": self._run_checks(job, checks, src, ws, env), "root": str(src)}
        else:
            checked = {}
        job.phase = "packing"
        return {
            "rc": rc,
            "build_seconds": seconds,
            "built": len(re.findall(r"^. \[\d+/\d+\] Built ", log, re.MULTILINE)),
            "modules": 0 if checks else self._pack(mapping, lake_dir, sent),
            "taken": len(sent),
            **checked,
            **({"log": log[-4000:]} if rc else {}),
        }

    def _run_checks(self, job: _Job, checks: dict[str, Any], src: Path, ws: Path, env: dict[str, str]) -> list[dict[str, Any]]:
        cache = ws / "checks"
        cache.mkdir(mode=0o700, exist_ok=True)
        with tempfile.TemporaryDirectory(prefix="checks-", dir=self.root) as tmp:
            scripts = Path(tmp) / "scripts"
            for name, text in checks["scripts"].items():
                (scripts / name).parent.mkdir(parents=True, exist_ok=True)
                (scripts / name).write_text(str(text), encoding="utf-8")

            def fill(text: str) -> str:
                for key, path in (("{scripts}", scripts), ("{root}", src), ("{cache}", cache)):
                    text = text.replace(key, str(path))
                return text

            def run(item: tuple[int, dict[str, Any]]) -> dict[str, Any]:
                i, command = item
                log, began = Path(tmp) / f"{i}.log", time.monotonic()
                rc = self._command(job, [fill(a) for a in command["argv"]], cwd=src, check=False, log_path=log,
                                   env={**env, **{k: fill(v) for k, v in (command.get("env") or {}).items()}})
                output = log.read_bytes()[-MAX_CHECK_OUTPUT:].decode("utf-8", "replace")
                return {"name": command["name"], "rc": rc, "seconds": round(time.monotonic() - began, 1), "output": output}

            with concurrent.futures.ThreadPoolExecutor(max_workers=len(checks["commands"])) as ex:
                return list(ex.map(run, enumerate(checks["commands"])))

    def _checkout(self, job: _Job, src: Path, env: dict[str, str]) -> None:
        req, base = job.req, job.req["base"]

        def git(*args: str, check: bool = True) -> int:
            return self._command(job, ["git", *args], cwd=src, env=env, check=check)

        if not (src / ".git").is_dir():
            shutil.rmtree(src, ignore_errors=True)
            partial = src.with_name("src.new")
            shutil.rmtree(partial, ignore_errors=True)
            self._command(job, ["git", "clone", "-q", "--no-checkout", "--filter=blob:none", req["url"], str(partial)],
                          cwd=src.parent, env=env)
            partial.rename(src)
        (src / ".git" / "index.lock").unlink(missing_ok=True)  # of a git that was killed: this is its only user
        if git("cat-file", "-e", f"{base}^{{commit}}", check=False):
            git("fetch", "-q", "origin", base)
        git("checkout", "-q", "--force", "--detach", base)
        git("clean", "-fdq")
        for name, text in req["files"].items():
            path = src / _safe_path(name)
            if text is None:
                path.unlink(missing_ok=True)
                continue
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(str(text).encode("utf-8"))

    def _cache_maps(self, job: _Job, lake: str, cache: dict[str, str], src: Path, ws: Path, env: dict[str, str]) -> None:
        """Let Lake fetch what the project's CI built. Without that a build would compile the whole project, so
        failing to get the maps ends it."""
        config = ws / "lake.toml"
        config.write_text(
            f'[[cache.service]]\nname = "{CACHE_SERVICE}"\nkind = "s3"\n'
            f"artifactEndpoint = {json.dumps(str(cache['artifacts']))}\nrevisionEndpoint = {json.dumps(str(cache['revisions']))}\n",
            encoding="utf-8")
        env["LAKE_CONFIG"] = str(config)
        have, want = ws / "maps-of", job.req["base"]
        if have.is_file() and have.read_text(encoding="utf-8") == want:
            return
        job.phase = "reading the project's cache"
        self._command(job, [lake, "cache", "get", "--service", CACHE_SERVICE, "--repo", str(cache["repo"]), "--mappings-only",
                            "--max-revs=100"], cwd=src, env=env)
        have.write_text(want, encoding="utf-8")

    def _take_compiled(self, job: _Job, lake: str, src: Path, env: dict[str, str]) -> set[str]:
        """Put the modules the client compiled into the Lake cache here; the hashes of their inputs. A build without
        them is only slower, so what cannot be used is left out."""
        data = job.req.pop("compiled", None)
        if not data:
            return set()
        with tempfile.TemporaryDirectory(prefix="compiled-", dir=self.root) as tmp:
            try:
                _unpack(data, Path(tmp), _OUTPUT.fullmatch)
                self._command(job, [lake, "cache", "unstage", tmp], cwd=src, env=env)
                return {json.loads(row)[0] for row in (Path(tmp) / "outputs.jsonl").read_text(encoding="utf-8").splitlines()[1:]}
            except (BuildError, OSError, ValueError, EOFError, tarfile.TarError) as exc:
                if job.cancelled.is_set():
                    raise
                with job.log.open("a", encoding="utf-8") as log:
                    log.write(f"the client's compiled modules are not used: {exc}\n")
                return set()

    def _pack(self, mapping: Path, lake_dir: Path, sent: set[str]) -> int:
        """The outputs neither the project's cache nor the client (`sent`) has, as `lake cache unstage` reads them, in `outputs.tar`."""
        if not mapping.is_file():
            return 0
        published = set(sent)
        for path in (lake_dir / "revisions").rglob("*.jsonl"):
            published.update(re.findall(r'^\["([0-9a-f]{16})"', path.read_text(encoding="utf-8"), re.MULTILINE))
        header, *rows = mapping.read_text(encoding="utf-8").splitlines()
        new = [(row, m[2]) for row in rows if (m := _ROW.match(row)) and m[1] not in published
               and (lake_dir / "artifacts" / m[2]).is_file()]
        if not new:
            return 0
        partial = self.root / ".outputs.tar"
        with tarfile.open(partial, "w") as tar:
            text = "\n".join([header, *(row for row, _ in new)]).encode("utf-8") + b"\n"
            entry = tarfile.TarInfo("outputs.jsonl")
            entry.size = len(text)
            tar.addfile(entry, io.BytesIO(text))
            for name in sorted({name for _, name in new}):
                tar.add(lake_dir / "artifacts" / name, arcname=name)
        partial.replace(self.root / "outputs.tar")
        return len(new)

    def _trim(self, ws: Path) -> None:
        """Lake never removes anything from its cache, and unpacks every module it fetches (about 0.8 MiB each)."""
        disk = shutil.disk_usage(ws)
        used = subprocess.run(["du", "-sk", str(ws)], capture_output=True, text=True, check=False).stdout.split()
        if disk.free > MIN_FREE_DISK * disk.total and used and int(used[0]) <= MAX_MIB * 1024:
            return
        with self._lock:
            if self.busy():
                return
            (ws / "maps-of").unlink(missing_ok=True)
            for d in (ws / "lake", ws / "src" / ".lake" / "build"):
                shutil.rmtree(d, ignore_errors=True)


# ---- client


def _git(root: Path, *args: str) -> str:
    res = subprocess.run(["git", *args], cwd=root, capture_output=True, check=False)
    if res.returncode:
        raise BuildError(f"git {args[0]}: {res.stderr.decode('utf-8', 'replace').strip()[-300:]}")
    return res.stdout.decode("utf-8", "surrogateescape")


def public_url(url: str) -> str:
    """The repository's https address without a user name or token in it."""
    if m := re.fullmatch(r"(?:ssh://)?git@([\w.-]+)[:/](.+)", url.strip()):
        return f"https://{m[1]}/{m[2]}"
    parts = urllib.parse.urlsplit(url.strip())
    if parts.scheme == "file":
        return url.strip()
    if parts.scheme != "https" or not parts.hostname:
        raise BuildError("the project's `origin` is not a repository the server can clone")
    host = parts.hostname + (f":{parts.port}" if parts.port else "")
    return f"https://{host}{parts.path}"


def changed_files(root: Path, base: str) -> dict[str, str | None]:
    """Every file that differs from `base`, new ones included, with its text; None for a deleted one."""
    names = _git(root, "diff", "--name-only", "--no-renames", "-z", base, "--").split("\0")
    names += _git(root, "ls-files", "--others", "--exclude-standard", "-z").split("\0")
    out: dict[str, str | None] = {}
    for name in sorted({n for n in names if n}):
        path = root / name
        if path.is_symlink() or path.is_dir():
            raise BuildError(f"cannot send {name}: not an ordinary file")
        try:
            out[name] = path.read_bytes().decode("utf-8") if path.exists() else None
        except UnicodeDecodeError as exc:
            raise BuildError(f"cannot send {name}: not a text file") from exc
    return out


def build_request(root: Path, targets: list[str], base: str, iofail: bool = True) -> dict[str, Any]:
    try:
        manifest = json.loads((root / "lake-manifest.json").read_text(encoding="utf-8"))
    except FileNotFoundError:
        manifest = None
    return {
        "url": public_url(_git(root, "remote", "get-url", "origin")),
        "base": _git(root, "rev-parse", "--verify", f"{base}^{{commit}}").strip(),
        "files": changed_files(root, base),
        "targets": targets,
        "iofail": iofail,
        "toolchain": (root / "lean-toolchain").read_text(encoding="utf-8").strip(),
        "lake_manifest": manifest,
        "cache": cache_endpoints(setting("LEANBOOST_REMOTE_ARTIFACTS") or ""),
    }


def compiled_here(root: Path, since: float) -> bytes | None:
    """The modules of the project this machine compiled after `since` and its public cache does not have, as `lake cache unstage` reads
    them. Lake writes a module's trace after all its outputs, so one with a trace is complete."""
    lib, ir = root / ".lake" / "build" / "lib" / "lean", root / ".lake" / "build" / "ir"
    published: set[str] = set()
    if cache := os.environ.get("LAKE_CACHE_DIR"):
        for path in (Path(cache) / "revisions").rglob("*.jsonl"):
            with contextlib.suppress(OSError):
                published.update(re.findall(r'^\["([0-9a-f]{16})"', path.read_text(encoding="utf-8"), re.MULTILINE))
    rows: list[str] = []
    files: dict[str, Path] = {}
    size = 0
    for trace in _newest_traces(lib, since):
        try:
            info = json.loads(trace.read_text(encoding="utf-8"))
            key, outputs = info["depHash"], info["outputs"]
        except (OSError, ValueError, KeyError, TypeError):
            continue
        # A trace without a log is of a module that was unpacked, not compiled.
        if not info.get("log") or not re.fullmatch(r"[0-9a-f]{16}", str(key)) or key in published:
            continue
        stem = trace.relative_to(lib).with_suffix("")
        found: dict[str, Path] = {}
        for name in _output_names(outputs):
            if not _OUTPUT.fullmatch(name):
                break
            ext = name.split(".", 1)[1]
            path = next((p for d in (lib, ir) if (p := d / f"{stem}.{ext}").is_file()), None)
            if path is None:
                break
            found[name] = path
        else:
            size += sum(p.stat().st_size for p in found.values())
            if size > MAX_COMPILED_BYTES:
                break
            files.update(found)
            rows.append(json.dumps([key, outputs], separators=(",", ":")))
    if not rows:
        return None
    buf = io.BytesIO()
    with tarfile.open(fileobj=buf, mode="w:gz", compresslevel=1) as tar:
        text = "\n".join([_MAP_VERSION, *rows]).encode("utf-8") + b"\n"
        entry = tarfile.TarInfo("outputs.jsonl")
        entry.size = len(text)
        tar.addfile(entry, io.BytesIO(text))
        for name, path in files.items():
            tar.add(path.resolve(), arcname=name)
    return buf.getvalue()


def _newest_traces(lib: Path, since: float) -> list[Path]:
    """The traces under `lib` written after `since`, the last one first."""
    found = []
    for folder, _, names in os.walk(lib):
        for name in names:
            if name.endswith(".trace"):
                with contextlib.suppress(OSError):
                    found.append((os.stat(os.path.join(folder, name)).st_mtime, os.path.join(folder, name)))
    return [Path(p) for t, p in sorted(found, reverse=True) if t >= since]


def install(data: bytes, root: Path, lake: str) -> int:
    """Put a build's outputs into this machine's Lake cache; how many modules."""
    with tempfile.TemporaryDirectory(prefix="leanboost-build-") as tmp:
        _unpack(data, Path(tmp), _ARCHIVE.fullmatch)
        res = subprocess.run([lake, "cache", "unstage", tmp], cwd=root, capture_output=True, text=True, check=False)
        if res.returncode:
            raise BuildError(f"lake cache unstage: {(res.stderr or res.stdout).strip()[-400:]}")
        return len((Path(tmp) / "outputs.jsonl").read_text(encoding="utf-8").splitlines()) - 1


def remote_build(transport: Any, root: Path, targets: list[str], base: str, *, lake: str, timeout: float,
                 since: float = 0.0, iofail: bool = True, checks: dict[str, Any] | None = None, gone: Callable[[], bool] = lambda: False,
                 note: Callable[[str], None] = lambda _: None) -> dict[str, Any]:
    """Build `targets` on the server and install the outputs here. Raises `BuildError` when that cannot be done.

    The server runs one build at a time: this waits for its turn. It stops when `gone` says nobody waits for it.
    With `checks` (`_valid_checks`) it runs those after the build and installs nothing; their results are in `checks`,
    which is missing when the build failed."""
    deadline = time.monotonic() + timeout

    def ask(path: str, body: dict[str, Any], wait: float = 60.0) -> dict[str, Any]:
        code, res = transport.request_json("POST", path, body, timeout=wait)
        if code != 200 or not res.get("ok"):
            raise BuildError(str(res.get("error") or f"the server answered {code}"))
        return res

    request = build_request(root, targets, base, iofail)
    if checks:
        request["checks"] = checks
    try:
        if data := compiled_here(root, since):
            code, raw = transport.send_bytes(COMPILED_PATH, data, timeout=600.0)
            if code == 200:
                request["compiled"] = json.loads(raw)["compiled"]
    except (OSError, ValueError, KeyError) as exc:
        note(f"remote build: the modules compiled here could not be sent ({exc})")
    waiting = False
    while True:
        code, res = transport.request_json("POST", START_PATH, request, timeout=60.0)
        if code != 409:
            break
        if gone() or time.monotonic() > deadline:
            raise BuildError(str(res.get("error")))
        if not waiting:
            note("remote build: waiting for another build to finish")
            waiting = True
        time.sleep(BUSY_WAIT_S)
    if code != 200 or not res.get("ok"):
        raise BuildError(str(res.get("error") or f"the server answered {code}"))
    job = res["id"]
    finished = False
    try:
        phase = ""
        while True:
            res = ask(STATUS_PATH, {"id": job, "wait": STATUS_WAIT_S})
            if res["state"] == "done":
                finished = True
                break
            if res["state"] != phase:
                phase = res["state"]
                note(f"remote build: {phase}")
            if gone():
                raise BuildError("stopped: nobody waits for it")
            if time.monotonic() > deadline:
                raise BuildError(f"not finished after {timeout:.0f} s")
    finally:
        if not finished:
            with contextlib.suppress(Exception):
                ask(CANCEL_PATH, {"id": job})
    if res.get("error"):
        raise BuildError(str(res["error"]))
    installed = 0
    if res.get("modules"):
        code, data = transport.request_bytes("POST", OUTPUTS_PATH, {"id": job}, timeout=600.0)
        if code != 200:
            raise BuildError(f"the server answered {code} for the build's outputs")
        installed = install(data, root, lake)
    return {"ok": True, "rc": res["rc"], "built": res["built"], "installed": installed, "sent": res.get("taken", 0), "seconds": res["seconds"],
            **({"checks": [{**c, "output": c["output"].replace(res["root"], str(root))} for c in res["checks"]]} if "checks" in res else {}),
            **({"log": res["log"]} if res.get("log") else {})}
