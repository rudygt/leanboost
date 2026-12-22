"""`lake`, with `lake build MODULE ...` compiled on the session's remote server first.

    python -m leanboost.lake --session-dir DIR --lake /path/to/lake -- build My.Module

For tools and agents that call `lake` themselves: put a script of that name with this command in front of the real one
on their PATH. The server's outputs go into the Lake cache here (`FileSessionPool.remote_build`), then the real `lake`
runs with the arguments as given. So the messages, the exit status and the files are those of an ordinary build.
Everything else goes straight to the real `lake`: other commands, options this does not know, targets that are not
modules of the project, a session without a remote server, and all of it with `LEANBOOST_LAKE=local`."""

from __future__ import annotations

import argparse
import os
import re
import subprocess
import sys
import time
from pathlib import Path

from .session import session_rpc

BUILD_TIMEOUT_S = 7200.0
_FLAGS = {"-q", "--quiet", "-v", "--verbose", "--iofail", "--wfail", "--ansi", "--no-ansi"}
_MODULE = re.compile(r"[^\W\d][\w'!?]*(?:\.[^\W\d][\w'!?]*)+")


def build_targets(args: list[str], root: Path) -> list[str] | None:
    """The modules `lake <args>` builds, as targets; None when that is not a build of named modules of the project.
    A name without a dot is a library or an executable: a whole one is not what a caller wants to wait for."""
    if not args or args[0] != "build":
        return None
    targets = []
    for arg in args[1:]:
        if arg in _FLAGS:
            continue
        name = arg.removeprefix("+")
        if name.endswith(".lean"):
            name = name.removeprefix("./").removesuffix(".lean").replace("/", ".")
        if not _MODULE.fullmatch(name) or not (root / (name.replace(".", "/") + ".lean")).is_file():
            return None
        targets.append(f"+{name}")
    return targets or None


def _base(root: Path) -> str | None:
    """The newest commit of the checkout that the project's public repository has."""
    for ref in ("origin/HEAD", "origin/main", "origin/master"):
        res = subprocess.run(["git", "merge-base", "HEAD", ref], cwd=root, capture_output=True, text=True, check=False)
        if res.returncode == 0:
            return res.stdout.strip()
    return None


def _say(message: str) -> None:
    print(f"leanboost-lake: {message}", file=sys.stderr, flush=True)


def build_remotely(args: list[str], root: Path, session_dir: Path) -> None:
    targets = build_targets(args, root)
    if targets is None or os.environ.get("LEANBOOST_LAKE") == "local":
        return
    try:
        if session_rpc(session_dir, {"op": "ping"}, 5.0).get("engine") != "remote" or (base := _base(root)) is None:
            return
        _say(f"the remote server builds {len(targets)} module(s)")
        began = time.monotonic()
        res = session_rpc(session_dir, {"op": "build", "targets": targets, "base": base, "timeout": BUILD_TIMEOUT_S,
                                        "iofail": "--iofail" in args}, BUILD_TIMEOUT_S + 900.0)
    except (OSError, ValueError) as exc:
        _say(f"no remote build ({exc}); building here")
        return
    if res.get("ok"):
        _say(f"{res.get('built')} compiled there in {time.monotonic() - began:.0f}s")
    else:
        _say(f"no remote build ({res.get('error')}); building here")


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(prog="python -m leanboost.lake", description=(__doc__ or "").split("\n", 1)[0])
    parser.add_argument("--session-dir", required=True, type=Path)
    parser.add_argument("--lake", required=True, help="the real lake")
    parser.add_argument("args", nargs=argparse.REMAINDER, help="-- and lake's own arguments")
    opts = parser.parse_args(argv)
    args = opts.args[1:] if opts.args[:1] == ["--"] else opts.args
    build_remotely(args, Path.cwd(), opts.session_dir)
    os.execv(opts.lake, [opts.lake, *args])


if __name__ == "__main__":
    sys.exit(main())
