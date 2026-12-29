"""User settings in `~/.config/leanboost/config.toml`, under the environment variables they stand in for.

An agent runs each command in a fresh shell, so settings kept only in the environment have to be repeated on every
call. The file keeps the engine and the remote's SSH settings instead; `leanboost-session remote use` writes it:

    engine = "remote"
    lean = "slean"                    # the Lean that runs local workers (default "official")

    [remote]
    target = "lean-worker"            # an SSH target, or unix:///path/to/server.sock
    ssh = "ssh -i ~/.ssh/worker_key"  # the SSH command and flags
    backend = "auto"                  # how the server runs workers
    artifacts = "https://..."         # the project's public Lake cache, which the server downloads from

    [server]                          # on the server itself
    cache_mib = "51200"               # disk for the projects' built files
    idle = "3600"                     # seconds without requests before it stops

A variable that is set and not empty wins over the file. Tokens are not read from the file: keep them in the
environment. `LEANBOOST_CONFIG` names another file; `XDG_CONFIG_HOME` moves the default one.
"""

from __future__ import annotations

import json
import os
import tomllib
from pathlib import Path
from typing import Any

# Each variable the file can stand in for, and where it sits in the file.
SETTINGS: dict[str, tuple[str, ...]] = {
    "LEANBOOST_ENGINE": ("engine",),
    "LEANBOOST_LEAN": ("lean",),
    "LEANBOOST_REMOTE": ("remote", "target"),
    "LEANBOOST_REMOTE_SSH": ("remote", "ssh"),
    "LEANBOOST_REMOTE_BACKEND": ("remote", "backend"),
    "LEANBOOST_REMOTE_ARTIFACTS": ("remote", "artifacts"),
    "LEANBOOST_REMOTE_CAS_MAX_MIB": ("server", "cache_mib"),
    "LEANBOOST_REMOTE_IDLE": ("server", "idle"),
}


class ConfigError(RuntimeError):
    """The config file exists but cannot be read as TOML, or a setting in it is not a string."""


def config_path() -> Path:
    if explicit := os.environ.get("LEANBOOST_CONFIG"):
        return Path(explicit).expanduser()
    base = os.environ.get("XDG_CONFIG_HOME") or str(Path.home() / ".config")
    return Path(base).expanduser() / "leanboost" / "config.toml"


def load(path: Path | None = None) -> dict[str, Any]:
    """The file's contents, or `{}` when there is none."""
    path = path or config_path()
    try:
        raw = path.read_bytes()
    except FileNotFoundError:
        return {}
    except OSError as exc:
        raise ConfigError(f"cannot read {path}: {exc}") from exc
    try:
        return tomllib.loads(raw.decode("utf-8"))
    except (UnicodeDecodeError, tomllib.TOMLDecodeError) as exc:
        raise ConfigError(f"{path} is not valid TOML: {exc}") from exc


def _lookup(data: dict[str, Any], keys: tuple[str, ...]) -> Any:
    node: Any = data
    for k in keys:
        if not isinstance(node, dict) or k not in node:
            return None
        node = node[k]
    return node


def setting(name: str, default: str | None = None) -> str | None:
    """`name`'s value: the environment variable when set and not empty, else the config file's, else `default`."""
    if value := (os.environ.get(name) or "").strip():
        return value
    keys = SETTINGS[name]
    value = _lookup(load(), keys)
    if value is None:
        return default
    if not isinstance(value, str):
        raise ConfigError(f"{config_path()}: `{'.'.join(keys)}` must be a string, not {type(value).__name__}")
    return value.strip() or default


def _toml_value(value: Any) -> str:
    if isinstance(value, bool):
        return "true" if value else "false"
    if isinstance(value, (int, float)):
        return repr(value)
    if isinstance(value, str):
        return json.dumps(value)  # a JSON string is a valid TOML basic string
    raise ConfigError(f"cannot write a {type(value).__name__} to the config file")


def dump(data: dict[str, Any]) -> str:
    """TOML for `data`: scalars at the top, then one table per dict of scalars (all `remote use` writes)."""
    lines = [f"{k} = {_toml_value(v)}" for k, v in data.items() if not isinstance(v, dict)]
    for table, items in data.items():
        if isinstance(items, dict):
            if lines:
                lines.append("")
            lines.append(f"[{table}]")
            lines.extend(f"{k} = {_toml_value(v)}" for k, v in items.items())
    return "\n".join(lines) + "\n"


def save(data: dict[str, Any], path: Path | None = None) -> Path:
    """Write `data` to the file, readable only by its owner, replacing it in one step."""
    path = path or config_path()
    text = dump(data)
    path.parent.mkdir(parents=True, exist_ok=True, mode=0o700)
    tmp = path.with_name(f".{path.name}.{os.getpid()}")
    fd = os.open(tmp, os.O_WRONLY | os.O_CREAT | os.O_TRUNC, 0o600)
    with os.fdopen(fd, "w", encoding="utf-8") as fp:
        fp.write(text)
    os.replace(tmp, path)
    return path
