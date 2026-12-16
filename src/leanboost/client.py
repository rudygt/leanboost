"""Synchronous Python client over an owned in-process `FileSessionPool`."""

from __future__ import annotations

from collections.abc import Callable, Iterable
import math
import os
from pathlib import Path
import threading
import tomllib
from typing import TYPE_CHECKING, Any

from .results import (
    CheckResult,
    ClientClosedError,
    ConfigurationError,
    GoalsResult,
    LeanboostError,
    RequestError,
    RequestTimeoutError,
    TacticAttempt,
    WorkerError,
    parse_check_result,
    parse_goals_result,
    parse_try_many_result,
    parse_try_result,
)

if TYPE_CHECKING:
    from .engine import Engine
    from .session import FileSessionPool

__all__ = ["Client"]

DEFAULT_CHECK_TIMEOUT = 300.0
DEFAULT_GOALS_TIMEOUT = 60.0
DEFAULT_TRY_TIMEOUT = 10.0


def _validate_timeout(timeout: float) -> float:
    if isinstance(timeout, bool) or not isinstance(timeout, (int, float)):
        raise TypeError(f"timeout must be a positive number, got {type(timeout).__name__}")
    value = float(timeout)
    if not math.isfinite(value) or value <= 0:
        raise ValueError(f"timeout must be finite and positive, got {timeout!r}")
    return value


def _validate_line(line: int) -> int:
    if isinstance(line, bool) or not isinstance(line, int):
        raise TypeError(f"line must be an int >= 1, got {type(line).__name__}")
    if line < 1:
        raise ValueError(f"line must be >= 1 (1-based), got {line}")
    return line


def _validate_col(col: int | None) -> int | None:
    if col is None:
        return None
    if isinstance(col, bool) or not isinstance(col, int):
        raise TypeError(f"col must be an int >= 0 or None, got {type(col).__name__}")
    if col < 0:
        raise ValueError(f"col must be >= 0 (0-based), got {col}")
    return col


def _validate_text(text: str | None) -> str | None:
    if text is not None and not isinstance(text, str):
        raise TypeError(f"text must be str or None, got {type(text).__name__}")
    return text


def _validate_tactics(tactics: Iterable[str]) -> list[str]:
    if isinstance(tactics, (str, bytes)):
        raise TypeError("tactics must be an iterable of tactic strings, not a single string")
    items = list(tactics)
    if not items:
        raise ValueError("tactics must not be empty")
    for idx, item in enumerate(items):
        if not isinstance(item, str):
            raise TypeError(f"tactics[{idx}] must be str, got {type(item).__name__}")
    return items


class Client:
    """Synchronous Lean verification client backed by one owned warm `FileSessionPool`.

    Use as a context manager (`with Client(project=...) as lean:`) or call `close()` when done.
    Operations never modify Lean source files on disk, even when `LEANBOOST_CHECK_FIX=1` is set.
    """

    def __init__(
        self,
        project: str | os.PathLike[str] | None = None,
        *,
        strict_config: bool = True,
        max_open: int | None = None,
        replicas: int | None = None,
        lean_options: dict[str, str] | None = None,
        memory_percent: float | None = None,
        engine: Engine | None = None,
    ) -> None:
        # Lazy imports keep `import leanboost` fast and free of `runpy` warnings for `python -m leanboost.session`.
        from .session import FileSessionPool, LakefileError
        from .toolchain import find_checkout

        if project is not None:
            resolved = Path(project).resolve()
            if not resolved.exists():
                raise FileNotFoundError(f"project directory does not exist: {resolved}")
            if not resolved.is_dir():
                raise NotADirectoryError(f"project path is not a directory: {resolved}")
            self._project: Path | None = resolved
            self._base_dir: Path = resolved
        else:
            cwd = Path.cwd().resolve()
            self._project = find_checkout(cwd)
            self._base_dir = self._project if self._project is not None else cwd

        pool_kwargs: dict[str, Any] = {
            "root": self._project,
            "lean_options": lean_options,
            "memory_percent": memory_percent,
            "engine": engine,
            "allow_toml_fallback": True,
        }
        if max_open is not None:
            pool_kwargs["max_open"] = max_open
        if replicas is not None:
            pool_kwargs["replicas"] = replicas

        try:
            pool = FileSessionPool(**pool_kwargs)
        except (LakefileError, tomllib.TOMLDecodeError, UnicodeDecodeError) as exc:
            cause = exc.__cause__ if isinstance(exc, LakefileError) and exc.__cause__ is not None else exc
            raise ConfigurationError(f"could not read project Lake configuration: {exc}") from cause

        raw_warning = getattr(pool, "lakefile_error", None)
        config_warning = raw_warning if isinstance(raw_warning, str) and raw_warning else None
        if config_warning is not None and strict_config:
            exc = getattr(pool, "_lakefile_exc", None)
            cause = exc.__cause__ if isinstance(exc, BaseException) and exc.__cause__ is not None else exc
            pool.close()
            if isinstance(cause, BaseException):
                raise ConfigurationError(config_warning) from cause
            raise ConfigurationError(config_warning)

        self._pool: FileSessionPool = pool
        self._config_warning: str | None = config_warning
        self._lock = threading.Lock()
        self._closed = False

    @property
    def project(self) -> Path | None:
        """Resolved project root directory, or `None` if no enclosing Lake checkout was found."""
        return self._project

    @property
    def config_warning(self) -> str | None:
        """Lake configuration warning when constructed with `strict_config=False`, else `None`."""
        return self._config_warning

    @property
    def closed(self) -> bool:
        """Whether `close()` has been called."""
        return self._closed

    def __enter__(self) -> Client:
        self._ensure_open()
        return self

    def __exit__(self, exc_type: Any, exc: Any, tb: Any) -> None:
        self.close()

    def close(self) -> None:
        """Close the owned session pool and stop its workers. Repeated calls are harmless."""
        with self._lock:
            if self._closed:
                return
            self._closed = True
        self._pool.close()

    def _ensure_open(self) -> None:
        if self._closed:
            raise ClientClosedError("Client is closed")

    def _resolve_path(self, path: str | os.PathLike[str]) -> Path:
        p = Path(path)
        return p.resolve() if p.is_absolute() else (self._base_dir / p).resolve()

    def _call_pool(self, fn: Callable[[], dict[str, Any]]) -> dict[str, Any]:
        try:
            return fn()
        except LeanboostError:
            raise
        except TimeoutError as exc:
            raise RequestTimeoutError(str(exc)) from exc
        except FileNotFoundError as exc:
            raise RequestError(str(exc)) from exc
        except (OSError, RuntimeError) as exc:
            raise WorkerError(str(exc)) from exc
        except Exception as exc:
            raise RequestError(f"leanboost request failed: {exc}") from exc

    def check(
        self,
        path: str | os.PathLike[str],
        *,
        text: str | None = None,
        timeout: float = DEFAULT_CHECK_TIMEOUT,
    ) -> CheckResult:
        """Elaborate `path` (or in-memory `text` overlay) and return diagnostics and status.

        Passing `text=""` checks an empty overlay rather than reading `path` from disk.
        Changed imports may start or select a different warm worker; imported local modules still
        need built `.olean` artifacts on disk (Lake restores or rebuilds stale local imports).
        """
        self._ensure_open()
        target = self._resolve_path(path)
        overlay = _validate_text(text)
        limit = _validate_timeout(timeout)
        raw = self._call_pool(lambda: self._pool.check(target, timeout=limit, text=overlay))
        return parse_check_result(raw)

    def goals(
        self,
        path: str | os.PathLike[str],
        line: int,
        *,
        col: int | None = None,
        text: str | None = None,
        timeout: float = DEFAULT_GOALS_TIMEOUT,
    ) -> GoalsResult:
        """Return the focused open goals at 1-based `line` (and optional 0-based `col`).

        Raises `GoalNotFoundError` when no command or tactic goal state exists at that position,
        distinguishing an unavailable goal from a successful result with empty `goals`.
        """
        self._ensure_open()
        target = self._resolve_path(path)
        line_no = _validate_line(line)
        col_no = _validate_col(col)
        overlay = _validate_text(text)
        limit = _validate_timeout(timeout)
        raw = self._call_pool(
            lambda: self._pool.goals(target, line_no, col=col_no, timeout=limit, text=overlay)
        )
        return parse_goals_result(raw)

    def try_tactic(
        self,
        path: str | os.PathLike[str],
        line: int,
        tactic: str,
        *,
        col: int | None = None,
        text: str | None = None,
        timeout: float = DEFAULT_TRY_TIMEOUT,
    ) -> TacticAttempt:
        """Try one `tactic` at 1-based `line` (and optional 0-based `col`) without editing `path`.

        `attempt.proved` refers only to the probed goal; re-check the full candidate with `check`
        to verify the whole file. A per-tactic child timeout returns `TacticAttempt(status="timeout")`;
        a worker/parent hang raises `RequestTimeoutError`.
        """
        self._ensure_open()
        target = self._resolve_path(path)
        line_no = _validate_line(line)
        col_no = _validate_col(col)
        if not isinstance(tactic, str):
            raise TypeError(f"tactic must be str, got {type(tactic).__name__}")
        overlay = _validate_text(text)
        limit = _validate_timeout(timeout)
        raw = self._call_pool(
            lambda: self._pool.try_tactic(target, line_no, tactic, col=col_no, timeout=limit, text=overlay)
        )
        return parse_try_result(raw, tactic)

    def try_many(
        self,
        path: str | os.PathLike[str],
        line: int,
        tactics: Iterable[str],
        *,
        col: int | None = None,
        max_parallel: int = 4,
        stop_on_proved: bool = True,
        text: str | None = None,
        timeout: float = DEFAULT_TRY_TIMEOUT,
    ) -> tuple[TacticAttempt, ...]:
        """Try multiple candidate `tactics` in parallel against the same goal snapshot.

        Returns attempts correlated by original 0-based `index`, preserving duplicate tactic strings.
        `timeout` is the per-tactic limit in seconds; per-tactic timeouts return `status="timeout"`,
        while exceeding the whole-request outer deadline raises `RequestTimeoutError`. When
        `stop_on_proved=True`, remaining tactics are cancelled once one closes the probed goal.
        """
        self._ensure_open()
        target = self._resolve_path(path)
        line_no = _validate_line(line)
        col_no = _validate_col(col)
        tac_list = _validate_tactics(tactics)
        if isinstance(max_parallel, bool) or not isinstance(max_parallel, int) or max_parallel < 1:
            raise ValueError(f"max_parallel must be an int >= 1, got {max_parallel!r}")
        overlay = _validate_text(text)
        limit = _validate_timeout(timeout)
        raw = self._call_pool(
            lambda: self._pool.try_many(
                target,
                line_no,
                tac_list,
                col=col_no,
                timeout=limit,
                stop_on_proved=bool(stop_on_proved),
                max_parallel=max_parallel,
                text=overlay,
            )
        )
        return parse_try_many_result(raw, tac_list, stop_on_proved=bool(stop_on_proved))
