"""Typed results, exceptions, and strict worker-response parsers for the Python client."""

from __future__ import annotations

from collections.abc import Sequence
from dataclasses import dataclass
import math
from typing import Any

__all__ = [
    "CheckResult",
    "ClientClosedError",
    "ConfigurationError",
    "Diagnostic",
    "GoalNotFoundError",
    "GoalsResult",
    "LeanboostError",
    "MalformedResponseError",
    "RequestError",
    "RequestTimeoutError",
    "TacticAttempt",
    "WorkerError",
]

_FAILING_TACTIC_STATUSES = frozenset({"error", "timeout", "cancelled", "crash"})
_TACTIC_CHILD_TIMEOUT_PREFIXES = ("Timed out after ", "Tactic timed out")
_GOAL_NOT_FOUND_PREFIXES = ("No tactic goal state at line ", "No command found at line ")


class LeanboostError(Exception):
    """Base exception for leanboost Python client errors."""


class ConfigurationError(LeanboostError):
    """Raised when a project's Lake configuration cannot be read or parsed."""


class ClientClosedError(LeanboostError):
    """Raised when an operation is called on a closed `Client`."""


class RequestError(LeanboostError):
    """Raised when a request could not complete normally (distinct from Lean rejections)."""


class RequestTimeoutError(RequestError, TimeoutError):
    """Raised when a whole request exceeds its deadline or a worker stops answering."""


class WorkerError(RequestError):
    """Raised when a worker crashes, fails to start, rejects a request, or cannot build imports."""


class MalformedResponseError(RequestError):
    """Raised when a worker returns an unexpected, contradictory, or incomplete payload."""


class GoalNotFoundError(RequestError):
    """Raised when no command or tactic goal state exists at the requested file position."""

    def __init__(self, message: str, *, diagnostics: tuple[Diagnostic, ...] = ()) -> None:
        super().__init__(message)
        self.diagnostics = diagnostics


@dataclass(frozen=True, slots=True)
class Diagnostic:
    """One Lean diagnostic using Lean's conventions: 1-based lines, 0-based columns."""

    severity: str
    line: int
    col: int
    message: str
    end_line: int | None = None
    end_col: int | None = None


@dataclass(frozen=True, slots=True)
class CheckResult:
    """Result of elaborating a Lean file or in-memory overlay."""

    ok: bool
    diagnostics: tuple[Diagnostic, ...]
    path: str | None = None
    wall_ms: float | None = None
    sync_ms: float | None = None
    child_ms: float | None = None
    cold_parent: bool | None = None
    parent_startup_s: float | None = None
    cached_cmds: int | None = None
    added_cmds: int | None = None
    reused_cmds: int | None = None
    built_imports: tuple[str, ...] = ()
    build_s: float | None = None
    hint: str | None = None

    @property
    def errors(self) -> tuple[Diagnostic, ...]:
        return tuple(d for d in self.diagnostics if d.severity == "error")

    @property
    def warnings(self) -> tuple[Diagnostic, ...]:
        return tuple(d for d in self.diagnostics if d.severity == "warning")


@dataclass(frozen=True, slots=True)
class GoalsResult:
    """Focused open goals at a tactic position, in worker order."""

    goals: tuple[str, ...]
    goals_after: tuple[str, ...] = ()
    line: int | None = None
    col: int | None = None
    end_line: int | None = None
    end_col: int | None = None
    tactic: str | None = None
    is_sorry: bool = False
    decl: str | None = None  # the declaration, when the request named one, and which place of it this is
    place: str | None = None
    path: str | None = None
    elab_ms: float | None = None
    wall_ms: float | None = None
    sync_ms: float | None = None
    target_cached: bool | None = None
    cold_parent: bool | None = None
    header_errors: tuple[str, ...] = ()
    built_imports: tuple[str, ...] = ()
    build_s: float | None = None


@dataclass(frozen=True, slots=True)
class TacticAttempt:
    """Outcome of running one candidate tactic on a probed goal.

    `proved` refers only to the probed goal, not to other declarations in the file.
    """

    tactic: str
    status: str
    ok: bool
    proved: bool
    goals: tuple[str, ...] = ()
    diagnostics: tuple[Diagnostic, ...] = ()
    error: str | None = None
    proof_status: str | None = None
    index: int | None = None
    goals_before: tuple[str, ...] = ()
    line: int | None = None
    col: int | None = None
    elab_ms: float | None = None
    wall_ms: float | None = None
    sync_ms: float | None = None
    target_cached: bool | None = None
    cold_parent: bool | None = None
    header_errors: tuple[str, ...] = ()
    built_imports: tuple[str, ...] = ()
    build_s: float | None = None
    finished_ms: float | None = None  # streamed attempts: when it finished, in ms from the start of the batch


# ---------------------------------------------------------------------------
# Strict field extractors (internal)
# ---------------------------------------------------------------------------


def _require_dict(raw: Any, context: str) -> dict[str, Any]:
    if not isinstance(raw, dict):
        raise MalformedResponseError(f"{context}: expected dict response, got {type(raw).__name__}")
    return raw


def _require_bool(raw: dict[str, Any], key: str, context: str) -> bool:
    if key not in raw or not isinstance(raw[key], bool):
        raise MalformedResponseError(f"{context}: missing or non-bool {key!r}")
    return raw[key]


def _optional_bool(raw: dict[str, Any], key: str, context: str) -> bool | None:
    if key not in raw or raw[key] is None:
        return None
    val = raw[key]
    if not isinstance(val, bool):
        raise MalformedResponseError(f"{context}: expected bool for {key!r}, got {type(val).__name__}")
    return val


def _require_int(raw: dict[str, Any], key: str, context: str) -> int:
    val = raw.get(key)
    if isinstance(val, bool) or not isinstance(val, int):
        raise MalformedResponseError(f"{context}: missing or non-int {key!r}")
    return val


def _optional_int(raw: dict[str, Any], key: str, context: str) -> int | None:
    if key not in raw or raw[key] is None:
        return None
    val = raw[key]
    if isinstance(val, bool) or not isinstance(val, int):
        raise MalformedResponseError(f"{context}: expected int for {key!r}, got {type(val).__name__}")
    return val


def _optional_float(raw: dict[str, Any], key: str, context: str) -> float | None:
    if key not in raw or raw[key] is None:
        return None
    val = raw[key]
    if isinstance(val, bool) or not isinstance(val, (int, float)) or not math.isfinite(val):
        raise MalformedResponseError(f"{context}: expected finite number for {key!r}, got {val!r}")
    return float(val)


def _require_str(raw: dict[str, Any], key: str, context: str, *, non_empty: bool = False) -> str:
    val = raw.get(key)
    if not isinstance(val, str) or (non_empty and not val):
        raise MalformedResponseError(f"{context}: missing or invalid string {key!r}")
    return val


def _optional_str(raw: dict[str, Any], key: str, context: str) -> str | None:
    if key not in raw or raw[key] is None:
        return None
    val = raw[key]
    if not isinstance(val, str):
        raise MalformedResponseError(f"{context}: expected string for {key!r}, got {type(val).__name__}")
    return val


def _require_str_tuple(raw: dict[str, Any], key: str, context: str) -> tuple[str, ...]:
    if key not in raw or not isinstance(raw[key], list):
        raise MalformedResponseError(f"{context}: missing or non-list {key!r}")
    items = raw[key]
    if not all(isinstance(x, str) for x in items):
        raise MalformedResponseError(f"{context}: {key!r} must contain only strings")
    return tuple(items)


def _optional_str_tuple(raw: dict[str, Any], key: str, context: str) -> tuple[str, ...]:
    if key not in raw or raw[key] is None:
        return ()
    return _require_str_tuple(raw, key, context)


def parse_diagnostic(raw: Any) -> Diagnostic:
    """Convert one worker diagnostic dict to a `Diagnostic`."""
    obj = _require_dict(raw, "diagnostic")
    severity = _require_str(obj, "severity", "diagnostic", non_empty=True)
    line = _require_int(obj, "line", "diagnostic")
    col = _require_int(obj, "col", "diagnostic")
    message = _require_str(obj, "message", "diagnostic")
    end_line = _optional_int(obj, "end_line", "diagnostic")
    end_col = _optional_int(obj, "end_col", "diagnostic")
    return Diagnostic(
        severity=severity,
        line=line,
        col=col,
        message=message,
        end_line=end_line,
        end_col=end_col,
    )


def _optional_diagnostics(raw: dict[str, Any], context: str) -> tuple[Diagnostic, ...]:
    if "diagnostics" not in raw or raw["diagnostics"] is None:
        return ()
    diags = raw["diagnostics"]
    if not isinstance(diags, list):
        raise MalformedResponseError(f"{context}: expected list for 'diagnostics'")
    return tuple(parse_diagnostic(d) for d in diags)


def _raise_goal_not_found_if_applicable(raw: dict[str, Any], context: str) -> None:
    error = _optional_str(raw, "error", context)
    if error and (raw.get("no_place") is True or error.startswith(_GOAL_NOT_FOUND_PREFIXES)):
        diags = _optional_diagnostics(raw, context)
        raise GoalNotFoundError(error, diagnostics=diags)
    if raw.get("has_errors") is True and "diagnostics" in raw and not error:
        diags = _optional_diagnostics(raw, context)
        detail = diags[0].message if diags else "header or syntax error prevented reading goals"
        raise GoalNotFoundError(detail, diagnostics=diags)


def _validate_tactic_attempt_invariants(
    *,
    ok: bool,
    status: str,
    has_goals_after: bool,
    goals_after: tuple[str, ...],
    diagnostics: tuple[Diagnostic, ...],
    error: str | None,
    proof_status: str | None,
    context: str,
) -> bool:
    """Validate single-tactic response invariants against `Session.lean` and return `proved`."""
    has_error_diag = any(d.severity == "error" for d in diagnostics)
    has_error_msg = bool(error)

    if status == "proved":
        if not ok:
            raise MalformedResponseError(f"{context}: contradictory ok=False with status='proved'")
        if not has_goals_after:
            raise MalformedResponseError(f"{context}: status='proved' missing 'goals_after'")
        if goals_after:
            raise MalformedResponseError(f"{context}: status='proved' reported remaining goals")
        if proof_status != "Completed":
            raise MalformedResponseError(
                f"{context}: status='proved' requires proof_status='Completed', got {proof_status!r}"
            )
        if has_error_msg:
            raise MalformedResponseError(f"{context}: contradictory error={error!r} with status='proved'")
        if has_error_diag:
            raise MalformedResponseError(f"{context}: contradictory error diagnostic with status='proved'")
        return True

    if status == "ok":
        if not ok:
            raise MalformedResponseError(f"{context}: contradictory ok=False with status='ok'")
        if not has_goals_after or not goals_after:
            raise MalformedResponseError(f"{context}: status='ok' requires non-empty 'goals_after'")
        if has_error_msg:
            raise MalformedResponseError(f"{context}: contradictory error={error!r} with status='ok'")
        if has_error_diag:
            raise MalformedResponseError(f"{context}: contradictory error diagnostic with status='ok'")
        if proof_status is not None and proof_status != "":
            raise MalformedResponseError(
                f"{context}: unexpected proof_status={proof_status!r} with status='ok'"
            )
        return False

    if status in _FAILING_TACTIC_STATUSES:
        if ok:
            raise MalformedResponseError(f"{context}: contradictory ok=True with status={status!r}")
        if proof_status == "Completed":
            raise MalformedResponseError(
                f"{context}: contradictory proof_status='Completed' with status={status!r}"
            )
        return False

    # Unknown status: preserve conservatively, never infer `proved=True`, still reject obvious contradictions.
    if ok and (has_error_msg or has_error_diag or (proof_status is not None and proof_status != "Completed")):
        raise MalformedResponseError(
            f"{context}: contradictory ok=True with error/failure details for status={status!r}"
        )
    return False


# ---------------------------------------------------------------------------
# Response converters (internal)
# ---------------------------------------------------------------------------


def parse_check_result(raw: Any) -> CheckResult:
    """Convert a `FileSessionPool.check` response dict to `CheckResult`."""
    obj = _require_dict(raw, "check")
    status = _optional_str(obj, "status", "check")
    error = _optional_str(obj, "error", "check")

    if status == "timeout":
        raise RequestTimeoutError(error or "check request timed out")
    if status == "crash":
        raise WorkerError(error or "worker crashed during check")
    if obj.get("header_changed") is True:
        raise WorkerError("worker reported header_changed after restart")
    if error:
        raise WorkerError(error)

    ok = _require_bool(obj, "ok", "check")
    if "diagnostics" not in obj or not isinstance(obj["diagnostics"], list):
        raise MalformedResponseError("check: missing or non-list 'diagnostics'")
    diags = tuple(parse_diagnostic(d) for d in obj["diagnostics"])

    has_errors = _optional_bool(obj, "has_errors", "check")
    if has_errors is not None and has_errors == ok:
        raise MalformedResponseError(f"check: contradictory ok={ok} and has_errors={has_errors}")
    any_error_diag = any(d.severity == "error" for d in diags)
    if ok and any_error_diag:
        raise MalformedResponseError("check: contradictory ok=True with error diagnostics")
    if not ok and not any_error_diag:
        raise MalformedResponseError("check: ok=False without error diagnostics or error message")

    return CheckResult(
        ok=ok,
        diagnostics=diags,
        path=_optional_str(obj, "rel_path", "check"),
        wall_ms=_optional_float(obj, "wall_ms", "check"),
        sync_ms=_optional_float(obj, "sync_ms", "check"),
        child_ms=_optional_float(obj, "child_ms", "check"),
        cold_parent=_optional_bool(obj, "cold_parent", "check"),
        parent_startup_s=_optional_float(obj, "parent_startup_s", "check"),
        cached_cmds=_optional_int(obj, "cached_cmds", "check"),
        added_cmds=_optional_int(obj, "added_cmds", "check"),
        reused_cmds=_optional_int(obj, "reused_cmds", "check"),
        built_imports=_optional_str_tuple(obj, "built_imports", "check"),
        build_s=_optional_float(obj, "build_s", "check"),
        hint=_optional_str(obj, "hint", "check"),
    )


def parse_goals_result(raw: Any) -> GoalsResult:
    """Convert a `FileSessionPool.goals` response dict to `GoalsResult`."""
    obj = _require_dict(raw, "goals")
    status = _optional_str(obj, "status", "goals")
    error = _optional_str(obj, "error", "goals")

    if status == "timeout":
        raise RequestTimeoutError(error or "goals request timed out")
    if status == "crash":
        raise WorkerError(error or "worker crashed during goals")
    if obj.get("header_changed") is True:
        raise WorkerError("worker reported header_changed after restart")

    ok = _require_bool(obj, "ok", "goals")
    if not ok:
        _raise_goal_not_found_if_applicable(obj, "goals")
        if error:
            raise WorkerError(error)
        raise MalformedResponseError("goals: ok=False without error details")
    if error:
        raise MalformedResponseError(f"goals: contradictory ok=True with error={error!r}")

    goals_before = _require_str_tuple(obj, "goals_before", "goals")
    goals_after = _optional_str_tuple(obj, "goals_after", "goals")
    is_sorry = _optional_bool(obj, "is_sorry", "goals")
    return GoalsResult(
        goals=goals_before,
        goals_after=goals_after,
        line=_optional_int(obj, "line", "goals"),
        col=_optional_int(obj, "col", "goals"),
        end_line=_optional_int(obj, "end_line", "goals"),
        end_col=_optional_int(obj, "end_col", "goals"),
        tactic=_optional_str(obj, "tactic", "goals"),
        is_sorry=bool(is_sorry) if is_sorry is not None else False,
        decl=_optional_str(obj, "decl", "goals"),
        place=_optional_str(obj, "place", "goals"),
        path=_optional_str(obj, "rel_path", "goals"),
        elab_ms=_optional_float(obj, "elab_ms", "goals"),
        wall_ms=_optional_float(obj, "wall_ms", "goals"),
        sync_ms=_optional_float(obj, "sync_ms", "goals"),
        target_cached=_optional_bool(obj, "target_cached", "goals"),
        cold_parent=_optional_bool(obj, "cold_parent", "goals"),
        header_errors=_optional_str_tuple(obj, "header_errors", "goals"),
        built_imports=_optional_str_tuple(obj, "built_imports", "goals"),
        build_s=_optional_float(obj, "build_s", "goals"),
    )


def parse_try_result(raw: Any, tactic: str) -> TacticAttempt:
    """Convert a `FileSessionPool.try_tactic` response dict to `TacticAttempt`."""
    obj = _require_dict(raw, "try_tactic")
    status = _optional_str(obj, "status", "try_tactic")
    error = _optional_str(obj, "error", "try_tactic")

    if status == "crash":
        raise WorkerError(error or "worker crashed during try_tactic")
    if obj.get("header_changed") is True:
        raise WorkerError("worker reported header_changed after restart")

    ok = _require_bool(obj, "ok", "try_tactic")
    header_errors = _optional_str_tuple(obj, "header_errors", "try_tactic")
    built_imports = _optional_str_tuple(obj, "built_imports", "try_tactic")
    build_s = _optional_float(obj, "build_s", "try_tactic")

    if status == "timeout":
        if ok:
            raise MalformedResponseError("try_tactic: contradictory ok=True with status='timeout'")
        if error is not None and error.startswith(_TACTIC_CHILD_TIMEOUT_PREFIXES):
            return TacticAttempt(
                tactic=tactic,
                status="timeout",
                ok=False,
                proved=False,
                error=error,
                elab_ms=_optional_float(obj, "elab_ms", "try_tactic"),
                wall_ms=_optional_float(obj, "wall_ms", "try_tactic"),
                sync_ms=_optional_float(obj, "sync_ms", "try_tactic"),
                target_cached=_optional_bool(obj, "target_cached", "try_tactic"),
                cold_parent=_optional_bool(obj, "cold_parent", "try_tactic"),
                header_errors=header_errors,
                built_imports=built_imports,
                build_s=build_s,
            )
        raise RequestTimeoutError(error or "try_tactic request timed out")

    if not ok and "goals_before" not in obj:
        _raise_goal_not_found_if_applicable(obj, "try_tactic")
        if error:
            raise WorkerError(error)
        raise MalformedResponseError("try_tactic: ok=False without goal state or error details")

    if status is None or not status:
        raise MalformedResponseError("try_tactic: missing or empty 'status'")

    goals_before = _require_str_tuple(obj, "goals_before", "try_tactic")
    has_goals_after = "goals_after" in obj and obj["goals_after"] is not None
    goals_after = _require_str_tuple(obj, "goals_after", "try_tactic") if has_goals_after else ()
    diags = _optional_diagnostics(obj, "try_tactic")
    proof_status = _optional_str(obj, "proof_status", "try_tactic")
    proved = _validate_tactic_attempt_invariants(
        ok=ok,
        status=status,
        has_goals_after=has_goals_after,
        goals_after=goals_after,
        diagnostics=diags,
        error=error,
        proof_status=proof_status,
        context="try_tactic",
    )
    return TacticAttempt(
        tactic=tactic,
        status=status,
        ok=ok,
        proved=proved,
        goals=goals_after,
        diagnostics=diags,
        error=error,
        proof_status=proof_status,
        index=None,
        goals_before=goals_before,
        line=_optional_int(obj, "line", "try_tactic"),
        col=_optional_int(obj, "col", "try_tactic"),
        elab_ms=_optional_float(obj, "elab_ms", "try_tactic"),
        wall_ms=_optional_float(obj, "wall_ms", "try_tactic"),
        sync_ms=_optional_float(obj, "sync_ms", "try_tactic"),
        target_cached=_optional_bool(obj, "target_cached", "try_tactic"),
        cold_parent=_optional_bool(obj, "cold_parent", "try_tactic"),
        header_errors=header_errors,
        built_imports=built_imports,
        build_s=build_s,
    )


def parse_tactic_attempt(
    item_raw: Any,
    tactics: Sequence[str],
    ctx: str,
    *,
    goals_before: tuple[str, ...] = (),
    line: int | None = None,
    col: int | None = None,
    sync_ms: float | None = None,
    target_cached: bool | None = None,
    cold_parent: bool | None = None,
    header_errors: tuple[str, ...] = (),
    built_imports: tuple[str, ...] = (),
    build_s: float | None = None,
) -> TacticAttempt:
    """One entry of a `try_many` response's `results`, or one `result` event of its stream, checked."""
    n = len(tactics)
    item = _require_dict(item_raw, ctx)
    idx = _require_int(item, "index", ctx)
    if idx < 0 or idx >= n:
        raise MalformedResponseError(f"{ctx}: index {idx} out of range 0..{n - 1}")
    item_tactic = _require_str(item, "tactic", ctx)
    if item_tactic != tactics[idx]:
        raise MalformedResponseError(
            f"{ctx}: tactic {item_tactic!r} does not match input[{idx}] {tactics[idx]!r}"
        )
    item_ok = _require_bool(item, "ok", ctx)
    item_status = _require_str(item, "status", ctx, non_empty=True)
    has_goals_after = "goals_after" in item and item["goals_after"] is not None
    item_goals = _require_str_tuple(item, "goals_after", ctx) if has_goals_after else ()
    item_diags = _optional_diagnostics(item, ctx)
    item_error = _optional_str(item, "error", ctx)
    item_proof_status = _optional_str(item, "proof_status", ctx)
    proved = _validate_tactic_attempt_invariants(
        ok=item_ok,
        status=item_status,
        has_goals_after=has_goals_after,
        goals_after=item_goals,
        diagnostics=item_diags,
        error=item_error,
        proof_status=item_proof_status,
        context=ctx,
    )
    return TacticAttempt(
        tactic=item_tactic,
        status=item_status,
        ok=item_ok,
        proved=proved,
        goals=item_goals,
        diagnostics=item_diags,
        error=item_error,
        proof_status=item_proof_status,
        index=idx,
        goals_before=goals_before,
        line=line,
        col=col,
        elab_ms=_optional_float(item, "elab_ms", ctx),
        wall_ms=None,
        sync_ms=sync_ms,
        target_cached=target_cached,
        cold_parent=cold_parent,
        header_errors=header_errors,
        built_imports=built_imports,
        build_s=build_s,
        finished_ms=_optional_float(item, "t_ms", ctx),
    )


def parse_try_many_result(
    raw: Any, tactics: Sequence[str], *, stop_on_proved: bool
) -> tuple[TacticAttempt, ...]:
    """Convert a `FileSessionPool.try_many` response dict to index-ordered `TacticAttempt`s."""
    obj = _require_dict(raw, "try_many")
    status = _optional_str(obj, "status", "try_many")
    error = _optional_str(obj, "error", "try_many")

    if status == "crash":
        raise WorkerError(error or "worker crashed during try_many")
    if obj.get("header_changed") is True:
        raise WorkerError("worker reported header_changed after restart")

    has_results = "results" in obj and obj["results"] is not None
    if not has_results:
        if status == "timeout":
            raise RequestTimeoutError(error or "try_many request timed out")
        if obj.get("ok") is False:
            _raise_goal_not_found_if_applicable(obj, "try_many")
        if error:
            raise WorkerError(error)
        raise MalformedResponseError("try_many: missing 'results'")

    results_raw = obj["results"]
    if not isinstance(results_raw, list):
        raise MalformedResponseError("try_many: 'results' must be a list")
    if not results_raw:
        if status == "timeout":
            raise RequestTimeoutError(error or "try_many request timed out")
        if obj.get("ok") is False:
            _raise_goal_not_found_if_applicable(obj, "try_many")
        if error:
            raise WorkerError(error)
        raise MalformedResponseError("try_many: empty 'results' list")

    if error:
        raise MalformedResponseError(f"try_many: contradictory top-level error={error!r} with non-empty 'results'")

    top_ok = _require_bool(obj, "ok", "try_many")
    top_status = _require_str(obj, "status", "try_many", non_empty=True)
    goals_before = _require_str_tuple(obj, "goals_before", "try_many")
    proved_index = _optional_int(obj, "proved_index", "try_many")
    proved_tactic = _optional_str(obj, "proved_tactic", "try_many")
    line = _optional_int(obj, "line", "try_many")
    col = _optional_int(obj, "col", "try_many")
    sync_ms = _optional_float(obj, "sync_ms", "try_many")
    target_cached = _optional_bool(obj, "target_cached", "try_many")
    cold_parent = _optional_bool(obj, "cold_parent", "try_many")
    header_errors = _optional_str_tuple(obj, "header_errors", "try_many")
    built_imports = _optional_str_tuple(obj, "built_imports", "try_many")
    build_s = _optional_float(obj, "build_s", "try_many")

    n = len(tactics)
    by_index: dict[int, TacticAttempt] = {}
    common = {
        "goals_before": goals_before, "line": line, "col": col, "sync_ms": sync_ms,
        "target_cached": target_cached, "cold_parent": cold_parent, "header_errors": header_errors,
        "built_imports": built_imports, "build_s": build_s,
    }
    for pos, item_raw in enumerate(results_raw):
        ctx = f"try_many.results[{pos}]"
        attempt = parse_tactic_attempt(item_raw, tactics, ctx, **common)
        if attempt.index in by_index:
            raise MalformedResponseError(f"{ctx}: duplicate index {attempt.index}")
        by_index[attempt.index] = attempt

    attempts = tuple(by_index[i] for i in sorted(by_index))
    any_proved = any(a.proved for a in attempts)
    if len(attempts) < n and not (stop_on_proved and any_proved):
        missing = [i for i in range(n) if i not in by_index]
        raise MalformedResponseError(f"try_many: incomplete results, missing indices {missing}")

    # Validate aggregate batch fields against `Session.lean`'s `runTryManyChild` protocol.
    any_ok = any(a.ok for a in attempts)
    all_timeout = all(a.status == "timeout" for a in attempts)
    if top_ok != any_ok:
        raise MalformedResponseError(
            f"try_many: top-level ok={top_ok} contradicts item outcomes (any_ok={any_ok})"
        )
    expected_status = (
        "proved" if any_proved else "ok" if any_ok else "timeout" if all_timeout else "error"
    )
    if top_status != expected_status:
        raise MalformedResponseError(
            f"try_many: top-level status={top_status!r} contradicts item outcomes (expected {expected_status!r})"
        )
    if any_proved:
        if proved_index is None or proved_tactic is None:
            raise MalformedResponseError(
                "try_many: proved batch must report both 'proved_index' and 'proved_tactic'"
            )
        winner = by_index.get(proved_index)
        if winner is None or not winner.proved:
            raise MalformedResponseError(
                f"try_many: proved_index={proved_index} does not refer to a proved attempt"
            )
        if proved_tactic != winner.tactic:
            raise MalformedResponseError(
                f"try_many: proved_tactic={proved_tactic!r} does not match results[{proved_index}]={winner.tactic!r}"
            )
    else:
        if proved_index is not None or proved_tactic is not None:
            raise MalformedResponseError(
                f"try_many: unproved batch reported proved_index={proved_index!r}, proved_tactic={proved_tactic!r}"
            )

    return attempts
