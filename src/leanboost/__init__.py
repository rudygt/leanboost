"""leanboost: a fast Lean 4 verification loop for AI agents."""

from .client import Client
from .results import (
    CheckResult,
    ClientClosedError,
    Diagnostic,
    GoalNotFoundError,
    GoalsResult,
    LeanboostError,
    MalformedResponseError,
    RequestError,
    RequestTimeoutError,
    TacticAttempt,
    WorkerError,
)

__all__ = [
    "CheckResult",
    "Client",
    "ClientClosedError",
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
