"""leanboost: a fast Lean 4 verification loop for AI agents."""

from .client import Client, TacticStream
from .results import (
    CheckResult,
    ClientClosedError,
    ConfigurationError,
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
    "ConfigurationError",
    "Diagnostic",
    "GoalNotFoundError",
    "GoalsResult",
    "LeanboostError",
    "MalformedResponseError",
    "RequestError",
    "RequestTimeoutError",
    "TacticAttempt",
    "TacticStream",
    "WorkerError",
]
