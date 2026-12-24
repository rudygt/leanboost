"""Notes on the session daemon's slow steps, for `check` to show while it waits.

A cold check can sit for a minute with nothing to say: a worker loading its imports, or a remote server installing a
toolchain and starting a microVM on its first request. The daemon notes each such step here; its `progress` op
returns the notes, and `check` prints the new ones to stderr while its own request is still running.
"""

from __future__ import annotations

import itertools
import threading
import time
from collections import deque
from typing import Any

_lock = threading.Lock()
_notes: deque[tuple[int, float, str]] = deque(maxlen=64)
_seq = itertools.count(1)


def note(message: str) -> None:
    with _lock:
        _notes.append((next(_seq), time.time(), message))


def since(t: float) -> list[dict[str, Any]]:
    """The notes made at or after wall time `t`, oldest first."""
    with _lock:
        return [{"seq": s, "time": at, "message": m} for s, at, m in _notes if at >= t]


def imports_summary(imports: tuple[str, ...] | list[str], limit: int = 3, sep: str = ", ") -> str:
    names = list(imports) or ["Init"]
    shown = sep.join(names[:limit])
    return shown + (f" and {len(names) - limit} more" if len(names) > limit else "")
