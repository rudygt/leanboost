# Python API (experimental)

`leanboost` exposes a small synchronous Python client over an owned in-process session pool. It
needs no running daemon, CLI parsing, or external credentials, and never modifies Lean source
files on disk (even when `LEANBOOST_CHECK_FIX=1` is set). The package ships a PEP 561
`py.typed` marker.

The public Python interface is experimental and may still change before 1.0. Existing callers of
`leanboost.session.FileSessionPool` and the `leanboost-session` / `leanboost-lemmas` CLIs continue
to work unchanged.

## Install into a Python environment

The Python `Client` API is new in 0.6.0. Install it into your application's own Python
environment:

```sh
uv add "leanboost @ git+https://github.com/rudygt/leanboost@v0.10.0"
# or: pip install "git+https://github.com/rudygt/leanboost@v0.10.0"

# From a local checkout:
uv add --editable /path/to/leanboost
# or: pip install /path/to/leanboost
```

Do not use `uv tool install` for Python imports: `uv tool install` isolates the CLI commands in
their own tool environment, so `import leanboost` is not visible to your application's interpreter.

## Quick start

With a file `Example.lean` in your project:

```lean
example (n : Nat) : n = n := by
  sorry
```

Run [examples/quickstart.py](../examples/quickstart.py):

```python
from pathlib import Path
from leanboost import Client

project = Path(".")
path = Path("Example.lean")
original = (project / path).read_text(encoding="utf-8")

with Client(project=project) as lean:
    print(lean.goals(path, line=2).goals)
    attempts = lean.try_many(
        path, line=2, tactics=["rfl", "exact False"], stop_on_proved=False
    )
    for attempt in attempts:
        print(attempt.index, attempt.tactic, attempt.status)

    winner = next(a for a in attempts if a.proved)
    candidate = original.replace("  sorry", "  " + winner.tactic, 1)
    result = lean.check(path, text=candidate)
    for diagnostic in result.diagnostics:
        print(diagnostic.line, diagnostic.col, diagnostic.message)
    assert result.ok

assert (project / path).read_text(encoding="utf-8") == original
```

`examples/quickstart.py` and `examples/Example.lean` are included in the repository.

## `Client`

```python
from leanboost import Client

with Client(project="path/to/project") as lean:
    ...
```

- **`project`**: path (`str` or `Path`) to a Lake project directory, or `None` to locate the
  nearest enclosing Lake checkout from the current working directory. Resolved once at
  construction; relative `path` arguments are resolved against that root even if the caller
  changes working directory later, and `Client` never mutates `os.getcwd()`.
- **Project configuration (`strict_config=True`)**: if a present `lakefile.lean` or
  `lakefile.toml` cannot be read or evaluated (malformed TOML, invalid UTF-8, unreadable file,
  dangling symlink, or failing `lakefile.lean`), `Client` raises `ConfigurationError` with the
  underlying cause by default rather than silently falling back to Lean defaults (for example
  `autoImplicit=true`). A genuinely absent lakefile is allowed. Pass `strict_config=False` to opt
  into fallback mode; the warning is then preserved on `lean.config_warning` and on the cold
  check's `CheckResult.hint`.
- **Lifecycle**: each `Client` owns one `FileSessionPool` and reuses its warm workers across
  calls. Use `with Client(...) as lean:` or call `lean.close()`. `close()` stops the owned
  workers once and is safe to call repeatedly. Any call on a closed client raises
  `ClientClosedError`.
- **Optional pool settings**: keyword-only `max_open`, `replicas`, `lean_options`,
  `memory_percent`, and `engine` forward to `FileSessionPool` with the existing defaults
  (including `LEANBOOST_ENGINE` selection; see [Engines](engines.md)).
- **No import side effects**: `import leanboost` does not start Lean, spawn a daemon, or import
  `leanboost.session`.

### Concurrency guarantees

`Client` is synchronous and designed for **sequential calls from a single thread**:

- Do not share one `Client` instance concurrently across threads; use separate `Client` instances
  if you need independent threads (shared concurrent/async clients are deferred to a later
  milestone).
- Parallelism happens **inside** `try_many(...)`, which evaluates up to `max_parallel` (1–8,
  default 4) candidate tactics concurrently in forked sub-children against one shared goal
  snapshot.
- Calls block until the worker replies or `timeout` expires; cancelling a wrapper thread or task
  does not interrupt an in-flight worker call.
- `close()` is idempotent, but should only be called after in-flight requests on that client have
  returned.

## Operations

All four operations accept `text: str | None = None` (an in-memory overlay; `text=""` checks an
empty overlay rather than reading disk) and `timeout: float` in seconds (matching
`FileSessionPool` defaults). Changed imports in `text` may select or start a worker with those
imports, and local imported modules still require built `.olean` artifacts on disk (Lake restores
or rebuilds stale local imports automatically).

Positions follow Lean's conventions everywhere: **1-based lines** and **0-based columns**.

### `check(path, *, text=None, timeout=300.0) -> CheckResult`

Elaborates the file (or `text` overlay) and returns a frozen `CheckResult`:

- `ok: bool` — `True` when Lean produced no error diagnostics. Note that a passing check can still
  carry warnings (such as `declaration uses \`sorry\``) or `information` diagnostics.
- `diagnostics: tuple[Diagnostic, ...]` — every Lean diagnostic (`severity`, `line`, `col`,
  `message`, `end_line`, `end_col`). Convenience properties `.errors` and `.warnings` filter by
  severity.
- Timing, cache, and warning metadata when reported by the worker: `path`, `wall_ms`, `sync_ms`,
  `child_ms`, `cold_parent`, `parent_startup_s`, `cached_cmds`, `added_cmds`, `reused_cmds`,
  `built_imports`, `build_s`, `hint`.

### `goals(path, line, *, col=None, text=None, timeout=60.0) -> GoalsResult`

Inspects the tactic state at 1-based `line` (and optional 0-based `col`) and returns a frozen
`GoalsResult`. `line` can also be a declaration's name, here and in the `try_*` methods, with `sorry=N` for
its N-th `sorry` (see [sessions](sessions.md)); `decl` and `place` (`"sorry"`, `"first error"` or
`"first tactic"`) then say what was found:

- `goals: tuple[str, ...]` — focused open goals before the tactic at `(line, col)`, in worker
  order.
- `goals_after: tuple[str, ...]` — goals remaining after the existing tactic on that line.
- `line`, `col`, `end_line`, `end_col`, `tactic`, `is_sorry`, `path`, plus timing, build, and
  header metadata (`elab_ms`, `wall_ms`, `sync_ms`, `target_cached`, `cold_parent`,
  `header_errors`, `built_imports`, `build_s`).

When no command or tactic goal state exists at `(line, col)` (for example a term-mode proof, a
line outside any command, or a header syntax error), `goals` raises `GoalNotFoundError` rather
than returning an empty `GoalsResult(goals=())`.

### `try_tactic(path, line, tactic, *, col=None, text=None, timeout=10.0) -> TacticAttempt`

Runs one candidate tactic against the goal snapshot at `(line, col)` in a forked child without
editing the file, returning a frozen `TacticAttempt`:

- `tactic: str` — the candidate tactic string.
- `status: str` — worker status (`"proved"`, `"ok"`, `"error"`, `"timeout"`, `"cancelled"`,
  `"crash"`, or any unknown worker status preserved verbatim).
- `ok: bool` — `True` when the tactic executed without error on the probed goal.
- `proved: bool` — `True` only when `ok` is `True`, `status == "proved"`, `goals` is empty,
  `proof_status == "Completed"`, and there are no error messages or error diagnostics. **`proved`
  refers only to the probed goal**, not to other declarations in the file; re-check the full
  candidate with `check` to verify the whole file.
- `goals: tuple[str, ...]` — goals remaining after the tactic (`()` when `proved` is `True`).
- `diagnostics: tuple[Diagnostic, ...]`, `error: str | None`, `proof_status: str | None`,
  `goals_before: tuple[str, ...]`, `line`, `col`, `elab_ms`, `wall_ms`, `sync_ms`,
  `target_cached`, `cold_parent`, `header_errors`, `built_imports`, `build_s`, `finished_ms`
  (streamed attempts only).

### `try_many(path, line, tactics, *, col=None, max_parallel=4, stop_on_proved=True, text=None, timeout=10.0) -> tuple[TacticAttempt, ...]`

Runs multiple candidate tactics in parallel against the same goal snapshot and returns a tuple of
`TacticAttempt`s ordered by original 0-based `attempt.index` (preserving duplicate tactic
strings).

- `timeout` is the **per-tactic** limit in seconds; individual tactics that exceed it return an
  attempt with `status="timeout"`, while exceeding the whole-request outer deadline raises
  `RequestTimeoutError`.
- With `stop_on_proved=True` (the default), once one candidate closes the probed goal the worker
  kills running siblings and marks remaining/unstarted tactics `status="cancelled"` (if a worker
  omits unstarted entries after a proof, only the actual returned attempts are included, each
  carrying its original `index`). Pass `stop_on_proved=False` to evaluate every candidate.
- `tactics` must be a non-empty iterable of strings (`ValueError` if empty, `TypeError` if given a
  bare `str`).

### `try_many_stream(path, line, tactics, *, col=None, max_parallel=4, stop_on_proved=True, text=None, timeout=10.0) -> TacticStream`

`try_many`, with each attempt handed over as soon as its tactic finishes, so a search can expand the
first useful goal state while slower candidates still run:

```python
with lean.try_many_stream("Foo.lean", 12, tactics, stop_on_proved=False) as stream:
    for attempt in stream:              # in the order the tactics finish
        if attempt.ok:
            stream.cancel()             # stop the tactics still running
            break
```

- Iterating the `TacticStream` yields each `TacticAttempt` as it finishes; `attempt.finished_ms`
  is when, in milliseconds from the start of the batch. `stream.goals_before` holds the probed goal
  once the first attempt is in.
- `stream.cancel()` stops the tactics still running and leaves the rest unstarted; they finish as
  `status="cancelled"`. Leaving the `with` block, or `stream.close()`, cancels too.
- `stream.result()` waits for the batch and returns every attempt by `index`, as `try_many` does.
  The exceptions `try_many` raises come from iterating the stream or from `result()`.
- Attempts stream with the `local` engine, forked or not. The `remote` and `firecracker` engines
  hand them all over when the batch ends, without `finished_ms`.

## Failure semantics and exceptions

Lean rejections are returned as values (`CheckResult(ok=False, diagnostics=...)`,
`TacticAttempt(status="error" | "timeout" | "cancelled" | "crash", proved=False)`). Configuration
and request-level failures raise from a small public hierarchy, preserving underlying causes
(`__cause__`):

- `LeanboostError`
  - `ConfigurationError` — project Lake configuration (`lakefile.lean` / `lakefile.toml`) could
    not be read or parsed (raised by default unless `strict_config=False`).
  - `ClientClosedError` — operation called after `close()`.
  - `RequestError` — request could not complete normally (for example a missing source file when
    `text=None`).
    - `RequestTimeoutError` (also a `TimeoutError`) — whole-request timeout: `check` or `goals`
      timed out, `try_many` exceeded its outer deadline, or the worker parent stopped answering
      before running a tactic. Distinct from a per-tactic timeout returned as
      `TacticAttempt(status="timeout")`.
    - `WorkerError` — worker crash, startup or transport failure, `fork()` failure, or failed
      `lake build` of a stale local import.
    - `MalformedResponseError` — worker returned a non-dict, contradictory, or incomplete payload
      (including contradictory `proof_status`, error messages/diagnostics alongside `proved`,
      missing completion evidence, or aggregate batch mismatches).
    - `GoalNotFoundError` — no command or tactic goal state exists at `(line, col)` (carries
      `.diagnostics` if Lean reported syntax/header diagnostics).
