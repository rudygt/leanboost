# How it works

- **Sessions.** One worker process per set of imports loads them once.
  - The worker keeps Lean's state after each command of the file. A check elaborates only
    from the first changed command onward.
  - The last command, goal queries and tactic tries run in a forked child process. The warm
    parent never changes, and a runaway tactic is killed without losing the session.
  - On macOS they run in the warm worker itself (`LEANBOOST_NO_FORK=1`). There `fork()` of a
    worker that has imported Mathlib takes 0.6 to 1.7 s: Lean maps each `.olean` file at its own
    fixed address, and macOS's fork cost grows with how widely those mappings are spread. Lean's
    states are immutable, so a request leaves the worker as it was. A request stops at its
    timeout through Lean's cancel token, which elaboration checks in every `whnf`, `isDefEq` and
    `simp` step; only code that never checks it (`sleep`, a loop in native code) costs the worker,
    which is replaced 10 s or a quarter of the timeout later.
  - After loading, the worker marks the imported environment as permanent and compacts its
    heap. Forked children then share that memory with the parent instead of copying it.
  - A worker answers one request at a time. For concurrent requests on different files with the
    same imports, the pool (`leanboost/pool.py`) starts more workers for those imports, up to
    `LEANBOOST_REPLICAS`, while requests wait and the memory budget has room. A file sticks to
    the worker that holds its checkpoints; a new file takes an idle worker. While a file's worker
    is busy, its request waits for it, for at most as long as the file's last full check took,
    then moves to another worker of its imports. An idle worker goes first to a request waiting
    for one of its own files.
- **Engines.** Where a worker runs is behind a small interface (`leanboost/engine.py`): start a
  worker for a header, send it requests, and report whether it is alive and how much memory it
  has written. The default runs workers as local child processes; others run them on another
  machine or in microVMs. See [Engines](engines.md).
- **Native tactics.** If the project has built Mathlib's shared library
  (`leanboost-session native`), workers load it, so tactics run compiled code.
  - For a file that is a `module`, Lean runs only part of each import's native initialization,
    but compiled tactic code can depend on the rest (a crash in Lean up to at least 4.38).
    Workers import such files with the initialization the language server uses, which runs both
    parts. The import itself (what the file can see) stays as in `lake build`.
- **Index.** A small Lean program reads each module's `.olean` files and writes, for every
  theorem, a 128-bit hash of its normalized statement. The session worker computes the same
  hash for a statement you type.
- **Profiling and fidelity.** `profile` records wall time, `IO.getNumHeartbeats`, unique
  substantive `InfoTree` tactic spans, and syntax-tree token counts per command inside the
  same forked worker. `fidelity` walks the file's kernel environment to hash alpha-normalized
  types and non-theorem bodies, and records each declaration's attributes and its axioms. After
  a proof edit it reuses the later commands' checkpoints like any check does: those still hold
  the old proof, so each constant is read from the state of the command that declared it, and
  axioms are collected through that current version (imported constants use Lean's
  `collectAxioms`, and from 4.38 on `lake collect-axioms` where a proof is not loaded).
