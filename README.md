# leanboost

Fast Lean 4 checking for AI agents that write proofs.

An agent proving theorems in Lean works in a loop: edit a file, check it, read the errors, try
again. With plain Lean every check re-imports Mathlib and re-elaborates the whole file, and every
mechanical mistake costs another round trip. leanboost makes each pass of that loop cheaper:

- **Warm sessions.** A background worker keeps the file's imports loaded and remembers the
  file command by command. After an edit, only the changed commands and the ones after them
  run again.
- **Lemma lookup by statement.** Every theorem of your project, its dependencies and the
  Lean toolchain is indexed by a normalized form of its statement. Before proving something,
  ask whether it already exists, whatever it is named.
- **Lean's own fixes, applied.** Unused simp arguments, deprecated names and Lean's
  "did you mean" hints are turned into exact source edits. You keep an edit only when a
  re-check shows no new problems.
- **Profiling and semantic fidelity.** Measure per-command elaboration time, deterministic
  heartbeats, tactic steps, and syntax tokens, and verify that proof rewrites preserve every
  public type, definition body, attribute, and kernel axiom.

## Measured

A copy of `PFR/Endgame.lean` (487 lines, imports Mathlib) in the
[PFR project](https://github.com/teorth/pfr), on one Linux machine (16 cores). The last
column has Mathlib's tactics built as native code (`leanboost-session native`, below).

| What | Time | With native Mathlib |
|---|---|---|
| `lake env lean` on the file (every check without leanboost) | 6.1 s | |
| First `leanboost-session check` (loads imports, checks the whole file) | 6.1 s | 5.0 s |
| of which starting the worker (imports and warm-up) | 3.5 s | 0.75 s |
| Check again, nothing changed | 0.5 s | 0.36 s |
| Add a theorem at the end, check | 0.4 s | 0.36 s |
| Change a proof in the middle of the file, check | 1.4 s | 1.4 s |

Native code speeds up Mathlib's own tactics (`norm_num`, `positivity`, `linarith`, simp
extensions), not Lean's elaborator, which is compiled already: this file's proofs barely
change, while tactic-heavy proofs have elaborated 2.4 times faster in our tests. Every new
worker starts faster, which matters whenever a file's imports change.

Lemma lookup on the same project (Mathlib, PFR and the toolchain: 11,710 modules, 568,343
theorems):

| What | Time |
|---|---|
| First `leanboost-lemmas index` | 46 s |
| Index again when nothing was rebuilt | 0.6 s |
| Look up a statement, session warm | about 0.15 s |

### In an agent loop

leanboost checks files for an agent worker on [Tau Ceti](https://github.com/TauCetiProject/TauCeti),
a Lean library downstream of Mathlib that AI agents write: Codex and Claude address review
comments and open pull requests. The table gives the wall time of the agents' check commands,
taken from their own session logs, on one machine:

| Codex rounds on Tau Ceti | Checks | Median | 90th percentile | Under 1 s | Over 10 s |
|---|---|---|---|---|---|
| `lake build <Module>` or `lake env lean` (23 rounds, without leanboost) | 134 | 3.1 s | 6.8 s | 1 | 11 |
| `leanboost-session check` (6 rounds) | 41 | 2.2 s | 5.9 s | 10 | 1 |

These rounds edit several files each. The first check of a file starts a worker that loads its
imports: Mathlib and up to a few hundred Tau Ceti modules. In a Claude round that wrote one new
file, the median of 18 checks was 0.59 s.

## Requirements

- Linux. The worker uses `fork()`.
- Python 3.11 or later.
- Lean 4.34 to 4.37. The tests run on 4.34.1, 4.36.0 and 4.37.0-rc1.
- [elan](https://github.com/leanprover/elan), with your project's toolchain installed.
- git and a C compiler (`cc`), to build the worker the first time.
- A Lake project that has been built (`lake build`, or `lake exe cache get` for Mathlib).

## Install

```sh
uv tool install git+https://github.com/rudygt/leanboost@v0.3.0
# or: pip install git+https://github.com/rudygt/leanboost@v0.3.0
```

This installs two commands: `leanboost-session` and `leanboost-lemmas`.

## Check files: `leanboost-session`

Run the commands anywhere inside your Lake project.

```sh
leanboost-session check MyProject/Foo.lean          # errors and warnings, as file:line:col
leanboost-session check --fix MyProject/Foo.lean    # and apply the fixes Lean spells out
leanboost-session goals MyProject/Foo.lean 42       # the open goals at line 42
leanboost-session try MyProject/Foo.lean 42 "simp [Nat.add_comm]"
leanboost-session try-many MyProject/Foo.lean 42 "rfl" "simp" "omega" "ring"
leanboost-session profile MyProject/Foo.lean        # per-command time, heartbeats, tactics, tokens
leanboost-session fidelity MyProject/Foo.lean --save base.json
leanboost-session fidelity MyProject/Foo.lean --baseline base.json
leanboost-session native                            # once: Mathlib's tactics as native code
leanboost-session remote setup my-server            # provision a remote SSH executor (zero open ports)
leanboost-session remote status my-server --stats   # live latency, CAS hit rate, snapshot & host metrics
leanboost-session status                            # the warm workers
leanboost-session stop
```

- `check` exits with status 1 when a file has an error or its check timed out, and 3 when the
  session could not check a file at all, so a script can fall back to `lake build`. With
  `--no-start` it uses only a daemon that is already running (exit 3 if there is none), for
  callers that start the daemon themselves, for example inside a sandbox.
- After an unknown identifier or constant
  it suggests the closest names in the project's lemma index (`leanboost-lemmas index`, below),
  or, if the name exists but is not imported, the module that declares it:
  ```
  Analysis/Section_5_1.lean:146:6: error: Unknown constant `Rat.Steady.co`
    did you mean `Chapter5.Rat.Steady.coe` (Analysis.Section_5_1)
  ```
- `check --fix` applies the edits Lean's own diagnostics spell out (below) and checks the file
  again. The edits stay only if the re-check shows no new problem; `check` then lists each fix
  and says the file changed on disk. Otherwise the file is put back as it was.
- `leanboost-session native` builds Mathlib's tactics as native code once per Mathlib version
  (`lake build Mathlib:shared`: about 2 minutes on 16 cores and 210 MB of libraries). Workers
  started afterwards load them; each worker then holds about 50 MB more memory. Until then,
  `check` says so once when it starts a worker that imports Mathlib.
- `try` runs a tactic at a line in a throwaway copy of the session. It prints `PROVED`, or the
  goals that remain, and the file is not changed. `try-many` races multiple candidate tactics in
  parallel against the same proof snapshot (cancelling slower siblings as soon as one closes all
  goals, or evaluating all candidates with `--all`).
- `--json` gives machine-readable output.
- The first command starts a background daemon for the project. It keeps up to two warm
  workers, one for each set of imports, and stops after 15 idle minutes. A daemon started by
  other leanboost code, before an upgrade or a branch switch, is stopped and replaced.
- If the file imports a module of your project that is missing, older than its source, or
  built before you last switched commits (checkout, pull, rebase), the check runs `lake build`
  for it first. Lake rebuilds only what is out of date, so after a switch the first check of
  each file can take longer.
- The project's Lean options (`leanOptions`: `autoImplicit`, linters, ...) apply per library,
  as in the editor. Arguments a project passes to command-line builds only (`moreLeanArgs`,
  such as `-Dwarn.sorry=false`) do not, so `check` still reports every `sorry`. A
  `lakefile.lean` is evaluated by Lake once per change to it; if that fails, `check` says it
  is using Lean's defaults.

### The first run

The worker links against the [Lean REPL](https://github.com/leanprover-community/repl) built
for your toolchain. On the first run, leanboost clones the REPL at the tag that matches your
Lean version (for example `v4.37.0-rc1`), builds it with your toolchain, and links the worker.
For a patch release that the REPL does not tag, such as 4.34.1, it uses the first release of
the same minor version (`v4.34.0`). All of this goes under `~/.cache/leanboost` and happens
once per toolchain. If the REPL has no tag for your version, build a matching REPL yourself
and set `LEANBOOST_REPL_DIR` to its directory.

## Find lemmas: `leanboost-lemmas`

```sh
leanboost-lemmas index                 # scan everything built; later runs rescan only what changed
leanboost-lemmas lookup "[DecidableEq α] (s t : Finset α) : #(s ∪ t) + #(s ∩ t) = #s + #t" --open Finset
leanboost-lemmas lookup --name card_union
leanboost-lemmas dups MyProject.Foo    # theorems in a module that are already proved elsewhere
```

```
key be8196982ad8e638661dba6bccd42577, elaborated in 0.14 s: 1 match(es)
mathlib	Finset.card_union_add_card_inter	Mathlib.Data.Finset.Card
```

`lookup` elaborates the statement in a warm session worker. It then compares the statement's
key with the index.

The key does not depend on:
- binder names;
- universe names;
- which binders are implicit;
- `>`, `≥` and `≠`, which match `<`, `≤` and `¬ =`.

The key does depend on the order of the binders. `lookup` finds restatements, not more general
lemmas: `0 ≤ x * y` stated for `ℝ` does not find `mul_nonneg`, which is stated for any ordered
semiring.

- **The statement's context.** By default the statement uses the imports `Mathlib` (or `Init`
  if the project has no Mathlib). Add `--import`, `--open`, or `--file` to elaborate it
  inside one of your files, with that file's imports and local definitions.
- **What the index reads.** `index` reads the compiled `.olean` files directly; it imports and
  elaborates nothing.
- **Where the index lives.** The index is at `.lake/leanboost/lemmas.sqlite` in your project.
  `lookup --catalog OTHER.sqlite` also searches an index built elsewhere, read-only, such as one
  that covers modules your checkout has not built. It lists only declarations your own index
  does not have, after your own index's matches.
- **What `dups` is for.** Run `dups` before you submit a module. It shows each new theorem
  that restates one already in Mathlib or in your project.

## Profile and verify fidelity

When optimizing slow proofs or simplifying verbose ones, you need both a fast deterministic
yardstick and a strict check that statements, definitions, and axioms did not drift.

### Per-command profiling: `leanboost-session profile`

```sh
leanboost-session profile MyProject/Foo.lean --save base.json
leanboost-session profile MyProject/Foo.lean --sort heartbeats --top 10
leanboost-session profile MyProject/Foo.lean --sort tokens --baseline base.json
leanboost-session profile MyProject/Foo.lean --fresh --baseline base.json
```

Each command reports elaboration time (`elab_ms`), deterministic `heartbeats`
(`IO.getNumHeartbeats`), substantive `InfoTree` `tactics`, syntax `tokens`, and line span.

- `--sort` ranks commands by `heartbeats` (default), `time`, `tactics`, or `tokens`.
- `--fresh` re-elaborates every command from a clean state with warm imports; without it,
  unchanged prefix commands are reused from the warm session.
- With `--baseline base.json`, `profile` reports total and per-declaration deltas plus an
  anti-golf **`pareto-simpler`** verdict: the candidate must compile with no new warnings,
  use strictly fewer tactics or syntax tokens (with neither increasing), and stay within
  `+5%` of baseline heartbeats. Packing tactics onto one line with `;` does not reduce
  `tactics` or `tokens`, and replacing explicit proofs with slow search tactics fails the
  heartbeat guard.

### Exact semantic fidelity: `leanboost-session fidelity`

```sh
leanboost-session fidelity MyProject/Foo.lean --save base_iface.json
leanboost-session fidelity MyProject/Foo.lean --baseline base_iface.json
```

`fidelity` extracts every non-auxiliary declaration's visibility, kind, universe parameters,
type hashes, non-theorem (`def`) body hash, attributes, and transitive kernel axioms (as
`#print axioms` reports them, also in `module` files), and verifies against `--baseline` that:

- no public declaration was removed or changed kind or universe parameters;
- every public declaration's type is alpha-equivalent with the same binder info
  (`--strict-binder-names` also rejects binder renames);
- no non-theorem (`def`) body changed (private helper prefixes from `deriving DecidableEq`
  are normalized so comparisons remain invariant across scratch copies);
- every public declaration has the same attributes (`@[simp]`, `@[irreducible]`, ...), and the
  file's `attribute [...]` commands are unchanged. Attributes are compared as written, so moving
  one between `@[...]` and an `attribute` command counts as a change;
- no declaration gained new axioms, and `sorryAx` appears only where the baseline had it.

Adding or removing `private` helper lemmas passes; `--forbid-added-public` also rejects new
public declarations. Exit code is `0` on `PASS` and `1` on `FAIL`.

## Use with an agent

Each command is one tool call for the agent. Diagnostics come in Lean's own `file:line:col`
form, and the exit codes tell a script what to do next. Put the commands in the agent's
instructions (`AGENTS.md`, `CLAUDE.md`, or your harness's system prompt), for example:

```markdown
## Checking Lean
- Check a file with `leanboost-session check --fix FILE.lean`, not `lake build` or
  `lake env lean`. Exit 0: no errors. Exit 1: errors, listed as file:line:col.
  Exit 3: the file was not checked; run `lake build` instead.
- When `check` lists fixes, it has edited the file. Read the file again before you edit it.
- See the goals at a line: `leanboost-session goals FILE.lean LINE`.
- Try a tactic without editing the file: `leanboost-session try FILE.lean LINE "TACTIC"`, or
  race several candidates in parallel: `leanboost-session try-many FILE.lean LINE "t1" "t2" "t3"`.
  It prints PROVED, or the goals that remain.
- Before you prove a lemma, look for it: `leanboost-lemmas lookup --file FILE.lean "STATEMENT"`
  (write every variable as a binder), or by name: `leanboost-lemmas lookup --name SUBSTRING`.
- Before you finish, build the module, run `leanboost-lemmas index`, then
  `leanboost-lemmas dups My.Module`. It lists the module's theorems that are already proved
  elsewhere.
- To optimize or simplify a file, snapshot `leanboost-session fidelity FILE.lean --save base.json`
  and `leanboost-session profile FILE.lean --save prof.json`, edit the top hotspot, then verify
  both `--baseline` gates pass.
```

- Run `leanboost-lemmas index` after each build. When nothing was rebuilt it takes about a
  second (1.1 s for Tau Ceti's 37,000 built modules), so the agent can run it at the start of
  each task.
- Add `--json` to any command for structured output, for a harness that wraps the commands
  as tools.
- The first check of a file starts a worker for its imports, which takes a few seconds with
  Mathlib. Later checks of files with the same imports reuse it. `leanboost-session native`
  makes each new worker start faster.
- If the agent's sandbox does not allow background processes, start the daemon outside the
  sandbox, and set `LEANBOOST_SESSION_DIR` in the agent's environment to the same directory:
  ```sh
  leanboost-session serve --root . --session-dir /tmp/leanboost-myproject --idle 0 &
  ```
  `check --no-start` then uses only that daemon, and exits 3 if it is not running.

## Apply Lean's fixes

`leanboost-session check --fix` does this from the command line. The same steps from Python:

```python
from pathlib import Path
from leanboost import autofix
from leanboost.session import FileSessionPool

pool = FileSessionPool(root=Path("."))
path = Path("MyProject/Foo.lean")
before = pool.check(path)
text = path.read_text()
edits = autofix.plan(text, before["diagnostics"])
path.write_text(autofix.apply(text, edits))
after = pool.check(path)
fixed = autofix.fixed_messages(before["diagnostics"], text, edits)
if not autofix.no_new_diagnostics(before["diagnostics"], fixed, after["diagnostics"]):
    path.write_text(text)  # the fix made things worse: put the file back
```

`autofix.plan` turns these diagnostics into edits:
- unused simp arguments;
- deprecated names, when the replacement has the same type;
- hints that show a character diff, such as `letI` to `let`.

`autofix.similar_names` lists the indexed names closest to an unknown identifier.

## How it works

- **Sessions.** One worker process per set of imports loads them once.
  - The worker keeps Lean's state after each command of the file. A check elaborates only
    from the first changed command onward.
  - The last command, goal queries and tactic tries run in a forked child process. The warm
    parent never changes, and a runaway tactic is killed without losing the session.
  - After loading, the worker marks the imported environment as permanent and compacts its
    heap. Forked children then share that memory with the parent instead of copying it.
- **Engines.** Where a worker runs is behind a small interface (`leanboost/engine.py`): start a
  worker for a header, send it requests, and report whether it is alive and how much memory it has
  written:
  - `local` (default): child processes on this machine, one `fork()` per request.
  - `firecracker`: networkless KVM microVM clones restored in ~2.6 ms (`MAP_PRIVATE`) from
    XFS-reflinked (or sparse ext4) memory snapshots, communicating over `AF_VSOCK`.
  - `remote`: forwards worker execution over SSH Unix-socket forwarding (`LEANBOOST_REMOTE=my-server`,
    zero TCP ports opened on the server), syncing only the file's transitive project `.olean` cone by
    SHA-256 and sharing warm workers across local worktrees. The remote Unix socket also speaks
    Kimina's `POST /api/check` and `POST /verify` endpoints (`leanboost-session remote tunnel my-server`
    forwards `127.0.0.1:8000` locally).
- **Native tactics.** If the project has built Mathlib's shared library
  (`leanboost-session native`), workers load it, so tactics run compiled code.
  - For a file that is a `module`, Lean runs only part of each import's native initialization,
    but compiled tactic code can depend on the rest (a crash in Lean up to at least 4.38).
    Workers import such files with the initialization the language server uses, which runs both
    parts. The import itself (what the file can see) stays as in `lake build`.
- **Index.** A small Lean program reads each module's `.olean` files and writes, for every
  theorem, a 128-bit hash of its normalized statement. The session worker computes the same
  hash for a statement you type.
- **Profiling & fidelity.** `profile` records wall time, `IO.getNumHeartbeats`, unique
  substantive `InfoTree` tactic spans, and syntax-tree token counts per command inside the
  same forked worker. `interface` walks the file's kernel environment (skipping spliced
  `staleProofs` checkpoints so axiom checks never read stale proofs) to hash alpha-normalized
  types and non-theorem bodies, and records each declaration's attributes and its axioms from
  Lean's `collectAxioms`.

## Configuration

| Variable | Effect |
|---|---|
| `LEANBOOST_REPL_DIR` | use this REPL build instead of cloning one |
| `LEANBOOST_CACHE` | cache directory (default `~/.cache/leanboost`) |
| `LEANBOOST_SESSION_DIR` | the daemon's directory (its socket and log); default: one per project under the cache |
| `LEANBOOST_MAX_OPEN` | warm workers per project (default 2) |
| `LEANBOOST_SESSION_IDLE` | seconds before an idle daemon stops (default 900) |
| `LEANBOOST_MEMORY_PERCENT` | share of the machine's memory (or the container's limit) a project's warm workers may hold together (default 50); past it, the least recently used worker is closed first (also `leanboost-session serve --memory-percent`) |
| `LEANBOOST_NATIVE_PRELOAD` | colon-separated native libraries to load into workers |
| `LEANBOOST_NO_NATIVE=1` | never load native libraries |
| `LEANBOOST_NATIVE_HINT=0` | never suggest `leanboost-session native` (for setups that build native code their own way) |
| `LEANBOOST_CHECK_FIX=1` | `check` applies Lean's fixes without `--fix` (`--no-fix` turns them off) |
| `LEANBOOST_LEMMA_DB` | lemma index that `check` takes name suggestions from (default: the project's) |
| `LEANBOOST_SESSION_NO_START=1` | reuse an externally managed session daemon; never stop, replace, or spawn one |
| `LEANBOOST_ENGINE` | where workers run: `local` (default), `firecracker`, or `remote` |
| `LEANBOOST_REMOTE` | SSH host (or `unix:///path/to/server.sock`) when `LEANBOOST_ENGINE=remote` |
| `LEANBOOST_REMOTE_SSH` | custom SSH command/flags for `remote` (for example `ssh -i /path/to/key`) |
| `LEANBOOST_REMOTE_CAS_MAX_MIB` | LRU disk cap for uploaded CAS `.olean` blobs on the remote server (default 4096 MiB) |
| `LEANBOOST_FC_MAX_SNAPS` | LRU disk cap for Firecracker context snapshots (default 20) |
| `LEANBOOST_FC_MAX_IMAGES` | LRU disk cap for Firecracker `rootfs`/`deps`/`preimport` images (default 3) |
| `LEAN_SYSROOT` | use this Lean toolchain |

## Status

0.3.0 is the latest release. leanboost runs the checks, goal queries, tactic tries and lemma
lookups of the Tau Ceti agent worker described above (locally or over SSH + Firecracker). The
commands and options may still change before 1.0.

## Development

```sh
PYTHONPATH=src uv run --no-project --with pytest python -m pytest tests
```

The tests build a real worker and need a Lean toolchain; without one, those tests are skipped.

Every commit passes `scripts/check-public.py` (also run in CI). The script blocks
home-directory paths, cloud account IDs, credentials, private keys and personal email
addresses. To enable it as a pre-commit hook, run `git config core.hooksPath .githooks`.

## License

Apache License 2.0. See [LICENSE](LICENSE) and [NOTICE](NOTICE).
