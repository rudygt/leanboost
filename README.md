# leanboost

> **Research branch** · [Proof directory and superoptimizer](SUPEROPTIMIZER.md) · [Checker benchmark](experiments/zip-replay/README.md)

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
- **Proof review.** Compare a rewrite with Git or the file on disk. Check for changes to
  public statements, definitions, attributes and axiom dependencies, and see how many
  tactics, tokens and heartbeats the edit saved.

## Experiments on this branch

From this checkout, `PYTHONPATH=src python3 -m leanboost.discover --help` shows
the [discovery loop](docs/profile-and-fidelity.md). The [FLT experiments](experiments/flt-discover/README.md)
summarize the worker trials. The [proof directory](docs/proof-directory.md) retrieves
related proof fragments across projects. The [knowledge guide](experiments/discovery-results/README.md) shows how
to feed one hint into discovery, record a result and replay proof selection.
Install from this branch to use these experiments.

## Measured

A copy of `PFR/Endgame.lean` (487 lines, imports Mathlib) in the
[PFR project](https://github.com/teorth/pfr), with Lean 4.37.0-rc1 on one Linux machine
(14 cores). Each check starts as soon as the previous one ends; times are medians of three
runs (`scripts/bench_pfr.py`). The last column has Mathlib's tactics built as native code
(`leanboost-session native`).

| What | Time | With native Mathlib |
|---|---|---|
| `lake env lean` on the file (every check without leanboost) | 5.4 s | |
| First `leanboost-session check` (loads imports, checks the whole file) | 6.2 s | 5.2 s |
| of which starting the worker (imports and warm-up) | 0.85 s | 0.78 s |
| Check again, nothing changed | 0.49 s | 0.37 s |
| Add a theorem at the end, check | 0.36 s | 0.36 s |
| Change a proof in the middle of the file, check | 1.7 s | 1.5 s |

Native code speeds up Mathlib's own tactics, not Lean's elaborator: tactic-heavy proofs have
elaborated 2.4 times faster in our tests, and a file's first check is about a second faster.

In an agent loop: leanboost checks files for an agent worker on
[Tau Ceti](https://github.com/TauCetiProject/TauCeti), a Lean library downstream of Mathlib that
AI agents write. The wall time of the agents' check commands, from their own session logs, on
one machine:

| Codex rounds on Tau Ceti | Checks | Median | 90th percentile | Under 1 s | Over 10 s |
|---|---|---|---|---|---|
| `lake build <Module>` or `lake env lean` (23 rounds, without leanboost) | 134 | 3.1 s | 6.8 s | 1 | 11 |
| `leanboost-session check` (6 rounds) | 41 | 2.2 s | 5.9 s | 10 | 1 |

These rounds edit several files each, and the first check of each file loads its imports. In a
Claude round that wrote one new file, the median of 18 checks was 0.59 s.

## Requirements

- Linux or macOS (Apple silicon). On Linux each request runs in a `fork()` of the warm worker; on macOS, where
  that fork is slow, in the worker itself. The `remote` and `firecracker` engines' servers
  need Linux; a Mac can use the `remote` engine as a client.
- Python 3.11 or later.
- Lean 4.33 to 4.38. The tests run on 4.33.1, 4.34.1, 4.36.0, 4.37.0 and 4.38.0-rc2.
- [elan](https://github.com/leanprover/elan), with your project's toolchain installed.
- A C compiler (`cc`) for the first worker build, which can run offline. On macOS, the
  Xcode Command Line Tools (`xcode-select --install`) provide the compiler and Git.
- A Lake project that has been built (`lake build`, or `lake exe cache get` for Mathlib).

## Install

```sh
uv tool install git+https://github.com/rudygt/leanboost@v0.11.0
# or: pip install git+https://github.com/rudygt/leanboost@v0.11.0
```

This installs the `leanboost` command, new in 0.11.0. It combines `leanboost-session` and
`leanboost-lemmas`, which both still work. You can also use `python -m leanboost` in a Python
environment.

The first run builds the worker for your toolchain [once](docs/sessions.md#the-first-run).
For [Python imports](docs/python.md#install-into-a-python-environment), install into your
application environment.

## Quick start

Run the commands anywhere inside your Lake project.

```sh
leanboost check --goals MyProject/Foo.lean     # errors, warnings and open goals
leanboost try MyProject/Foo.lean add_swap 'exact?'
leanboost try-many MyProject/Foo.lean add_swap "rfl" "simp" "omega" "ring"
leanboost check --fix MyProject/Foo.lean       # apply fixes Lean spells out
leanboost review MyProject/Foo.lean            # compare a proof rewrite with Git HEAD

leanboost index                                # index every built theorem
leanboost lookup "[DecidableEq α] (s t : Finset α) : #(s ∪ t) + #(s ∩ t) = #s + #t" --open Finset
```

`check` exits 0 when the file has no errors, 1 when it has errors, and 3 when it could not
check the file (fall back to `lake build`). Add `--json` to any command for machine-readable
output.

## Use with an agent

Each command is one tool call for the agent. Diagnostics come in Lean's own `file:line:col`
form, and the exit codes tell a script what to do next. Put the commands in the agent's
instructions (`AGENTS.md`, `CLAUDE.md`, or your harness's system prompt), for example:

```markdown
## Checking Lean
- Check a file with `leanboost check --fix FILE.lean`, not `lake build` or
  `lake env lean`. Exit 0: no errors. Exit 1: errors, listed as file:line:col.
  Exit 3: the file was not checked; run `lake build` instead.
- When `check` lists fixes, it has edited the file. Read the file again before you edit it.
- See the goals at a line: `leanboost goals FILE.lean LINE`. A theorem's name works in
  place of LINE, here and in `try` and `try-many`: it means the proof's first `sorry`, else its
  first error, and stays right when an edit moves the lines (`--sorry 2`: its second `sorry`).
- Try a tactic without editing the file: `leanboost try FILE.lean LINE "TACTIC"`, or
  race several candidates in parallel: `leanboost try-many FILE.lean LINE "t1" "t2" "t3"`.
  It prints PROVED, or the goals that remain.
- Before you prove a lemma, look for it: `leanboost lookup --file FILE.lean "STATEMENT"`
  (write every variable as a binder), or by name: `leanboost lookup --name SUBSTRING`.
- Before you finish, build the module, run `leanboost index`, then
  `leanboost dups My.Module`. It lists the module's theorems that are already proved
  elsewhere.
- To simplify a proof, find expensive declarations with `leanboost profile FILE.lean`.
  After editing, run `leanboost review FILE.lean --require-simpler` against Git HEAD.
  To compare a proposed edit with the file on disk, add `--edits PATCH.json`.
```

- Run `leanboost index` after each build. When nothing was rebuilt it takes about a
  second, so the agent can run it at the start of each task.
- If the agent's sandbox does not allow background processes, start the daemon outside the
  sandbox ([how](docs/sessions.md#sandboxes-and-managed-daemons)).

## Scoped builds (experimental)

Changing one module makes Lake rebuild every module that imports it, because the changed module's
`.olean` hash changed. But a change can only *affect* an importer if it alters the changed module's
**public interface** — an exported declaration's signature, or an exported environment-extension
entry (an `instance`, a `@[simp]` lemma, `notation`, `macro`, or other global `attribute`). An edit
confined to proof terms, `private` declarations, or comments preserves the interface, so its
importers need not be re-elaborated.

`leanboost.interface` detects that from source, conservatively enough to gate a build on (with CI as
the backstop): an addition counts as interface-preserving only when it is provably so — a complete
new declaration at a declaration boundary, with no global attribute, that existing code does not
refer to — and anything else counts as a change (see [docs/scoped-builds.md](docs/scoped-builds.md)):

```python
from leanboost.interface import change_interface_delta

delta = change_interface_delta({"My.Module": (base_src, new_src)})
if not delta.changed:
    ...  # importers are unaffected — build only the changed modules, skip the closure
```

This release ships the detector as a library API; wiring it into the build is in progress. See
[Scoped builds](docs/scoped-builds.md) for the API, the exact soundness contract, and the known gaps.

## Documentation

- [Python API](docs/python.md): experimental synchronous `Client` for checking overlays,
  inspecting goals and comparing tactics from Python ([example](examples/quickstart.py)).
- [Checking files](docs/sessions.md): every `leanboost-session` command, the daemon, the first
  run, and applying Lean's fixes from Python.
- [Scoped builds](docs/scoped-builds.md): detecting when a change can't affect importers, so a build
  can skip the importer closure.
- [Finding lemmas](docs/lemmas.md): `leanboost-lemmas index`, `lookup` and `dups`, and what a
  statement key ignores.
- [Profiling and fidelity](docs/profile-and-fidelity.md): per-command cost, and the checks that
  a rewrite changed no statement, definition, attribute or axiom.
- [Engines](docs/engines.md): running workers on another machine over SSH, or in Firecracker
  microVMs, and the Kimina-compatible API.
- [How it works](docs/how-it-works.md): sessions, native tactics, the lemma index.
- [Configuration](docs/configuration.md): environment variables.

## Status

0.11.0 is the latest release. leanboost runs the checks, goal queries, tactic tries and lemma
lookups of the Tau Ceti agent worker described above. 0.5.0 added
[dry-run overlays](docs/sessions.md#dry-run-overlays---content-and---edits): `check`, `goals`,
`try`, `try-many`, `profile` and `fidelity` take a candidate's text (`--content`, `--edits`, or
`text` over RPC) and check it without writing the file. 0.5.1 made `fidelity` after a proof edit
faster and stricter: it catches `abbrev` to `def`, `instance` to `def`, a changed instance
priority and a changed private definition. 0.5.2 fixed two ways the `fidelity` and `profile`
checks could pass falsely: against a baseline that failed to elaborate, and with `--save` and
`--baseline` naming the same file. 0.6.0 added an experimental Python API: a synchronous
[`Client`](docs/python.md) that checks a candidate's text, reads goals and compares tactics
without writing the file, with typed results and its own exceptions for requests that could not run.
0.6.1 reads a file's header as Lean does, so a file whose imports share a line with a comment
or with each other is no longer refused; `profile`'s pareto-simpler verdict refuses a candidate
that trades a warning for a different one; and a `remote tunnel` on TCP now requires the server,
not only the client, to enforce a token.
0.6.2 runs on Lean 4.33, whose older memory allocator the worker now supports, so projects
pinned to 4.33.1 can use it.
0.7.0 saves the remote in a config file (`leanboost-session remote use`), so an agent's
fresh shells need no variables; adds `check --warning-as-error`; prints progress to stderr
while a slow check starts a worker or deploys a remote; and is tested on Lean 4.37.0.
0.7.1 exits 3 (not checked), not 1, when the session daemon cannot start, for example in a
sandbox that forbids Unix sockets or mounts the session cache read-only.
0.8.0 runs on macOS (Apple silicon): the local engine, where each request runs in the warm
worker instead of a fork of it, and the `remote` engine as a client.
0.9.0 streams `try-many`: each tactic's result as it finishes (`--stream`, and
`Client.try_many_stream` in Python), which a search can act on while slower candidates run;
returns a forked request's result before its child exits; and makes `try` agree with the file
on nested multi-line tactics and on errors inside a tactic.
0.9.1 builds stale imports only with the project's own toolchain's Lake, never the newest
installed one; and makes `check` stop at `maxErrors` and report module linters, the messages of
realized declarations and a command's printed output, as `lean` does.
0.10.0 runs on Lean 4.38 (tested on 4.38.0-rc2); lets `goals`, `try` and `try-many` take a
theorem's name in place of a line, which stays right when an edit moves the lines; adds
`check --try-command`, which ends a failed proof's report with a command that tries tactics
there; and indexes a checkout that still holds files of another Lean version.
0.11.0 adds the `leanboost` command and `leanboost review`, which compares a proof rewrite with
Git or the file on disk; builds the worker without the Lean REPL, so also offline; replaces
`check --try-command` with `check --goals`, which prints the goal itself; and fixes tactics that
run a program on Lean 4.38, which hung in 2-3 % of the requests.
The commands and options may still change before 1.0.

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
