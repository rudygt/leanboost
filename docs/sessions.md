# Checking files: `leanboost-session`

Run the commands anywhere inside your Lake project.

```sh
leanboost-session check MyProject/Foo.lean          # errors and warnings, as file:line:col
leanboost-session check --fix MyProject/Foo.lean    # and apply the fixes Lean spells out
leanboost-session goals MyProject/Foo.lean 42       # the open goals at line 42
leanboost-session try MyProject/Foo.lean 42 "simp [Nat.add_comm]"
leanboost-session try-many MyProject/Foo.lean 42 "rfl" "simp" "omega" "ring"
leanboost-session review MyProject/Foo.lean         # check a proof rewrite against Git HEAD
leanboost-session profile MyProject/Foo.lean        # per-command time, heartbeats, tactics, tokens
leanboost-session fidelity MyProject/Foo.lean --save base.json
leanboost-session fidelity MyProject/Foo.lean --baseline base.json
leanboost-session native                            # once: Mathlib's tactics as native code
leanboost-session remote use my-server              # run workers on another machine (see engines.md)
leanboost-session status                            # the warm workers
leanboost-session stop
```

`--json` gives machine-readable output for every command. `review`, `profile` and `fidelity` are
described in [Profiling and fidelity](profile-and-fidelity.md), `remote` in
[Engines](engines.md).

## `check`

- Exit status: 0 when the file has no errors, 1 when it has an error or its check timed out,
  and 3 when the session could not check the file at all, so a script can fall back to
  `lake build`. That includes a session daemon that could not start, for example in a sandbox
  that forbids Unix sockets or mounts the session cache read-only (`LEANBOOST_SESSION_DIR` can
  name a writable directory instead); with `--json` such a file prints `"status": "unchecked"`
  and no `diagnostics`. With `--warning-as-error` a warning also exits 1, as
  `lean -DwarningAsError=true` does, so `check` can stand in for `lean` in a Makefile or CI.
- Information messages print too, such as the output of `#print axioms`.
- A check still running after 3 seconds prints what it is waiting on to stderr: a worker
  starting for new imports, a remote server being deployed or installing a toolchain, and a
  `still checking` line every 15 seconds without news. Standard output keeps only the result,
  so `--json` stays parseable.
- After an unknown identifier or constant, it suggests the closest names in the project's lemma
  index ([`leanboost-lemmas index`](lemmas.md)), or, if the name exists but is not imported, the
  module that declares it:
  ```
  Analysis/Section_5_1.lean:146:6: error: Unknown constant `Rat.Steady.co`
    did you mean `Chapter5.Rat.Steady.coe` (Analysis.Section_5_1)
  ```
- `check --fix` applies the edits Lean's own diagnostics spell out ([below](#apply-leans-fixes))
  and checks the file again. The edits stay only if the re-check shows no new problem; `check`
  then lists each fix and says the file changed on disk. Otherwise the file is put back as it
  was.
- `check --goals` also shows the goal at a `sorry`, and at a failed tactic whose message does not
  show it, right below the message: up to three a file, long ones without their first hypotheses.
- If the file imports a module of your project that is missing, older than its source, or
  built before you last switched commits (checkout, pull, rebase), the check runs `lake build`
  for it first. Lake rebuilds only what is out of date, so after a switch the first check of
  each file can take longer. When you check several files in one command, what they all need is built
  in one go first.
- The project's Lean options (`leanOptions`: `autoImplicit`, linters, ...) apply per library,
  as in the editor. Arguments a project passes to command-line builds only (`moreLeanArgs`,
  such as `-Dwarn.sorry=false`) do not, so `check` still reports every `sorry`. A
  `lakefile.lean` is evaluated by Lake once per change to it; if that fails, `check` says it
  is using Lean's defaults.

## `goals`, `try` and `try-many`

- `goals FILE LINE` prints the open goals at a line.
- `try FILE LINE TACTIC` runs a tactic at a line in a throwaway copy of the session. It prints
  `PROVED`, or the goals that remain, and the file is not changed.
- When Lean suggests a replacement, `try` and `try-many` print it below the successful tactic.
  For example, `leanboost-session try Foo.lean add_swap 'exact?'` can show
  `exact Nat.add_comm a b`. With `--json`, look for `Try this:` or `Try these:` in the tactic's diagnostics.
- A tactic may call the theorem it is proving, as in `exact foo n`. `PROVED` then means that the step fits, with a
  note under it: whether the recursion ends shows only when you `check` the file.
- `try-many FILE LINE T1 T2 ...` runs several candidate tactics in parallel against the same
  proof state. It stops the others as soon as one closes all goals; `--all` runs every
  candidate. `--parallel` sets how many run at once (default 4, at most 8) and `--timeout`
  the limit per tactic (default 10 s).
- `FILE THEOREM` works in place of `FILE LINE` in all three, and still means the same proof after an edit
  moved every line: `goals Foo.lean add_swap`, `try-many Foo.lean add_swap "simp" "omega"`. It is the
  proof's first `sorry`, else its first error, else its first tactic; the output says which, and lists the
  other `sorry`s. `--sorry 2` takes the second one.
  - The name can leave out its namespaces. If two declarations fit, both are listed and nothing runs.
  - The name is looked up in the file's text, so it works while the file, or the statement itself, has
    errors. A theorem an attribute generates (`foo_assoc` of `@[reassoc]`) gives the one it is written on.
  - `sorry` as the name is the only `sorry` of the file, for an `example` or an unnamed instance.
- `try-many --stream` prints each tactic's result as soon as it finishes, with when it finished
  (`@12 ms` from the start of the batch), and the summary at the end. With `--json` it prints a
  `{"event": "start", "goals_before": ...}` line, one `{"event": "result", "t_ms": ...}` line per
  tactic, then the full result. Results stream with the `local` engine; the `remote` and
  `firecracker` engines send them all when the batch ends.

## `refute`: is the goal true at all?

`refute FILE PLACE` looks for values of the variables that satisfy the hypotheses and make the goal false. It takes the
same places as `goals`, runs in the warm session and usually answers in well under a second:

```text
$ leanboost refute Foo.lean add_step
# Foo.lean:4:2 in add_step, sorry 1 of 1 (10 ms)
⊢ step s (a + b) = step s a + step s b
FALSE at s = 2, a = 1, b = 1 (checked by Lean)
```

`try-many` asks it when no tactic makes progress, and prints what it finds (`--no-refute` turns that off).

- **`FALSE ... (checked by Lean)`**: the kernel accepted a proof that the statement fails at these values, with the
  usual axioms only. `FALSE, it seems` means that the search found the values and Lean could not confirm them.
- **`NOT ENOUGH`**: the goal fails if a term that could not be read, such as `Real.exp x`, may be any number, or if a
  hypothesis that could not be read is left out. The goal may still be true, but `omega` and `linarith` will not prove
  it without another fact. The answer names those terms and hypotheses.
- **`NO COUNTEREXAMPLE`**: nothing found, which does not prove the goal. For natural numbers it says up to which number
  every value was tried, when it could compute the goal at all of them.
- **`NO VALUES`**: nothing that was tried satisfies the hypotheses. They may contradict each other.
- A hypothesis that `omega` and `linarith` may not see, such as `h : j.le i` or `h : Big n`, is shown as the relation it
  stands for. If one of them closes the goal once that is spelled out, the answer has the tactic.

It reads arithmetic over `Nat`, `Int`, `Rat`, `Real`, `Bool` and `Prop`, with bounded quantifiers, and tries simple
functions for a function variable. Functions of the file are compiled and run on small values. Numbers too large to
write down, such as `2 ^ (48 * (2 ^ m) ^ 4)`, are compared by their exponents. It tries small numbers, those around the
numbers of the statement and the solutions of its equations, and then walks downhill towards a counterexample, which
finds gaps about 1/1000 wide between them. `Real.exp`, `Real.log`, `Real.sin` and `Real.cos` can be any number to it. It
does not look for lists, sets or other structures. `--budget` sets the seconds to search (1.5). The exit code is
1 when the goal is false.

A function of the file that does not end, or needs too much memory, stops the search, though it only gets values up to
100,000. On macOS, where requests run in the warm worker itself, the worker then has to start again, so there the search
after a failed `try-many` does not run functions of the file. `leanboost refute` does.

## Dry-run overlays (`--content` and `--edits`)

`check`, `goals`, `try`, `try-many`, `review`, `profile` and `fidelity` accept a candidate file or patch
in memory without touching the target file on disk:

```sh
leanboost-session check MyProject/Foo.lean --content /tmp/candidate.lean
leanboost-session check MyProject/Foo.lean --edits /tmp/patch.json
leanboost-session goals MyProject/Foo.lean 42 --edits /tmp/patch.json
leanboost-session fidelity MyProject/Foo.lean --baseline base.json --edits /tmp/patch.json
```

Pass `-` to read `--content` or `--edits` from stdin. Because overlays come from a file or stdin
rather than an inline CLI string, multi-line Lean code needs no shell escaping.

- `--content PATH` evaluates `PATH` (or stdin) in place of `FILE`. The path of `FILE` determines
  the project root, module name and `leanOptions`. Only `review` needs `FILE` to exist on disk
  for this option, since it uses that file as the baseline.
- `--edits PATH` reads JSON search/replace edits and applies them sequentially in memory to
  `FILE`'s text on disk. Both `{"edits": [{"file": "...", "old": "...", "new": "..."}]}` and a
  bare JSON array `[...]` are accepted; `"file"` is optional, and every `"old"` must be
  non-empty and match uniquely at its step.
- Overlays apply to one target file. Passing multiple files to `check` with an overlay, or an
  edit whose `"file"` names another file, exits 2 (cross-file edits that change an imported
  module still need to be written and built on disk so Lean can load its `.olean`).
- `check --fix` is rejected with an overlay (exit 2), and `LEANBOOST_CHECK_FIX=1` is ignored so
  dry-run checks never edit disk.
- `profile` and `fidelity` can save their JSON reports to a separate path with `--save`.
- From Python or the daemon JSON-RPC socket, pass `text="..."` to `check`, `goals`, `try_tactic`
  (`try`), `try_many`, `profile`, `interface` or `statement_key`. Supply `file_path` when passing
  `text` to `statement_key`. For clients that connect directly to the socket, a `ping` reply with
  `"overlays": true` indicates that the daemon accepts `text`.
- A worker caches up to three recent versions per file. Once it has cached the saved version,
  it reserves a slot for it so speculative candidates can keep sharing its prefix checkpoints.
  Changes to imports can use a different worker.

## `native`

`leanboost-session native` builds Mathlib's tactics as native code once per Mathlib version
(`lake build Mathlib:shared`: about 2 minutes on 16 cores and 210 MB of libraries). Workers
started afterwards load them; each worker then holds about 50 MB more memory. Until then,
`check` says so once when it starts a worker that imports Mathlib.

Native code speeds up Mathlib's own tactics (`norm_num`, `positivity`, `linarith`, simp
extensions), not Lean's elaborator, which is compiled already. Every new worker starts faster,
which matters whenever a file's imports change.

## The daemon

- The first command starts a background daemon for the project. It keeps workers warm for up
  to two sets of imports, and stops after 15 idle minutes.
- A daemon started by other leanboost code, before an upgrade or a branch switch, is stopped
  and replaced.
- `status` lists the warm workers; `stop` stops the daemon.
- The first check of a file starts a worker for its imports, which takes a few seconds with
  Mathlib. Later checks of files with the same imports reuse it.
- Checks of different files run at the same time. A request that finds every worker for its
  imports busy waits for one, and the daemon starts another worker for those imports, up to
  four (`LEANBOOST_REPLICAS`), if the memory budget has room. The request takes whichever
  worker is free first.
- A file goes back to the worker that checked it last, which keeps its checkpoints, so a check
  after an edit elaborates only what changed. Each worker keeps checkpoints for its last 16
  files (`LEANBOOST_MAX_FILES`). If that worker is busy with another file, the check waits for
  it, for at most as long as the file's last full check took. After that it moves to another
  worker for the same imports and elaborates in full there once. A free worker goes first to
  checks of its own files.

### Sandboxes and managed daemons

If the agent's sandbox does not allow background processes, start the daemon outside the
sandbox, and set `LEANBOOST_SESSION_DIR` in the agent's environment to the same directory:

```sh
leanboost-session serve --root . --session-dir /tmp/leanboost-myproject --idle 0 &
```

`check --no-start` then uses only that daemon, and exits 3 if it is not running.
`LEANBOOST_SESSION_NO_START=1` makes every command reuse the running daemon and never stop,
replace or start one. In either mode, an overlay request exits 3 if the running daemon lacks
overlay support.

## The first run

On first use, leanboost compiles the packaged Lean and C sources against the installed Lean
toolchain. The worker build can run offline. It needs no separate Lean REPL checkout or build.
The result is cached under `~/.cache/leanboost/bin` and shared across projects using the same
toolchain and worker sources. If several clients start together, one builds and the others wait.

Earlier versions used `LEANBOOST_REPL_DIR`. It now has no effect. Project dependencies and
remote setup may still need network access.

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
