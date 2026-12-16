# Profiling and fidelity

When optimizing slow proofs or simplifying verbose ones, you need both a fast deterministic
yardstick and a strict check that statements, definitions, and axioms did not drift.

## Per-command profiling: `leanboost-session profile`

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
  anti-golf **`pareto-simpler`** verdict: the candidate must compile with no new warnings
  (each of its warnings must be one the baseline has in the same declaration; `new_warnings`
  lists any that are not),
  use strictly fewer tactics or syntax tokens (with neither increasing), and stay within
  `+5%` of baseline heartbeats. Packing tactics onto one line with `;` does not reduce
  `tactics` or `tokens`, and replacing explicit proofs with slow search tactics fails the
  heartbeat guard.

## Exact semantic fidelity: `leanboost-session fidelity`

```sh
leanboost-session fidelity MyProject/Foo.lean --save base_iface.json
leanboost-session fidelity MyProject/Foo.lean --baseline base_iface.json
```

`fidelity` extracts every non-auxiliary declaration's visibility, kind, universe parameters,
type hashes, non-theorem (`def`) body hash, attributes, reducibility, instance priority, and
transitive kernel axioms (as `#print axioms` reports them, also in `module` files), and verifies
against `--baseline` that:

- no public declaration was removed or changed kind or universe parameters;
- every public declaration's type is alpha-equivalent with the same binder info
  (`--strict-binder-names` also rejects binder renames);
- no non-theorem (`def`) body changed (private helper prefixes from `deriving DecidableEq`
  are normalized so comparisons remain invariant across scratch copies);
- every public declaration has the same attributes (`@[simp]`, `@[irreducible]`, ...), and the
  file's `attribute [...]` commands are unchanged. Attributes are compared as written, so moving
  one between `@[...]` and an `attribute` command counts as a change;
- every public declaration keeps its reducibility, whether it is an instance and with which
  priority, and whether it is a class, as Lean's environment records them. These catch changes
  no attribute shows: `abbrev` to `def`, `instance` to `def`, a new `(priority := ...)`;
- no private definition that both versions have changed its type or value, since public
  definitions that use it would mean something else. Private theorems' proofs may change;
- no declaration gained new axioms, and `sorryAx` appears only where the baseline had it.

A baseline that failed to elaborate, or that is not a `fidelity` snapshot, fails the check
(`baseline_invalid`), and `profile` never calls a candidate `pareto-simpler` than a baseline that
failed. `--save` and `--baseline` must name different files.

Adding or removing `private` helper lemmas passes; `--forbid-added-public` also rejects new
public declarations. Exit code is `0` on `PASS` and `1` on `FAIL`.

Both `profile` and `fidelity` also accept `--content` and `--edits`
([Dry-run overlays](sessions.md#dry-run-overlays---content-and---edits)) to evaluate a candidate
against `--baseline` without modifying the file on disk.

## Iterative optimization loop: `leanboost-discover`

`leanboost-discover` wraps `profile` and `fidelity` into an iterative propose → measure →
verify → keep/revert loop (workflow inspired by ideas in DuoDiscover, `arXiv:2610.17184`):

```sh
# Inspect auto-selected mode and top hotspot targets without editing
leanboost-discover --dry-run MyProject/Foo.lean

# Run an external LLM/agent proposer against a copy, with cold ground-truth verification
leanboost-discover MyProject/Foo.lean \
  --output MyProject/Foo.opt.lean \
  --mode auto \
  --proposer-cmd "python3 my_proposer.py" \
  --max-iters 15 \
  --cold-verify 3 \
  --log run.jsonl

# Zero-LLM built-in cleanup pass
leanboost-discover MyProject/Foo.lean --output MyProject/Foo.opt.lean --proposer builtin
```

- **Modes (`--mode`):**
  - `speed`: accepts edits that pass fidelity, add no warnings, and reduce heartbeats by at
    least `--min-hb-gain` (default `1%`).
  - `simplify`: accepts edits that pass fidelity and the `pareto-simpler` check.
  - `pareto`: requires non-regressing improvement across heartbeats, tactics, and tokens.
  - `auto` (default): chooses `speed` when the top 5 proof commands account for `≥ 30%` of
    total heartbeats (with `≥ 10M` total heartbeats), and `simplify` on flat-runtime files.
- **Proposer contract (`--proposer-cmd`):** receives a `TargetContext` JSON object on stdin
  (`mode`, `target_decl`, `start_line`, `end_line`, `target_source`, `file_header`,
  `target_metrics`, `best_totals`, `recent_attempts` with prior Lean errors/violations, a
  ready-to-use `prompt`, and `current_text`, the whole file with every accepted rewrite so far).
  Stdout may be raw/fenced replacement Lean code for the target command, or JSON
  `{"replacement": "...", "note": "..."}` (or `{"full_text": "..."}`).
- **Editing in place:** without `--output`, `leanboost-discover` edits FILE itself, once, at the
  end of the run: candidates are checked without writing them, so FILE keeps its original text
  while the run lasts. It is written only if some rewrite was accepted and FILE still holds what
  the run started from. If FILE changed meanwhile, your edit stays: the result goes to
  `FILE.discover` and the run fails, naming it. In a git checkout, `git diff` shows what the run
  kept. Use `--output COPY` to write the result to COPY instead, always.
- **Safety:** a candidate is rejected on a compile error, an objective failure, or a fidelity
  violation against the immutable baseline interface. Discover changes proofs only, so it
  also rejects a candidate that removes a private declaration or changes its kind, universe
  parameters or statement (`private_decl_removed`, `private_statement_changed`), which
  `fidelity` alone allows for private theorems. Use `--cold-verify N` to confirm real wall-clock
  speedups with `N` cold Lean trials (with the project's `leanOptions`); if they fail, the run
  fails, with `--json` too.

From Python:

```python
from pathlib import Path
from leanboost.discover import BuiltinProposer, PoolBackend, run_discover
from leanboost.session import FileSessionPool

with FileSessionPool(root=Path(".")) as pool:
    report = run_discover(
        Path("MyProject/Foo.lean"),
        PoolBackend(pool),
        BuiltinProposer(),  # or any callable (TargetContext) -> Proposal | str | None
        mode="auto",
        output_path=Path("MyProject/Foo.opt.lean"),
        max_iters=10,
    )
```
