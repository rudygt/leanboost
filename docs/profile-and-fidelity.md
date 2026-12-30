# Profiling and fidelity

When optimizing slow proofs or simplifying verbose ones, you need both a fast deterministic
yardstick and a strict check that statements, definitions, and axioms did not drift.

## Review a proof rewrite

```sh
leanboost review MyProject/Foo.lean
leanboost review MyProject/Foo.lean --base main --require-simpler
leanboost review MyProject/Foo.lean --content /tmp/candidate.lean
leanboost review MyProject/Foo.lean --edits /tmp/patch.json --json
```

By default, `review` compares the working file with the same path at Git `HEAD`. Use
`--base REV` to choose another revision. With [an overlay](sessions.md#dry-run-overlays---content-and---edits),
the file on disk becomes the baseline and the overlay is the candidate. This works outside Git
and accepts `-` for stdin. The command leaves the source file and Git index untouched.

Both versions must elaborate. The review runs the fidelity checks below with
`--strict-binder-names` and `--forbid-added-public`, then reports the change in tactics,
tokens, heartbeats and warnings. Use `--require-simpler` to require the profile's
`pareto-simpler` verdict as well. A shorter proof of a different theorem still fails.

| Exit | JSON `status` | Meaning |
| --- | --- | --- |
| 0 | `passed` | The candidate passes the requested checks. |
| 1 | `failed` | The candidate has Lean errors, fails fidelity or misses a required improvement. |
| 2 | `invalid` | Check the file, revision, overlay or changed import header. |
| 3 | `unchecked` | The baseline failed to elaborate or the session could not complete the review. |

Use this on **one trusted file** with unchanged imports and module header. Both versions use
the current toolchain, project options and dependencies. Lean can run code during elaboration,
and the session can build missing or stale imports. A pass permits existing `sorryAx`
dependencies and changes to private helper lemmas under the rules below. Build the project
with Lake to check downstream files or changes across modules.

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
- no declaration gained new axioms, and `sorryAx` appears only where the baseline had it. A `module` file
  imports theorems without their proofs; from Lean 4.38 on, `fidelity` asks `lake collect-axioms` for the axioms
  of those. One whose proof cannot be loaded is listed as `unresolved import <name>`, so using it is refused;
- every `example` is still there with the same statement, and uses `sorry` only where the baseline did.
  Statements are compared as written. New examples may be added.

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
- **Rules per proof (simplification runs):** the per-step rule of a mode judges each edit on its
  own. These options judge it in the context of the proof:
  - `--hb-budget proof`: an edit may raise heartbeats only while the proof's running heartbeat
    change over its accepted edits stays at or below zero. A good edit that costs a little is
    kept if earlier edits to the same proof paid for it, while a run of edits that slows the
    proof down is not.
  - `--min-token-cut N`: each accepted edit must remove at least `N` tokens.
  - `--max-accepts-per-target N` (default `2`): retire a proof after `N` accepted edits.
    Proofs with fewer accepted edits are tried first.
  - `--min-hb-effect F` (default `0.01`): an edit that changes only heartbeats, with tactics and
    tokens unchanged, must save at least the share `F` of the proof's heartbeats. In `pareto`
    mode any drop is accepted otherwise, including noise such as replacing `unfold` with `delta`
    to save 161 heartbeats of a 100,000-heartbeat proof. `0` turns it off.

  On one project, replaying 56 accepted edits against a human review of each changed proof,
  `--hb-budget proof --min-token-cut 3` would have raised the share of changed proofs that
  survived review from 62% to 81%. That was a replay, so a proposer under these rules might
  have proposed something else.
- **Proposer contract (`--proposer-cmd`):** receives a `TargetContext` JSON object on stdin
  (`mode`, `target_decl`, `start_line`, `end_line`, `target_source`, `file_header`,
  `target_metrics`, `best_totals`, `recent_attempts` with prior Lean errors/violations, `rules`
  with everything the verdict depends on, and a ready-to-use `prompt`). The prompt states the rule
  an edit has to meet. In the `simplify` and `pareto` modes it also says what reviewers turned down
  although it passed: of 119 changed proofs in one project, 47 were dropped, nearly all as golf, the
  same argument in other words, a trivial edit, or explicit terms in place of `linarith` or `ring`. Stdout may be raw/fenced replacement Lean code for the target command, or JSON
  `{"replacement": "...", "note": "..."}` (or `{"full_text": "..."}`). An empty answer, an empty
  `replacement`, or the target returned unchanged is a decline: the proof is retired and the
  loop moves on, instead of retrying it. A proposer that exits
  non-zero is a proposer error, not a rejected edit: after `--max-proposer-errors` errors in a
  row (default `3`) the run stops and exits with status 3, so an outage such as running out of
  quota does not use up the targets. The log records each accepted edit's original and
  replacement text.
- **An agent as proposer:** [`examples/discover_codex.sh`](../examples/discover_codex.sh) runs the Codex
  CLI in a read-only sandbox. Its only Lean is [`examples/discover_mcp.py`](../examples/discover_mcp.py),
  an MCP server on the loop's own session: `evaluate_candidate` (the loop's verdict, and the goal at each
  error), `goals`, `try_tactics` and, after `leanboost-lemmas index`, `lookup_lemma`. Name the tools as
  steps of the workflow in the prompt: as a list of what is available, `goals` was called 3 times for 33 proofs
  and `try_tactics` never; as steps, 95 and 75 times for 18 proofs (at a higher reasoning effort, too).
  In your own proposer, `leanboost.discover.judge_candidate` gives the loop's verdict on two profiles.
- **Safety:** edits are reverted immediately on compile error, objective failure, or fidelity
  violation against the immutable baseline interface. Use `--output` to leave the source file
  untouched, and `--cold-verify N` to confirm real wall-clock speedups with `N` cold
  `lake env lean` trials.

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

## Measured optimizations

Real before/after runs verified with `leanboost-session fidelity` (`0` violations) and
3-trial median cold `lake env lean` on one Linux machine:

| File (domain) | Mode | Cold `lake env lean` | Heartbeats | Complexity delta | Fidelity |
|---|---|---|---|---|---|
| `PFR/BoundingMutual.lean` (info theory) | `speed` | 7.45 s → 3.12 s (**2.38×**) | 69.8M → 47.8M | — | PASS (4/4) |
| `PFR/MoreRuzsaDist.lean` (info theory) | `speed` | 13.76 s → 8.11 s (**1.70×**) | -48.8M on hotspot | — | PASS (54/54) |
| `PFR/MoreRuzsaDist.lean` (`multidist_ruzsa_IV`) | `simplify` | — | 37.4M → 29.9M (-20%) | **-119 tac (-49%)**, -814 tok, -101 lines | PASS (54/54) |
| `arXiv:2407.14091` `TechnicalInequality.lean` (combinatorics) | `speed`+`simplify` | 6.50 s → 2.05 s (**3.18×**) | 174.3M → 58.1M (**3.00×**) | **-149 tac (-26%)**, -2,939 tok, -187 lines | PASS (21/21) |
| `arXiv:2603.09735` `CentralizedMWF.lean` (matrix linalg) | `speed`+`simplify` | 2.65 s → 2.22 s (**1.20×**) | 64.5M → 48.8M (top hotspots 4.6–8.5×) | **-26 tac**, -449 tok, -45 lines | PASS (210/210) |
| `arXiv:2603.01463` `Checker.lean` (PL metatheory) | `simplify` | 2.36 s → 2.36 s (import-bound) | -1.25M (edited lemmas 7–10.7×) | **-116 tac** (-50% to -87% on targets), -65 lines | PASS (781/781) |
