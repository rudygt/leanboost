# What to carry into the next proof search

See [What the proof index taught us](proof-search.md) for the graph search experiments,
what transferred between projects and the offline [rule ranking replay](rank_rules.py).

The [proof directory](../../docs/proof-directory.md) is the retrieval layer.
The [discovery loop](../../docs/profile-and-fidelity.md) tests edits and
compares their effects. Keep the two stages separately observable. A nearby
match, a candidate that elaborates and a better implementation are three
different observations.

## Use a directory with discovery

Build the directory first. Use a reviewed index of trusted repositories with
distinct project labels and a revision matching the input. The integrated
branch adds these opt-in commands.

```bash
export PYTHONPATH="$PWD/src"
python3 -m leanboost.knowledge "$db" "$project" "$revision" "$owner"
python3 -m leanboost.discover "$file" --output "$scratch" --log "$log" \
  --proposer-cmd "$proposer" --directory "$db" "$project" "$revision"
```

Set the paths and the command for your own proposer. The second command
runs that proposer and may use model quota. Use a new scratch path. Do not
publish the log, which may contain source, model responses and local paths.

The loop can show one different lemma name from another project on the
first attempt for a declaration. It ignores missing-premise matches and
restricts prompt text to ordinary Lean names. The index represents the
starting snapshot. A supplied revision is checked against the database,
not against the working tree. A stale snapshot can mislead. The hint is
optional and leaves every existing acceptance gate in place. The builtin
proposer has no use for a prompt. Omit the option for a control.

For each suggestion shown the log has a separate hint event. **Do not
automatically credit the hint for a later successful rewrite.** Only after
reviewing an actual attempt, use the site's number and full keys from that
event to record its final result. For example, with those fields in shell
variables and a unique trial ID, one rejected trial can be entered as follows.

```bash
python3 -m leanboost.knowledge "$db" "$project" "$revision" "$owner" \
  --record "$(python3 -c 'import json,sys
trial,site,key,recipe=sys.argv[1:]
print(json.dumps(dict(trial=trial,site=int(site),goal_key=key,recipe=recipe,outcome="rejected")))' \
  "$trial" "$site" "$key" "$recipe")"
```

Use `verified` for a confirmed application after the combined rebuild,
`rejected` for a failed attempt and `reverted` for a local success later
discarded. Include elapsed_ms if known. Only verified rows can carry
tokens_saved and heartbeats_saved. Negative numbers mean regressions.
Keep one consistent metric and toolchain per experiment. The ledger trusts
the reviewer's assessment. It rejects duplicate trial IDs and checks the
site and recipe against the current snapshot before recording. Earlier
observations survive replacement of a project's index.

For a new target, rank by (verified + 1) / (attempts + 2), then distinct
supporting modules. Exclude the target project from donor selection and
trial counts. The frequency is an experimental ordering heuristic. It is
not an estimate of causal benefit. A meaningful evaluation also needs
controls, failed trials and an untouched test set. When benchmarking proof
creation, hide the target solution before extraction or supply a separately
constructed goal. An index of completed target proofs is suitable for
refactoring experiments only.

## Measured examples

[FLTspeedrun #109](https://github.com/AndrewVSutherland2/FLTspeedrun/pull/109)
reduced 545,829 to 543,070 source tokens in local checks. The final five
pairs contributed **365** of the 2,759 tokens. The [checkpoint ledger](rounds.json)
covers 720 completed tests and 114 kept edits from a starting score of
543,435. Earlier reductions combined other methods and are outside that
ledger. Two active workers each used a separate warm Lean backend. There
was no plain-Lean control for these sessions.

| Modules | Saved | Cumulative score |
|---|---:|---:|
| M40, M151 | 143 | 543,292 |
| M31, Sweep | 99 | 543,193 |
| M205, Tile | 56 | 543,137 |
| M41, WittScale | 20 | 543,117 |
| M38, Construction | 47 | 543,070 |

The mixed pairs requested Neon XHigh and Sonnet 5.6 Medium. Claude Code
switched to 5.5 before testing Tile. Antigravity returned success despite
a command denial. The first mixed run resumed twice and saved 48 tokens on
M205. The next stopped after a third denial and saved zero on M41. These
are different modules with different active times. Record the actual model,
attempts and terminal reason, not just the requested model or exit code.

## Selection after profiling

On Zeta23.ThmD.PsiC at Anthropic formal-math revision
`6bb031d7ecd6f25331359cd20e5d4333f389da9b`, a 12-minute Sonnet 5.5
Medium pass reduced 7,443 tokens to 6,216 but raised raw heartbeats from
64,960,075 to 88,186,186. Recombine four measured versions of each of the
25 proof bodies. At a given token saving, retain the least expensive
combination. Require a predicted heartbeat drop of at least one percent.

```bash
python3 experiments/discovery-results/select_variants.py
python3 -m unittest discover -s experiments/discovery-results
python3 -m unittest discover -s experiments/discover-memory/rulebook
PYTHONPATH=src python3 -m unittest discover -s tests -p test_knowledge.py
```

The [per-body data](psi.json) records [source tokens, raw heartbeats] for
control, raw, less automation and more direct inequalities. The offline
selector reproduces the original 25 decisions. It predicts 1,156 tokens
saved and 1,274,441 fewer heartbeats. **The measured combined result**
was 6,287 tokens and 63,720,271 heartbeats. The strict comparison passed
on 28 public declarations. Cost is not perfectly additive. Always measure
the combined file. A control on three retrieved sites saved 12 tokens by
omitting explicit types with either lemma head. The graph substitution
alone saved zero.

## Worker practice

- Start from the last verified snapshot. Pin inputs and keep a separate
  source overlay, deadline and append-only attempt log per worker. Avoid
  assigning the same module twice. Use a warm session with a memory limit
  and capture time blocked on the checker separately from model time.
- Prioritize repeated structure. Fill constructor fields directly in
  `refine`, merge redundant rewrites, try inference for unused arguments,
  look up a packaged lemma and test whether a smaller simp set suffices.
  Replacing a long dotted name need not reduce lexical tokens.
- Match on typed local structure and available evidence. Separate exact
  statement lookup from syntax heuristics, [historical review patterns](../discover-memory/rulebook/README.md)
  and algebraic fingerprints. Use each to generate candidates. Lean
  decides whether the actual instantiation works. See the separate
  [feat/algebra-key](https://github.com/rudygt/leanboost/tree/feat/algebra-key) branch for algebraic lookup.
- Screen the edited theorem, snapshot every passing improvement and keep
  failure reasons. A prefix check can miss a downstream change in the
  inferred value of a definition. Rebuild all affected callers, compare
  statements, definitions, attributes, diagnostics and axioms, and replay
  the combined patch on clean inputs before promoting the baseline.
- Treat removed helper declarations as an explicit review decision.
  Restore the original public signature when an edit silently adds an
  assumption. Keep changes to API and proof bodies in separate batches.
- Use the [LeanMR replay](../stream-replay/PLANNING.md) to compare scheduling
  policies. It is historical simulation. See the [lean-zip replay](../zip-replay/README.md)
  for paired live checks, including first-use and session costs.
