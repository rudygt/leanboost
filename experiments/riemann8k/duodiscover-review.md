# What to borrow from DuoDiscover for LeanBoost

The first experiment I would run is to pass one successful proof idea to other workers facing the same proof shape. Keep the existing acceptance checks and target order fixed for the comparison.

## What is already here

[DuoDiscover §§2.2–2.4](https://arxiv.org/pdf/2610.17184#page=3) lets each worker choose a region and build a cheap way to rank edits there. The coordinator repeatedly tests those rankings against expensive results, shares confirmed work and redistributes effort. In [Tables 4–5](https://arxiv.org/pdf/2610.17184#page=10), removing transfer caused the largest loss among individual coordination actions on repositories. On kernels, removing combination cost the most. These experiments optimized runtime. Their effect sizes do not predict Lean proof savings.

| Component | LeanBoost and the FLT expedition |
|---|---|
| Search | At `feat/discover-loop` commit `d08e81c`, `src/leanboost/discover.py` ranks simplification targets by tactics, syntax tokens and heartbeats, and supports reordering by prior wins. The [Haiku wrapper](../flt-discover/README.md) supplies one exclusive target at a time without those win counts. |
| Measurement | The FLT lexer measures source tokens directly. The warm Lean check tests elaboration, warnings, simplicity, heartbeat limits and interface preservation. The wrapper caches profiles even on requests for a fresh profile. Verify the combined result independently. |
| Fidelity | LeanBoost checks the public interface and axioms. DuoDiscover asks whether a cheap score still orders candidate edits correctly. A learned rule about which proof to try is a separate prediction to evaluate on held-out attempts. |
| Coordination | Claims prevent concurrent edits to the same declaration. A collector reconstructs the combined source. There is no channel in the four worker tools for a lesson learned by another lane. |

## A transfer we can test

In the coordinator run `discovery-98a` through 15:09 UTC on 2026-12-28, 126 proposals had verdicts. The 20 warm acceptances across 14 proofs saved 65 contest tokens. Seven acceptances on a second or third try contributed 24 of those tokens. Attempt numbers reset after a win. These are counts from a partial run and do not estimate the causal value of retrying.

One second try by worker 07 on `Nat.wittW.slot_teich_mul` saved 11 contest tokens. Its diff in `live/haiku-07/proposals/0012.diff` contains the following change.

```diff
-  change (Nat.wittW.ofFull F p.teichmuller r * _).coeff _ = _
-  simp [← map_mul, this]
+  simp [Nat.wittW.teich, ← map_mul, this]
```

**Brief to test** — When `change` exposes a definition for the following `simp`, try simplifying directly with that definition added to the existing simp set. Check the original goal first. If the step selects a specific normal form or disambiguates a coercion, it may be necessary.

[The scan](change-simp.csv) found 50 other occurrences in 45 declarations across 28 modules at FLT commit `8d17d62`. Six occurrences were in `SoupFast`. The scanner looks for consecutive, equally indented lines in top-level `_root_` lemmas or theorems with `:= by`. It excludes `change … at …` and the seed theorem. The token column measures just the original `change` line. The scan does not establish that the lines can be removed. Resolve by name and recheck the pattern on the latest base.

Regenerate from a checkout containing `judge` and `proof-tokens` with

```bash
python3 -B experiments/riemann8k/change_simp.py build/flt-duplicates/status-96/entry96 > experiments/riemann8k/change-simp.csv
```

## Test one decision at a time

1. **Transfer.** Start two clean copies of each eligible declaration. Randomize which runs first. Give only one copy the brief. Use the same model, effort, context, backend, attempts and time limit, with no cross-arm history. Measure the difference in fresh-verified FLT tokens saved per model hour, counting failures as zero. Report model cost, Lean wait time, heartbeat changes and combined patch savings for each arm. Count a declaration once even when it contains two matches.
2. **Target choice.** Separately test the [Riemann-8K `calc` lead](README.md) against the current ranking under equal budgets on untouched modules. Track gains including misses. Keep some randomly chosen targets so we can detect when a once-useful preference stops helping. The Riemann data measure gaps between available proofs. Our outcome measures what a worker can find within budget.
3. **Consolidation.** If the first test succeeds, have the reviewer extract a short trigger, edit, counterexample and source diff from each promising win. Feed matching briefs into `next_target`. Retire ineffective advice based on held-out results. Reserve broader review for changes spanning declarations and verify the combined source in a fresh Lean environment.
