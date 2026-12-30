# Riemann-8K as a source of LeanBoost search ideas

The first experiment I would run is a small trial of a different proof strategy for declarations containing `calc`. A generic search for single-use local facts looks less promising. The [target list](calc-targets.csv) has 41 candidate blocks in 33 FLT declarations.

## Evidence

I read the [Riemann-8K-SFT release](https://huggingface.co/datasets/WaltonFuture/Riemann-8K-SFT/tree/847019cf6c9fa077fb42225fb71547b48bc4b92c) as data, discarded teacher reasoning, and scored final Lean answers with the FLT source lexer. The [authors](https://github.com/waltonfuture/Riemann-8K) verified the proofs in their own environment. This analysis did not run the proofs again. A token count here estimates replacement size. The FLT vocabulary, fidelity, warning, elaboration and heartbeat gates still apply independently.

I grouped the 8,058 rows by exact user prompt and task. Of 3,976 whole-proof prompts, 1,945 had multiple solutions. For 1,779 the lengths differed. In those unequal groups the median spread from shortest to longest was 34 FLT tokens, or 26.3% of the longer solution. Among all 1,945 groups, 1,120 had a gap of at least 20 tokens and 689 had a gap of at least 50. The extreme pair in groups with three or more answers favors large gaps. Each prompt counts only once.

**Can the starting proof tell us where to look?** For the 1,756 whole-proof prompts with exactly two answers, treat each answer in turn as the starting proof. Count how often the other answer saves at least 20 tokens. For each starting proof with a feature, find answers without it from other prompts within 5% of its length (at least one token either way), require at least ten such controls and average their hit rates. The orientations share prompts and controls can be reused. These are exploratory associations. A 52.5% rate here does not imply a 52.5% chance that an agent will improve an FLT proof.

| Feature | Eligible starting answers | Other answer saves ≥20 | Matched comparison |
|---|---:|---:|---:|
| `calc` | 769 | 52.5% | 40.1% |
| `change` | 418 | 43.3% | 37.7% |
| `have` | 1,393 | 31.1% | 33.5% |
| Approximate single-use `have` | 1,327 | 32.4% | 38.2% |

There were only eight eligible hinted `calc` starts with enough controls. Two had a ≥20-token saving in the alternative. That small comparison gives no independent confirmation. The whole-proof result is conditioned on two solutions already being available. Subject area and tactic choice can confound it.

## Concrete interventions

1. **Give a precise alternative route.** In 46 unequal groups, only the longer answer used `calc` and only the shorter used a same-line `simpa … using`. The reverse occurred seven times. This comparison tests presence anywhere in each answer. It does not establish a direct substitution. In one 53-to-25-token example, the shorter proof transports a matrix entry equality through a map with `congrArg`, then simplifies the result. For equalities, ask if a map can transport an existing equality directly. For inequalities, ask whether monotonicity and transitivity can remove the need to restate intermediate bounds.
2. **Change the task on retry.** After a failure, keep the prefix through the last valid tactic, fetch the goal and local context with LeanBoost, and ask for just the continuation. If the obstruction is an intermediate bound, ask for a helper fact, its proof and how to finish. Riemann-8K includes 263 continuation exercises and 21 intermediate-lemma exercises. Its eight repair exercises are too few to identify a general repair policy. Recheck the whole reconstructed declaration before keeping it.
3. **Measure retrieval.** Across 374 identical source contexts present in both whole and hinted tasks, the median hinted solution was shorter in 190, longer in 154, and tied in 30. The median paired advantage was only 0.75 token. Try a few goal-matched index results on failure. Measure accepted improvements against a retry without hints. The data do not isolate the effect of hinting.

## FLT pilot

The [scan](calc-targets.csv) covers line-leading `calc` inside a restricted set of top-level `_root_` lemmas and theorems with a `:= by` body. It is not a full Lean parser. Locations refer to the PR 98 source snapshot. Resolve declarations by name in newer files. The two active modules have only three matching blocks, two in `Map.Match.socketCharge_sparse` and one in `Real.Span.cap`. Broaden to the other modules for the experiment.

For each eligible theorem, compare ordinary discovery against one explicit alternative-strategy prompt, starting from independent clones of the same proof. Randomize order. Match model, effort, context, attempts, backend and maximum time. Record failures as zero. Use fresh Lean verification, official contest savings per model hour, and heartbeat regressions. Use a second matched set of similarly sized declarations without `calc` to test target selection separately. No live agent instructions were changed.

## Reproduce

From the LeanBoost repository root, with the local public dataset and PR 98 checkout available, run

```bash
data=build/flt-duplicates/status-96/entry96
python3 -B experiments/riemann8k/mine.py build/riemann8k/rows.jsonl \
  --judge "$data/judge" --flt "$data/proof-tokens" --out build/riemann8k/report
```

The script records the pinned dataset URL. The report directory contains row IDs, pair gaps, feature counts, matched comparisons and FLT leads. The raw download stays under the local build directory.
