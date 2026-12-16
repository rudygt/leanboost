# Empirical evidence: leanboost in a model's edit-and-check loop

This addendum records a measurement made on 11 December 2026: three Claude models, in four runs,
simplified proofs in six files of a real research library, and every rewrite they proposed was
checked twice, once with plain Lean and once with leanboost.

The loop that drove the models, `leanboost-discover`, is an experiment on the
[`feat/discover-pilot`][branch] branch and is not part of a release. It is the workload here, not
the subject: what this page measures is leanboost's checks against plain Lean's on the same edits.
The data and scripts are on that branch, in [`experiments/discover-pilot/`][data] (links here are to
commit `1896af8`). Every number below comes from [`evidence.py`][evidence] run on that data, except
those in [The gate](#the-gate), which come from [`recheck_interface.py`][recheck].

## Summary

The models made 120 attempts at shorter proofs. 78 of them produced a rewrite to check; in the
others the model declined or changed nothing. Checking those 78 one after another, as the models
produced them:

- **leanboost used one sixth of the CPU** of plain `lean`: 265 CPU-s against 1,700 CPU-s for the
  78 rewrites, and 2.6× less wall time (263 s against 687 s).
- **The first check of each file costs more with leanboost** in wall time (442 s against 211 s
  for 24 first checks), and slightly less CPU. Counting it, leanboost still used 3.1× less CPU and
  1.3× less wall time over the whole runs, and less memory at peak.
- **Both agreed on every verdict:** on all 78 rewrites, plain `lean` and leanboost agreed on
  whether the file compiled.
- **The gate held:** each of the 47 accepted rewrites of the first three runs, checked again
  afterwards with code that re-elaborates the whole file, keeps every statement, definition,
  attribute and axiom. The fourth run used the corrected gate.

## Setup

- **Code:** [google-deepmind/formal-papers](https://github.com/google-deepmind/formal-papers)
  at commit `7308d77` (Lean 4.36.0, Mathlib, built with Lake). Six `PaperLib` files of
  1,057–1,453 lines each, from number theory, probability, combinatorics and topology:
  `OddDyadicShift`, `ExponentialExit`, `Crosscut` (`SimpleGraph`), `PrimitiveCounting`,
  `NegativeDriftMoments` and `CrookedWalk`.
- **Task:** shorten proofs without changing any statement. For each file the loop picks the
  proofs with the most tactics. A model gets the whole file with the target proof cut out plus
  the target, and returns one replacement. The candidate is checked: it must compile with no new
  warnings, be simpler (fewer tactics or syntax tokens, neither going up, heartbeats within
  5%), and keep every statement, definition, attribute and axiom (`leanboost-session fidelity`).
  The edit is kept if it passes and reverted otherwise, and the model sees the errors on its
  next attempt. Five attempts per file, at most three on one proof, so 30 model calls per run.
- **Models:** Claude Opus 5.5 at medium effort, Claude Sonnet 5.5 at medium effort (twice, with
  two rules for declining), and Claude Haiku 5.5 at xhigh effort, called through Amazon Bedrock.
- **Machine:** one Linux worker, AMD Ryzen 7 PRO 8700GE (8 cores, 16 threads), 64 GB RAM, with
  a 14 GB memory cap on the run.

## How the checks were compared

Each run saved every candidate file it checked, in order. Afterwards the same sequence was checked
again in two ways on the same machine, with no other job running. The one exception is the last
minute of the Haiku run's leanboost replay, which overlapped the start of the gate recheck below
(three single-threaded jobs on the 16-thread machine).

- **Plain Lean** ([`replay_plain_lean.py`][replay-plain]): each candidate is a cold `lake env lean`
  run with the project's `leanOptions`, as an agent without leanboost would check it.
- **leanboost** ([`replay_leanboost.py`][replay-leanboost]): one new leanboost daemon per file. The
  original file is checked first, then each candidate in the order the model produced them.

Both record wall time, the CPU time of the whole process tree, and peak memory. Plain Lean and
leanboost agreed on whether every candidate compiled (0 disagreements).

## Results

### Checking a candidate

78 rewrites over the four runs, each checked after the ones before it:

| | Plain `lean` | leanboost | Ratio |
|---|---|---|---|
| Wall time, all 78 | 687 s | 263 s | 2.6× |
| CPU time, all 78 | 1,700 CPU-s | 265 CPU-s | 6.4× |
| Median wall time per rewrite, by run | 9.3 s, 9.5 s, 7.5 s, 9.2 s | 4.6 s, 1.1 s, 2.8 s, 3.0 s | |
| Peak memory, by run | 2,058, 2,052, 2,047, 2,047 MiB | 1,742, 1,871, 2,033, 2,016 MiB | |

Plain `lean` elaborates on several threads, so its CPU time is about 2.5× its wall time. leanboost
checks on one thread and reuses every command the edit did not touch, so its CPU time and wall time
are about equal, and small.

### The first check of each file

Before the first rewrite, each file is checked once as it is: 24 checks, one per file and run.

| | Plain `lean` | leanboost |
|---|---|---|
| Wall time | 211 s | 442 s |
| CPU time | 529 CPU-s | 445 CPU-s |

leanboost's first check takes about twice as long in wall time: it elaborates on one thread and
keeps a checkpoint after every command. Each later rewrite then saves about 5 s of wall time, so
leanboost is ahead in wall time from the second or third rewrite of a file, and ahead in CPU time
from the first check.

### The three models

Each run had 30 model calls, five attempts per file.

| | Opus 5.5, medium | Sonnet 5.5, medium | Haiku 5.5, xhigh | Sonnet 5.5, medium, again |
|---|---|---|---|---|
| May decline | any attempt | any attempt | from the 3rd at a proof | from the 3rd at a proof |
| Accepted rewrites | 24 | 10 | 13 | 10 |
| Declined, or returned no rewrite | 1 | 18 | 6 | 6 |
| Returned the proof unchanged | 0 | 2 | 1 | 8 |
| Net tactics | −184 | −147 | −177 | −63 |
| Net syntax tokens | −1,749 | −1,781 | −1,925 | −837 |
| Net lines | −113 | −104 | −90 | −31 |
| Net heartbeats | −38.8M | −98.3M | −176.3M | −89.6M |
| Model spend | $12.29 | $3.10 | $0.94 | $3.39 |
| Model time, 30 calls | 35 min | 3.6 min | 99 min | 12 min |
| Output tokens | 287K | 36K | 1.67M | 161K |

The fourth run repeated the second with one change: Sonnet could decline only from its third attempt
at a proof. It declined less, but returned the proof unchanged more often, and its extra attempts
failed to compile or were not simpler. Model spend is computed from the tokens each call used, at
Anthropic's list prices per million tokens (cache writes and reads at their own rates), which the
proposer's `--price-*` options hold.

## What the numbers mean

- **The saving is in CPU.** An agent checks a rewrite, reads the result, and edits again. With
  leanboost each of those checks took a sixth of the CPU of a cold `lean` run. On a machine that
  runs several agents, or a large search, that is the resource they share.
- **The model's time can dominate the wall clock.** Haiku at xhigh effort thought for 99 minutes
  in total, against 70 s of leanboost checks. With Sonnet at medium effort the model took 3.6
  minutes, and the checks are a large share of the loop. The faster the model, the more the
  checks matter.
- **The gate matters as much as the speed.** A rewrite that compiles is not enough: during these
  runs the models proposed rewrites that compile but are not simpler, which the gate rejected,
  and a rewrite can change a statement or add an axiom. Checking the interface after every edit
  is what made it safe to keep the edits automatically.

## The gate

The runs kept an edit only if `leanboost-session fidelity` found no change to any statement,
definition, attribute or axiom. Reviewing that gate afterwards found a bug in the version used for
the second and third runs: after a proof edit that adds internal constants (an `omega` or `grind`
proof's `_proof_N` lemmas, a `native_decide` axiom), the reused later states lack them, and axioms
reached through them went missing. It was fixed in leanboost 0.5.1, together with four changes the
gate did not see (`abbrev` to `def`, `instance` to `def`, an instance's priority, a private
definition's value).

All 47 accepted rewrites were then checked again (`recheck_interface.py`): once with code that
re-elaborates the whole file after every edit, and once with 0.5.1. No rewrite fails the gate, and
the two interfaces are identical on all 47. With 0.5.1, the 29 rewrites that keep their internal
constants took 0.5–1 s each instead of 5–13 s; the 18 that change them take as long as before. In
total the interface checks took 159 s instead of 338 s. The recheck ran its three runs in parallel,
each code version under the same load.

A later review of the loop found that the gate allowed a private theorem's statement to change, or a
private declaration to be removed: `fidelity` guards the public interface, and a private theorem
cannot change what a public statement means. The loop now also requires every private declaration to
stay with its statement. That rule was not in place for these runs. Checked afterwards, none of the
47 accepted rewrites of the first three runs removed or changed any of the 156 private declarations
in the six files, and the fourth run's accepted diffs change only proof lines.

## Limits

- One machine and one trial per check. Each file's first check was repeated in all four runs:
  plain `lean` took 52.0–53.3 s in total, leanboost 109.2–112.8 s, so run-to-run variation is
  a few percent, far below the ratios above.
- Every candidate edits one proof. That is leanboost's best case: it reuses every command
  before the edit and every command after it whose statement did not change. An edit to a
  statement, or to a definition other commands unfold, reuses less.
- leanboost's first check of a file is slower than a plain `lean` run: it elaborates on one
  thread and records a checkpoint after every command. It pays off from the second check on.
- Plain `lean` was run cold each time, as an agent's shell command would run it. An editor
  with a Lean server also keeps elaborated state, but it is not a tool an agent calls.
- The models' results come from one run each, on six files. They show what the loop did on
  this library, not a ranking of the models.

## Reproducing

The scripts and the loop are on the [`feat/discover-pilot`][branch] branch; run these from a
checkout of it. The runs need a built formal-papers checkout and AWS credentials with Bedrock
access; the replays need only the checkout and the saved candidates, which are in
[`experiments/discover-pilot/`][data].

```sh
# a run (calls the model; the budget is in US dollars). --proposer-args picks the model, for
# example "--client runtime --model us.anthropic.claude-sonnet-5-5 --effort medium" plus its prices
python3 experiments/discover-pilot/discover_pilot.py --project ~/formal-papers \
  --run runs/pilot-2 --budget-usd 10 --max-iters 5 --proposer-args "..." FILES...

# the two replays of a finished run
python3 experiments/discover-pilot/replay_plain_lean.py --project ~/formal-papers --run runs/pilot-2
python3 experiments/discover-pilot/replay_leanboost.py --project ~/formal-papers --run runs/pilot-2

# the numbers in this page
python3 experiments/discover-pilot/evidence.py runs/pilot-1 runs/pilot-2 runs/pilot-3 runs/pilot-4

# the gate recheck of the accepted rewrites (see the script for the two code versions)
python3 experiments/discover-pilot/recheck_interface.py compare runs/pilot-1 runs/pilot-2 runs/pilot-3
```

The candidate files in the run folders are copies of formal-papers files changed by the models;
formal-papers is licensed under the Apache License 2.0.

[data]: https://github.com/rudygt/leanboost/tree/1896af8/experiments/discover-pilot
[evidence]: https://github.com/rudygt/leanboost/blob/1896af8/experiments/discover-pilot/evidence.py
[recheck]: https://github.com/rudygt/leanboost/blob/1896af8/experiments/discover-pilot/recheck_interface.py
[replay-plain]: https://github.com/rudygt/leanboost/blob/1896af8/experiments/discover-pilot/replay_plain_lean.py
[replay-leanboost]: https://github.com/rudygt/leanboost/blob/1896af8/experiments/discover-pilot/replay_leanboost.py
[branch]: https://github.com/rudygt/leanboost/tree/feat/discover-pilot
