# Searching for shorter FLT proofs

Start each round from the latest verified checkpoint. Give each worker a
separate scratch directory, an immutable copy of the input and a different
set of declarations. Record claims by declaration and revision, rotate
toward less visited modules and save each passing patch immediately. A
worker can stop unexpectedly or produce a worse final draft. Preserve its
best checked edit and enough information to replay it.

Reuse a warm checker for sequential edits to the same module. Bound
concurrent sessions by available memory. Track queue time separately from
elaboration and model time. A timer limits the experiment, while the
coordinator hands out new work after each verdict. Count actual active
seconds and completed attempts even when a worker ends early.

## Generating leads

- [Trace a substitution](transfer_leads.py) from a successful diff into
  other proofs that use the old lemma.
- [Find repeated obligations](structural/scan.py) and compare the cost of
  sharing a helper with the cost of the original proofs.
- [Generate deterministic mutations](mechanical/mutations.py) for cheap
  local checks before spending a model call.
- [Mine source history](../discover-memory/rulebook/README.md) to identify
  recurring changes and flag cases that need review.

These scripts produce leads. Recheck each candidate, then combine compatible
patches and rebuild downstream modules. Deduplicate identical drafts across
workers and count the final source delta once. The
[paired hint trial](../discover-memory/pilot/memory-98a.md) illustrates how
duplicate wins distort an apparent improvement. See the
[discovery guide](../discovery-results/README.md) for the reusable loop.
Machine-specific launchers and worker transcripts are outside this checkout.

## Measured checkpoint history

These are historical source-token counts from 28–29 December 2026. Each row
describes verified progress relative to the previous row.

| Checkpoint | Tokens | Saved | Recorded Flash usage |
|---|---:|---:|---:|
| PR 98 reference | 562,430 | — | — |
| Earlier cumulative search and manual edits | 561,825 | 605 | — |
| Three structural Sonnet workers and a Flash pilot | 561,446 | 379 | — |
| Ten Flash workers, rotation wave 1 | 561,281 | 165 | $2.23 |
| Ten Flash workers, rotation wave 2 | 561,074 | 207 | $2.35 |

The structural workers and Flash pilot started at 561,825 independently.
Their changes saved 261 and 118 tokens respectively when combined. The next
two waves ran sequentially and saved 372 more for about $4.58 in estimated API
usage. That excludes machines and other models. The two waves rebuilt 35
affected modules each. Different baselines, targets and worker schedules make
these numbers unsuitable for ranking models or estimating LeanBoost's effect.
The paired Haiku trial measured only the hint, with 8 tokens saved under
guidance and 10 in the control group across five pairs. The rotation shares
claim history, so workers can favor less visited proofs. It does not distribute
the lesson from that trial.
