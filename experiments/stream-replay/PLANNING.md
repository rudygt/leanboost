# What the LeanMR traces tell us about scheduling

The first decision is which proof paths deserve a check. The second is where and when to run those checks. The graph index can suggest paths. LeanMR's scheduling work can inform dispatch once we have a queue. Only Lean can validate a suggestion in the destination context.

## Reproduce the offline comparison

From the LeanBoost root with the sibling LeanMR checkouts available, run

```bash
python3 -B experiments/stream-replay/plan_replay.py
python3 -B experiments/stream-replay/plan_replay.py --replay ../leanmr-strategy/research/stream-replay/observe2.jsonl.gz
python3 -B ../leanmr/research/stream-replay/frontier_replay.py ../leanmr-strategy/research/stream-replay
```

The script uses the local Lean Workbook recording from LeanMR at 8eeeb11. There are 100 distinct statements, 929 batches and 12,128 attempts after deduplication. The optional replay logs are local experimental data. No model or Lean process is required. The experiment leaves the production API and worker ordering unchanged.

Each held-out theorem is scored using only the other 99 trees. Group candidates by first whitespace-delimited token and whether the model proposed the same tactic more than once. Smooth group proof frequency and mean elapsed time with 20 attempts at the training mean. These are exploratory features. The corpus contains many related problems and long trees contribute more attempts.

## Results

The table uses the observed LeanBoost elaboration durations from observe2. Each row orders the same candidates. The first two metrics count batches containing a closing tactic in the given prefix, out of 84 batches with at least one. The final column sums simulated time across all 929 batches with four parallel slots and a stop on proof or exhaustion.

| Priority | First slot | First four | Simulated seconds |
|---|---:|---:|---:|
| Recorded model frequency | 29 | 48 | 459.7 |
| Higher closure probability | 47 | 68 | 454.0 |
| Higher probability per millisecond | 38 | 64 | 455.0 |
| Shorter expected duration | 22 | 33 | 461.6 |
| Longer expected duration | 45 | 70 | 449.8 |

Longer expected duration first also gave the lowest simulated four-slot time on the original recording (456.9 vs 462.4 seconds) and observe (448.4 vs 458.8 seconds). Those are the same problems measured again. The baseline spent 435.6 of 459.7 simulated seconds on the 845 batches with no closing tactic. Reordering cannot remove that work. A productive tactic that creates a new subgoal receives no credit under this metric.

The simulator assumes fixed durations, immediate dispatch and free cancellation. It omits synchronization, setup, model time, resource contention, and changes to downstream search. Recorded elapsed time and replay elaboration time use different timing boundaries. Compare policies within each run. These figures do not estimate live speedup or additional theorems solved.

## Integration boundary

* **Map** each completed attempt to a local observation. Include a search ID, batch ID, original candidate index, goal and context fingerprints, tactic family, proposal multiplicity when available, toolchain, backend, worker warmth, budget, outcome and elapsed time. Track goal closure, new state, repeated state, rejection, timeout, cancellation and infrastructure failure separately. A cancelled sibling has an unknown outcome.
* **Reduce** by goal family, required facts and tactic. Keep sample size, closure frequency, new-state frequency and duration distributions. Maintain a separate view of queue, sync and setup latency. Store exact replay identity separately from structural keys used for ranking.
* **Plan** outside the worker. Preserve indices, deterministic ties and the default stop-on-proof contract of `try_many_stream`. Respect the caller's choice to gather all alternatives. LeanMR's module scheduler can inform which warm session to use. Its dependency DAG assumes each prerequisite is required, while proof alternatives can replace one another.
* **Evaluate** on unseen problem families with equal wall-clock and model budgets. Compare verified solves, time to first proof, useful states expanded, wasted generation and peak memory. A useful next test is overlapping generation with live checking only when the waiting frontier already determines the next choice. Keep the remaining proof attempts running until a proof arrives or the budget expires.
