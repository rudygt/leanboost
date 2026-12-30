# What the proof index taught us

**Start with a repeated proof step for which a shorter alternative exists.**
An efficient search can begin with a successful edit or a common subexpression,
find other sites with the same argument relationships, and check each proposed
rewrite. Similarity of entire theorems was a weaker guide.

These experiments used different checkpoints, budgets and source filters.
They are evidence about methods. The numbers below must not be added to
estimate a contribution to a leaderboard entry.

## 1. Learn the change, then find other places to apply it

For each historical edit, pair old and new proof spans, keep the surrounding
statement fixed, trim unchanged tokens and turn repeated identifiers into
shared slots. A slot can acquire a suffix on the right. Require evidence
from different bindings, and keep file and commit provenance. An example
from FLT is `V $0 _ le` becoming `$0.infer1.le`. These notations depend on
the target project. The transformation language can travel between projects.

In an earlier FLT study, 2,936 training examples produced 290 rules, 81 with
parameters. On 866 known changed fragments held out from training, the
expected output appeared in the top three 82 times with literals and 146
times with templates included. On 382 pairs absent from training the scores
were 0 and 49. These numbers measure recovery of edits, not the probability
of improving an arbitrary theorem. A separate walk of TauCeti history added
15 distinct exact outputs beyond the 153 recovered at any rank on those
same 866 fragments. Commit, path and span are safer identifiers than PR
number alone.

### A scheduling replay

The 548,317 → 547,416 FLT pass applied a project-specific prefilter to
nonoverlapping proposals. Of 943 proposals, 792 survived local screening
and 784 remained after line limits. The combined build passed. There were
901 tokens saved in 270 proofs across 56 modules. Of these, 364 tokens
came from 291 edits whose literal pair was absent from training.

[Per-rule evidence](rule-yield.tsv) covers the 25 rules represented in those
943 proposals. It combines the historical rule support, candidate estimates
before checking and final results. The lab inputs were
`shortcuts/learn/{rules.json,scan.json}` and
`shortcuts/learn/mined-1/{rule-results.tsv,edits.json}`.
Each rule had one fixed predicted token reduction per match.

```bash
python3 experiments/discovery-results/rank_rules.py
```

| Ordering | Sites in top four rules | Recorded tokens in top four | Estimated tokens at 600 sites |
|---|---:|---:|---:|
| Distinct training files | 631 | 539 | 522.8 |
| Number of matching sites | 667 | 566 | 531.0 |
| Predicted total token reduction | 667 | 566 | 531.0 |
| Predicted reduction per site | 26 | 75 | 667.5 |
| Actual total reduction, hindsight only | 583 | 594 | 608.7 |

Rule ID breaks ties in historical training order. The 600-site column
stops partway through a rule and uses that fraction of its realized total,
equivalent to uniform sampling within the last family. Actual total gain
ranks whole rules and is not an upper bound at a fixed site budget.
The replay keeps outcomes fixed. It cannot measure independent success,
interacting edits or checker time. The 600-site cutoff was chosen after
the run. No subset was rebuilt separately.

**The 60 multi-token proposals yielded 59 retained edits and 176 tokens.**
The other 883 yielded 725 tokens. One template with six training examples
matched 29 sites and saved 87 tokens. High support alone would have put it
far down the queue. The original filter was tailored to FLT notation.
On a fresh project test savings per site against alternatives under the
same elapsed time and candidate budget. Record screening and rebuild cost.

## 2. Use the proof graph in both directions

- **From a target to its siblings.** Bind repeated argument slots in the
  elaborated expression. The pattern `x + k = y + k` produced 265 nodes.
  Requiring x and y to be structurally different left 80 in 35 proofs
  across 23 modules. This is a syntactic distinction, not a proof of
  inequality. Check that the candidate occurs in the source proof body.
- **From a library proof back to its name.** Search Mathlib proof bodies
  for a composition recurring in the project. Its enclosing declaration
  can already package those steps. Recover explicit arguments, their order
  and inferred slots. For instance, a constant numerator over a denominator
  tending to infinity can use `h.const_div_atTop c`. Of 106 frequent FLT
  families, 24 had candidate wrappers and five had a simple argument mapping.
  A selected six-site trial saved 24 tokens. A later automatic rendering
  pass saved another 28 at 15 sites.
- **From one win to a family.** Replacing `h.eventually (ge_mem_nhds hε)`
  with `h.eventually_le_const hε` was one of four related transformations.
  The Tendsto family kept 47 of 50 proposals for 75 tokens across 23
  modules. A separate 16 rewrites saved 23 more. Audit the inferred
  bounds on each copy. One site lost a bound Lean needed.
- **From a caller to a potential deletion.** Check reverse dependencies
  including generated auxiliary declarations. Five attempted hint removals
  based on missing direct edges all failed. Rebuild callers after inlining
  single-use helpers and account for every changed declaration.

## 3. Retrieve the local goal and the facts that make it usable

Represent the goal, its slot types, local definitions and supporting facts
with the same slot numbering. Keep theorem identity separate from
implementation identity. Exact normalized lookup, structural similarity
and algebraic fingerprints serve different purposes. A fingerprint before
and after a tactic can flag a step to try deleting. Equal fingerprints
cannot establish that the remaining proof elaborates. A separate algebra
pass saved 125 tokens on the 548,739 FLT checkpoint.

In an earlier four-project sample, 3,079 sites had donors but just 117
had a donor with matching explicit evidence. Preferring available evidence
increased exact first-place matches from 63 to 85. Those 85 came from only
nine keys. Report distinct keys as well as occurrences. An interesting
next experiment is one step of premise adaptation, such as using
`ht.1.le` to satisfy `1 ≤ x` when `ht.1` proves `1 < x`.

In a selected 57-site Zeta and Navier pilot, retrieved fragments alone
saved 112 tokens. Five cheap tactics saved 191. Combining the two saved
202. The two additional sites used `Real.exp_pos _` and
`Real.log_nonneg ht.1.le`. Eight tactic-only wins used `bound`.
The tactic control was designed after early successes, had a different
attempt budget and used the same graph-selected sites. Full edited modules
were checked individually. There was no aggregate downstream build.
The retrieval increment on that sample was 11 tokens. The index's ability
to choose **where to look** still needs its own control.

## 4. Keep simple baselines and a local memory

On 1,123 masked rewrite sequences, predicting a missing name and direction
from the previous name gave 188 top-three hits. Using up to three prior
names plus earlier lines in the current file gave 225. On 898 sequences
absent from external training the corresponding counts were 75 and 102.
A larger GLN source corpus previously added only four net hits on that
unseen subset with the one-name method. Count votes by distinct files and
exclude the target line and everything after it.

On 12,868 cross-lab label-prediction cases, voting with individual
application edges gave 1,742 hits versus 1,871 for popularity. At up to
256 statement nodes it improved 1,051 to 1,122, but that cutoff was chosen
after observing results and the effect differed by project. Avoid making
it a hard cutoff. Test extra features at the same top-k and time budget.

## 5. Separate the index, the cost model and the judge

A packed prototype over 64 FLT modules took 183.9 MiB versus 1,173.6 MiB
for the SQLite reference. It memory-mapped node arrays, indexed head symbols
and selected argument positions, then scanned the smallest applicable posting
list. Eight fixed patterns took 1.94 ms per warm batch on one machine.
This does not predict arbitrary query latency or Lean checking throughput.
The experimental CLI uses SQLite for bounded sites. It does not ship that
native matcher.

Keep versions under a common typed goal. Record proof identity, module,
revision, actual Lean options, local assumptions, source span and separately
measured tokens, heartbeats, proof nodes and wall time. Missing values
remain unknown. The archive had 33 statement signatures with multiple
proof signatures. In the 901-token pass, **258 of the 270 edited proofs
grew in graph nodes**. Summed per-proof nodes rose by 35,584. Those are
neither kernel instructions nor serialized proof bytes. Keep competing
implementations until a workload specifies its objective. See the
[profile replay](README.md#selection-after-profiling).

## What to test next

Freeze a clean corpus and a held-out set of proof bodies. With identical
candidate and time limits compare cheap tactics alone, graph-selected
sites with those same tactics, and those sites plus premise-aware retrieval
and historically learned rewrites. Separately replay identical edits with
plain Lean and LeanBoost. Report unique full-build gains over the simpler
arm per minute, warm and first-check costs, and net heartbeat changes.
Do not train on the target answers or count a hint merely shown to an agent.

The older lab reports behind these figures are in the local FLT graph lab
(outside this checkout)
under `FAST.md`, `profiles/`, `reuse/`, `tendsto-run4/`, `shortcuts/`,
`tauref/walk/`, `sweep/patterns/`, and `frontier/graph/`. These studies
used different versions of the extractor. The [current directory](../../docs/proof-directory.md)
and [discovery integration](README.md) implement only a subset.
