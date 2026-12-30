# A proof directory for a Lean superoptimizer

A proof that worked yesterday can tell us where to look today. Suppose a
proof of `Real.log_nonneg` needs `1 ≤ x` and the local context has
`ht.1 : 1 < x`. Searching for the theorem name is useful. Recovering the
little argument `ht.1.le` could save the next round trip. In a
[57-site study](experiments/discovery-results/proof-search.md#3-retrieve-the-local-goal-and-the-facts-that-make-it-usable)
this was one of just two additional wins beyond five cheap tactics.
That small difference is a good test for every new feature we put in the index.

This branch collects the LeanBoost experiments from the FLT search and the
first lean-zip replay. It includes a working directory, an optional connection
to discovery and offline analyses. The full superoptimizer is a research goal.

## Start here

Use Python 3.11 or newer. These commands read the included measurements and
run synthetic directory tests. They require no model, Lean build or API key.

```bash
git clone --single-branch --branch research/proof-directory-superoptimizer https://github.com/rudygt/leanboost.git
cd leanboost
export PYTHONPATH="$PWD/src"
python3 -B experiments/discovery-results/rank_rules.py
python3 -B experiments/discovery-results/select_variants.py
python3 -B experiments/zip-replay/report.py
python3 -B -m unittest discover -s tests -p test_directory.py
```

For a live experiment, [index two trusted, built projects](docs/proof-directory.md)
and inspect a few matches in both directions. Then [give the proposer one
hint and record a reviewed outcome](experiments/discovery-results/README.md).
The proposer can spend model quota. Use the checkout for experimental commands.
The released package may have a different interface.

## What should have a common identity?

Group implementations by a **typed goal in context**. Assign slots to local
variables and reuse the numbering for the goal, types, definitions and
premises. Keep the actual serialized shape with its lookup key. A variable
rename can disappear in this representation. Changing a hypothesis, type or
argument order can make an apparently identical solution unusable.

1. [Extract](src/leanboost/scan/ProofGraph.lean) elaborated terms from built
   modules. The compiled proof can reveal which lemma solved a subgoal.
   Recovering the author's tactic text requires source or elaboration traces.
2. [Index](src/leanboost/directory.py) bounded sites in SQLite. Retain the
   project, revision, owner and site for each occurrence. Count distinct
   donors so repeated builds cannot manufacture support. The current sample
   covers whole statements and selected local bindings.
3. [Retrieve](src/leanboost/knowledge.py) recipes from other projects. Check
   the local evidence before suggesting one. Treat every hit as unverified
   until Lean checks it at the destination.
4. [Try the edit](docs/profile-and-fidelity.md). Preserve the source patch,
   trial identity and outcome. Record failures and later reversions too.
   Rebuild callers and compare interfaces, attributes, diagnostics and
   axioms before promoting the combined checkpoint.
5. Keep competing implementations when their costs differ. A future profile
   should attach tokens, heartbeats, proof nodes and time to the exact
   implementation, build options and toolchain. Leave unavailable values
   unknown. Select from the Pareto frontier for a stated objective.

## How to use the accumulated work

| Question | Method and current status |
|---|---|
| Does this statement already exist? | Look up a [normalized statement](docs/lemmas.md). Check the declaration's role and callers before deleting any helper. |
| Is the same algebra written differently? | The separate [algebra-key experiment](https://github.com/rudygt/leanboost/tree/feat/algebra-key) uses fingerprints to propose matches. An FLT pass saved 125 tokens on the 548,739 checkpoint. Lean still checks each candidate. |
| Where does a repeated shape occur? | In the [graph study](experiments/discovery-results/proof-search.md), filtering `x + k = y + k` by structural difference left 80 of 265 hits. The historical packed matcher is outside this branch. |
| Has someone packaged this sequence already? | Search library proof bodies for wrappers around a recurring application, then reconstruct their arguments. The historical reverse search saved 24 tokens in a selected trial and 28 more in a rendering pass. |
| Can another project solve this local obligation? | Use [directory lookup](docs/proof-directory.md). Rank matching premises first. A next step is to synthesize one missing argument using a cheap implication. |
| Which rewrite should we learn? | [Mine before and after examples](experiments/discover-memory/rulebook/README.md), preserve shared variables and [replay the ranking](experiments/discovery-results/rank_rules.py). The historical template generator is outside this checkout. |
| What should follow the previous rewrite? | The [masked sequence study](experiments/discovery-results/proof-search.md) found 225 top-three hits in 1,123 cases with local history, up from 188. Hide later lines to avoid leaking the answer. |
| Where could a successful edit work again? | [Trace substitutions and repeated obligations](experiments/flt-discover/README.md). Charge shared helpers for their declaration and every call site. Recheck downstream imports and assumptions. |

Keep the serving path small until measurements justify a larger index.
The prototype reads SQLite locally. The older packed experiment used
posting lists for selected heads and arguments. Query latency, the fraction
of useful hits and time to a checked improvement measure different things.
A larger corpus earns its storage cost by supplying new usable recipes on
held-out projects.

## What changed our priorities

- **Try cheap tactics first.** On the selected 57 sites, fragments saved 112
  tokens, tactics saved 191 and the combination saved 202. The incremental
  11 came from individually checked modules. Budgets differed and there was
  no combined downstream build. Test the choice of sites separately.
- **Learn where to spend a check.** In [one FLT pass](experiments/discovery-results/proof-search.md),
  784 of 943 proposals survived for 901 tokens. The 60 proposals predicted
  to save multiple tokens yielded 176. At 600 sites, a retrospective
  simulation estimated 667.5 tokens using predicted savings per site and
  522.8 using training-file support. Site budgets do not control elapsed time.
- **Measure more than length.** In that pass 258 of 270 edited proofs grew
  in graph nodes. The [variant replay](experiments/discovery-results/README.md)
  shows how a heartbeat constraint changes which edits to take. Measure
  the combined build again because individual costs can interact.
- **Keep a control.** The [paired Haiku trial](experiments/discover-memory/pilot/memory-98a.md)
  saved 8 tokens with a shared hint and 10 without it. Four of five pairs
  tied. The [Riemann-8K analysis](experiments/riemann8k/README.md) and
  [DuoDiscover review](experiments/riemann8k/duodiscover-review.md) suggest
  candidate strategies. Each needs its own held-out trial.
- **Accumulate from verified checkpoints.** The [last five pairs](experiments/discovery-results/rounds.json)
  kept 114 edits from 720 tests for 365 tokens. They contributed to the
  545,829 → 543,070 local result for [FLT #109](https://github.com/AndrewVSutherland2/FLTspeedrun/pull/109).
  The experiments above use different snapshots and overlapping changes.
  Their savings cannot be added.

A useful planner would estimate the chance of a *retained* win, multiply
by the expected improvement and divide by the time to check it. Track
sample counts, reserve some attempts for rarely tried ideas and compare
against a simple fixed order. [LeanMR trace replay](experiments/stream-replay/PLANNING.md)
explores dispatch once a queue exists. It requires external traces.
The current directory uses a simpler smoothed success rate and module support.

## Next benchmark on lean-zip

The [checker replay](experiments/zip-replay/README.md) held the edits fixed.
Across two trials on eight Huffman proof sites, the two checkers agreed on
22 acceptances and 48 rejections. With the worker executable already built,
total time including session setup and shutdown fell from 51.828 s to
20.060 s. The six first checks took **3.971 s with direct Lean and 8.635 s
with LeanBoost**. The 64 warm checks took 47.857 s and 10.350 s respectively.
This measures waiting for Lean. End-to-end agent productivity remains open.

For the next trial, assign the same held-out tasks to three independent arms.

| Arm | Checks | Suggestions |
|---|---|---|
| A | Plain Lean | Common baseline |
| B | Warm LeanBoost | Common baseline |
| C | Warm LeanBoost | Baseline plus one directory hint |

Pin the project, model, effort, budget, checker options and machine.
Randomize arm order and separate caches. Record first-use installation,
first check, warm checks, queue delay, model time, cost and full-build
results. Compare A with B for checking overhead and B with C for the
incremental value of retrieval. Report unique solved tasks per hour for
proof creation and net verified savings per hour for refactoring.

Start with refactoring. Current lookup reads completed target proofs.
For proof creation, first capture the live goal with its proof hidden,
exclude the solution and its derivatives from retrieval, and audit the
prompt for leakage. That adapter is still needed.
