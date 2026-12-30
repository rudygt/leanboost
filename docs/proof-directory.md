# Proof directory experiment

Use the [lemma catalog](lemmas.md) to find existing statements. Use this
directory to inspect small proof terms that accompany recurring local goals.
Index **trusted, already built** Lean projects. Use one stable project name
per repository so reindexing replaces old observations instead of giving a
frequently rebuilt project extra votes. The CLI runs independently of the
ordinary lemma index and never starts a proof session.

```bash
export PYTHONPATH="$PWD/src"
mkdir -p build
db=build/directory.sqlite
python3 -m leanboost.directory "$db" index A "$(git -C ../a rev-parse HEAD)" ../a
python3 -m leanboost.directory "$db" index B "$(git -C ../b rev-parse HEAD)" ../b
python3 -m leanboost.directory "$db" hot
python3 -m leanboost.directory "$db" sites A --owner My.theorem
python3 -m leanboost.directory "$db" lookup A My.theorem --limit 3
```

Pass repeated `--module A.B` flags to index a subset. This replaces the
**whole snapshot** of A, including modules left out. A revision is a
caller-provided label. Build from a clean checkout before recording it.
For existing M/N/T graph exports use `ingest A REV graph.tsv.gz ...`.
Supply all shards in one invocation. Duplicate modules and malformed records
abort the import and retain the prior snapshot. The database is experimental.
Use a fresh file after changing the encoding.

## What is compared

The Lean scanner reads a module's public theorems, using the private
implementation when available. It emits a graph in child-before-parent order
and frees each module's mapped Lean regions. It uses the project toolchain
and refuses stale builds. Index project modules in batches via separate
exports if a single uncompressed temporary graph would be too large.

A site is the whole type (site 0) or a bounded local binding under a
`let` or applied lambda. Local heads are restricted to common relations
and predicates. This is a syntactic sample. Indexing skips terms outside
the supported fragment. Free variables receive slots in first-use order.
We include their type dependencies and local let definitions, preserve
argument order, literals and universe strings, and retain bound indices
under binders. A goal has a budget of 64 visited node/depth pairs, up to 12
outer slots and 40 visits per slot type or definition. A recipe holds up to
48 visits to a constant-headed proof term and its local evidence. The
database stores bounded shapes and terms, not every edge of the input graph.

Lookup matches goal keys **and** serialized shapes. It holds out the target
project, checks required evidence against available expressions in the same
slots, groups identical recipes and counts distinct donor modules.
`--soft` includes recipes with missing arguments after those with full
evidence. Each result identifies the source project, revision, owner and
site. In the postorder term, x0, x1, ... are goal slots, h0, h1, ... index
the premises array and missing lists unavailable premise indices. Use
`sites A --key KEY` to enumerate occurrences of a hot shape.

The result is a search suggestion. Local definitions, implicit arguments,
instances, theorem availability, universe names and different library
versions can all affect applicability. Graph matches neither establish
definitional equality nor certify a proof. Never import the held-out answer
or splice terms automatically. Check an adapted candidate in the target
context, then build dependents and compare the interface and axioms.

## Smoke test

On 30 December 2026 a local sample combined 61 Zeta, 32 Navier, 41 TauCeti
and three lean-zip modules. The first three used archived graph streams.
The lean-zip modules were freshly scanned with Lean 4.38.0-rc2 from
0ec87527f685364142e677fd0f1793ee2d92cbfc. Across 3,381 public theorem
records there were 2,999 indexed sites, 2,112 shapes, 354 distinct
recipes and 26 shapes occurring in more than one project. Sampling included
shards chosen for known overlap. This is a compatibility check.

For `Zeta23.PsiC.integral_psi_sq_mul_abs_le`, site 33 retrieved
`ne_of_gt` with one premise from
`NavierStokes.AxisWeightEstimates.coreWeight_parameter_shift`.
The original used `LT.lt.ne'`. In a separate controlled Zeta replay,
swapping only the proof head saved zero tokens. Omitting explicit types
saved 12 tokens across three sites with either proof head. Measure the
incremental benefit of a suggestion separately from nearby cleanup.

Run the fixture tests with
`PYTHONPATH=src python3 -m unittest discover -s tests -p test_directory.py`.
