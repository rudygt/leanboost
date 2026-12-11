# Discover pilot: three models, four runs, simplifying PaperLib proofs

The data and scripts behind [docs/empirical-evidence.md](../../docs/empirical-evidence.md).

| Run | Model |
|---|---|
| `pilot-1/` | Claude Opus 5.5, medium effort |
| `pilot-2/` | Claude Sonnet 5.5, medium effort |
| `pilot-3/` | Claude Haiku 5.5, xhigh effort |
| `pilot-4/` | Claude Sonnet 5.5, medium effort, declining only from the third attempt at a proof |

Each run folder holds, per file, the loop's log (`<module>.jsonl`), every candidate it checked
(`<module>.candidates/<sha256>.lean`) and the change it kept (`<module>.diff`), plus the model calls
(`ledger.jsonl`), the per-file summary (`pilot.json`), the two replays (`replay.json` for plain
`lean`, `replay_leanboost.json`) and the gate recheck (`recheck_ref.json`, `recheck_fix.json`).
`pilot-*.log` are the drivers' console output.

| Script | What it does |
|---|---|
| `discover_pilot.py` | Runs `leanboost-discover` on each file with `bedrock_proposer.py` as the proposer, within a budget |
| `bedrock_proposer.py` | Asks a Claude model on Amazon Bedrock for a rewrite, and records each call's tokens and cost |
| `replay_plain_lean.py` | Checks every candidate again with a cold `lake env lean` |
| `replay_leanboost.py` | Checks every candidate again with leanboost alone |
| `recheck_interface.py` | Rechecks the accepted rewrites' interfaces with two versions of leanboost |
| `evidence.py` | Computes the numbers in the evidence page |
| `analyze.py` | The first per-file summary of `pilot-1` |

## Third-party code

The `.lean` files under `*/*.candidates/` and the `.diff` files are copies of files from
[google-deepmind/formal-papers](https://github.com/google-deepmind/formal-papers) at commit
`7308d778fb017668cbed66cd6ebb2cd693f6d181`, licensed under the Apache License 2.0
([`FORMAL-PAPERS-LICENSE`](FORMAL-PAPERS-LICENSE)). Each is either the original file or the file
with one or more proofs rewritten by the model named for its run; the `.diff` files show the changes
each run kept.
