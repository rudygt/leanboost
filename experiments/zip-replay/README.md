# What does an agent spend waiting for Lean on DEFLATE?

[Weber's GNU Gzip study, sections 4.2 and 4.3](https://arxiv.org/html/2612.44904v1#S4.SS2)
reports 122 hours of Isabelle proof checking in 171 agent-active hours. This
experiment asks a narrower question on [lean-zip](https://github.com/kim-em/lean-zip/tree/0ec87527f685364142e677fd0f1793ee2d92cbfc).
How much wall time does a persistent LeanBoost session save on the same sequence of proof attempts?

## Local replay on 30 December 2026

LeanBoost 5154b21, Lean 4.38.0-rc2, Linux x86-64. The table includes client
setup, the first check and shutdown per module per trial. The worker executable
was built before timing. The [70 paired observations](paired.jsonl) cover two
trials of the same eight proof sites. All 22 accepted checks and 48 rejections
agreed. Error line sets matched on the rejections.

| Module | Lines | Checks | Direct Lean | LeanBoost | Time saved |
|---|---:|---:|---:|---:|---:|
| Huffman | 175 | 18 | 4.334 s | 3.807 s | 12.2% |
| HuffmanKraft | 357 | 26 | 18.151 s | 6.676 s | 63.2% |
| HuffmanEncode | 2,061 | 26 | 29.343 s | 9.577 s | 67.4% |
| All | | 70 | 51.828 s | 20.060 s | 61.3% |

The six first checks including client setup took 3.971 s versus 8.635 s.
The 64 edits took 47.857 s versus 10.350 s (4.62×). Shutdown adds another
1.075 s for LeanBoost. An [earlier run with an empty worker cache](first-install.jsonl)
took 49.917 s versus 37.970 s. Its first LeanBoost check took 20.047 s
including the worker build. That preliminary run recorded status only and
omitted teardown. Local background work was uncontrolled in both runs.

## Reproduce

Use the LeanBoost source checkout with Python 3.11+ and the pinned Lean
toolchain installed. The two dependency checkouts only supply source files.
The script checks their hashes and builds a temporary Lake package with five
files inside the output directory. It never writes to the input repositories.

```bash
mkdir -p build/zip
git clone https://github.com/kim-em/lean-zip.git build/zip/source
git -C build/zip/source checkout --detach 0ec87527f685364142e677fd0f1793ee2d92cbfc
git clone https://github.com/kim-em/lean-zip-common.git build/zip/common
git -C build/zip/common checkout --detach d52d880df5933416bc495a775d38ad17d8fcea86
export PYTHONPATH="$PWD/src"
export LEANBOOST_CACHE="$PWD/build/zip/cache"
for run in first installed; do
  python3 experiments/zip-replay/replay.py build/zip/source build/zip/common "build/zip/$run.jsonl"
  python3 experiments/zip-replay/report.py "build/zip/$run.jsonl"
done
```

The control starts the pinned Lean executable directly with compiled imports
on LEAN_PATH. Neither side pays for preparing imports or writing edits. Both
check the entire same file on disk. A fresh client handles each module. We
reverse module order on the second trial and alternate which checker goes
first. We replace each selected proof body with rfl, assumption and simp in
turn and restore the original proof. Only the restorations and initial
checks succeeded. The saved source hashes let readers distinguish repeated
cases from independent proofs.

## Limits and a follow-up

This is a fixed synthetic edit trace on three files. It does not measure
the full gzip C verification task, a persistent editor server, agent solve
rate, or the time an agent spends deciding what to try. Do not extrapolate
the ratio to the Isabelle hours. For a live experiment, hide the same bodies
in independent checkouts, balance engine order across tasks, pin model,
effort, tools and time, and record accepted proofs, time blocked on checks,
model time and peak memory. Exclude target solutions from any retrieval
index. Verify final full files and interfaces independently. Compare graph
retrieval in a separate arm to isolate the effect of faster checking.
