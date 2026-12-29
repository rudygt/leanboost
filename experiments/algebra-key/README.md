# Algebra keys

Can a fingerprint of the goals shorten proofs without a model? A key (`worker/AlgebraKey.lean`) is the value of an
expression at pseudorandom points modulo 2^127 - 1, so it is the same for whatever ring arithmetic makes equal. The
worker's `steps` report gives the keys of the goals before and after every tactic, `simplify.py` turns them into edits,
and leanboost keeps those Lean accepts. `report.py` summarizes a run.

## The six PaperLib files of the discover pilots (29 December 2026)

google-deepmind/formal-papers at `7308d77`, Lean 4.36.0. Tactic steps removed:

| File | Keys | Opus 5.5 | Sonnet 5.5 | Haiku 5.5 | Sonnet 5.5 again |
|---|---|---|---|---|---|
| OddDyadicShift | 42 | 42 | 19 | 95 | 22 |
| ExponentialExit | 25 | 4 | 7 | 5 | 6 |
| PrimitiveCounting | 14 | 24 | 3 | 18 | 12 |
| NegativeDriftMoments | 5 | 27 | 0 | 6 | 6 |
| CrookedWalk | 3 | 63 | 25 | 32 | 17 |
| Crosscut | 0 | 24 | 93 | 21 | 0 |
| Total | 89 | 184 | 147 | 177 | 63 |
| Model cost | $0 | $12.29 | $3.10 | $0.94 | $3.39 |

The edits are in `paperlib.patch`. All six results pass `fidelity`, and compile with `lake lean` without errors, warnings
or `sorry`. Heartbeats went up by about 0.5% in all. The run took 20 minutes of work, almost all of it Lean's.

The first request elaborates the file once, and the session keeps the keys of every command. After an edit only the
changed commands are read again, and the comparison at the end reuses what is there. On `CrookedWalk`, side by side on
the same machine, this took 111 s against 139 s before, with the same result. Definitions are left alone: a tactic that
also closes the goal can change their value.

| Suggested by | Tried | Worked |
|---|---|---|
| a goal that is a combination of equations in context (`linear_combination`) | 15 | 11 |
| a goal that arithmetic alone proves (`ring`, `field_simp`) | 257 | 59 |
| a hypothesis that says the same as the goal (`linarith`, `omega`, ...) | 427 | 87 |
| a tactic that leaves the keys as they were (delete it) | 229 | 36 |
| a `rw` rule that leaves the keys as they were (delete it) | 412 | 57 |
| nothing: random deletions, to compare | 120 | 6 |

Not measured: how often `ring` or `linarith` would work where no key suggests them.
