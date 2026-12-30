# Algebra keys

Can a fingerprint of the goals shorten proofs without a model? A key (`worker/AlgebraKey.lean`) is the value of an
expression at 8 pseudorandom points modulo a prime, so it is the same for whatever ring arithmetic makes equal. The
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

## Eight points modulo a safe prime (30 December 2026)

The run above used one point modulo 2^127 - 1, where the powers of 2 repeat after 127: 2,000 variables `n` gave 127 keys
for `2 ^ n`, and about half of them made `(-1) ^ n` equal to 1. `0 ^ n` was 0, though it is 1 at `n = 0`. Now `p` and
`(p - 1) / 2` are both prime, there are 8 points, and `0 ^ n` is a term of its own unless the exponent cannot be 0. The
2,000 variables give 2,000 keys for `2 ^ n`, and `(-1) ^ n` looks like 1 for about one in 256. An equation also has the
key of its multiples, as `2 * a = 2 * b` and `a = b`; an inequality does not, since the key would not tell `a ≤ b` from
`b ≤ a`.

The same six files, on the same machine:

| | Tactic steps | Rough tokens | Heartbeats | Time |
|---|---|---|---|---|
| One point | -89 | -1155 | +4.9 million | 1411 s |
| Eight points | -90 | -1165 | +9.1 million | 1391 s |

Four of the six results are the same to the letter. A first version stopped looking for a `linear_combination` once a
hypothesis was a multiple of the goal, and lost three steps in `OddDyadicShift`: `linarith` does nothing in `ZMod 3`.

## The order of variables and hypotheses (30 December 2026)

`∀ a b, a - b = 5` and `∀ b a, a - b = 5` had two keys, since a bound variable was named by its position. Now it is named
after the part it has: the key of the whole statement with that variable marked. Of 1,500 random statements, reordered,
renamed and rearranged, all keep their key; before, 47 of 500 did. Of 1,500 with two variables of the goal exchanged, 610
have the same key, and trying every permutation shows that each of those says the same. It misses 7 that also do, where a
variable cancels, as in `x - x`. A statement with 40 variables of one type takes under 50 ms. The six files above come out
the same to the letter.

## In the lemma index (30 December 2026)

`leanboost-lemmas lookup --algebraic` looks a statement up by this key. The scanner has no environment, so there the
key knows types and instances by name (`AlgebraKey.byName`), and `lookup` computes it the same way. In the index of
Mathlib and a project (327,065 usable theorems with a key), 1,531 groups of theorems, 3,427 together, say the same only
to this key. Lean proved one from the other for 376 of 400 random pairs of them. Of the other 24, most say the same in
another universe or in a form that the tactics tried do not reach; a few do not, such as `P ≈ Q` in Jacobian and in
projective coordinates, where only the instance differs.

## General lemmas from one case (30 December 2026)

Most of Mathlib is about every ring, ordered field and so on. Such a lemma gets a second key, with a placeholder for the
type and its instances left out, and a statement about `ℝ` gets it with `ℝ` as the placeholder. In the same index 106,965
usable Mathlib lemmas have one. To measure it, 1,881 random ones were specialized to `ℝ`: 1,630 (87%) keep the key, and
of 419 of these, Lean proved 393 (94%) from the general lemma. Most of the others mention `ℝ` themselves, as a distance
does, so that the two types become one in the case for `ℝ`.
