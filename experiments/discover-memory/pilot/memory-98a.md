# Did the shared proof hint help Haiku?

**28 December 2026 · Run memory-98a · Keep the hint experimental**

The five workers given the hint saved 8 contest tokens. The five controls saved 10. Four pairs tied. One control found a two-token improvement that its partner missed. The mean paired difference was **−0.4 contest tokens per proof**. All five pairs came from Fermion. This tells us little about transfer to other modules. Both arms used LeanBoost, so this experiment cannot measure the effect of using LeanBoost itself.

## Proofs

| Proof | Guided drafts | Control drafts | Guided saving | Control saving | What happened |
|---|---:|---:|---:|---:|---|
| `wickSum_cons` | 3 | 3 | 0 | 0 | Both made the same 18-token cut first. Lean left goals unsolved. |
| `wickSum_reverse` | 1 | 1 | 8 | 8 | Both inlined a single-use helper into a later `simp only`. The two files were identical. |
| `listWeight_sort` | 3 | 2 | 0 | 2 | Control kept `change` and wrote `Multiset.ofList` in place of a type ascription. |
| `Fin.annihilation_mul_creation` | 3 | 3 | 0 | 0 | Both first drafts failed to resolve `s.val`. |
| `normal_mul_normal` | 2 | 2 | 0 | 0 | Both dropped a namespace first, which saved zero contest tokens. Both later removed a necessary rewrite from their respective drafts. |

**Two distinct proofs saved 10 tokens in total.** The best combination and the control combination had the same SHA-256 digest. The source checker measured 562,223 → 562,213. The guided combination measured 562,215. LeanBoost's separate internal counter fell by 12 on the best combination. Two fresh profiles of the same combined source each counted one fewer tactic, with 69,080 and 67,745 fewer elaboration heartbeats. These heartbeat readings are subject to variation and do not measure the contest's checking cost.

## Where the lesson went wrong

The matcher saw a `change` followed immediately by `simp` and offered lesson `change-simp` v1. The proof of `listWeight_sort` illustrates why that match is too broad. Removing the explicit list-to-multiset conversion left a sum over a sorted list on one side and a finite-set sum on the other. The guided worker tried three versions without `change`. One failed at `rfl`, one saved zero tokens and one used an unknown constant. Its partner found a cheaper way to express the same conversion. Neither winning edit removed a `change`.

Before another trial, consider skipping explicit type conversions and indexed sums when offering this hint. The repeated eight-token win suggests another possible test. Look for a local lemma used just once in a later `simp only`, then try its underlying theorem and the side-condition lemma directly. Both workers found that edit unaided here, so any future test should measure incremental value on unseen proofs. This run made no changes to the lesson or the ranking policy.

## Cost and time

| Measure | Guided | Control |
|---|---:|---:|
| Complete sessions | 5 | 5 |
| Recorded drafts | 12 | 11 |
| No source reduction | 4 | 4 |
| Lean rejected | 7 | 5 |
| Accepted and rechecked | 1 | 2 |
| Aggregate worker seconds | 467.668 | 365.830 |
| Warm checks, seconds | 8.727 | 8.501 |
| Recorded lock wait, ms | 0 | 0 |
| Model output tokens | 102,135 | 77,144 |
| CLI cost estimate | $0.1252 | $0.1019 |
| Contest tokens saved per estimated dollar | 63.9 | 98.2 |
| Contest tokens saved per aggregate worker hour | 61.6 | 98.4 |
| Contest tokens saved per shared search hour | 141.2 | 176.5 |

The common search interval lasted about 204 seconds (16:14:30–16:17:54 UTC). The rate per shared search hour divides each arm's savings by this interval. Warmup, fresh verification and downstream rebuilding are outside that interval. Mac verification finished at 16:20:09 UTC. The ten workers used 833.498 aggregate seconds. Counting each win once yields 43.2 contest tokens per aggregate worker hour across the experiment. Short-run rates should not be extrapolated to a day of work. The guided worker on the last pair alone took 203.916 seconds to the control's 80.141, more than the entire time difference. There was no separate model review. The $0.2271 total comes from the workers' reported cost estimates. Actual subscription quota usage and infrastructure cost are unknown.

## Audit

Ten isolated Haiku 5.5 xhigh sessions ran on the coordinator with six minutes and at most three drafts per worker. The prompt, frozen proof, imports and Mac LeanBoost backend were common to each pair. The first ticket carried the lesson for exactly five sessions. Exposure hashes confirm delivery. All ten exited successfully. The [session rows](memory-98a.csv) include time, cache usage, charges estimated by Claude Code and outcomes.

The 23 drafts produced 19 distinct full-module digests. Four pairs of identical drafts occurred across arms. Every accepted draft passed fresh verification against the immutable source. Ten calls used stale tickets, including six attempts to decline and four attempts to evaluate. All four evaluation bodies also appeared in valid calls in the same sessions. Neither the stale calls nor the overlapping win add to the savings. For a future run, return a reminder to call `next_target` with each verdict and log stale tickets separately.

The base was `153ca4b2c7a08583ef73b5901d214da5fe986496`.

A separate worker verified the digests of all 68 Lean sources and rebuilt all 53 affected modules through `FLT.lean` with Lean 4.34.1. The source checker and patch replays passed. The consolidated checkpoint is `pr98-562213`. Its 217-token reduction against the pinned 562,430-token PR 98 submission leaves 2,596 more tokens to reach the 0.5% requirement at that baseline. This was a local verification run. The current leaderboard and official judge results were outside the trial.
