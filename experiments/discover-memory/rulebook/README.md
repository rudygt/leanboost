# Proof improvement rules for LeanBoost

This read-only experiment turns source patterns into review suggestions for the discovery loop.
Run it from this directory. It only needs Python 3.11+ and the LeanBoost source checkout.

~~~bash
python3 -B -m unittest -v test_scan
python3 -B scan.py /path/to/TauCeti/TauCeti
python3 -B scan.py --jsonl /path/to/proof-tokens > hints.jsonl
~~~

Each JSON line records a relative file, its SHA-256, a one-based line number, a stable rule name,
a suggested action and `verified: false`. Counts go to stderr with `--jsonl`.
The scanner masks comments and literals using LeanBoost's source reader.
It matches text, so a change of indentation, quoted identifier or multiline term can lead to
a missed or spurious hint. It does not execute Lean or change the scanned tree.

## Rules and counterexamples

| Rule | What to try | When to keep the original |
| --- | --- | --- |
| `term-proof` | Collapse a short `by exact h` or `by rfl` to a term. | A following line supplies more arguments or elaboration needs the tactic's expected type. |
| `direct-lemma` | Take each name in a short simp list and try a direct application in the current goal. | Rewriting under a function, several lemmas or a coercion are necessary. A definition in the list may have no proof to apply. |
| `change-simp` | When `change` exposes one definition for the next `simp`, try adding it to that list. | The target type or normal form matters. A local change at a hypothesis is outside this rule. |
| `finite-setup` | If at least three setups occur in one file, look for a common section for a local instance. Charge the setup once. | The declarations need different instance priorities or definitionally different enumerations. Review other declarations in scope. |
| `omit-scope` | Repeated `omit … in` can suggest moving assumptions to a smaller section or single lemma. | Public binder order, required instances or the signature would change. Route intentional API changes to a separate review. |

Ordinary Lean projects should use normal proof terms. FLT-specific abbreviations belong to the
contest profile. Lean's own unused simp argument diagnostics already have an edit planner in
`src/leanboost/autofix.py`. Use that planner for those diagnostics.

## Evidence

A local scan of Tau Ceti at `de54290a` (Lean 4.36.0-rc1) found 18,039 hints across 7,006
of 19,846 files. The FLT comparison used 68 modules at 560,258 source tokens (Lean 4.34.1).
Repeated setup contributes one hint per file. A line can have multiple kinds of hint.

| Rule | Tau Ceti hints | Tau Ceti files | FLT hints | FLT files |
| --- | ---: | ---: | ---: | ---: |
| term-proof | 256 | 173 | 1 | 1 |
| direct-lemma | 14,076 | 6,009 | 803 | 57 |
| change-simp | 133 | 92 | 59 | 32 |
| finite-setup | 20 | 20 | 19 | 19 |
| omit-scope | 3,554 | 1,509 | 26 | 14 |

- In Tau Ceti commit `40eaa661`, moving assumptions in
  `RepresentationTheory/Quiver/Zigzag/Projective/LinearResolution.lean` took the
  omit count from 18 to zero. Commit `de54290a` took it from two to zero in
  `NumberTheory/NumberField/Cyclotomic/EisensteinPrimary.lean`. These two historical edits
  motivated the matcher. They are training examples and say nothing about precision on new files.
- In `RepresentationTheory/Induction/Mackey/Intertwining.lean` the scanner found eleven
  finite setup lines. Check the different types and section boundaries before suggesting any edit.
- In FLT, Qwen proposed `simp [Real.coneUp, PiLp.single_add]` for `Cone.up_add`.
  It solved the goal without saving tokens. The direct term `PiLp.single_add ..`
  saved five contest tokens and passed the interface comparison and a fresh module compile.
- Sharing a low-priority instance in FLT's M83 compiled. The same file-wide experiment in
  PriceModel left a typeclass problem stuck, and Arch failed a later grind. These failures
  belong in the regression set alongside the passing case.

## Promotion to a verified rewrite

1. Recheck the file hash. Locate the declaration and any affected scope in Lean.
2. Record the baseline profile, warnings and interface. Try a single edit in isolation.
   Use the warm worker to reject failures quickly. Keep the error and the source range.
3. Require the selected objective to improve. For FLT use the official lexer and vocabulary
   checks. For ordinary simplification use the discovery branch's profile and interface checks.
4. Rebuild the combined file and affected imports downstream from a clean output directory.
   Compare the result to the original and retain both failures and successes. Attribute a gain
   to one rule only when its effect was measured separately.
5. Evaluate on held-out modules and later commits. Report attempted sites, verified improvements,
   tokens saved, heartbeat regressions and elapsed time by rule. Keep untested rules opt-in.


## Mine the review history

`history.py` extracts structured `redteam:v1` tags and checklist lines from numbered Tau Ceti
commits. A PR can have several labels or address several findings. Keep one row per PR,
and never pair the labels and findings by position. The notes are untrusted reviewer or author
text. Use the linked diff to check an idea before turning it into guidance for a worker.

~~~bash
python3 -B history.py --repo /path/to/TauCeti --pattern repeated-reasoning > examples.jsonl
git -C /path/to/TauCeti log HEAD --no-merges --grep=redteam:v1 --format='%H%x00%B%x00' | gzip > history.gz
python3 -B history.py --archive history.gz > lessons.jsonl
python3 -B replay.py /path/to/TauCeti fca8ab39 --limit 148 --folder TauCeti > edits.jsonl
python3 -B -m unittest discover -v
~~~

The worker snapshot through `03c4c8828bb` yielded **5,740 distinct tagged PRs**.
Of those, 2,139 mentioned `unnecessary-hypothesis`, 1,454 `long-proof`, 77 `repeated-reasoning`,
77 `rebuilt-instead-of-reused` and 58 `reprovable-from-api`. These counts describe the tagged sample.
They cannot estimate the prevalence in a library or the probability of saving tokens.
Keep API changes separate from proof-only trials, even where an assumption looks unnecessary.

A newer checkout at `cbc82c39a` has 102,001 Lean files under TauCeti. The same five source rules
gave 111,024 hints in 40,465 files. Of these, 82,835 are short simp lists. Prioritize a specific
lemma whose statement fits the goal over presenting all such lists to the worker.

For a separate historical check, the 148-commit window ending at `fca8ab39` contained 256
modifications of existing Lean files. `replay.py` compares counts per file across each edit.
Two independent scope changes removed 17 and 15 hints respectively in
[Basic](https://github.com/TauCetiProject/TauCeti/pull/22403) and
[GaloisAction](https://github.com/TauCetiProject/TauCeti/pull/22400).
Other edits added seven. A lower hint count can also result from deleting a theorem.

### Decisions worth reusing

| Trigger | Trial | Evidence and limitation |
| --- | --- | --- |
| A proof rebuilds a library fact | Search the imported API first. Test the direct lemma with the local goal. | [#43955](https://github.com/TauCetiProject/TauCeti/pull/43955) reused support and bump-function results. Check proof-only imports again after deletion. |
| Two proofs differ by an offset | Abstract the changing value and try a helper. Charge its proof, statement and all call sites. | [#1374](https://github.com/TauCetiProject/TauCeti/pull/1374) shares the analytic isolated-value argument. A shorter longest proof may increase total cost. |
| A profiled rewrite is expensive on a concrete carrier | Try `simp only` with the same equations. Measure elaboration and tokens separately. | [#13008](https://github.com/TauCetiProject/TauCeti/pull/13008) targeted slow matching. A bare `rw` is insufficient evidence. |
| A catalog hit suggests deleting a lemma | Kernel-check both directions, inspect attributes, aliases and generated declarations, then rebuild callers. | [#72251](https://github.com/TauCetiProject/TauCeti/pull/72251) preserved a simp attribute. [#55752](https://github.com/TauCetiProject/TauCeti/pull/55752#issuecomment-7515463073) shows how a cleanup can leave unused imports or hide a reusable fact. |

### Check a statement match

Use `leanboost-lemmas dups` to identify a pair. In a separate scratch Lean file import the two
declarations, then include the contents of [CheckPair.lean](CheckPair.lean) with the imports at
the top. Append a command such as the one below and run `lake env lean` on that file. Keep the
check outside the proof under review. This example requires the snapshot before PR #72251.

~~~lean
#check_pair Finset.prod_Ioc_consecutive' and Finset.prod_Ioc_mul_prod_Ioc
~~~

On one cached Lean 4.38.0-rc2 environment, 840 modules produced 18,673 non-auxiliary theorem
rows. The two repeated keys were the product pair above and its generated additive pair.
Both passed both directions with fresh kernel declarations. Two negative checks rejected a
universe-count mismatch and distinct statements at matching universe counts. Count one
source edit here because of `@[to_additive]`. This command checks direct reuse in the given
universe order. A failure can reflect universe ordering or resource limits. A success still
requires checking for dependency cycles, visibility, simp attributes and callers after deletion.

## Rotate between modules

Run `python3 -B shuffle.py hints.jsonl --history attempts.txt --exclude busy.txt --cooldown 10 --limit 5`
to select up to five distinct paths from a scan. Keep one relative path per line in each text
file. Record every actual attempt in chronological order, including attempts without wins.
List frozen files and active assignments in `busy.txt`. A single coordinator should distribute
one list across the workers. This command does not reserve tasks or modify the history.

The last ten attempts in this example are ineligible even if that leaves slots empty. Among
the remaining paths, fewer previous attempts come first. Ties are shuffled without weighting
by number of hints. Add `--seed 42` for a reproducible order. Use a fresh scan after rebasing.
