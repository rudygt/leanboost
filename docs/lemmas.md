# Finding lemmas: `leanboost-lemmas`

```sh
leanboost-lemmas index                 # scan everything built; later runs rescan only what changed
leanboost-lemmas lookup "[DecidableEq α] (s t : Finset α) : #(s ∪ t) + #(s ∩ t) = #s + #t" --open Finset
leanboost-lemmas lookup --algebraic "(x : ℝ) : 1 - Real.sin x ^ 2 = Real.cos x ^ 2"
leanboost-lemmas lookup --name card_union
leanboost-lemmas dups MyProject.Foo    # theorems in a module that are already proved elsewhere
```

```
key be8196982ad8e638661dba6bccd42577, elaborated in 0.14 s: 1 match(es)
mathlib	Finset.card_union_add_card_inter	Mathlib.Data.Finset.Card
```

## What a lookup matches

`lookup` elaborates the statement in a warm session worker. It then compares the statement's
key with the index.

The key does not depend on:
- binder names;
- universe names;
- which binders are implicit;
- `>`, `≥` and `≠`, which match `<`, `≤` and `¬ =`.

The key does depend on the order of the binders, unless you add `--algebraic`. `lookup` finds restatements, not more general
lemmas: `0 ≤ x * y` stated for `ℝ` does not find `mul_nonneg`, which is stated for any ordered
semiring.

## The same up to algebra: `--algebraic`

`lookup --algebraic` also finds theorems that say the same after ring arithmetic, and with the variables and
hypotheses in another order. Lean then applies each one to your statement, and you get the tactic that worked:

```
$ leanboost-lemmas lookup --algebraic "(x : ℝ) : 1 - Real.sin x ^ 2 = Real.cos x ^ 2"
key 6278809ff46975f7ad30fb20446a1b0a, elaborated in 0.07 s: 0 match(es)
the same up to ring arithmetic and the order of variables and hypotheses: 4 more
mathlib	Real.sin_sq	Mathlib.Analysis.Complex.Trigonometric	proves it: linear_combination -(Real.sin_sq x)
...
```

- **What it sees through.** `a - b = c` and `a = c + b`, an equation and its multiples, `¬ y < x` and `x ≤ y`, `n < m`
  and `n + 1 ≤ m` for whole numbers, `f (x + y)` and `f (y + x)`.
- **Where it knows the arithmetic.** In `ℕ`, `ℤ`, `ℚ`, `ℝ`, `ℂ`, and in a type that the statement itself makes a
  commutative (semi)ring or field, as `[CommRing R]` does.
- **`[general]`** marks a lemma about every type with some structure, found from its case for `ℕ`, `ℤ`, `ℚ`, `ℝ` or `ℂ`:
  `4 * a * b ≤ (b + a) ^ 2` for real numbers finds `four_mul_le_pow_two_add`. Lean checks that the type has the
  structure. The lemma can be about one such type only, not about a ring and a module over it.
- **`[not proved]`** marks a theorem that only the key suggests. Often it does say the same and the tactics tried are too
  weak; sometimes it does not, as when two statements differ in an instance only, which the key leaves out.
- **`[not imported]`** marks one that Lean could not check, since the statement's imports do not include it.
- **`arithmetic alone proves it`** means that no lemma is needed: `ring`, `linarith` or `omega` does it.
- With `--json`, `proof` is the tactic and `intro` the names that it uses for the variables and hypotheses, in order.

An index made by an older leanboost has no such keys. Run `leanboost-lemmas index` once more; it then scans every module
again.

## Options

- **The statement's context.** By default the statement uses the imports `Mathlib` (or `Init`
  if the project has no Mathlib). Add `--import`, `--open`, or `--file` to elaborate it
  inside one of your files, with that file's imports and local definitions.
- **What the index reads.** `index` reads the compiled `.olean` files directly; it imports and
  elaborates nothing.
- **Where the index lives.** The index is at `.lake/leanboost/lemmas.sqlite` in your project.
  `lookup --catalog OTHER.sqlite` also searches an index built elsewhere, read-only, such as one
  that covers modules your checkout has not built. It lists only declarations your own index
  does not have, after your own index's matches.
- **What `dups` is for.** Run `dups` before you submit a module. It shows each new theorem
  that restates one already in Mathlib or in your project.

## Measured

The algebra keys, on Mathlib and what a project of papers adds to it (11,556 modules, 556,097 theorems; 16 cores, 8 of
them for the scan): the scan takes 44 s, and 33 s without the keys and in one process, as before. A lookup with
`--algebraic` takes 0.3 to 1.2 s once the session is warm, and up to 6 s if Lean cannot confirm some of the theorems. Of 400 random pairs of theorems that only the algebra key
finds equal, Lean proved one from the other in 376; `linarith` or `omega` proves 45 of these without the other theorem. Of 1,881 random general lemmas, 1,630 are found
from their case for `ℝ`, and Lean confirmed 393 of the 419 of these that it was asked about.

On the [PFR project](https://github.com/teorth/pfr) (Mathlib, PFR and the toolchain: 11,710
modules, 568,343 theorems), on one Linux machine (16 cores):

| What | Time |
|---|---|
| First `leanboost-lemmas index` | 46 s |
| Index again when nothing was rebuilt | 0.6 s |
| Look up a statement, session warm | about 0.15 s |

On Tau Ceti's 37,000 built modules, indexing again when nothing was rebuilt takes 1.1 s, so an
agent can run `index` at the start of each task.
