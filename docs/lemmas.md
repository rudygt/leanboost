# Finding lemmas: `leanboost-lemmas`

```sh
leanboost-lemmas index                 # scan everything built; later runs rescan only what changed
leanboost-lemmas lookup "[DecidableEq α] (s t : Finset α) : #(s ∪ t) + #(s ∩ t) = #s + #t" --open Finset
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

The key does depend on the order of the binders. `lookup` finds restatements, not more general
lemmas: `0 ≤ x * y` stated for `ℝ` does not find `mul_nonneg`, which is stated for any ordered
semiring.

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

On the [PFR project](https://github.com/teorth/pfr) (Mathlib, PFR and the toolchain: 11,710
modules, 568,343 theorems), on one Linux machine (16 cores):

| What | Time |
|---|---|
| First `leanboost-lemmas index` | 46 s |
| Index again when nothing was rebuilt | 0.6 s |
| Look up a statement, session warm | about 0.15 s |

On Tau Ceti's 37,000 built modules, indexing again when nothing was rebuilt takes 1.1 s, so an
agent can run `index` at the start of each task.

See the [experimental proof directory](proof-directory.md) for cross-project searches inside proofs.
