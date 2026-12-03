# leanboost

A fast Lean 4 verification loop for AI agents.

Agents that write Lean spend most of their time and tokens waiting on builds, re-reading
long files and repeating mechanical mistakes. leanboost keeps Lean warm and answers in place:

- **Warm file sessions**: check, goals and tactic tries against an already-elaborated file
  prefix, instead of a cold `lake env lean` per attempt.
- **Lean's own fixes, applied**: unused simp arguments, deprecated names and "Try this"
  suggestions are fixed in place and kept only when a re-check adds no new diagnostics.
- **Does this already exist?**: every theorem of a project, its dependencies (Mathlib) and
  the toolchain, keyed by its normalized statement, so a lemma is found whatever its name,
  binder names, universe names or which binders are implicit. The same index suggests the name an unknown identifier
  most likely meant.

Status: pre-release, being extracted from a private research codebase. Linux only (the
session worker forks).

## Use

Requires Python 3.11+, [elan](https://github.com/leanprover/elan) with the project's
toolchain installed, git and a C compiler. Run the commands inside a built Lake project.

```sh
# Check files incrementally; a background daemon keeps one warm worker per import set.
leanboost-session check MyProject/Foo.lean
leanboost-session goals MyProject/Foo.lean 42
leanboost-session try MyProject/Foo.lean 42 "simp [Nat.add_comm]"

# Index every built theorem (Mathlib: about a minute, then only what was rebuilt).
leanboost-lemmas index
leanboost-lemmas lookup "[DecidableEq α] (s t : Finset α) : #(s ∪ t) + #(s ∩ t) = #s + #t" --open Finset
leanboost-lemmas lookup --name card_union
leanboost-lemmas dups MyProject.Foo   # theorems of a module already proved elsewhere
```

The first session builds its worker: leanboost clones the
[Lean REPL](https://github.com/leanprover-community/repl) at the tag of your toolchain's Lean
version, builds it, and links the worker against it under `~/.cache/leanboost`. Set
`LEANBOOST_REPL_DIR` to use a REPL build of your own. The lemma catalog lives in the project
at `.lake/leanboost/lemmas.sqlite`.

When the project has built `Mathlib:shared` (`lake build Mathlib:shared`), workers load the
native Mathlib libraries so tactics run compiled code.

## Publishing hygiene

Every commit passes `scripts/check-public.py`, which refuses home-directory paths, cloud
account ids, credentials, private keys and personal email addresses. CI runs it on each push.
