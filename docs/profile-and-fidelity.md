# Profiling and fidelity

When optimizing slow proofs or simplifying verbose ones, you need both a fast deterministic
yardstick and a strict check that statements, definitions, and axioms did not drift.

## Review a proof rewrite

```sh
leanboost review MyProject/Foo.lean
leanboost review MyProject/Foo.lean --base main --require-simpler
leanboost review MyProject/Foo.lean --content /tmp/candidate.lean
leanboost review MyProject/Foo.lean --edits /tmp/patch.json --json
```

By default, `review` compares the working file with the same path at Git `HEAD`. Use
`--base REV` to choose another revision. With [an overlay](sessions.md#dry-run-overlays---content-and---edits),
the file on disk becomes the baseline and the overlay is the candidate. This works outside Git
and accepts `-` for stdin. The command leaves the source file and Git index untouched.

Both versions must elaborate. The review runs the fidelity checks below with
`--strict-binder-names` and `--forbid-added-public`, then reports the change in tactics,
tokens, heartbeats and warnings. Use `--require-simpler` to require the profile's
`pareto-simpler` verdict as well. A shorter proof of a different theorem still fails.

| Exit | JSON `status` | Meaning |
| --- | --- | --- |
| 0 | `passed` | The candidate passes the requested checks. |
| 1 | `failed` | The candidate has Lean errors, fails fidelity or misses a required improvement. |
| 2 | `invalid` | Check the file, revision, overlay or changed import header. |
| 3 | `unchecked` | The baseline failed to elaborate or the session could not complete the review. |

Use this on **one trusted file** with unchanged imports and module header. Both versions use
the current toolchain, project options and dependencies. Lean can run code during elaboration,
and the session can build missing or stale imports. A pass permits existing `sorryAx`
dependencies and changes to private helper lemmas under the rules below. Build the project
with Lake to check downstream files or changes across modules.

## Per-command profiling: `leanboost-session profile`

```sh
leanboost-session profile MyProject/Foo.lean --save base.json
leanboost-session profile MyProject/Foo.lean --sort heartbeats --top 10
leanboost-session profile MyProject/Foo.lean --sort tokens --baseline base.json
leanboost-session profile MyProject/Foo.lean --fresh --baseline base.json
```

Each command reports elaboration time (`elab_ms`), deterministic `heartbeats`
(`IO.getNumHeartbeats`), substantive `InfoTree` `tactics`, syntax `tokens`, and line span.

- `--sort` ranks commands by `heartbeats` (default), `time`, `tactics`, or `tokens`.
- `--fresh` re-elaborates every command from a clean state with warm imports; without it,
  unchanged prefix commands are reused from the warm session.
- With `--baseline base.json`, `profile` reports total and per-declaration deltas plus an
  anti-golf **`pareto-simpler`** verdict: the candidate must compile with no new warnings
  (each of its warnings must be one the baseline has in the same declaration; `new_warnings`
  lists any that are not),
  use strictly fewer tactics or syntax tokens (with neither increasing), and stay within
  `+5%` of baseline heartbeats. Packing tactics onto one line with `;` does not reduce
  `tactics` or `tokens`, and replacing explicit proofs with slow search tactics fails the
  heartbeat guard.

## Exact semantic fidelity: `leanboost-session fidelity`

```sh
leanboost-session fidelity MyProject/Foo.lean --save base_iface.json
leanboost-session fidelity MyProject/Foo.lean --baseline base_iface.json
```

`fidelity` extracts every non-auxiliary declaration's visibility, kind, universe parameters,
type hashes, non-theorem (`def`) body hash, attributes, reducibility, instance priority, and
transitive kernel axioms (as `#print axioms` reports them, also in `module` files), and verifies
against `--baseline` that:

- no public declaration was removed or changed kind or universe parameters;
- every public declaration's type is alpha-equivalent with the same binder info
  (`--strict-binder-names` also rejects binder renames);
- no non-theorem (`def`) body changed (private helper prefixes from `deriving DecidableEq`
  are normalized so comparisons remain invariant across scratch copies);
- every public declaration has the same attributes (`@[simp]`, `@[irreducible]`, ...), and the
  file's `attribute [...]` commands are unchanged. Attributes are compared as written, so moving
  one between `@[...]` and an `attribute` command counts as a change;
- every public declaration keeps its reducibility, whether it is an instance and with which
  priority, and whether it is a class, as Lean's environment records them. These catch changes
  no attribute shows: `abbrev` to `def`, `instance` to `def`, a new `(priority := ...)`;
- no private definition that both versions have changed its type or value, since public
  definitions that use it would mean something else. Private theorems' proofs may change;
- no declaration gained new axioms, and `sorryAx` appears only where the baseline had it. A `module` file
  imports theorems without their proofs; from Lean 4.38 on, `fidelity` asks `lake collect-axioms` for the axioms
  of those. One whose proof cannot be loaded is listed as `unresolved import <name>`, so using it is refused;
- every `example` is still there with the same statement, and uses `sorry` only where the baseline did.
  Statements are compared as written. New examples may be added.

A baseline that failed to elaborate, or that is not a `fidelity` snapshot, fails the check
(`baseline_invalid`), and `profile` never calls a candidate `pareto-simpler` than a baseline that
failed. `--save` and `--baseline` must name different files.

Adding or removing `private` helper lemmas passes; `--forbid-added-public` also rejects new
public declarations. Exit code is `0` on `PASS` and `1` on `FAIL`.

Both `profile` and `fidelity` also accept `--content` and `--edits`
([Dry-run overlays](sessions.md#dry-run-overlays---content-and---edits)) to evaluate a candidate
against `--baseline` without modifying the file on disk.
