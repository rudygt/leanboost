# Scoped builds (experimental)

When you change one module, Lake rebuilds every module that transitively imports it: the changed
module's `.olean` content hash changed, so every dependent is marked out of date. For a foundational
module that is thousands of modules — the *importer closure*.

Most of that work is unnecessary. A change to a module can **affect** a module that imports it only
if it changes the first module's **public interface** — the part the Lean module system exports to
importers:

- the signature of an exported declaration, or
- an exported environment-extension entry: an `instance`, a `@[simp]` lemma, `notation`, `macro`,
  `syntax`, or any other global `attribute`.

An edit confined to proof terms (`:= by ...`), `private` declarations, or comments preserves the
public interface, so its importers do not need to be re-elaborated — even though Lake's content hash
still marks them out of date. Detecting that lets a build skip the importer closure and rebuild only
the changed modules: it recovers the rebuild that Lean's own module system elides for the
interface-preserving case, without a full module-system migration.

`leanboost.interface` is the source-level detector for this. It does not build anything; it answers
one question — *did this change touch the public interface?* — which a build driver can use to decide
whether the importer closure is safe to skip.

## API

```python
from leanboost.interface import change_interface_delta

# Map each MODIFIED EXISTING module to (base source, new source).
delta = change_interface_delta({
    "My.Module": (base_src, new_src),
})

if not delta.changed:
    # Every modified module preserved its public interface:
    # build only the changed modules and skip the importer closure.
    ...
else:
    for name, d in delta.per_module.items():
        if d.changed:
            print(name, "->", d.reason())   # e.g. "new global x1 (@[simp] theorem foo ...)"
```

- `change_interface_delta(modules) -> ChangeInterfaceDelta` — `modules` maps a module name to
  `(base_src, new_src)`. `.changed` is `False` exactly when every modified module preserves its
  public interface; `.per_module` holds the per-module verdicts.
- `interface_delta(base_src, new_src) -> InterfaceDelta` — one module. `.changed`, plus the counts
  `.signature_changes` and `.new_attributes` (with `.signature_samples` / `.attribute_samples`), and
  `.reason()` for a short human-readable explanation.
- `strip_comments(text) -> str` — the Lean comment/docstring stripper the diff is built on, exposed
  for reuse.

## What counts as an interface change

Conservative by design — safe to gate a build on, with CI as the backstop. A change is flagged
interface-*changing* if either:

- **a code line was removed or changed** (after comments and docstrings are stripped). This catches
  any changed or removed signature. It also flags a pure proof-body rewrite, which is importer-safe —
  a safe-but-missed win, not a soundness hole.
- **an added line registers a global environment-extension entry** — a channel marker anywhere inside
  `@[...]` (`simp`, `instance`, `to_additive`, `norm_num`, …), a channel-introducing command
  (`instance`, `notation`, `macro`, `syntax`, `infixl`, …), an `attribute [...]` command, or
  `deriving`.

Otherwise the change is interface-*preserving* and the importer closure is safe to skip.

## What the caller owns

`change_interface_delta` only sees the modules you hand it source for. You own:

- **the import graph** — which modules import the changed ones (the closure to skip).
- **deletions** — a deleted module is interface-changing (its importers must now import something
  else). Account for it yourself; do not rely on the classifier.
- **new files** — a brand-new file is interface-preserving by construction (nothing imported it at
  the base, so even a new `@[simp]` in it cannot reach an existing importer). Do **not** pass new
  files to `change_interface_delta`; build them, but they add nothing to the closure.

## Residual gaps

Two rare cases the source-level detector can miss, both caught by a normal CI rebuild:

- a **custom macro** that expands to a global channel without a literal marker in the source;
- **name shadowing** — a new declaration that changes how an unqualified name resolves in a
  downstream module.

The fully sound version compares the base and new `.olean` environment-extension entries directly;
that is future work. Until then, run this only where a CI rebuild backstops a missed interface change.

## Status

Experimental, and a library API only — there is no `leanboost-session` command for it yet, and the
build integration that skips the importer closure is in progress. The classifier itself is covered by
`tests/test_interface.py`.
