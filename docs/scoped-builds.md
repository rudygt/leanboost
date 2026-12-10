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
  `.signature_changes`, `.new_attributes` and `.other_changes` (with `.signature_samples` /
  `.attribute_samples` / `.other_samples`), and `.reason()` for a short human-readable explanation.
- `strip_comments(text) -> str` — the Lean comment/docstring stripper the diff is built on, exposed
  for reuse.

## What counts as an interface change

Conservative by design — safe to gate a build on, with CI as the backstop. Comments and docstrings
are stripped first. A change then **preserves** the interface only when it consists of:

- whitespace, comment or docstring edits, and
- additions that are provably outside the interface of existing code: complete new declarations
  (`theorem`, `lemma`, `def`, `abbrev`, `example`, `opaque`, `inductive`, `structure`, with optional
  `private`/`protected`/`public`/`noncomputable`/`nonrec`/`partial`/`unsafe`) that
  - are inserted at a declaration boundary, not inside an existing declaration;
  - carry no attribute other than `nolint`, `inline`, `noinline` or `specialize`, and no `deriving`;
  - introduce no name (declaration, field or constructor) that later code of the same module
    mentions, since that code could now resolve the name differently;
- scope and context commands (`namespace`, `section`, `open`, `variable`, `universe`, `set_option`,
  `include`, `omit`, `end`) only where they cannot reach existing code: inside a scope the addition
  itself opens and closes, as an `… in` prefix of a new declaration, or followed by nothing but `end`.

Everything else **changes** the interface:

- **a removed or edited code line** (`signature_changes`): a changed signature or definition value
  is never missed. A pure proof-body rewrite is flagged too, which is importer-safe — a missed win,
  not a soundness hole.
- **a new global environment-extension entry** (`new_attributes`): any attribute outside the short
  inert list, on a new declaration or on an existing one (`@[simp]` on its own line above it,
  however the `@[...]` is laid out across lines); an `instance`, `class`, `notation`, `macro`,
  `syntax`, `infixl`, … with any modifier (`public`, `noncomputable`, `scoped`, …); an `attribute`
  command with or without `scoped`/`local`; `deriving`.
- **any other addition not proven safe** (`other_changes`): a line inserted inside an existing
  declaration (a structure field, an inductive constructor, a binder line, a `match` arm of a
  definition); an `export`; an `import`, except a private one in a file of Lean's module system (a
  plain `import` after the `module` header is not visible to importers; `public import` is, and in a
  non-module file every import is transitive); a scope or context command that reaches existing
  code; a new name that existing code below now resolves to; an `axiom`; any command not recognized
  above (custom commands are flagged, not assumed safe).

## What the caller owns

`change_interface_delta` only sees the modules you hand it source for. You own:

- **the import graph** — which modules import the changed ones (the closure to skip).
- **deletions** — a deleted module is interface-changing (its importers must now import something
  else). Account for it yourself; do not rely on the classifier.
- **new files** — a brand-new file is interface-preserving by construction (nothing imported it at
  the base, so even a new `@[simp]` in it cannot reach an existing importer). Do **not** pass new
  files to `change_interface_delta`; build them, but they add nothing to the closure.

## Residual gaps

Two rare cases the source-level detector cannot see, both caught by a normal CI rebuild:

- a new public declaration can change how an **importer** resolves an unqualified name or dot
  notation (the detector checks the changed module's own later code, but it is not given importers'
  source);
- a new private import can change how the module's own existing statements elaborate (a newly
  visible instance is tried first), which changes their exported form.

The fully sound version compares the base and new module's environment-extension entries
semantically; that is future work. A byte comparison of the `.olean` does not do: a rebuilt module's
`.olean` is not byte-identical to the CI-built one even when its interface is unchanged. Until then,
run this only where a CI rebuild backstops a missed interface change.

## Status

Experimental, and a library API only — there is no `leanboost-session` command for it yet, and the
build integration that skips the importer closure is in progress. The classifier itself is covered by
`tests/test_interface.py`.
