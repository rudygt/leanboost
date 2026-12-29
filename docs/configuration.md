# Configuration

| Variable | Effect |
|---|---|
| `LEAN_SYSROOT` | use this Lean toolchain |
| `LEANBOOST_CACHE` | cache directory (default `~/.cache/leanboost`) |
| `LEANBOOST_SESSION_DIR` | the daemon's directory (its socket and log); default: one per project under the cache |
| `LEANBOOST_SOCKET_DIR` | where the daemon's socket goes when the session directory's path is too long for a Unix socket (104 bytes on macOS, 108 on Linux); default `/tmp/leanboost-<uid>`, which must be a directory only you can use |
| `LEANBOOST_SESSION_NO_START=1` | reuse an externally managed session daemon; never stop, replace, or start one |
| `LEANBOOST_MAX_OPEN` | sets of imports a project keeps warm workers for (default 2); a set of imports that requests are using is never closed, so there can be more for a while: the sets past the limit close, least recently used first, when a worker starts for another set of imports |
| `LEANBOOST_REPLICAS` | workers per set of imports, so that checks of different files run at the same time (default: the number of CPUs, at most 4); another one starts only while a request waits for a worker and the memory budget has room (also `leanboost-session serve --replicas`) |
| `LEANBOOST_MAX_FILES` | files whose checkpoints each worker keeps, least recently checked dropped first (default 16) |
| `LEANBOOST_SESSION_IDLE` | seconds before an idle daemon stops (default 900) |
| `LEANBOOST_MEMORY_PERCENT` | share of the machine's memory (or the container's limit) a project's warm workers may hold together (default 50); past it, idle workers are closed, least recently used first, and no extra worker starts for a set of imports (also `leanboost-session serve --memory-percent`) |
| `LEANBOOST_NATIVE_PRELOAD` | colon-separated native libraries to load into workers |
| `LEANBOOST_NO_NATIVE=1` | never load native libraries |
| `LEANBOOST_NO_FORK` | `1` runs each request in the warm worker itself instead of a `fork()` of it: the default on macOS, where forking a worker that has imported Mathlib takes a second or more. A request stops at its timeout through Lean's cancel token; code that never checks it (`sleep`, a native loop) takes the worker down, and the next request starts another. `0` forks, the default elsewhere |
| `LEANBOOST_NATIVE_HINT=0` | never suggest `leanboost-session native` (for setups that build native code their own way) |
| `LEANBOOST_CHECK_FIX=1` | `check` applies Lean's fixes without `--fix` (`--no-fix` turns them off) |
| `LEANBOOST_LEMMA_DB` | lemma index that `check` takes name suggestions from (default: the project's) |
| `LEANBOOST_ENGINE` | where workers run: `local` (default), `remote` or `firecracker`; also the config file's `engine` |
| `LEANBOOST_LEAN` | the Lean that runs warm workers on this machine: `official` (default) or `slean`, see [below](#workers-on-slean-experimental); also the config file's `lean` |
| `LEANBOOST_CONFIG` | the config file (default `~/.config/leanboost/config.toml`) |

## Workers on slean (experimental)

[slean](https://github.com/vjeux/slean) is a rewrite of the Lean toolchain in Rust that aims to give the same results
faster. With `LEANBOOST_LEAN=slean`, or `lean = "slean"` in the config file, this machine's warm workers run on it, and
your project stays on official Lean:

```bash
elan toolchain install vjeux/slean:v4.36.0-slean.1.28.0   # the Lean version of your project
LEANBOOST_LEAN=slean leanboost check MyProject/File.lean
LEANBOOST_LEAN=official leanboost check MyProject/File.lean   # back again
```

- leanboost takes the newest installed slean for the Lean version that `lean-toolchain` names. Workers read the `.olean`
  files that official Lean and Lake built, and Lake still builds them.
- A C compiler (`cc`) has to be on `PATH`: slean brings none, and leanboost compiles its worker once per toolchain.
- **Check the final result with official Lean** (`lake build`). slean is young, and its kernel is another program.
- A worker needs more memory. With `import Lean` on Lean 4.34.1 it had 1.4 GB of its own, against 0.1 GB on official
  Lean, which maps its library from disk. `LEANBOOST_REPLICAS=1` keeps one worker per set of imports.
- Native Mathlib (`leanboost-session native`) is not loaded, since it is compiled for the official runtime.
- Tested on Linux with slean 1.28.0 for Lean 4.34.1. The `remote` and `firecracker` engines do not use this setting.

A project whose `lean-toolchain` itself names slean works too: leanboost then has Lake write `.olean` files
(`SLEAN_PACK=0`), which it needs.

The variables of the `remote` and `firecracker` engines are listed in [Engines](engines.md#variables).
The engine and the remote's settings can also live in a [config file](engines.md#config-file),
which `leanboost-session remote use` writes; a variable that is set wins over it.
