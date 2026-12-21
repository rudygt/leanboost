# Configuration

| Variable | Effect |
|---|---|
| `LEAN_SYSROOT` | use this Lean toolchain |
| `LEANBOOST_REPL_DIR` | use this REPL build instead of cloning one |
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
| `LEANBOOST_NO_PACK=1` | never use the `.olean` pack that `leanboost-session pack` made (prototype, Linux) |
| `LEANBOOST_NO_FORK` | `1` runs each request in the warm worker itself instead of a `fork()` of it: the default on macOS, where forking a worker that has imported Mathlib takes a second or more. A request stops at its timeout through Lean's cancel token; code that never checks it (`sleep`, a native loop) takes the worker down, and the next request starts another. `0` forks, the default elsewhere |
| `LEANBOOST_NATIVE_HINT=0` | never suggest `leanboost-session native` (for setups that build native code their own way) |
| `LEANBOOST_CHECK_FIX=1` | `check` applies Lean's fixes without `--fix` (`--no-fix` turns them off) |
| `LEANBOOST_LEMMA_DB` | lemma index that `check` takes name suggestions from (default: the project's) |
| `LEANBOOST_ENGINE` | where workers run: `local` (default), `remote` or `firecracker`; also the config file's `engine` |
| `LEANBOOST_CONFIG` | the config file (default `~/.config/leanboost/config.toml`) |

The variables of the `remote` and `firecracker` engines are listed in [Engines](engines.md#variables).
The engine and the remote's settings can also live in a [config file](engines.md#config-file),
which `leanboost-session remote use` writes; a variable that is set wins over it.
