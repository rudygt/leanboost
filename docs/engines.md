# Engines: where workers run

A worker is the process that keeps a file's imports loaded. `LEANBOOST_ENGINE` (or the
[config file](#config-file)) chooses where workers run:

| Engine | Where | Needs |
|---|---|---|
| `local` (default) | a warm process per set of imports on this machine; each request in a `fork()` of it on Linux, in the process itself on macOS | nothing more |
| `remote` | on another machine, reached over SSH | SSH access to a Linux host |
| `firecracker` | in KVM microVMs on this machine, cloned from memory snapshots | `/dev/kvm`, Firecracker |

`local` is what the measurements in the README use. `remote` and `firecracker` are new in 0.3.0.
All engines implement the same small interface (`leanboost/engine.py`), so the commands and
their output are the same whichever engine runs them.

## `remote`: workers on another machine

The remote engine runs workers on a server you can reach over SSH. Your machine keeps the
files and the daemon; the server keeps the warm workers.

- The connection is an SSH forward of a Unix socket (`ssh -L local.sock:remote.sock`). The
  server opens no TCP port.
- Only your project's own `.olean` files that the checked file imports are uploaded, each once,
  by SHA-256. The server fetches pinned dependencies such as Mathlib itself, from your
  `lake-manifest.json`.
- Several local worktrees of the same project share the server's warm workers.

### Set up

The server needs Linux, `python3`, `git`, `curl`, and SSH access with a key (`BatchMode`).
From inside your project:

```sh
leanboost-session remote setup my-server
```

This installs elan and your project's toolchain on the server if they are missing, copies this
leanboost to it and starts its server, fetches the project's dependencies from
`lake-manifest.json`, builds Mathlib's native tactics (`--no-native` skips this) and warms an
`import Mathlib` worker (`--no-warm` skips this). The first setup of a Mathlib project can take
a while; later ones reuse what is there.

Then save the server as your remote, and check files as usual:

```sh
leanboost-session remote use my-server              # once: checks now run on my-server
leanboost-session check MyProject/Foo.lean
leanboost-session remote use --off                  # back to local checks
```

`my-server` is anything `ssh` accepts as a target; a `Host` alias in `~/.ssh/config` keeps the
key and user there. `--ssh` replaces the SSH command, for example `ssh -i /path/to/key`, and
`--engine` sets how the server runs workers (below). `remote use` writes these to
[`~/.config/leanboost/config.toml`](#config-file), so every new shell, an agent's included,
picks them up; `remote use` alone shows what is in effect. The `remote` commands below then
default to the saved server.

Setup is optional: when the server is not running, because it was never set up or stopped
after an idle hour, the first check starts it, installing the toolchain and fetching
dependencies as it goes. `check` prints what it is waiting on to stderr while it does.

The same settings can come from the environment instead, which wins over the file:
`LEANBOOST_ENGINE=remote`, `LEANBOOST_REMOTE=my-server` and `LEANBOOST_REMOTE_SSH`.
`LEANBOOST_REMOTE` can also be `unix:///path/to/server.sock`, for a socket that is already
forwarded or local. For dry-run
overlays on an existing socket, run a server version that supports overlays. Older servers
reject overlay requests and can still serve regular disk checks.

### Projects with a Lake cache

When your project's CI publishes its outputs with `lake cache put`, the server can download them
instead of getting them from you, which helps on a slow uplink:

```sh
export LEANBOOST_REMOTE_ARTIFACTS=https://cache.example.org/artifacts/owner/repo
```

leanboost finds a module's archive through the revision maps that `lake cache get` left on your
machine. The server keeps only files whose SHA-256 you asked for; you upload the rest. The setting
names one project's cache: with several projects, set it in each one's environment, not in the
config file.

### `lake build` on the server

A session on the remote engine can also build modules there (op `build` of the session daemon,
`FileSessionPool.remote_build` in Python). It takes the target modules and a commit of the
project's public repository. The server checks that commit out in its own clone of `origin`,
writes the files you changed, runs `lake build`, and sends back the outputs that the project's
cache does not have. Modules your machine compiled since the session started are sent along, so
the server does not compile them again. They go into your Lake cache with `lake cache unstage`, so your own
`lake build` restores them. That build is still the one to trust: it compiles whatever
the server did not deliver, and it prints the errors.

A check does this by itself: when a module that the file imports was edited, the server compiles it
before `lake build` runs here. So there is no need to build an edited module before checking its importers.

A `build` request to the session can also carry `checks`: commands, such as the project's linters, that
run on the server after the build, all at the same time, with scripts the client sends along. The
answer has each one's output and exit status. One that cannot start, or is not done within its time
limit (10 minutes unless it names one), has an `error` instead and does not affect the others.

Each client has its own clone and Lake cache on the server, so what one client sends or compiles is
not handed to another. That is no protection from a client's code itself: every build runs as the
server's user, so only let people you trust use a server.

- `origin` must be readable without a login. A user name or token in its URL is not sent.
- Run `remote setup` first: a build does not fetch the project's dependencies.
- One build runs at a time, and others wait for it. It stops when its client is gone, or when 90 % of the
  server's memory is in use.
- Set `LEANBOOST_REMOTE_ARTIFACTS` for a large project; without it the server compiles every
  module the targets import.

### Manage the server

```sh
leanboost-session remote status my-server          # the server's state, as JSON
leanboost-session remote status my-server --stats  # latency per operation, upload hit rate, snapshots, host memory and disk
leanboost-session remote stop my-server
```

On the server, `--engine` (or `LEANBOOST_REMOTE_BACKEND` on the client) picks how workers run:
`firecracker` when `/dev/kvm` is usable and Firecracker and a guest kernel are found, otherwise
`local`; that is `auto`, the default. The server stops after an hour without requests.

### Kimina-compatible API

The server also answers the [Kimina Lean server](https://github.com/project-numina/kimina-lean-server)
endpoints `POST /api/check` and `POST /verify`, so tools written for Kimina can use it.

```sh
leanboost-session remote tunnel my-server --sock ~/.leanboost/kimina.sock   # a private Unix socket
LEANBOOST_REMOTE_TOKEN=... leanboost-session remote tunnel my-server        # http://127.0.0.1:8000 (--port to change)
```

```sh
curl -s --unix-socket ~/.leanboost/kimina.sock http://localhost/api/check -H 'Content-Type: application/json' \
  -d '{"snippets": [{"id": "1", "code": "import Mathlib\ntheorem t : 2 + 2 = 4 := by norm_num"}], "timeout": 60}'
```

### Access

The server's socket lives in a directory only your user on the server can open, so anyone who
can use it can already run commands as you there.

A tunnel on TCP `127.0.0.1` is different: every local user can reach it. The server requires a
bearer token (`Authorization: Bearer ...`) only when `LEANBOOST_REMOTE_TOKEN` (or
`LEAN_SERVER_API_KEY`) is set in its own environment, and reports whether it does as
`auth_required` in `/health`. `remote tunnel` therefore opens a TCP tunnel only when the token is
set locally and the server reports `auth_required: true`, so set it on both sides
(`--allow-unauthenticated` overrides this); `--sock` forwards to a Unix socket that only you
can open instead.

The server removes the token from its environment when it starts, so a checked file does not find it
there. With the `local` and `unix_socket` engines the file's code still runs as the server's user.

A daemon that refuses your token is left running: starting or reaching it fails with an error
that says so, instead of a second daemon replacing its socket.

## `firecracker`: workers in microVMs

The Firecracker engine runs each worker in a networkless KVM microVM, and talks to it over
`AF_VSOCK`. The first time a regular check needs a set of imports, a microVM loads them and answers
the request itself. Its memory is then saved as a snapshot in the background, and the worker
moves to a copy-on-write clone of the snapshot. A later worker for the same imports restores a
clone in milliseconds instead of loading them again. A proof runs with no network and sees only
the microVM's own disks.

A dry-run overlay on a cold context waits for the snapshot before the worker checks the candidate.
If the snapshot fails, the builder can still check the candidate in its private VM.

```sh
LEANBOOST_ENGINE=firecracker leanboost-session check MyProject/Foo.lean
```

It also runs as the backend of a `remote` server, which picks it by default where it can.

Requirements:

- Linux with `/dev/kvm` readable and writable by your user.
- A Firecracker binary (written against Firecracker 1.18's snapshot API): `LEANBOOST_FC_BIN`,
  `firecracker` on `PATH`, or `firecracker-v*-<arch>` under the work directory.
- A guest kernel: `LEANBOOST_FC_KERNEL`, or a `vmlinux*` file under the work directory or `~/fc`.
- `mkfs.ext4`. The guest's root file system is built from the Lean toolchain and the worker,
  on top of a base system: `LEANBOOST_FC_BASE_ROOTFS` (a directory), `LEANBOOST_FC_SQUASHFS`,
  or a `*squashfs*` file under the work directory or `~/fc` (needs `unsquashfs`). Without one,
  a minimal system is copied from the host.
- Preferably XFS for the work directory (`LEANBOOST_FC_DIR`, default
  `~/.cache/leanboost/firecracker`): snapshots are then copied as reflinks, in milliseconds. On
  ext4 they are sparse copies.

Each microVM gets 5 GiB of memory (`LEANBOOST_FC_MEM_MIB`) and 2 to 4 vCPUs
(`LEANBOOST_FC_VCPUS`).

`LEANBOOST_ENGINE=unix_socket` runs the same worker protocol over a Unix socket without KVM.
The tests use it, and it works on hosts without KVM.

## Config file

`leanboost-session remote use` writes `~/.config/leanboost/config.toml` (under
`$XDG_CONFIG_HOME` when that is set; `LEANBOOST_CONFIG` names another file), readable only by
you. You can also edit it:

```toml
engine = "remote"

[remote]
target = "my-server"              # LEANBOOST_REMOTE
ssh = "ssh -i ~/.ssh/my-key"      # LEANBOOST_REMOTE_SSH
backend = "auto"                  # LEANBOOST_REMOTE_BACKEND
artifacts = "https://..."         # LEANBOOST_REMOTE_ARTIFACTS

[server]                          # on the server; numbers are quoted too
cache_mib = "4096"                # LEANBOOST_REMOTE_CAS_MAX_MIB
build_mib = "30720"               # LEANBOOST_REMOTE_BUILD_MAX_MIB
idle = "3600"                     # LEANBOOST_REMOTE_IDLE
```

Each key stands in for the variable next to it; a variable that is set and not empty wins.
Tokens are never read from the file: keep `LEANBOOST_REMOTE_TOKEN` in the environment.

## Variables

Client (each of the first five can also come from the [config file](#config-file)):

| Variable | Effect |
|---|---|
| `LEANBOOST_ENGINE` | `local` (default), `remote`, `firecracker` or `unix_socket` |
| `LEANBOOST_REMOTE` | SSH target, or `unix:///path/to/server.sock`, for `remote` |
| `LEANBOOST_REMOTE_SSH` | SSH command and flags for `remote` (for example `ssh -i /path/to/key`) |
| `LEANBOOST_REMOTE_BACKEND` | how the server runs workers: `auto` (default), `firecracker`, `local` or `unix_socket` |
| `LEANBOOST_REMOTE_ARTIFACTS` | the project's public Lake cache, `<base>/artifacts/<owner>/<repo>`, for the server to download from |
| `LEANBOOST_REMOTE_TOKEN` | bearer token sent to the server (`LEAN_SERVER_API_KEY` also works) |

Server (read from the server's environment):

| Variable | Effect |
|---|---|
| `LEANBOOST_REMOTE_TOKEN` | require this bearer token (`LEAN_SERVER_API_KEY` also works) |
| `LEANBOOST_REMOTE_DIR` | the server's state directory (default `~/.cache/leanboost/remote`) |
| `LEANBOOST_REMOTE_IDLE` | seconds without requests before the server stops (default 3600) |
| `LEANBOOST_REMOTE_MEMORY_PERCENT` | share of the server's memory its workers may hold together (default 65) |
| `LEANBOOST_REPLICAS`, `LEANBOOST_MAX_FILES` | workers per set of imports and files each worker keeps checkpoints for, as for local workers ([Configuration](configuration.md)) |
| `LEANBOOST_REMOTE_CAS_MAX_MIB` | disk cap for uploaded `.olean` files, least recently used dropped first (default 4096) |
| `LEANBOOST_REMOTE_BUILD_MAX_MIB` | disk cap for the server's clone and Lake cache of a project; past it, unpacked modules are deleted after a build, and all of the cache only when their small archives alone are too much (default 30720). A build that leaves less than 2 GiB of the disk free is stopped, unpacked modules are deleted, and it goes on |
| `LEANBOOST_FC_MIN_FREE_PERCENT` | Firecracker snapshots are dropped while less of the disk is free (default 15) |

Firecracker:

| Variable | Effect |
|---|---|
| `LEANBOOST_FC_DIR` | work directory for images and snapshots (default `~/.cache/leanboost/firecracker`) |
| `LEANBOOST_FC_BIN` | the Firecracker binary |
| `LEANBOOST_FC_KERNEL` | the guest kernel |
| `LEANBOOST_FC_SQUASHFS`, `LEANBOOST_FC_BASE_ROOTFS` | base system for the guest, as a squashfs image or a directory |
| `LEANBOOST_FC_MEM_MIB` | memory per microVM (default 5120) |
| `LEANBOOST_FC_VCPUS` | vCPUs per microVM (default: the number of CPUs, between 2 and 4) |
| `LEANBOOST_FC_MAX_SNAPS` | snapshots of loaded imports to keep, least recently used dropped first (default 20) |
| `LEANBOOST_FC_MAX_IMAGES` | root, dependency and pre-import images to keep (default 3) |
