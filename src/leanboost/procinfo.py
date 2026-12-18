"""Process information the session needs, on Linux (`/proc`) and macOS (`libproc` and `sysctl`, through ctypes)."""

from __future__ import annotations

import contextlib
import ctypes
import ctypes.util
import errno
import os
import re
import sys
from functools import cache
from pathlib import Path

DARWIN = sys.platform == "darwin"


@cache
def _libc() -> ctypes.CDLL:
    return ctypes.CDLL(ctypes.util.find_library("c") or "libc.dylib", use_errno=True)


@cache
def _libproc() -> ctypes.CDLL:
    return ctypes.CDLL(ctypes.util.find_library("proc") or "/usr/lib/libproc.dylib", use_errno=True)


# <libproc.h> / <sys/resource.h>: `proc_pid_rusage(pid, RUSAGE_INFO_V2, &info)`, where `ri_phys_footprint`
# follows a 16-byte UUID and seven 64-bit counters.
_RUSAGE_INFO_V2 = 2
_PHYS_FOOTPRINT_OFFSET = 16 + 7 * 8
# <sys/proc_info.h>: `proc_pidinfo(pid, PROC_PIDTBSDINFO, 0, &info, sizeof info)`; `pbi_status` is the second
# 32-bit field, and a zombie's is SZOMB.
_PROC_PIDTBSDINFO = 3
_PROC_BSDINFO_SIZE = 136
_SZOMB = 5
# <sys/sysctl.h>: `{CTL_KERN, KERN_PROCARGS2, pid}` gives argc, the executable path and then the arguments.
_CTL_KERN, _KERN_PROCARGS2 = 1, 49


def anon_kib(pid: int) -> int:
    """Memory the process has written (KiB), 0 if it is gone. Linux: resident anonymous memory (`RssAnon`),
    copy-on-write copies of private file mappings included; read from `status` because `smaps_rollup` walks
    every mapping. macOS: the physical footprint, its dirty and compressed memory."""
    if DARWIN:
        buf = ctypes.create_string_buffer(512)
        if _libproc().proc_pid_rusage(ctypes.c_int(pid), ctypes.c_int(_RUSAGE_INFO_V2), buf) != 0:
            return 0
        return int.from_bytes(buf.raw[_PHYS_FOOTPRINT_OFFSET : _PHYS_FOOTPRINT_OFFSET + 8], sys.byteorder) // 1024
    try:
        txt = Path(f"/proc/{pid}/status").read_text(encoding="utf-8")
    except OSError:
        return 0
    m = re.search(r"^RssAnon:\s+(\d+) kB", txt, re.MULTILINE)
    return int(m.group(1)) if m else 0


def running(pid: int) -> bool:
    """Whether `pid` exists and has not exited: a zombie, which its parent has not reaped yet, has."""
    if DARWIN:
        buf = ctypes.create_string_buffer(_PROC_BSDINFO_SIZE)
        got = _libproc().proc_pidinfo(ctypes.c_int(pid), ctypes.c_int(_PROC_PIDTBSDINFO), ctypes.c_uint64(0), buf,
                                      ctypes.c_int(_PROC_BSDINFO_SIZE))
        if got != _PROC_BSDINFO_SIZE:
            return ctypes.get_errno() == errno.EPERM  # another user's process: it exists
        return int.from_bytes(buf.raw[4:8], sys.byteorder) != _SZOMB
    try:
        stat = Path(f"/proc/{pid}/stat").read_text(encoding="utf-8")
    except OSError:
        return False
    return ") Z " not in stat


def cmdline(pid: int) -> list[str] | None:
    """The process's arguments, or None if it is gone or a zombie (whose arguments are gone as well)."""
    if DARWIN:
        mib = (ctypes.c_int * 3)(_CTL_KERN, _KERN_PROCARGS2, pid)
        size = ctypes.c_size_t(1 << 20)
        buf = ctypes.create_string_buffer(size.value)
        if _libc().sysctl(mib, 3, buf, ctypes.byref(size), None, ctypes.c_size_t(0)) != 0 or size.value < 4:
            return None
        raw = buf.raw[: size.value]
        argc = int.from_bytes(raw[:4], sys.byteorder)
        rest = raw[4:]
        end = rest.find(b"\0")  # the executable path, then NUL padding, then argv
        if end < 0:
            return None
        rest = rest[end:].lstrip(b"\0")
        args = rest.split(b"\0")[:argc]
        return [a.decode("utf-8", "replace") for a in args] if args and args[0] else None
    try:
        raw = Path(f"/proc/{pid}/cmdline").read_bytes()
    except OSError:
        return None
    return raw.decode("utf-8", "replace").split("\0") if raw else None


def physical_memory_kib() -> int:
    """Installed physical memory (KiB), 0 if unknown."""
    with contextlib.suppress(OSError, ValueError):
        for line in Path("/proc/meminfo").read_text().splitlines():
            if line.startswith("MemTotal:"):
                return int(line.split()[1])
    with contextlib.suppress(OSError, ValueError, AttributeError):
        return os.sysconf("SC_PHYS_PAGES") * os.sysconf("SC_PAGE_SIZE") // 1024
    return 0
