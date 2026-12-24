"""`leanboost-session check`: diagnostics for an agent, with what Lean already knows how to fix taken care of.

For each file it prints `file:line:col: severity: message` (information too, such as `#print axioms` output) and a
summary line. It exits 1 when a file has an error (or, with `--warning-as-error`, a warning) or its check timed
out, and 3 when the session could not check a file at all (a caller can fall back to `lake build`). It starts the
project's session daemon if none runs; with `--no-start` it uses only a running one and exits 3 without it. A
check that takes more than a few seconds (a new worker starting, a remote's first request) prints what it is
waiting on to stderr. On top of the session's diagnostics:

- With `--fix` (or `LEANBOOST_CHECK_FIX=1`), the edits Lean's diagnostics spell out (`autofix.plan`) are applied
  to the file and it is checked again. They are kept only when the re-check shows no new problem, and each one
  is reported; otherwise the file is put back as it was.
- An unknown identifier or constant is followed by the closest names in the project's lemma index (after
  `leanboost-lemmas index`), or, when the name exists, by where it is declared (an import is missing).
- With `--goals`, the goal at a `sorry`, and at a failed tactic whose message does not show it, follows the message.
"""

from __future__ import annotations

import argparse
import contextlib
import json
import os
import re
import sqlite3
import sys
import time
from concurrent.futures import Future, ThreadPoolExecutor, wait
from pathlib import Path
from typing import Any

from . import autofix, places
from .session import _resolve_root, _rpc, default_session_dir, ensure_daemon, load_overlay_text

MAX_SUGGESTED = 4  # unknown names per run that get suggestions
PROGRESS_AFTER_S = 3.0  # a check still running after this long shows the daemon's progress notes
PROGRESS_POLL_S = 2.0
HEARTBEAT_S = 15.0  # with no new note for this long, say the check is still running


def _relative(root: Path | None, file: Path) -> str:
    with contextlib.suppress(ValueError, TypeError):
        return file.relative_to(root).as_posix()  # type: ignore[arg-type]
    return str(file)


def _check(sock: Path, file: Path, timeout: float, *, text: str | None = None) -> dict[str, Any]:
    req: dict[str, Any] = {"op": "check", "file_path": str(file), "timeout": timeout}
    if text is not None:
        req["text"] = text
    return _ask(sock, req, timeout, file.name)


def _ask(sock: Path, req: dict[str, Any], timeout: float, label: str) -> dict[str, Any]:
    since = time.time()
    with ThreadPoolExecutor(max_workers=1) as ex:
        fut = ex.submit(_rpc, sock, req, timeout + 30.0)
        _show_progress(sock, fut, since, label)
        try:
            return fut.result()
        except (OSError, ValueError) as exc:
            return {"ok": False, "status": "unchecked", "error": f"session unavailable ({exc})"}


def _show_progress(sock: Path, fut: Future[Any], since: float, label: str) -> None:
    """While `fut` runs past `PROGRESS_AFTER_S`, print the daemon's new progress notes to stderr (stdout stays the
    result's), and a line every `HEARTBEAT_S` without one. A daemon without the `progress` op gets heartbeats only."""
    if wait([fut], timeout=PROGRESS_AFTER_S).done:
        return
    t0 = time.monotonic() - PROGRESS_AFTER_S
    last = time.monotonic()
    shown: set[int] = set()
    while not fut.done():
        notes: list[dict[str, Any]] = []
        with contextlib.suppress(OSError, ValueError):
            notes = _rpc(sock, {"op": "progress", "since": since}, timeout=5.0).get("notes") or []
        for n in notes:
            if n.get("seq") not in shown:
                shown.add(n.get("seq"))
                print(f"leanboost-check: {label}: {n.get('message')}", file=sys.stderr, flush=True)
                last = time.monotonic()
        if time.monotonic() - last >= HEARTBEAT_S:
            print(f"leanboost-check: {label}: still checking ({time.monotonic() - t0:.0f}s)", file=sys.stderr,
                  flush=True)
            last = time.monotonic()
        wait([fut], timeout=PROGRESS_POLL_S)


def autofixed(sock: Path, file: Path, res: dict[str, Any], timeout: float) -> tuple[dict[str, Any], list[str], bool]:
    """Apply the edits Lean's diagnostics spell out and keep them only if the re-check adds nothing.

    Returns the result to report, the fixes made (`autofix.Edit.what`), and whether they were kept."""
    raw = file.read_bytes()
    try:
        text = raw.decode("utf-8")
    except UnicodeDecodeError:
        return res, [], False
    edits = autofix.plan(text, res["diagnostics"])
    if not edits:
        return res, [], False
    candidate = autofix.apply(text, edits).encode("utf-8")
    file.write_bytes(candidate)
    again = _check(sock, file, timeout)
    fixed = autofix.fixed_messages(res["diagnostics"], text, edits)
    if "diagnostics" in again and autofix.no_new_diagnostics(res["diagnostics"], fixed, again["diagnostics"]):
        return again, [e.what for e in edits], True
    # Put the file back only if it still holds the edits: anything else is a save made meanwhile.
    if file.read_bytes() != candidate:
        return dict(res, changed_during_fix=True), [e.what for e in edits], False
    file.write_bytes(raw)
    return res, [e.what for e in edits], False


def name_hints(catalog: Path, home_package: str, diagnostics: list[dict[str, Any]],
               cache: dict[str, list[tuple[str, str, str]]]) -> dict[int, str]:
    """For each unknown-name diagnostic (by index), one line: where the name is declared, or names close to it."""
    if not catalog.is_file():
        return {}
    out: dict[int, str] = {}
    conn = None
    try:
        for i, d in enumerate(diagnostics):
            m = autofix.UNKNOWN_NAME.search(str(d.get("message", "")))
            if not m or (m.group(1) not in cache and len(cache) >= MAX_SUGGESTED):
                continue
            name = m.group(1)
            if name not in cache:
                try:
                    conn = conn or sqlite3.connect(f"file:{catalog}?mode=ro", uri=True)
                    cache[name] = autofix.similar_names(conn, name, home_package=home_package)
                except sqlite3.Error:
                    cache[name] = []
            rows = cache[name]
            if rows and rows[0][0] == name:
                out[i] = (f"  `{name}` is declared in `{rows[0][1]}`; check that this file imports it "
                          "(`public import` if a public declaration needs it)")
            elif rows:
                out[i] = "  did you mean " + ", ".join(f"`{n}` ({mod})" for n, mod, _ in rows)
    finally:
        if conn is not None:
            conn.close()
    return out


# Errors of a tactic whose message does not always show the goal it was run on.
_TACTIC_FAILED = re.compile(r"Tactic `[^`]+` failed|`\w+` (?:made no progress|failed)|The `\w+` tactic failed|\w+ failed\b")
MAX_GOALS = 3  # places a file whose goal is shown
MAX_GOAL_CHARS = 1500
GOALS_BUDGET_S = 5.0  # no further goal is asked for after this long


def _shortened(goal: str) -> str:
    """`goal` without its first hypotheses when it is long: the last ones and the target say most."""
    if len(goal) <= MAX_GOAL_CHARS:
        return goal
    at = goal.rfind("\n⊢")
    target = goal[at + 1 :] if at >= 0 else goal
    if len(target) > MAX_GOAL_CHARS:
        return target[:MAX_GOAL_CHARS] + " …"
    kept = goal[max(0, at - (MAX_GOAL_CHARS - len(target))) : max(at, 0)]
    kept = kept.split("\n", 1)[1] + "\n" if "\n" in kept else ""
    return f"… (earlier hypotheses left out)\n{kept}{target}"


def goal_places(text: str, diagnostics: list[dict[str, Any]]) -> list[tuple[int, int, int, str]]:
    """Where a goal is open that no message shows: `(index of the diagnostic, line, column, what is there)`."""
    masked = places.mask(text)
    lines = masked.split("\n")
    decls = places.declarations(masked)
    out: list[tuple[int, int, int, str]] = []
    for i, d in enumerate(diagnostics):
        message, line = str(d.get("message", "")), int(d.get("line", 0))
        if message.startswith("declaration uses"):
            decl = next((x for x in reversed(decls) if x.line <= line), None)
            if decl is None or line > decl.last_line:
                continue
            out += [(i, n, col, "the `sorry`") for n in range(decl.line, decl.last_line + 1)
                    for col in places.sorry_columns(lines[n - 1])]
        elif d.get("severity") == "error" and _TACTIC_FAILED.match(message) and "⊢" not in message:
            out.append((i, line, int(d.get("col", 0)), "this tactic"))
    return out


def open_goals(sock: Path, file: Path, text: str, overlay: bool, diagnostics: list[dict[str, Any]],
               timeout: float) -> dict[int, list[str]]:
    """For diagnostics (by index) that leave a goal unseen, the goal. A place Lean has none for is passed over."""
    out: dict[int, list[str]] = {}
    shown = 0
    stop = time.monotonic() + GOALS_BUDGET_S
    for i, line, col, what in goal_places(text, diagnostics):
        if shown == MAX_GOALS or time.monotonic() > stop:
            break
        req = {"op": "goals", "file_path": str(file), "line": line, "col": col, "timeout": min(timeout, 2 * GOALS_BUDGET_S),
               **({"text": text} if overlay else {})}
        try:
            res = _rpc(sock, req, timeout=2 * GOALS_BUDGET_S + 5.0)
        except (OSError, ValueError):
            break
        goals = res.get("goals_before") or []
        if not res.get("ok") or not goals or (res.get("line"), res.get("col")) != (line, col):
            continue
        more = f" (the first of {len(goals)})" if len(goals) > 1 else ""
        out.setdefault(i, []).append(f"goal at {what} on line {line}{more}:\n{_shortened(str(goals[0]))}")
        shown += 1
    return out


def cli_check(args: argparse.Namespace) -> int:
    from .lemmas import package_name, store_path

    files = [Path(f).resolve() for f in args.files]
    content_path = getattr(args, "content", None)
    edits_path = getattr(args, "edits", None)
    has_overlay = content_path is not None or edits_path is not None
    if has_overlay:
        if len(files) != 1:
            print("leanboost-check: --content and --edits require a single target file", file=sys.stderr)
            return 2
        if args.fix is True:
            print("leanboost-check: --fix cannot be used with --content or --edits", file=sys.stderr)
            return 2
    if content_path is None:
        missing = [str(f) for f in files if not f.is_file()]
        if missing:
            print(f"leanboost-check: no such file: {', '.join(missing)}", file=sys.stderr)
            return 2
    fix = False if has_overlay else (args.fix if args.fix is not None else os.environ.get("LEANBOOST_CHECK_FIX") == "1")
    root = _resolve_root(args.root, files[0])
    overlay_text: str | None = None
    if has_overlay:
        try:
            overlay_text = load_overlay_text(files[0], content_path=content_path, edits_path=edits_path, root=root)
        except (OSError, ValueError) as exc:
            print(f"leanboost-check: {exc}", file=sys.stderr)
            return 2
    sdir = Path(args.session_dir) if args.session_dir else default_session_dir(root)
    try:
        sock = ensure_daemon(sdir, root, no_start=args.no_start, require_overlay=has_overlay)
    except ConnectionError as exc:
        print(f"leanboost-check: {exc}", file=sys.stderr)
        if args.json:
            for _ in files:
                print(json.dumps({"ok": False, "status": "unchecked", "error": str(exc), "fixes": [],
                                  "fixes_kept": False, "name_hints": {}}, ensure_ascii=False))
        return 3
    catalog = Path(os.environ.get("LEANBOOST_LEMMA_DB") or (store_path(root) if root else Path("/nonexistent")))
    home = package_name(root) if root else ""
    suggested: dict[str, list[tuple[str, str, str]]] = {}

    if len(files) > 1:  # a daemon without this op says so, and each check builds what its file needs
        _ask(sock, {"op": "imports", "files": [str(f) for f in files], "timeout": args.timeout}, args.timeout,
             f"{len(files)} files")
    failed = unchecked = False
    for f in files:
        rel = _relative(root, f)
        started = time.monotonic()
        res = _check(sock, f, args.timeout, text=overlay_text) if overlay_text is not None else _check(sock, f, args.timeout)
        fixes: list[str] = []
        kept = False
        if fix and res.get("diagnostics") and res.get("status") != "timeout":
            res, fixes, kept = autofixed(sock, f, res, args.timeout)
        elapsed = time.monotonic() - started
        diags = res.get("diagnostics") or []
        hints = name_hints(catalog, home, diags, suggested)
        goals: dict[int, list[str]] = {}
        if args.goals and diags and res.get("status") != "timeout" and not res.get("changed_during_fix"):
            with contextlib.suppress(OSError, UnicodeDecodeError):
                text = overlay_text if overlay_text is not None else f.read_text(encoding="utf-8")
                goals = open_goals(sock, f, text, overlay_text is not None, diags, args.timeout)
        if args.json:
            out = dict(res, fixes=fixes, fixes_kept=kept, name_hints={str(i): h.strip() for i, h in hints.items()})
            if args.goals:
                out["goals"] = {str(i): g for i, g in goals.items()}
            print(json.dumps(out, ensure_ascii=False))
        else:
            for i, d in enumerate(diags):
                print(f"{rel}:{d['line']}:{d['col']}: {d['severity']}: {d['message']}")
                if i in hints:
                    print(hints[i])
                for goal in goals.get(i, ()):
                    print(goal)
            if fixes and kept:
                for what in fixes:
                    print(f"leanboost-check: {rel}: fixed: {what}")
                print(f"leanboost-check: {rel} was edited on disk by these fixes; re-read it before editing those lines")
            elif fixes and res.get("changed_during_fix"):
                print(f"leanboost-check: {rel} changed on disk while Lean's suggested edits were re-checked; it was "
                      "left as saved, and the diagnostics above are from before the edits: check it again")
            elif fixes:
                print(f"leanboost-check: {rel}: Lean's suggested edits were not kept (the re-check changed other "
                      "diagnostics)")
            if res.get("status") == "timeout":
                print(f"leanboost-check: {rel}: timed out after {args.timeout:.0f}s", file=sys.stderr)
            elif not res.get("ok") and not diags:
                print(f"leanboost-check: {rel}: {res.get('error', 'check failed')}", file=sys.stderr)
            if res.get("hint"):
                print(res["hint"], file=sys.stderr)
            if "diagnostics" in res:
                counts = {sev: sum(d["severity"] == sev for d in diags) for sev in ("error", "warning")}
                print(f"leanboost-check: {rel}: {counts['error']} error(s), {counts['warning']} warning(s) "
                      f"in {elapsed:.2f}s")
            else:
                print(f"leanboost-check: {rel}: not checked ({elapsed:.2f}s)")
        failed |= not res.get("ok")
        if args.warning_as_error and any(d.get("severity") == "warning" for d in diags):
            failed = True
            if not args.json:
                sys.stdout.flush()
                print(f"leanboost-check: {rel}: warnings fail the check (--warning-as-error)", file=sys.stderr)
        unchecked |= "diagnostics" not in res and res.get("status") != "timeout"
    return 3 if unchecked else 1 if failed else 0
