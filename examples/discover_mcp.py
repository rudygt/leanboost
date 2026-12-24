"""An MCP server (stdio) that gives a `leanboost-discover` proposer the loop's own warm Lean session.

An agent that proposes edits needs to test them. Its sandbox usually has no Lean and no sockets; an MCP server runs
outside that sandbox. The tools answer from the daemon the loop already runs, so nothing is compiled twice and
`evaluate_candidate` gives the loop's own verdict. The file on disk is never changed. See `discover_codex.sh`.

Environment: `LB_CTX`, a file with the `TargetContext` JSON of this proposal; `LB_ROOT`, the project (default: the
current directory); `LB_LOG`, a JSONL file that gets one line per call (optional).
"""

from __future__ import annotations

import json
import os
import sys
import time
from pathlib import Path
from typing import Any

from leanboost.check import open_goals
from leanboost.discover import judge_candidate, splice_command_lines
from leanboost.fidelity import compare_interface
from leanboost.lemmas import file_imports, open_catalog, statement_key, store_path
from leanboost.session import _rpc, default_session_dir, ensure_daemon

CTX = json.loads(Path(os.environ["LB_CTX"]).read_text(encoding="utf-8"))
ROOT = Path(os.environ.get("LB_ROOT") or ".").resolve()
FILE = Path(CTX["file_path"])
START, END = int(CTX["start_line"]), int(CTX["end_line"])
MAX_ERRORS = 6
_baseline: dict[str, dict[str, Any]] = {}


def rpc(op: str, timeout: float = 300.0, **request: Any) -> dict[str, Any]:
    sock = ensure_daemon(default_session_dir(ROOT), ROOT, no_start=True)
    return _rpc(sock, {"op": op, "file_path": str(FILE), "timeout": timeout, **request}, timeout=timeout + 30.0)


def baseline(op: str) -> dict[str, Any]:
    if op not in _baseline:
        _baseline[op] = rpc(op)  # the file on disk is the best version so far
    return _baseline[op]


def candidate(args: dict[str, Any]) -> str:
    text = FILE.read_text(encoding="utf-8")
    replacement = args.get("replacement")
    return text if replacement is None else splice_command_lines(text, START, END, replacement)


def position(args: dict[str, Any]) -> dict[str, int]:
    return {"line": START + int(args["line"]) - 1, **({"col": int(args["col"])} if args.get("col") is not None else {})}


def evaluate_candidate(args: dict[str, Any]) -> dict[str, Any]:
    text = candidate(args)
    profile = rpc("profile", text=text)
    ok, reason, diff = judge_candidate(CTX["mode"], baseline("profile"), profile, CTX["rules"])
    out: dict[str, Any] = {"would_accept": ok, "verdict": reason,
                           "delta": {k: diff.get(f"delta_{k}") for k in ("tactics", "tokens", "heartbeats")}}
    if errors := [d for d in profile.get("diagnostics") or [] if d.get("severity") == "error"][:MAX_ERRORS]:
        # The goal comes with the error: agents rarely ask for it in a second call.
        sock = ensure_daemon(default_session_dir(ROOT), ROOT, no_start=True)
        goals = open_goals(sock, FILE, text, True, errors, 60.0)
        out["errors"] = [{"line": int(d.get("line") or START) - START + 1, "message": d.get("message"),
                          **({"goal": "\n".join(g.split(":\n", 1)[-1] for g in goals[i])} if i in goals else {})}
                         for i, d in enumerate(errors)]
    if ok:
        fidelity = compare_interface(baseline("interface"), rpc("interface", text=text))
        out["would_accept"] = bool(fidelity["ok"])
        if not fidelity["ok"]:
            out["verdict"] = "fidelity_failed: " + "; ".join(
                f"[{v['kind']}] {v.get('decl') or ''}: {v['detail']}" for v in fidelity["violations"][:3])
    return out


def goals(args: dict[str, Any]) -> dict[str, Any]:
    return rpc("goals", 60.0, text=candidate(args), **position(args))


def try_tactics(args: dict[str, Any]) -> dict[str, Any]:
    return rpc("try_many", 60.0, text=candidate(args), tactics=list(args["tactics"]), stop_on_proved=False, **position(args))


def lookup_lemma(args: dict[str, Any]) -> dict[str, Any]:
    limit = max(1, min(int(args.get("limit") or 10), 25))
    catalog = open_catalog(ROOT)
    try:
        if name := args.get("name"):
            rows = [r for r in catalog.by_name(str(name), 200) if r["kind"] != "aux"]
            rows.sort(key=lambda r: (r["source_pkg"] != "mathlib", len(r["decl_name"])))
        elif statement := args.get("statement"):
            key = statement_key(ROOT, str(statement), tuple(file_imports(FILE)), tuple(args.get("opens") or ()),
                                file_path=FILE, timeout=60.0)
            if not key.get("ok"):
                return {"error": key.get("error") or "the statement did not elaborate", "messages": key.get("messages")}
            rows = [r for r in catalog.by_keys(key.get("norm_keys_any_level_order") or [key["norm_key"]]) if r["kind"] != "aux"]
        else:
            return {"error": "give `name` or `statement`"}
    finally:
        catalog.close()
    rows = rows[:limit]
    types = _types([r["decl_name"] for r in rows])
    return {"matches": [{"name": r["decl_name"], "module": r["module"], "type": types.get(r["decl_name"])} for r in rows]}


def _types(names: list[str]) -> dict[str, str]:
    """The names' types as the file sees them; none for a name it does not import."""
    base = FILE.read_text(encoding="utf-8").rstrip("\n")
    first = base.count("\n") + 2
    res = rpc("check", 120.0, text=base + "\n" + "".join(f"#check @{n}\n" for n in names)) if names else {}
    return {names[d["line"] - first]: " ".join(str(d["message"]).split())[:400] for d in res.get("diagnostics") or []
            if d.get("severity") == "information" and first <= int(d["line"]) < first + len(names)}


REPLACEMENT = {"type": "string", "description": "Complete Lean code for the target command (all of its lines)."}
AT = {"line": {"type": "integer", "description": "Line in the target command; 1 is its first."},
      "col": {"type": "integer", "description": "Column, from 0, of a tactic inside the line, such as the one after "
              "`:= by` in `have h : P := by tac`. Without it: the line's first tactic."}}
TOOLS = {
    "evaluate_candidate": (evaluate_candidate, ["replacement"], {"replacement": REPLACEMENT},
        ("Compile a replacement for the target in memory and return the loop's own verdict: would_accept, why, the change in "
        "tactics, tokens and heartbeats, and each error with the goal there.")),
    "goals": (goals, ["line"], {**AT, "replacement": REPLACEMENT},
        "The goal and hypotheses at a tactic: what the step has to prove and what it may use."),
    "try_tactics": (try_tactics, ["line", "tactics"],
        {**AT, "tactics": {"type": "array", "items": {"type": "string"}}, "replacement": REPLACEMENT},
        ("Put each of several tactics in place of the one there and say which close the goal. Much cheaper than "
        "evaluate_candidate: use it to test one step, or `exact?`, `apply?` and `rw?` to find a lemma.")),
}
if store_path(ROOT).is_file():  # after `leanboost-lemmas index`
    TOOLS["lookup_lemma"] = (lookup_lemma, [],
        {"name": {"type": "string"}, "statement": {"type": "string"},
         "opens": {"type": "array", "items": {"type": "string"}}, "limit": {"type": "integer"}},
        ("Search the theorems of the project and its dependencies. `name`: names that contain this text, with their types. "
        "`statement`: theorems that state exactly this, such as `(a b : ℝ) (h : 0 < a) : 0 < a * a`; not more general ones."))


def log(record: dict[str, Any]) -> None:
    if path := os.environ.get("LB_LOG"):
        with open(path, "a", encoding="utf-8") as f:
            f.write(json.dumps(record, ensure_ascii=False) + "\n")


def handle(message: dict[str, Any]) -> dict[str, Any]:
    method, params = message.get("method"), message.get("params") or {}
    if method == "initialize":
        return {"protocolVersion": params.get("protocolVersion") or "2025-06-18", "capabilities": {"tools": {}},
                "serverInfo": {"name": "leanboost", "version": "0.1"}}
    if method == "ping":
        return {}
    if method == "tools/list":
        return {"tools": [{"name": name, "description": about, "inputSchema": {
            "type": "object", "properties": properties, "required": required}}
            for name, (_, required, properties, about) in TOOLS.items()]}
    if method != "tools/call":
        raise LookupError(f"unknown method {method}")
    started, failed = time.monotonic(), False
    try:
        out = TOOLS[params["name"]][0](params.get("arguments") or {})
    except Exception as exc:  # the agent's to read, not the end of the server
        out, failed = {"error": f"{type(exc).__name__}: {exc}"}, True
    log({"target": CTX.get("target_decl"), "tool": params.get("name"), "s": round(time.monotonic() - started, 2),
         "error": failed, "would_accept": out.get("would_accept")})
    return {"content": [{"type": "text", "text": json.dumps(out, ensure_ascii=False)}], "isError": failed}


def main() -> None:
    for line in filter(str.strip, sys.stdin):
        message = json.loads(line)
        if message.get("id") is None:
            continue  # a notification
        try:
            answer = {"result": handle(message)}
        except LookupError as exc:
            answer = {"error": {"code": -32601, "message": str(exc)}}
        print(json.dumps({"jsonrpc": "2.0", "id": message["id"], **answer}, ensure_ascii=False), flush=True)


if __name__ == "__main__":
    main()
