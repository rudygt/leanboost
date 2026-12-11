"""Iterative profile-and-fidelity optimization & proof-simplification loop for Lean 4.

Workflow inspired by ideas in DuoDiscover (arXiv:2610.17184): separate fast iterative
yardstick evaluation from exact semantic verification. Loops over a Lean file using
`leanboost`'s warm session yardstick (`profile`) and exact semantic contract (`fidelity`):

1. Measure baseline `profile` (per-command `elab_ms`, `heartbeats`, `tactics`, `tokens`)
   and save the immutable baseline `interface` (public types, def values, kernel axioms).
2. Auto-select or follow the requested objective:
   - `speed`: minimize deterministic heartbeats (for concentrated algebraic/analytic files).
   - `simplify`: Pareto anti-golf simplification (strictly fewer tactics or tokens,
     neither increases, no new warnings, heartbeats within +5%).
   - `pareto`: joint non-regressing improvement in heartbeats and/or complexity.
   - `auto`: chooses `speed` when top-5 proof commands account for >= 30% of heartbeats
     (with >= 10M total heartbeats), else `simplify`.
3. Iteratively select the hottest unexhausted proof command, ask a pluggable proposer
   (Python callable, external CLI `--proposer-cmd`, or built-in deterministic cleanup)
   for a candidate rewrite, evaluate via warm `profile`, verify exact semantic
   equivalence via `interface` against the immutable baseline, and keep or revert.
4. Optionally run cold `lake env lean` trials comparing original vs final best.
"""

from __future__ import annotations

import argparse
import dataclasses
import hashlib
import json
import os
import re
import statistics
import subprocess
import sys
import tempfile
import time
from pathlib import Path
from typing import Any, Callable, Protocol

from .fidelity import _decl_key, compare_interface, compare_profile


@dataclasses.dataclass
class TargetContext:
    """Context passed to a proposer for one candidate optimization attempt."""

    iteration: int
    attempt: int
    mode: str
    file_path: str
    target_decl: str
    start_line: int
    end_line: int
    target_source: str
    file_header: str
    target_metrics: dict[str, Any]
    best_totals: dict[str, Any]
    recent_attempts: list[dict[str, Any]]
    prompt: str
    # The file as the loop has it now, with every accepted rewrite. The file on disk keeps the original until
    # the run ends, so a proposer that wants the whole file reads it here.
    current_text: str = ""

    def to_dict(self) -> dict[str, Any]:
        return dataclasses.asdict(self)


@dataclasses.dataclass
class Proposal:
    """Candidate rewrite returned by a proposer."""

    replacement: str | None = None
    full_text: str | None = None
    note: str = ""


ProposerFn = Callable[[TargetContext], Proposal | str | None]


class SessionBackend(Protocol):
    """Checks `file_path` as if it held `text` (when given), without writing it."""

    def profile(
        self, file_path: Path, *, fresh: bool = False, timeout: float = 120.0, text: str | None = None
    ) -> dict[str, Any]: ...
    def interface(self, file_path: Path, *, timeout: float = 120.0, text: str | None = None) -> dict[str, Any]: ...


class PoolBackend:
    """In-process backend wrapping a `FileSessionPool`."""

    def __init__(self, pool: Any) -> None:
        self._pool = pool

    def profile(
        self, file_path: Path, *, fresh: bool = False, timeout: float = 120.0, text: str | None = None
    ) -> dict[str, Any]:
        return self._pool.profile(file_path, fresh=fresh, timeout=timeout, text=text)

    def interface(self, file_path: Path, *, timeout: float = 120.0, text: str | None = None) -> dict[str, Any]:
        return self._pool.interface(file_path, timeout=timeout, text=text)


class DaemonBackend:
    """RPC backend talking to a running `leanboost-session` daemon."""

    def __init__(self, sock: Path) -> None:
        self._sock = sock

    def profile(
        self, file_path: Path, *, fresh: bool = False, timeout: float = 120.0, text: str | None = None
    ) -> dict[str, Any]:
        from .session import _rpc

        req: dict[str, Any] = {"op": "profile", "file_path": str(file_path), "fresh": fresh, "timeout": timeout}
        if text is not None:
            req["text"] = text
        return _rpc(self._sock, req, timeout=timeout + 30.0)

    def interface(self, file_path: Path, *, timeout: float = 120.0, text: str | None = None) -> dict[str, Any]:
        from .session import _rpc

        req: dict[str, Any] = {"op": "interface", "file_path": str(file_path), "timeout": timeout}
        if text is not None:
            req["text"] = text
        return _rpc(self._sock, req, timeout=timeout + 30.0)


def choose_mode(profile: dict[str, Any], requested: str = "auto") -> str:
    """Resolve `auto` to `speed` (concentrated heartbeats) or `simplify` (flat profile)."""
    if requested in ("speed", "simplify", "pareto"):
        return requested
    if requested != "auto":
        raise ValueError(f"unknown mode: {requested!r}")
    total_hb = int(profile.get("total_heartbeats") or 0)
    cmds = list(profile.get("commands") or [])
    proof_cmds = [c for c in cmds if int(c.get("tactics") or 0) > 0] or cmds
    top5_hb = sum(sorted((int(c.get("heartbeats") or 0) for c in proof_cmds), reverse=True)[:5])
    share = (top5_hb / total_hb) if total_hb > 0 else 0.0
    if total_hb >= 10_000_000 and share >= 0.30:
        return "speed"
    return "simplify"


def select_targets(
    profile: dict[str, Any],
    *,
    mode: str,
    target_filter: str | None = None,
    exhausted: set[str] | None = None,
    max_targets: int = 10,
) -> list[dict[str, Any]]:
    """Rank candidate proof commands for the active objective."""
    exhausted = exhausted or set()
    cmds = list(profile.get("commands") or [])
    out: list[dict[str, Any]] = []
    for c in cmds:
        key = _decl_key(c)
        if key in exhausted:
            continue
        if target_filter:
            decls = " ".join(c.get("decls") or [])
            preview = str(c.get("preview") or "")
            if target_filter not in decls and target_filter not in preview:
                continue
        elif int(c.get("tactics") or 0) <= 0:
            # Skip non-proof declarations (structures, inductives, pure defs) unless explicitly targeted.
            continue
        out.append(c)

    if mode == "speed":
        out.sort(key=lambda c: (int(c.get("heartbeats") or 0), int(c.get("tactics") or 0)), reverse=True)
    elif mode == "simplify":
        out.sort(
            key=lambda c: (int(c.get("tactics") or 0), int(c.get("tokens") or 0), int(c.get("heartbeats") or 0)),
            reverse=True,
        )
    else:  # pareto
        out.sort(
            key=lambda c: (int(c.get("heartbeats") or 0) * max(1, int(c.get("tactics") or 0))),
            reverse=True,
        )
    return out[:max_targets]


def evaluate_objective(
    mode: str,
    best_profile: dict[str, Any],
    cand_profile: dict[str, Any],
    *,
    min_hb_gain: float = 0.01,
) -> tuple[bool, str, dict[str, Any]]:
    """Decide whether `cand_profile` improves on `best_profile` under `mode`."""
    diff = compare_profile(best_profile, cand_profile)
    if not cand_profile.get("ok"):
        diags = [d for d in cand_profile.get("diagnostics") or [] if d.get("severity") == "error"]
        msg = diags[0]["message"] if diags else str(cand_profile.get("error") or "elaboration failed")
        return False, f"compile_error: {msg}", diff

    if diff["candidate_warnings"] > diff["baseline_warnings"]:
        return (
            False,
            f"new_warnings: {diff['baseline_warnings']} -> {diff['candidate_warnings']}",
            diff,
        )

    b_hb = diff["baseline_heartbeats"]
    c_hb = diff["candidate_heartbeats"]
    b_tac = diff["baseline_tactics"]
    c_tac = diff["candidate_tactics"]
    b_tok = diff["baseline_tokens"]
    c_tok = diff["candidate_tokens"]

    if mode == "speed":
        min_drop = max(1, int(b_hb * min_hb_gain))
        if b_hb > 0 and (b_hb - c_hb) >= min_drop:
            return True, f"faster: -{b_hb - c_hb:,} hb ({diff['speedup_heartbeats']}x)", diff
        return False, f"not_faster: delta_hb={diff['delta_heartbeats']:+,} (need <= -{min_drop:,})", diff

    if mode == "simplify":
        if diff["pareto_simpler"]:
            return (
                True,
                f"pareto_simpler: {diff['delta_tactics']:+d} tac, {diff['delta_tokens']:+d} tok, "
                f"{diff['delta_heartbeats']:+,} hb",
                diff,
            )
        reasons = []
        if not ((c_tac < b_tac or c_tok < b_tok) and c_tac <= b_tac and c_tok <= b_tok):
            reasons.append(f"tac {b_tac}->{c_tac}, tok {b_tok}->{c_tok}")
        if b_hb > 0 and c_hb > int(b_hb * 1.05):
            reasons.append(f"hb regressed >5% ({b_hb:,}->{c_hb:,})")
        return False, "not_pareto_simpler: " + ("; ".join(reasons) or "no improvement"), diff

    # pareto: strictly better on at least one of (heartbeats, tactics, tokens) with no regression on any.
    no_reg = c_hb <= b_hb and c_tac <= b_tac and c_tok <= b_tok
    strict = c_hb < b_hb or c_tac < b_tac or c_tok < b_tok
    if no_reg and strict:
        return (
            True,
            f"pareto: {diff['delta_heartbeats']:+,} hb, {diff['delta_tactics']:+d} tac, {diff['delta_tokens']:+d} tok",
            diff,
        )
    return (
        False,
        f"not_pareto: delta_hb={diff['delta_heartbeats']:+,}, delta_tac={diff['delta_tactics']:+d}, "
        f"delta_tok={diff['delta_tokens']:+d}",
        diff,
    )


def private_violations(baseline: dict[str, Any], candidate: dict[str, Any]) -> list[dict[str, Any]]:
    """What a candidate changed in the file's private declarations, which `compare_interface` leaves to the
    proofs' discretion for theorems: discover changes proofs only, so every private declaration stays, with
    its kind, universe parameters and statement. (Private definitions' values are `compare_interface`'s.)"""
    cand = {d["name"]: d for d in candidate.get("declarations") or [] if d.get("visibility") == "priv"}
    out: list[dict[str, Any]] = []
    for b in baseline.get("declarations") or []:
        if b.get("visibility") != "priv":
            continue
        name = b["name"]
        c = cand.get(name)
        if c is None:
            out.append({"kind": "private_decl_removed", "decl": name, "detail": f"private {b.get('kind')} removed"})
            continue
        changed = [key for key in ("kind", "level_params", "alpha_type_hash") if c.get(key) != b.get(key)]
        if changed:
            out.append({
                "kind": "private_statement_changed",
                "decl": name,
                "detail": f"private {b.get('kind')} changed: {', '.join(changed)}",
            })
    return out


def _save_result(src_path: Path, work_path: Path, orig_text: str, best_text: str, accepted: int) -> dict[str, Any]:
    """Write the result. To a separate output file, always. In place, only when a rewrite was accepted and the
    file still holds what the run started from: someone may have edited it meanwhile, and then their edit
    stays and the result goes next to it, in `<file>.discover`."""
    if work_path != src_path:
        work_path.parent.mkdir(parents=True, exist_ok=True)
        _write_atomic(work_path, best_text)
        return {"saved": str(work_path)}
    if accepted == 0:
        return {"saved": None}
    try:
        on_disk = work_path.read_text(encoding="utf-8")
    except OSError:
        on_disk = None
    if on_disk == orig_text:
        _write_atomic(work_path, best_text)
        return {"saved": str(work_path)}
    aside = work_path.with_name(work_path.name + ".discover")
    _write_atomic(aside, best_text)
    return {"saved": str(aside), "conflict": f"{work_path} changed during the run; it was left as it is"}


def _lean_lines(text: str) -> list[str]:
    """`text`'s lines, ends kept, split only at `\\n` as Lean counts them (`str.splitlines` also splits at
    `\\f`, `\\x85`, U+2028 and others, which would shift every later line number)."""
    lines = text.split("\n")
    out = [line + "\n" for line in lines[:-1]]
    return out + [lines[-1]] if lines[-1] else out


def _write_atomic(path: Path, text: str) -> None:
    """Replace `path`'s contents in one step, so a run stopped mid-write never leaves it truncated."""
    tmp = path.with_name(f".{path.name}.leanboost-tmp")
    tmp.write_text(text, encoding="utf-8")
    os.replace(tmp, path)


def extract_lines(text: str, start_line: int, end_line: int) -> str:
    """Return 1-indexed inclusive lines `start_line..end_line` from `text`."""
    lines = _lean_lines(text)
    lo = max(0, start_line - 1)
    hi = min(len(lines), end_line)
    return "".join(lines[lo:hi])


def splice_command_lines(text: str, start_line: int, end_line: int, replacement: str) -> str:
    """Replace 1-indexed inclusive lines `start_line..end_line` of `text` with `replacement`."""
    lines = _lean_lines(text)
    lo = max(0, start_line - 1)
    hi = min(len(lines), end_line)
    if replacement and not replacement.endswith("\n"):
        if hi < len(lines) or (lines and lines[-1].endswith("\n")):
            replacement = replacement + "\n"
    return "".join(lines[:lo]) + replacement + "".join(lines[hi:])


def extract_file_header(text: str, max_lines: int = 40) -> str:
    """Extract leading module/import/open header lines for proposer context."""
    out: list[str] = []
    for line in text.splitlines()[:max_lines]:
        s = line.strip()
        if (
            s == "module"
            or s.startswith("import ")
            or s.startswith("public import ")
            or s.startswith("open ")
            or s.startswith("namespace ")
            or s.startswith("section")
            or s.startswith("variable ")
        ):
            out.append(line)
    return "\n".join(out)


def _strip_markdown_fence(raw: str) -> str:
    s = raw.strip()
    m = re.match(r"^```(?:lean4?|lean)?\s*\n(.*?)\n```\s*$", s, flags=re.DOTALL)
    return m.group(1) if m else s


def format_target_prompt(
    *,
    mode: str,
    target_decl: str,
    start_line: int,
    end_line: int,
    target_source: str,
    file_header: str,
    target_metrics: dict[str, Any],
    recent_attempts: list[dict[str, Any]],
) -> str:
    """Build a focused, domain-neutral optimization prompt for an external LLM proposer."""
    if mode == "speed":
        goal = (
            "Reduce elaboration heartbeats and wall time of the target Lean 4 command without "
            "changing any public declaration's type, non-theorem body, or axioms, and without adding warnings."
        )
        tactics_hint = (
            "High-yield speed techniques: narrow `linarith` to `linarith only [...]`, replace bare `simp` "
            "with `simp only [...]` or targeted `rw`, replace `field_simp` with explicit `div_sub_div`/"
            "`one_sub_div`/`div_mul_div_comm` + `ac_rfl`/`ring`, avoid `nlinarith` on large contexts."
        )
    elif mode == "simplify":
        goal = (
            "Structurally simplify the target Lean 4 proof (fewer tactics and syntax tokens, no semicolon "
            "golfing, no new warnings, heartbeats within +5% of baseline) while preserving exact public "
            "types, def values, and axioms."
        )
        tactics_hint = (
            "High-yield simplification techniques: factor repeated local `have` blocks into one helper, "
            "eliminate dead intermediate bindings, combine symmetric branches, avoid replacing explicit "
            "steps with slow search tactics (`grind`/`aesop`/`simp_all`) that blow up heartbeats."
        )
    else:
        goal = (
            "Jointly improve elaboration heartbeats and/or proof complexity (tactics/tokens) with no "
            "regression on any metric and no new warnings, preserving exact public interface and axioms."
        )
        tactics_hint = (
            "Factor repeated proof boilerplate and replace slow decision procedures (`field_simp`, bare "
            "`simp`, context-heavy `linarith`/`nlinarith`) with direct lemmas."
        )

    parts = [
        f"Objective ({mode}): {goal}",
        tactics_hint,
        "",
        f"Target: {target_decl} (lines {start_line}-{end_line})",
        (
            f"Current metrics: {target_metrics.get('heartbeats', 0):,} hb, "
            f"{target_metrics.get('elab_ms', 0):.1f} ms, "
            f"{target_metrics.get('tactics', 0)} tactics, "
            f"{target_metrics.get('tokens', 0)} tokens"
        ),
    ]
    if file_header:
        parts += ["", "File imports/context:", "```lean", file_header, "```"]
    if recent_attempts:
        parts += ["", "Previous failed attempts on this target (learn from these):"]
        for att in recent_attempts[-3:]:
            parts.append(f"- Attempt {att.get('attempt')}: {att.get('reason')}")
            for diag in (att.get("diagnostics") or [])[:3]:
                parts.append(f"    L{diag.get('line')}: {diag.get('message')}")
    parts += [
        "",
        "Current target Lean code (return ONLY the complete replacement Lean code for this command):",
        "```lean",
        target_source.rstrip("\n"),
        "```",
    ]
    return "\n".join(parts)


class CommandProposer:
    """Proposer backed by an external shell command reading JSON context on stdin."""

    def __init__(self, command: str, *, timeout: float = 120.0) -> None:
        self.command = command
        self.timeout = timeout

    def __call__(self, ctx: TargetContext) -> Proposal | None:
        try:
            proc = subprocess.run(
                self.command,
                shell=True,
                input=json.dumps(ctx.to_dict(), ensure_ascii=False),
                text=True,
                capture_output=True,
                timeout=self.timeout,
            )
        except subprocess.TimeoutExpired:
            return Proposal(replacement=None, note=f"proposer timed out after {self.timeout:g}s")
        if proc.returncode != 0:
            err = (proc.stderr or proc.stdout).strip().splitlines()[:2]
            return Proposal(replacement=None, note=f"proposer exited {proc.returncode}: {' '.join(err)}")
        out = proc.stdout.strip()
        if not out:
            return None
        if out.startswith("{"):
            try:
                obj = json.loads(out)
                if isinstance(obj, dict):
                    rep = obj.get("replacement")
                    full = obj.get("full_text")
                    note = str(obj.get("note") or "")
                    if isinstance(rep, str):
                        rep = _strip_markdown_fence(rep)
                    if isinstance(full, str):
                        full = _strip_markdown_fence(full)
                    return Proposal(replacement=rep, full_text=full, note=note)
            except json.JSONDecodeError:
                pass
        return Proposal(replacement=_strip_markdown_fence(out))


class BuiltinProposer:
    """Zero-LLM deterministic cleanup proposer for smoke tests and safe local rewrites."""

    def __call__(self, ctx: TargetContext) -> Proposal | None:
        src = ctx.target_source
        # 1. Collapse single-tactic `:= by\n  exact <term>` into `:= <term>`.
        m = re.sub(
            r":=\s*by\s*\n\s*exact\s+([^\n;]+)\s*$",
            r":= \1",
            src.rstrip("\n"),
            count=1,
        )
        if m != src.rstrip("\n"):
            return Proposal(replacement=m + "\n", note="builtin: collapse single `by exact` to term proof")

        # 2. Collapse single-line `:= by exact <term>` into `:= <term>`.
        m2 = re.sub(r":=\s*by\s+exact\s+([^\n;]+)\s*$", r":= \1", src.rstrip("\n"), count=1)
        if m2 != src.rstrip("\n"):
            return Proposal(replacement=m2 + "\n", note="builtin: collapse inline `by exact` to term proof")

        # 3. Drop trivially redundant `have <id> : <T> := rfl\n  rw [<id>]\n` or `have _ := rfl`.
        m3 = re.sub(
            r"\n[ \t]*have\s+(\w+)\s*:\s*[^\n]+:=\s*rfl\s*\n[ \t]*rw\s*\[\1\]\s*(?=\n)",
            "",
            src,
            count=1,
        )
        if m3 != src:
            return Proposal(replacement=m3, note="builtin: drop redundant `have ... := rfl; rw [...]`")

        # 4. Replace `by\n  rfl` with `rfl`.
        m4 = re.sub(r":=\s*by\s*\n\s*rfl\s*$", ":= rfl", src.rstrip("\n"), count=1)
        if m4 != src.rstrip("\n"):
            return Proposal(replacement=m4 + "\n", note="builtin: collapse `by rfl` to `rfl`")

        return None


def _summarize_totals(prof: dict[str, Any]) -> dict[str, Any]:
    return {
        "elab_ms": round(float(prof.get("total_elab_ms") or 0.0), 2),
        "heartbeats": int(prof.get("total_heartbeats") or 0),
        "tactics": int(prof.get("total_tactics") or 0),
        "tokens": int(prof.get("total_tokens") or 0),
        "lines": int(prof.get("total_lines") or 0),
        "warnings": sum(1 for d in prof.get("diagnostics") or [] if d.get("severity") == "warning"),
    }


def cold_verify(
    root: Path | None,
    orig_text: str,
    best_text: str,
    *,
    stem: str = "DiscoverVerify",
    trials: int = 3,
    lean_args: list[str] | None = None,
    timeout: float = 180.0,
    file_path: Path | None = None,
) -> dict[str, Any]:
    """Run ground-truth cold Lean trials comparing original vs final best.

    In a Lake project (`root`), each trial is `lake env lean` there, with the `leanOptions` the project gives
    `file_path`'s module as `-D` flags, as leanboost's own checks apply them. Without a project, the `lean` of the
    toolchain leanboost finds (`find_lean_sysroot`)."""
    extra = list(lean_args or [])
    results: dict[str, Any] = {"trials": trials}
    if root is not None and file_path is not None:
        from .session import LakefileError, extract_header_info, lean_options_for, read_lakefile

        try:
            module = extract_header_info(file_path, root)["module_name"]
            options = lean_options_for(read_lakefile(root), module)
        except (LakefileError, OSError) as exc:
            return {**results, "ok": False, "error": f"cannot read the project's Lean options: {exc}"}
        extra = [f"-D{k}={v}" for k, v in options.items()] + extra
    results["lean_args"] = extra
    if root is not None:
        lean = ["lake", "env", "lean"]
    else:
        from .toolchain import find_lean_sysroot

        try:  # the toolchain leanboost's own workers use without a project
            lean = [str(find_lean_sysroot(None) / "bin" / "lean")]
        except RuntimeError as exc:
            return {**results, "ok": False, "error": str(exc)}
    with tempfile.TemporaryDirectory(prefix="leanboost-cold-") as td:
        tmp = Path(td)
        for label, text in (("baseline", orig_text), ("final", best_text)):
            p = tmp / f"{stem}_{label}.lean"
            p.write_text(text, encoding="utf-8")
            times: list[float] = []
            for _ in range(trials):
                t0 = time.perf_counter()
                try:
                    proc = subprocess.run(
                        [*lean, *extra, str(p)],
                        cwd=str(root) if root is not None else td,
                        capture_output=True,
                        text=True,
                        timeout=timeout,
                    )
                except subprocess.TimeoutExpired:
                    results["ok"] = False
                    results["error"] = f"cold {label} timed out after {timeout:g}s"
                    return results
                dt = time.perf_counter() - t0
                if proc.returncode != 0:
                    results["ok"] = False
                    results["error"] = f"cold {label} failed (rc={proc.returncode}): {(proc.stdout + proc.stderr)[:400]}"
                    return results
                times.append(round(dt, 4))
            results[f"{label}_s"] = times
            results[f"{label}_median_s"] = round(statistics.median(times), 4)
    b_med = results["baseline_median_s"]
    f_med = results["final_median_s"]
    results["ok"] = True
    results["speedup_cold"] = round(b_med / f_med, 3) if f_med > 0 else None
    results["delta_cold_s"] = round(f_med - b_med, 4)
    return results


def run_discover(
    file_path: Path,
    backend: SessionBackend,
    proposer: ProposerFn,
    *,
    mode: str = "auto",
    output_path: Path | None = None,
    max_iters: int = 10,
    max_attempts_per_target: int = 3,
    target_filter: str | None = None,
    min_hb_gain: float = 0.01,
    strict_binder_names: bool = False,
    forbid_added_public: bool = False,
    timeout: float = 120.0,
    log_path: Path | None = None,
    on_event: Callable[[dict[str, Any]], None] | None = None,
) -> dict[str, Any]:
    """Run the iterative profile-and-fidelity optimization/simplification loop on `file_path`."""
    src_path = file_path.resolve()
    work_path = output_path.resolve() if output_path else src_path
    orig_text = src_path.read_text(encoding="utf-8")
    # Every check below goes through the backend with the text (an overlay): the file on disk is not written
    # until the end, and then only as `_save_result` allows.

    best_text = orig_text
    t_start = time.perf_counter()

    candidates_dir = log_path.with_name(log_path.stem + ".candidates") if log_path is not None else None

    def save_candidate(text: str) -> str | None:
        """With a log: keep `text` as `<log stem>.candidates/<sha256>.lean`, for replaying the run later."""
        if candidates_dir is None:
            return None
        sha = hashlib.sha256(text.encode("utf-8")).hexdigest()
        candidates_dir.mkdir(parents=True, exist_ok=True)
        out = candidates_dir / f"{sha}.lean"
        if not out.exists():
            out.write_text(text, encoding="utf-8")
        return sha

    def emit(ev: dict[str, Any]) -> None:
        if log_path is not None:
            log_path.parent.mkdir(parents=True, exist_ok=True)
            with log_path.open("a", encoding="utf-8") as fh:
                fh.write(json.dumps(ev, ensure_ascii=False) + "\n")
        if on_event is not None:
            on_event(ev)

    # 1. Immutable baseline profile + semantic interface. Profiled like the candidates (not `fresh`, which
    # keeps nothing), so the interface check and the first candidate reuse what this elaboration leaves.
    t_base = time.perf_counter()
    base_prof = backend.profile(work_path, fresh=False, timeout=timeout, text=orig_text)
    baseline_s = time.perf_counter() - t_base
    if not base_prof.get("ok"):
        return {
            "ok": False,
            "error": "baseline file failed to elaborate",
            "baseline_profile": base_prof,
        }
    base_iface = backend.interface(work_path, timeout=timeout, text=orig_text)
    if not base_iface.get("ok"):
        return {
            "ok": False,
            "error": "baseline interface extraction failed",
            "baseline_interface": base_iface,
        }

    resolved_mode = choose_mode(base_prof, mode)
    best_prof = base_prof
    accepted_count = 0
    attempts_by_target: dict[str, list[dict[str, Any]]] = {}
    exhausted: set[str] = set()
    history: list[dict[str, Any]] = []

    emit({
        "event": "start",
        "work_file": str(work_path),
        "baseline_candidate": save_candidate(orig_text),
        "baseline_s": round(baseline_s, 3),
        "file": str(work_path),
        "requested_mode": mode,
        "resolved_mode": resolved_mode,
        "baseline": _summarize_totals(base_prof),
        "public_decls": sum(
            1 for d in base_iface.get("declarations") or [] if d.get("visibility") == "user"
        ),
    })

    try:
        for it in range(1, max_iters + 1):
            targets = select_targets(
                best_prof,
                mode=resolved_mode,
                target_filter=target_filter,
                exhausted=exhausted,
                max_targets=5,
            )
            if not targets:
                emit({"event": "stop", "iteration": it, "reason": "no_remaining_targets"})
                break

            target = targets[0]
            tkey = _decl_key(target)
            prior = attempts_by_target.setdefault(tkey, [])
            attempt_no = len(prior) + 1
            start_line = int(target.get("start_line") or 1)
            end_line = int(target.get("end_line") or start_line)
            target_src = extract_lines(best_text, start_line, end_line)
            header = extract_file_header(best_text)
            metrics = {
                "elab_ms": target.get("elab_ms"),
                "heartbeats": target.get("heartbeats"),
                "tactics": target.get("tactics"),
                "tokens": target.get("tokens"),
            }
            prompt = format_target_prompt(
                mode=resolved_mode,
                target_decl=tkey,
                start_line=start_line,
                end_line=end_line,
                target_source=target_src,
                file_header=header,
                target_metrics=metrics,
                recent_attempts=prior,
            )
            ctx = TargetContext(
                iteration=it,
                attempt=attempt_no,
                mode=resolved_mode,
                file_path=str(work_path),
                target_decl=tkey,
                start_line=start_line,
                end_line=end_line,
                target_source=target_src,
                file_header=header,
                target_metrics=metrics,
                best_totals=_summarize_totals(best_prof),
                recent_attempts=list(prior),
                prompt=prompt,
                current_text=best_text,
            )

            # Per-attempt record fields for replays: the candidate's text (by hash) and what each step took.
            extra: dict[str, Any] = {}
            t_prop = time.perf_counter()
            raw_prop = proposer(ctx)
            extra["proposer_s"] = round(time.perf_counter() - t_prop, 3)
            if raw_prop is None:
                prop = Proposal()
            elif isinstance(raw_prop, str):
                prop = Proposal(replacement=raw_prop)
            else:
                prop = raw_prop

            if prop.full_text is not None:
                cand_text = prop.full_text
            elif prop.replacement is not None:
                cand_text = splice_command_lines(best_text, start_line, end_line, prop.replacement)
            else:
                rec = {
                    "event": "iteration",
                    "iteration": it,
                    **extra,
                    "attempt": attempt_no,
                    "target": tkey,
                    "accepted": False,
                    "reason": f"no_proposal{': ' + prop.note if prop.note else ''}",
                    "note": prop.note,
                }
                prior.append(rec)
                exhausted.add(tkey)
                history.append(rec)
                emit(rec)
                continue

            if cand_text == best_text:
                rec = {
                    "event": "iteration",
                    "iteration": it,
                    **extra,
                    "attempt": attempt_no,
                    "target": tkey,
                    "accepted": False,
                    "reason": "no_change",
                    "note": prop.note,
                }
                prior.append(rec)
                if len(prior) >= max_attempts_per_target:
                    exhausted.add(tkey)
                history.append(rec)
                emit(rec)
                continue

            # Gate 1 (warm profile), on the candidate's text.
            extra["candidate"] = save_candidate(cand_text)
            t_check = time.perf_counter()
            cand_prof = backend.profile(work_path, fresh=False, timeout=timeout, text=cand_text)
            extra["check_s"] = round(time.perf_counter() - t_check, 3)
            extra["compiled"] = bool(cand_prof.get("ok")) and not any(
                d.get("severity") == "error" for d in cand_prof.get("diagnostics") or []
            )
            obj_ok, obj_reason, diff = evaluate_objective(
                resolved_mode, best_prof, cand_prof, min_hb_gain=min_hb_gain
            )
            if not obj_ok:
                err_diags = [
                    {"line": d.get("line"), "severity": d.get("severity"), "message": d.get("message")}
                    for d in (cand_prof.get("diagnostics") or [])
                    if d.get("severity") == "error"
                ][:5]
                rec = {
                    "event": "iteration",
                    "iteration": it,
                    **extra,
                    "attempt": attempt_no,
                    "target": tkey,
                    "accepted": False,
                    "reason": obj_reason,
                    "note": prop.note,
                    "delta_heartbeats": diff["delta_heartbeats"],
                    "delta_tactics": diff["delta_tactics"],
                    "delta_tokens": diff["delta_tokens"],
                    "diagnostics": err_diags,
                }
                prior.append(rec)
                if len(prior) >= max_attempts_per_target:
                    exhausted.add(tkey)
                history.append(rec)
                emit(rec)
                continue

            # Gate 2: exact semantic fidelity against the immutable baseline interface.
            t_iface = time.perf_counter()
            cand_iface = backend.interface(work_path, timeout=timeout, text=cand_text)
            extra["interface_s"] = round(time.perf_counter() - t_iface, 3)
            fid = compare_interface(
                base_iface,
                cand_iface,
                strict_binder_names=strict_binder_names,
                forbid_added_public=forbid_added_public,
            )
            if cand_iface.get("ok"):
                priv = private_violations(base_iface, cand_iface)
                if priv:
                    fid = {**fid, "ok": False, "violations": [*fid["violations"], *priv]}
            if not fid["ok"]:
                rec = {
                    "event": "iteration",
                    "iteration": it,
                    **extra,
                    "attempt": attempt_no,
                    "target": tkey,
                    "accepted": False,
                    "reason": "fidelity_failed: " + "; ".join(
                        f"[{v['kind']}] {v.get('decl') or ''}: {v['detail']}"
                        for v in fid["violations"][:3]
                    ),
                    "note": prop.note,
                    "violations": fid["violations"],
                }
                prior.append(rec)
                if len(prior) >= max_attempts_per_target:
                    exhausted.add(tkey)
                history.append(rec)
                emit(rec)
                continue

            # Accepted!
            best_text = cand_text
            best_prof = cand_prof
            accepted_count += 1
            attempts_by_target[tkey] = []
            rec = {
                "event": "iteration",
                "iteration": it,
                **extra,
                "attempt": attempt_no,
                "target": tkey,
                "accepted": True,
                "reason": obj_reason,
                "note": prop.note,
                "delta_heartbeats": diff["delta_heartbeats"],
                "delta_tactics": diff["delta_tactics"],
                "delta_tokens": diff["delta_tokens"],
                "delta_lines": diff["delta_lines"],
                "totals": _summarize_totals(best_prof),
            }
            history.append(rec)
            emit(rec)
    finally:
        # Also when the loop stops on an error: what was accepted is kept.
        saved = _save_result(src_path, work_path, orig_text, best_text, accepted_count)

    # The best text, profiled as the baseline was; it was checked when it was accepted, so this reuses that.
    final_prof = (
        backend.profile(work_path, fresh=False, timeout=timeout, text=best_text) if accepted_count > 0 else base_prof
    )
    overall_diff = compare_profile(base_prof, final_prof)
    report = {
        "ok": "conflict" not in saved,
        **({"error": saved["conflict"]} if "conflict" in saved else {}),
        "saved": saved["saved"],
        "file": str(work_path),
        "requested_mode": mode,
        "resolved_mode": resolved_mode,
        "iterations": len(history),
        "accepted": accepted_count,
        "wall_s": round(time.perf_counter() - t_start, 3),
        "baseline": _summarize_totals(base_prof),
        "final": _summarize_totals(final_prof),
        "diff": {k: v for k, v in overall_diff.items() if k != "decl_deltas"},
        "decl_deltas": overall_diff["decl_deltas"][:15],
        "history": history,
    }
    emit({"event": "done", "accepted": accepted_count, "diff": report["diff"]})
    return report


def _build_parser() -> argparse.ArgumentParser:
    p = argparse.ArgumentParser(
        prog="leanboost-discover",
        description="Iterative Lean 4 optimization loop: warm profile yardstick + exact semantic fidelity gate.",
    )
    p.add_argument("file", help="Lean file to optimize or simplify")
    p.add_argument("--root", default=None, help="Lake project root (auto-detected if omitted)")
    p.add_argument("--session-dir", default=None, help="Override leanboost session directory")
    p.add_argument(
        "--mode",
        choices=("auto", "speed", "simplify", "pareto"),
        default="auto",
        help="Optimization objective (default: auto)",
    )
    p.add_argument("--output", default=None, help="Write edits to this copy instead of editing FILE in place")
    p.add_argument("--proposer-cmd", default=None, help="External command receiving TargetContext JSON on stdin")
    p.add_argument(
        "--proposer",
        choices=("builtin",),
        default=None,
        help="Built-in deterministic proposer (zero-LLM smoke/cleanup mode)",
    )
    p.add_argument("--dry-run", action="store_true", help="Profile and print top targets + prompt without editing")
    p.add_argument("--max-iters", type=int, default=10, help="Maximum loop iterations (default: 10)")
    p.add_argument(
        "--max-attempts-per-target",
        type=int,
        default=3,
        help="Failed attempts before moving on to the next hotspot (default: 3)",
    )
    p.add_argument("--target", default=None, help="Only target declarations matching this substring")
    p.add_argument(
        "--min-hb-gain",
        type=float,
        default=0.01,
        help="Minimum relative heartbeat drop to accept in speed mode (default: 0.01)",
    )
    p.add_argument("--strict-binder-names", action="store_true")
    p.add_argument("--forbid-added-public", action="store_true")
    p.add_argument("--timeout", type=float, default=120.0, help="Per-command Lean timeout in seconds")
    p.add_argument("--proposer-timeout", type=float, default=120.0, help="Proposer command timeout in seconds")
    p.add_argument("--cold-verify", type=int, default=0, help="Run N cold `lake env lean` trials after the loop")
    p.add_argument("--log", default=None, help="Append JSONL iteration trace to this path")
    p.add_argument("--json", action="store_true", help="Print final report as JSON")
    return p


def main(argv: list[str] | None = None) -> int:
    from .session import _resolve_root, default_session_dir, ensure_daemon

    args = _build_parser().parse_args(argv)
    f = Path(args.file).resolve()
    if not f.is_file():
        print(f"leanboost-discover: no such file: {args.file}", file=sys.stderr)
        return 2

    root = _resolve_root(args.root, f)
    sdir = Path(args.session_dir) if args.session_dir else default_session_dir(root)
    sock = ensure_daemon(sdir, root)
    backend = DaemonBackend(sock)

    if args.dry_run:
        prof = backend.profile(f, fresh=True, timeout=args.timeout)
        if not prof.get("ok"):
            print(f"leanboost-discover: baseline failed to elaborate", file=sys.stderr)
            return 1
        resolved = choose_mode(prof, args.mode)
        targets = select_targets(prof, mode=resolved, target_filter=args.target, max_targets=5)
        if args.json:
            print(json.dumps({"resolved_mode": resolved, "totals": _summarize_totals(prof), "targets": targets}))
            return 0
        tot = _summarize_totals(prof)
        print(
            f"{f.name}: mode={resolved} (requested={args.mode}), "
            f"{tot['elab_ms']:.1f} ms, {tot['heartbeats']:,} hb, {tot['tactics']} tac, {tot['tokens']:,} tok"
        )
        for i, t in enumerate(targets, 1):
            print(
                f"  {i}. L{t['start_line']}-L{t['end_line']}  "
                f"{int(t.get('heartbeats') or 0):>11,} hb  "
                f"{int(t.get('tactics') or 0):>4} tac  "
                f"{int(t.get('tokens') or 0):>5} tok  {_decl_key(t)}"
            )
        return 0

    proposer: ProposerFn
    if args.proposer_cmd:
        proposer = CommandProposer(args.proposer_cmd, timeout=args.proposer_timeout)
    elif args.proposer == "builtin":
        proposer = BuiltinProposer()
    else:
        print(
            "leanboost-discover: specify --proposer-cmd CMD, --proposer builtin, or --dry-run",
            file=sys.stderr,
        )
        return 2

    orig_text = f.read_text(encoding="utf-8")

    def on_event(ev: dict[str, Any]) -> None:
        if args.json:
            return
        kind = ev.get("event")
        if kind == "start":
            b = ev["baseline"]
            print(
                f"[start] {Path(ev['file']).name} mode={ev['resolved_mode']} "
                f"({b['elab_ms']:.1f} ms, {b['heartbeats']:,} hb, {b['tactics']} tac, "
                f"{b['tokens']:,} tok, {ev['public_decls']} public decls)",
                flush=True,
            )
        elif kind == "iteration":
            tag = "ACCEPT" if ev.get("accepted") else "REJECT"
            print(
                f"[iter {ev['iteration']} #{ev['attempt']}] {tag} {ev['target']}: {ev['reason']}",
                flush=True,
            )

    report = run_discover(
        f,
        backend,
        proposer,
        mode=args.mode,
        output_path=Path(args.output) if args.output else None,
        max_iters=args.max_iters,
        max_attempts_per_target=args.max_attempts_per_target,
        target_filter=args.target,
        min_hb_gain=args.min_hb_gain,
        strict_binder_names=args.strict_binder_names,
        forbid_added_public=args.forbid_added_public,
        timeout=args.timeout,
        log_path=Path(args.log) if args.log else None,
        on_event=on_event,
    )

    if args.cold_verify > 0 and report.get("ok") and report.get("accepted", 0) > 0:
        final_text = Path(report["saved"]).read_text(encoding="utf-8")
        report["cold_verify"] = cold_verify(
            root, orig_text, final_text, stem=f.stem, trials=args.cold_verify, timeout=args.timeout, file_path=f
        )

    cold_failed = "cold_verify" in report and not report["cold_verify"].get("ok")
    if args.json:
        print(json.dumps(report, ensure_ascii=False))
        return 0 if report.get("ok") and not cold_failed else 1

    if not report.get("ok"):
        aside = f"; the result is in {report['saved']}" if report.get("saved") else ""
        print(f"leanboost-discover: {report.get('error', 'failed')}{aside}", file=sys.stderr)
        return 1

    d = report["diff"]
    print(
        f"[done] accepted={report['accepted']}/{report['iterations']} in {report['wall_s']:.1f}s: "
        f"{d['delta_ms']:+.1f} ms ({d['speedup_ms']}x), "
        f"{d['delta_heartbeats']:+,} hb ({d['speedup_heartbeats']}x), "
        f"{d['delta_tactics']:+d} tac, {d['delta_tokens']:+d} tok, {d['delta_lines']:+d} lines"
    )
    if "cold_verify" in report:
        cv = report["cold_verify"]
        if cv.get("ok"):
            print(
                f"[cold] {cv['baseline_median_s']:.3f}s -> {cv['final_median_s']:.3f}s "
                f"({cv['speedup_cold']}x, {cv['trials']} trials)"
            )
        else:
            print(f"[cold] FAILED: {cv.get('error')}", file=sys.stderr)
            return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
