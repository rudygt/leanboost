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
import json
import re
import statistics
import subprocess
import sys
import tempfile
import time
from pathlib import Path
from typing import Any, Callable, Protocol

from .fidelity import _decl_key, compare_interface, compare_profile
from .toolchain import project_lake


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
    rules: dict[str, Any] = dataclasses.field(default_factory=dict)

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
    def profile(self, file_path: Path, *, fresh: bool = False, timeout: float = 120.0) -> dict[str, Any]: ...
    def interface(self, file_path: Path, *, timeout: float = 120.0) -> dict[str, Any]: ...


class PoolBackend:
    """In-process backend wrapping a `FileSessionPool`."""

    def __init__(self, pool: Any) -> None:
        self._pool = pool

    def profile(self, file_path: Path, *, fresh: bool = False, timeout: float = 120.0) -> dict[str, Any]:
        return self._pool.profile(file_path, fresh=fresh, timeout=timeout)

    def interface(self, file_path: Path, *, timeout: float = 120.0) -> dict[str, Any]:
        return self._pool.interface(file_path, timeout=timeout)


class DaemonBackend:
    """RPC backend talking to a running `leanboost-session` daemon."""

    def __init__(self, sock: Path) -> None:
        self._sock = sock

    def profile(self, file_path: Path, *, fresh: bool = False, timeout: float = 120.0) -> dict[str, Any]:
        from .session import _rpc

        return _rpc(
            self._sock,
            {"op": "profile", "file_path": str(file_path), "fresh": fresh, "timeout": timeout},
            timeout=timeout + 30.0,
        )

    def interface(self, file_path: Path, *, timeout: float = 120.0) -> dict[str, Any]:
        from .session import _rpc

        return _rpc(
            self._sock,
            {"op": "interface", "file_path": str(file_path), "timeout": timeout},
            timeout=timeout + 30.0,
        )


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
    accepted: dict[str, int] | None = None,
) -> list[dict[str, Any]]:
    """Rank candidate proof commands for the active objective.

    With `accepted` (accepted edits per target), targets edited fewer times come first; the
    objective's order breaks ties. Without it the hottest target wins every round, so one proof
    gets re-golfed while others are never tried."""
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
    if accepted:
        out.sort(key=lambda c: accepted.get(_decl_key(c), 0))  # stable: keeps the objective order within a tier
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


def extract_lines(text: str, start_line: int, end_line: int) -> str:
    """Return 1-indexed inclusive lines `start_line..end_line` from `text`."""
    lines = text.splitlines(keepends=True)
    lo = max(0, start_line - 1)
    hi = min(len(lines), end_line)
    return "".join(lines[lo:hi])


def splice_command_lines(text: str, start_line: int, end_line: int, replacement: str) -> str:
    """Replace 1-indexed inclusive lines `start_line..end_line` of `text` with `replacement`."""
    lines = text.splitlines(keepends=True)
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


_SCOPE_OPEN = re.compile(r"^(?:(?:noncomputable|public|private)\s+)*(?:namespace|section|mutual)\b")
_SCOPE_END = re.compile(r"^end(?:\s+[\w.«»]+)?\s*$")
_SCOPED_DECL = re.compile(
    r"^(?:variable|universe|open|omit|include|set_option|attribute\s+\[local|"
    r"(?:local|scoped)\s+(?:notation|infix[lr]?|prefix|postfix|macro|syntax|macro_rules|elab|instance)|"
    r"notation|infix[lr]?|prefix|postfix)\b"
)


def extract_scope_header(text: str, line: int, *, max_imports: int = 25) -> str:
    """Return the context in effect at 1-indexed `line`: module/import lines, then every
    namespace/section still open there with the `variable`/`open`/local-notation commands
    declared in it. Scopes closed by `end` before `line` are dropped, unlike a prefix scan."""
    lines = text.splitlines()[: max(0, line - 1)]
    preamble: list[str] = []
    root: list[str] = []
    stack: list[tuple[str, list[str]]] = []
    in_comment = False
    i = 0
    while i < len(lines):
        raw = lines[i]
        s = raw.strip()
        i += 1
        if in_comment:
            in_comment = "-/" not in s
            continue
        if s.startswith("/-"):
            in_comment = "-/" not in s[2:]
            continue
        if not s or s.startswith("--") or raw[:1] in (" ", "\t"):
            continue
        if s == "module" or s.startswith(("import ", "public import ", "meta import ")):
            preamble.append(raw)
            continue
        if _SCOPE_END.match(s):
            if stack:
                stack.pop()
            continue
        if _SCOPE_OPEN.match(s) and not s.endswith(" in"):
            stack.append((raw, []))
            continue
        if _SCOPED_DECL.match(s) and not re.search(r"\bin\s*$", s):
            block = [raw]
            while i < len(lines) and lines[i][:1] in (" ", "\t") and lines[i].strip():
                block.append(lines[i])
                i += 1
            (stack[-1][1] if stack else root).extend(block)
    imports = [l for l in preamble if l.strip() != "module"]
    head = [l for l in preamble if l.strip() == "module"]
    if len(imports) > max_imports:
        imports = imports[:max_imports] + [f"-- ({len(imports) - max_imports} more imports)"]
    out = head + imports + root
    for opener, body in stack:
        out.append(opener)
        out.extend(body)
    return "\n".join(out)


def _strip_markdown_fence(raw: str) -> str:
    s = raw.strip()
    m = re.match(r"^```(?:lean4?|lean)?\s*\n(.*?)\n```\s*$", s, flags=re.DOTALL)
    return m.group(1) if m else s


_ACCEPT_RULE = {
    "simplify": "tactics and tokens must not increase and at least one must drop; the file's heartbeats at most +5%",
    "speed": "the file's heartbeats must drop by at least {gain}",
    "pareto": "no metric may increase and at least one must drop",
}


def acceptance_rule(mode: str, rules: dict[str, Any]) -> str:
    """What `judge_candidate` requires, in words, for the proposer."""
    out = [_ACCEPT_RULE[mode].format(gain=f"{100 * float(rules.get('min_hb_gain', 0.01)):g}%")]
    if rules.get("hb_budget") == "proof":
        spent = int(rules.get("proof_hb_change") or 0)
        out.append(f"this proof's heartbeats must not end above where the run started (accepted edits so far: {spent:+,}), "
                   "so a step may cost only what earlier ones saved")
    if int(rules.get("min_token_cut") or 0) > 0:
        out.append(f"at least {int(rules['min_token_cut'])} tokens must go")
    if mode != "simplify" and float(rules.get("min_hb_effect") or 0) > 0:
        out.append(f"an edit that changes only heartbeats must save at least "
                   f"{100 * float(rules['min_hb_effect']):g}% of this proof's")
    return "; ".join(out) + "; no new warnings; every public type, definition value and axiom stays the same"


# From a review of 119 changed proofs that had passed the loop's gates: 47 were dropped, nearly all as one of these.
_REVIEW_NOTES = """\
Worth proposing: a mathematical step that becomes unnecessary. An existing lemma states it, a case split or auxiliary \
construction is not needed, one fact proved once serves several places, or a weaker bound is enough.
Not worth proposing, even when the numbers improve (reviewers turn these down):
- golf: a named `have` inlined into a term, several `rw`/`simp` calls merged into one, point-free or `▸` terms
- the same argument with another lemma name or order of steps, or a single hint or tactic dropped
- a chain of explicit lemma terms or rewrites in place of `linarith`, `omega`, `ring`, `abel`, `positivity` or `field_simp`
- a stated type, an explanatory intermediate claim or a comment removed
If there is nothing worth proposing, return the target unchanged: that is a good answer."""


def check_proof_rules(
    diff: dict[str, Any],
    *,
    hb_budget: str = "step",
    proof_hb_change: int = 0,
    min_token_cut: int = 0,
    target_heartbeats: int = 0,
    min_hb_effect: float = 0.0,
) -> tuple[bool, str]:
    """Rules on top of the mode's objective, judged per proof rather than per step.

    hb_budget="proof": a step may raise heartbeats only while the proof's running total since the
    loop started stays <= 0 (a good idea that costs a little is kept if earlier steps paid for it).
    min_token_cut: each accepted step must remove at least this many tokens (a minimum effect size;
    one- or two-token edits were mostly lateral).
    min_hb_effect: a step whose only gain is heartbeats (tactics and tokens unchanged) must save at least
    this share of the proof's heartbeats; smaller savings are noise, not a better proof."""
    d_hb = int(diff.get("delta_heartbeats") or 0)
    d_tok = int(diff.get("delta_tokens") or 0)
    d_tac = int(diff.get("delta_tactics") or 0)
    if (min_hb_effect > 0 and target_heartbeats > 0 and d_tac == 0 and d_tok == 0
            and -d_hb < min_hb_effect * target_heartbeats):
        return False, (f"below_min_effect: only heartbeats changed ({d_hb:+,}), less than {min_hb_effect:.0%} "
                       f"of this proof's {target_heartbeats:,}")
    if hb_budget == "proof" and proof_hb_change + d_hb > 0:
        return False, (f"not_proof_budget: this proof's heartbeats would be {proof_hb_change + d_hb:+,} since the start "
                       f"(this step {d_hb:+,}, earlier accepted steps {proof_hb_change:+,}); the total must stay <= 0")
    if min_token_cut > 0 and d_tok > -min_token_cut:
        return False, f"not_min_cut: tokens {d_tok:+d}; each step must remove at least {min_token_cut} tokens"
    return True, ""


def judge_candidate(
    mode: str, best_profile: dict[str, Any], cand_profile: dict[str, Any], rules: dict[str, Any]
) -> tuple[bool, str, dict[str, Any]]:
    """The loop's verdict on a candidate's profile: the mode's objective, then the rules per proof.

    `rules` is `TargetContext.rules`. A proposer that measures its own candidates calls this with them, so it is
    told exactly what the loop will decide."""
    ok, reason, diff = evaluate_objective(mode, best_profile, cand_profile, min_hb_gain=float(rules.get("min_hb_gain", 0.01)))
    if ok:
        ok, why = check_proof_rules(
            diff,
            hb_budget=str(rules.get("hb_budget") or "step"),
            proof_hb_change=int(rules.get("proof_hb_change") or 0),
            min_token_cut=int(rules.get("min_token_cut") or 0),
            target_heartbeats=int(rules.get("target_heartbeats") or 0),
            min_hb_effect=float(rules.get("min_hb_effect") or 0.0),
        )
        reason = reason if ok else why
    return ok, reason, diff


def _first_error(prof: dict[str, Any]) -> str:
    """The first error a failed profile reports, for a message that says why."""
    for d in prof.get("diagnostics") or []:
        if d.get("severity") == "error":
            return f"line {d.get('line')}: {_clip(str(d.get('message') or ''), 300)}"
    return _clip(str(prof.get("error") or "no error message"), 300)


def _clip(s: str, limit: int) -> str:
    s = s.strip()
    return s if len(s) <= limit else s[:limit].rstrip() + " …"


def describe_attempt(
    att: dict[str, Any], *, start_line: int, max_error: int = 600, max_code_lines: int = 40
) -> list[str]:
    """Render one rejected attempt for the next prompt: why it failed in target terms
    (target-relative line, the target's own metric deltas) and the candidate that was tried."""
    reason = str(att.get("reason") or "")
    kind = reason.split(":", 1)[0]
    head = f"- Attempt {att.get('attempt')}"
    if kind == "compile_error":
        diags = att.get("diagnostics") or []
        if diags:
            d = diags[0]
            ln = d.get("line")
            where = f" at target line {ln - start_line + 1}" if isinstance(ln, int) else ""
            msg = str(d.get("message") or "")
        else:
            where, msg = "", reason.split(":", 1)[-1]
        out = [f"{head}: compile error{where}: {_clip(msg, max_error)}"]
    elif kind in ("not_proof_budget", "not_min_cut", "below_min_effect"):
        out = [f"{head}: not accepted: {reason.split(':', 1)[1].strip()}"]
    elif kind.startswith("not_") and "delta_tactics" in att:
        out = [
            f"{head}: not accepted: tactics {att.get('delta_tactics', 0):+d}, tokens {att.get('delta_tokens', 0):+d}, "
            f"heartbeats {att.get('delta_heartbeats', 0):+,}"
        ]
    else:
        out = [f"{head}: {_clip(reason, 300)}"]
    cand = att.get("candidate")
    if isinstance(cand, str) and cand.strip():
        code = cand.rstrip("\n").splitlines()
        if len(code) > max_code_lines:
            code = code[:max_code_lines] + [f"-- … ({len(code) - max_code_lines} more lines)"]
        out += ["  Candidate tried:", "  ```lean", *code, "  ```"]
    return out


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
    rules: dict[str, Any] | None = None,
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
            "combine symmetric branches, avoid replacing explicit steps with slow search tactics "
            "(`grind`/`aesop`/`simp_all`) that blow up heartbeats.\n" + _REVIEW_NOTES
        )
    else:
        goal = (
            "Jointly improve elaboration heartbeats and/or proof complexity (tactics/tokens) with no "
            "regression on any metric and no new warnings, preserving exact public interface and axioms."
        )
        tactics_hint = (
            "Factor repeated proof boilerplate, state the one fact a slow `nlinarith` or bare `simp` has to "
            "find, and give context-heavy `linarith` only the facts it needs.\n" + _REVIEW_NOTES
        )

    parts = [
        f"Objective ({mode}): {goal}",
        f"Accepted only if: {acceptance_rule(mode, rules or {})}.",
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
        parts += ["", "Previous failed attempts on this target (do not repeat them):"]
        for att in recent_attempts[-3:]:
            parts += describe_attempt(att, start_line=start_line)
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
    root: Path,
    orig_text: str,
    best_text: str,
    *,
    stem: str = "DiscoverVerify",
    trials: int = 3,
    lean_args: list[str] | None = None,
    timeout: float = 180.0,
) -> dict[str, Any]:
    """Run ground-truth cold `lake env lean` trials comparing original vs final best."""
    extra = list(lean_args or [])
    results: dict[str, Any] = {"trials": trials, "lean_args": extra}
    try:
        lake = project_lake(root)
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
                        [lake, "env", "lean", *extra, str(p)],
                        cwd=str(root),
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
    max_accepts_per_target: int = 2,
    hb_budget: str = "step",
    min_token_cut: int = 0,
    min_hb_effect: float = 0.01,
    max_proposer_errors: int = 3,
    target_filter: str | None = None,
    min_hb_gain: float = 0.01,
    strict_binder_names: bool = False,
    forbid_added_public: bool = False,
    timeout: float = 120.0,
    log_path: Path | None = None,
    on_event: Callable[[dict[str, Any]], None] | None = None,
    directory: tuple[Path, str, str] | None = None,
) -> dict[str, Any]:
    """Run the iterative profile-and-fidelity optimization/simplification loop on `file_path`."""
    src_path = file_path.resolve()
    work_path = output_path.resolve() if output_path else src_path
    orig_text = src_path.read_text(encoding="utf-8")
    if work_path != src_path:
        work_path.parent.mkdir(parents=True, exist_ok=True)
        work_path.write_text(orig_text, encoding="utf-8")

    best_text = orig_text
    t_start = time.perf_counter()

    def emit(ev: dict[str, Any]) -> None:
        if log_path is not None:
            log_path.parent.mkdir(parents=True, exist_ok=True)
            with log_path.open("a", encoding="utf-8") as fh:
                fh.write(json.dumps(ev, ensure_ascii=False) + "\n")
        if on_event is not None:
            on_event(ev)

    if directory is not None:
        from .knowledge import guide
        proposer = guide(proposer, *directory, emit)

    # 1. Immutable baseline profile + semantic interface.
    base_prof = backend.profile(work_path, fresh=True, timeout=timeout)
    if not base_prof.get("ok"):
        return {
            "ok": False,
            "error": "baseline file failed to elaborate: " + _first_error(base_prof),
            "baseline_profile": base_prof,
        }
    base_iface = backend.interface(work_path, timeout=timeout)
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
    accepts_by_target: dict[str, int] = {}
    hb_by_target: dict[str, int] = {}  # running heartbeat change of each proof over its accepted steps
    proposer_errors = 0
    stopped_reason: str | None = None
    history: list[dict[str, Any]] = []

    emit({
        "event": "start",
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
                accepted=accepts_by_target,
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
            header = extract_scope_header(best_text, start_line)
            metrics = {
                "elab_ms": target.get("elab_ms"),
                "heartbeats": target.get("heartbeats"),
                "tactics": target.get("tactics"),
                "tokens": target.get("tokens"),
            }
            # Everything `judge_candidate` needs besides the two profiles.
            rules = {"hb_budget": hb_budget, "proof_hb_change": hb_by_target.get(tkey, 0), "min_token_cut": min_token_cut,
                     "min_hb_effect": min_hb_effect, "min_hb_gain": min_hb_gain,
                     "target_heartbeats": int(metrics["heartbeats"] or 0)}
            prompt = format_target_prompt(
                mode=resolved_mode,
                target_decl=tkey,
                start_line=start_line,
                end_line=end_line,
                target_source=target_src,
                file_header=header,
                target_metrics=metrics,
                recent_attempts=prior,
                rules=rules,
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
                rules=dict(rules),
            )

            raw_prop = proposer(ctx)
            if raw_prop is None:
                prop = Proposal()
            elif isinstance(raw_prop, str):
                prop = Proposal(replacement=raw_prop)
            else:
                prop = raw_prop
            if prop.full_text is None and prop.replacement is not None and not prop.replacement.strip():
                # An empty replacement is a decline, not a request to delete the proof.
                prop = Proposal(note=prop.note or "empty replacement")

            if prop.full_text is not None:
                cand_text = prop.full_text
            elif prop.replacement is not None:
                cand_text = splice_command_lines(best_text, start_line, end_line, prop.replacement)
            else:
                failed = prop.note.startswith("proposer exited")
                rec = {
                    "event": "iteration",
                    "iteration": it,
                    "attempt": attempt_no,
                    "target": tkey,
                    "accepted": False,
                    "reason": f"{'proposer_error' if failed else 'no_proposal'}{': ' + prop.note if prop.note else ''}",
                    "note": prop.note,
                }
                history.append(rec)
                emit(rec)
                if failed:
                    # The proposer broke (e.g. out of quota), not the target: don't retire the target.
                    proposer_errors += 1
                    if max_proposer_errors > 0 and proposer_errors >= max_proposer_errors:
                        emit({"event": "stop", "iteration": it, "reason": "proposer_failing",
                              "detail": f"{proposer_errors} proposer errors in a row; last: {prop.note}"})
                        stopped_reason = "proposer_failing"
                        break
                    continue
                proposer_errors = 0
                prior.append(rec)
                exhausted.add(tkey)
                continue
            proposer_errors = 0

            if cand_text == best_text:
                rec = {
                    "event": "iteration",
                    "iteration": it,
                    "attempt": attempt_no,
                    "target": tkey,
                    "accepted": False,
                    "reason": "no_change",
                    "note": prop.note,
                }
                prior.append(rec)
                # Returning the proof unchanged is a decline: retrying the same target rarely helps and
                # invites noise edits, so retire it like no_proposal.
                exhausted.add(tkey)
                history.append(rec)
                emit(rec)
                continue

            # Write candidate and run Gate 1 (warm profile).
            work_path.write_text(cand_text, encoding="utf-8")
            cand_prof = backend.profile(work_path, fresh=False, timeout=timeout)
            obj_ok, obj_reason, diff = judge_candidate(resolved_mode, best_prof, cand_prof, rules)
            if not obj_ok:
                work_path.write_text(best_text, encoding="utf-8")
                err_diags = [
                    {"line": d.get("line"), "severity": d.get("severity"), "message": d.get("message")}
                    for d in (cand_prof.get("diagnostics") or [])
                    if d.get("severity") == "error"
                ][:5]
                rec = {
                    "event": "iteration",
                    "iteration": it,
                    "attempt": attempt_no,
                    "target": tkey,
                    "accepted": False,
                    "reason": obj_reason,
                    "note": prop.note,
                    "delta_heartbeats": diff["delta_heartbeats"],
                    "delta_tactics": diff["delta_tactics"],
                    "delta_tokens": diff["delta_tokens"],
                    "diagnostics": err_diags,
                    "candidate": (prop.replacement or "")[:6000] or None,
                }
                prior.append(rec)
                if len(prior) >= max_attempts_per_target:
                    exhausted.add(tkey)
                history.append(rec)
                emit(rec)
                continue

            # Gate 2: exact semantic fidelity against the immutable baseline interface.
            cand_iface = backend.interface(work_path, timeout=timeout)
            fid = compare_interface(
                base_iface,
                cand_iface,
                strict_binder_names=strict_binder_names,
                forbid_added_public=forbid_added_public,
            )
            if not fid["ok"]:
                work_path.write_text(best_text, encoding="utf-8")
                rec = {
                    "event": "iteration",
                    "iteration": it,
                    "attempt": attempt_no,
                    "target": tkey,
                    "accepted": False,
                    "reason": "fidelity_failed: " + "; ".join(
                        f"[{v['kind']}] {v.get('decl') or ''}: {v['detail']}"
                        for v in fid["violations"][:3]
                    ),
                    "note": prop.note,
                    "violations": fid["violations"],
                    "candidate": (prop.replacement or "")[:6000] or None,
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
            accepts_by_target[tkey] = accepts_by_target.get(tkey, 0) + 1
            hb_by_target[tkey] = hb_by_target.get(tkey, 0) + int(diff["delta_heartbeats"] or 0)
            if max_accepts_per_target > 0 and accepts_by_target[tkey] >= max_accepts_per_target:
                exhausted.add(tkey)  # later passes on one proof tend to compress rather than simplify
            rec = {
                "event": "iteration",
                "iteration": it,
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
                "original": target_src[:6000],
                "replacement": (prop.replacement or "")[:6000] or None,
            }
            history.append(rec)
            emit(rec)
    finally:
        # Always leave `work_path` at the last verified `best_text`.
        work_path.write_text(best_text, encoding="utf-8")

    # Final fresh profile against baseline for apples-to-apples reporting.
    final_prof = backend.profile(work_path, fresh=True, timeout=timeout) if accepted_count > 0 else base_prof
    overall_diff = compare_profile(base_prof, final_prof)
    report = {
        "ok": True,
        "file": str(work_path),
        "requested_mode": mode,
        "resolved_mode": resolved_mode,
        "iterations": len(history),
        "accepted": accepted_count,
        "stopped": stopped_reason,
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
    p.add_argument("--directory", nargs=3, metavar=("DB", "PROJECT", "REVISION"),
                   help="Offer one cross-project proof hint to an external proposer")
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
    p.add_argument(
        "--max-accepts-per-target",
        type=int,
        default=2,
        help="Accepted edits before a target is retired; targets with fewer accepted edits are tried first "
        "(default: 2; 0 = no limit)",
    )
    p.add_argument(
        "--hb-budget",
        choices=("step", "proof"),
        default="step",
        help="step: only the mode's per-step rule. proof: also keep each proof's running heartbeat change over its "
        "accepted steps <= 0, so one step may cost heartbeats that earlier steps saved (default: step)",
    )
    p.add_argument("--min-token-cut", type=int, default=0,
                   help="Each accepted step must remove at least this many tokens (default: 0)")
    p.add_argument("--min-hb-effect", type=float, default=0.01,
                   help="A step that changes only heartbeats must save at least this share of the proof's "
                   "heartbeats (default: 0.01; 0 = off)")
    p.add_argument("--max-proposer-errors", type=int, default=3,
                   help="Stop after this many proposer failures in a row, e.g. out of quota (default: 3; 0 = never)")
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

    parser = _build_parser()
    args = parser.parse_args(argv)
    if args.directory and (not args.proposer_cmd or args.dry_run):
        parser.error("--directory needs --proposer-cmd and a live run")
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
            print(f"leanboost-discover: baseline failed to elaborate: {_first_error(prof)}\n"
                  f"  (is the module and everything it imports built? try `lake build`)", file=sys.stderr)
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
        elif kind == "stop" and ev.get("reason") == "proposer_failing":
            print(f"[stop] {ev.get('detail')}", flush=True)

    report = run_discover(
        f,
        backend,
        proposer,
        mode=args.mode,
        output_path=Path(args.output) if args.output else None,
        max_iters=args.max_iters,
        max_attempts_per_target=args.max_attempts_per_target,
        max_accepts_per_target=args.max_accepts_per_target,
        hb_budget=args.hb_budget,
        min_token_cut=args.min_token_cut,
        min_hb_effect=args.min_hb_effect,
        max_proposer_errors=args.max_proposer_errors,
        target_filter=args.target,
        min_hb_gain=args.min_hb_gain,
        strict_binder_names=args.strict_binder_names,
        forbid_added_public=args.forbid_added_public,
        timeout=args.timeout,
        log_path=Path(args.log) if args.log else None,
        on_event=on_event,
        directory=(Path(args.directory[0]), *args.directory[1:]) if args.directory else None,
    )

    if args.cold_verify > 0 and report.get("ok") and report.get("accepted", 0) > 0:
        final_text = Path(report["file"]).read_text(encoding="utf-8")
        report["cold_verify"] = cold_verify(
            root, orig_text, final_text, stem=f.stem, trials=args.cold_verify, timeout=args.timeout
        )

    if args.json:
        print(json.dumps(report, ensure_ascii=False))
        return 3 if report.get("stopped") == "proposer_failing" else (0 if report.get("ok") else 1)

    if not report.get("ok"):
        print(f"leanboost-discover: {report.get('error', 'failed')}", file=sys.stderr)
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
    if report.get("stopped") == "proposer_failing":
        print("leanboost-discover: stopped early, the proposer kept failing", file=sys.stderr)
        return 3
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
