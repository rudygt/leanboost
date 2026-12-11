#!/usr/bin/env python3
"""A `leanboost-discover --proposer-cmd` that asks Claude on Amazon Bedrock for a rewrite, within a budget.

Reads the loop's `TargetContext` JSON on stdin and prints the replacement Lean command as JSON
(`{"replacement": ..., "note": ...}`); prints nothing when the model gives no usable code.

Every call is appended to `--ledger` (JSONL) with its token counts and cost. Before a call, the cost of
the ledger so far plus this call's worst case (its whole prompt plus `--max-tokens` of output) must stay
within `--budget-usd`; otherwise the script exits 3 without calling, and the loop moves on. Run one
loop at a time per ledger.

Costs use the `--price-*` rates, in USD per million tokens. The defaults are Anthropic's list prices for
Claude Opus 5.5; Bedrock sets its own, so pass Bedrock's rates for an exact ledger.

Credentials come from the usual AWS sources (`AWS_ACCESS_KEY_ID`/`AWS_SECRET_ACCESS_KEY`/
`AWS_SESSION_TOKEN`, or a Bedrock API key in `AWS_BEARER_TOKEN_BEDROCK`), the region from `--region`,
`AWS_REGION` or `AWS_DEFAULT_REGION`. Needs `anthropic[bedrock]`.

    leanboost-discover F.lean --proposer-cmd \\
      "uv run --no-project --with 'anthropic[bedrock]' experiments/discover-pilot/bedrock_proposer.py --ledger run/ledger.jsonl --budget-usd 25"
"""

from __future__ import annotations

import argparse
import datetime
import json
import re
import sys
import time
from pathlib import Path
from typing import Any

BUDGET_EXHAUSTED = 3

SYSTEM = """You rewrite one Lean 4 command (a theorem, lemma or definition) from a file that builds on \
Mathlib, as the request describes. A checker compiles your rewrite in place of the original and rejects \
it if it fails to compile, adds warnings, changes the statement (name, binders, type), changes the value \
of a non-theorem definition, or uses new axioms, `sorry` or `native_decide`. Projects often treat \
warnings as errors and run Mathlib's style linters: keep every line at most 100 characters, and leave \
no unused variables, unused `have`s or unreachable tactics.

The whole file comes first, for its definitions, lemmas and notation, with the command to rewrite cut \
out and marked; the request after it shows that command.

Reply with exactly one ```lean code block holding the complete replacement for the whole command, \
statement included, and nothing after it."""

# After the request, outside the cached prefix: whether this attempt may decline.
PROPOSE = ("Propose your best rewrite, even if the gain is small or you are unsure it compiles: a rewrite that "
           "fails costs little, and the checker's errors come back to you on the next attempt.")
MAY_DECLINE = ("This target has had {n} attempts. If you still see no rewrite that meets the objective, reply "
               "with the single word NONE instead of a code block.")


def earlier_attempts(ledger: Path, file_path: str | None, target: str | None) -> int:
    """How many answered calls the ledger records for this target of this file (API errors do not count)."""
    if not ledger.exists() or not target:
        return 0
    rows = (json.loads(line) for line in ledger.read_text().splitlines() if line.strip())
    return sum(1 for r in rows if r.get("file") == file_path and r.get("target") == target and not r.get("error"))


def decline_rule(attempts: int, decline_after: int) -> str:
    """Declining (NONE) is a last resort: allowed only once the target has had `decline_after` attempts."""
    return MAY_DECLINE.format(n=attempts) if attempts >= decline_after else PROPOSE


def ledger_spent(ledger: Path) -> float:
    if not ledger.exists():
        return 0.0
    return sum(float(json.loads(line).get("cost_usd") or 0) for line in ledger.read_text().splitlines() if line.strip())


def cost(usage: dict[str, int], prices: dict[str, float]) -> float:
    return (usage.get("input_tokens", 0) * prices["in"] + usage.get("cache_creation_input_tokens", 0) * prices["cache_write"]
            + usage.get("cache_read_input_tokens", 0) * prices["cache_read"]
            + usage.get("output_tokens", 0) * prices["out"]) / 1_000_000


def worst_case(prompt_chars: int, max_tokens: int, prices: dict[str, float]) -> float:
    """A call's highest possible cost: about 2 characters per token for Lean code is generous, every input
    token billed as a cache write (the dearest input rate), and every allowed output token used."""
    return (prompt_chars / 2 * max(prices["in"], prices["cache_write"]) + max_tokens * prices["out"]) / 1_000_000


TARGET_MARK = "-- (the command to rewrite stands here; the request below shows it)"


def file_context(path: str | None, max_chars: int, start_line: int | None = None, end_line: int | None = None,
                 text: str | None = None) -> str:
    """The current file, for its local definitions and lemmas, with the target's lines (1-indexed, inclusive)
    replaced by `TARGET_MARK`; when longer than `max_chars`, its last `max_chars` characters. The current file is
    `text`, which discover sends as `current_text` (the file on disk keeps the original during a run), else `path`.

    It goes before the request and is cached. The target is cut out because the edits change only the target:
    later attempts on the same target, after an edit was accepted too, reread the same text at the cache price."""
    if max_chars <= 0:
        return ""
    if not text:
        if not path:
            return ""
        try:
            text = Path(path).read_text(encoding="utf-8")
        except OSError:
            return ""
    if start_line and end_line and 1 <= start_line <= end_line:
        lines = text.splitlines(keepends=True)
        text = "".join(lines[: start_line - 1]) + TARGET_MARK + "\n" + "".join(lines[end_line:])
    return text[-max_chars:]


def lean_block(text: str) -> str | None:
    """The last fenced code block of `text`, or None when the reply has none or declines."""
    blocks = re.findall(r"```(?:lean4?|)\s*\n(.*?)```", text, flags=re.S)
    if not blocks or text.strip() == "NONE":
        return None
    return blocks[-1].rstrip("\n") + "\n"


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--ledger", required=True, type=Path)
    ap.add_argument("--budget-usd", required=True, type=float)
    ap.add_argument("--model", default="anthropic.claude-opus-5-5")
    ap.add_argument("--effort", default="medium", choices=("low", "medium", "high", "xhigh", "max"))
    ap.add_argument("--max-tokens", type=int, default=32000)
    ap.add_argument("--region", default=None)
    ap.add_argument("--client", default="mantle", choices=("mantle", "runtime"),
                    help="Bedrock's Messages endpoint (mantle, `anthropic.` model IDs) or its InvokeModel API "
                         "(runtime, inference profile IDs such as `us.anthropic.claude-sonnet-5-5`)")
    ap.add_argument("--decline-after", type=int, default=2,
                    help="attempts on a target before the model may reply NONE instead of a rewrite")
    ap.add_argument("--context-chars", type=int, default=150_000,
                    help="how much of the file to send ahead of the request (0: none)")
    ap.add_argument("--price-in", type=float, default=4.0)
    ap.add_argument("--price-out", type=float, default=20.0)
    ap.add_argument("--price-cache-write", type=float, default=5.0)
    ap.add_argument("--price-cache-read", type=float, default=0.20)
    args = ap.parse_args()
    prices = {"in": args.price_in, "out": args.price_out, "cache_write": args.price_cache_write,
              "cache_read": args.price_cache_read}

    ctx = json.load(sys.stdin)
    prompt = ctx["prompt"]
    context = file_context(ctx.get("file_path"), args.context_chars, ctx.get("start_line"), ctx.get("end_line"),
                           text=ctx.get("current_text"))
    spent = ledger_spent(args.ledger)
    worst = worst_case(len(SYSTEM) + len(context) + len(prompt), args.max_tokens, prices)
    if spent + worst > args.budget_usd:
        print(f"budget: ${spent:.2f} of ${args.budget_usd:.2f} spent; this call could cost up to ${worst:.2f}",
              file=sys.stderr)
        return BUDGET_EXHAUSTED

    import anthropic
    from anthropic import AnthropicBedrock, AnthropicBedrockMantle

    client_class = AnthropicBedrockMantle if args.client == "mantle" else AnthropicBedrock
    client = client_class(aws_region=args.region) if args.region else client_class()
    t0 = time.perf_counter()
    record: dict[str, Any] = {
        "time": datetime.datetime.now(datetime.timezone.utc).isoformat(timespec="seconds"),
        "file": ctx.get("file_path"), "target": ctx.get("target_decl"), "attempt": ctx.get("attempt"),
        "model": args.model, "effort": args.effort,
    }
    content: list[dict[str, Any]] = []
    if context:
        content.append({"type": "text", "text": f"The file:\n```lean\n{context}\n```",
                        "cache_control": {"type": "ephemeral"}})
    attempts = earlier_attempts(args.ledger, ctx.get("file_path"), ctx.get("target_decl"))
    content.append({"type": "text", "text": f"{prompt}\n\n{decline_rule(attempts, args.decline_after)}"})
    record["earlier_attempts"] = attempts
    try:
        # Streamed: the SDK refuses a plain request whose `max_tokens` could take over 10 minutes.
        with client.messages.stream(
            model=args.model,
            max_tokens=args.max_tokens,
            system=SYSTEM,
            output_config={"effort": args.effort},
            messages=[{"role": "user", "content": content}],
        ) as stream:
            resp = stream.get_final_message()
    except anthropic.APIStatusError as exc:
        record.update(error=f"{exc.status_code}: {exc.message}", seconds=round(time.perf_counter() - t0, 1), cost_usd=0)
        _append(args.ledger, record)
        print(f"Bedrock error {exc.status_code}: {exc.message}", file=sys.stderr)
        return 1
    except anthropic.APIConnectionError as exc:
        print(f"Bedrock connection error: {exc}", file=sys.stderr)
        return 1

    usage = {k: int(getattr(resp.usage, k, 0) or 0) for k in
             ("input_tokens", "output_tokens", "cache_creation_input_tokens", "cache_read_input_tokens")}
    text = "".join(b.text for b in resp.content if b.type == "text")
    record.update(usage=usage, cost_usd=round(cost(usage, prices), 5), stop_reason=resp.stop_reason,
                  seconds=round(time.perf_counter() - t0, 1), request_id=getattr(resp, "_request_id", None))
    _append(args.ledger, record)

    if resp.stop_reason != "end_turn":  # `refusal` or `max_tokens`: no usable rewrite this time
        return 0
    code = lean_block(text)
    if code is None:
        return 0
    print(json.dumps({"replacement": code, "note": f"{args.model} {args.effort}, ${record['cost_usd']:.3f}"}))
    return 0


def _append(ledger: Path, record: dict[str, Any]) -> None:
    ledger.parent.mkdir(parents=True, exist_ok=True)
    with ledger.open("a", encoding="utf-8") as fh:
        fh.write(json.dumps(record) + "\n")


if __name__ == "__main__":
    sys.exit(main())
