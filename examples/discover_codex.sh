#!/usr/bin/env bash
# A proposer for `leanboost-discover --proposer-cmd`: the Codex CLI, with the loop's Lean session as its only Lean
# (discover_mcp.py). Run the loop from the project's directory, for example:
#   leanboost-discover MyProject/Foo.lean --mode simplify --output /tmp/Foo.lean --log /tmp/foo.jsonl \
#     --hb-budget proof --min-token-cut 3 --proposer-timeout 600 --proposer-cmd /path/to/examples/discover_codex.sh
# LB_PYTHON: the Python that leanboost is installed in. CODEX_MODEL, CODEX_EFFORT: optional.
set -uo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
tmp="$(mktemp -d)"; trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/ctx.json"
cat > "$tmp/schema.json" <<'JSON'
{"type": "object", "properties": {"replacement": {"type": "string"}, "note": {"type": "string"}},
 "required": ["replacement", "note"], "additionalProperties": false}
JSON
cat > "$tmp/prompt.txt" <<'TEXT'
You propose ONE replacement for a Lean 4 command. The `leanboost` tools are your only Lean: `lean` and `lake` do not
work in your shell. You may read the project's files.

1. Read the target. Call `goals` at its main steps to see what each `have`, case and calculation really needs.
2. Look for a step that is not needed: a lemma that states it, a fact already in context, a better case split. Test
   single steps with `try_tactics` (and find lemmas with `lookup_lemma`, if you have it) before you rewrite the proof.
3. Put the replacement together, call `evaluate_candidate`, and fix what it reports until `would_accept` is true.
   Otherwise return the target unchanged.

Answer with `replacement`, the complete Lean code of the command, and `note`, one sentence: which step became simpler,
or why nothing changed.

TEXT
python="${LB_PYTHON:-python3}"
"$python" -c 'import json, sys; print(json.load(open(sys.argv[1]))["prompt"])' "$tmp/ctx.json" >> "$tmp/prompt.txt" || exit 1
options=()
[ -n "${CODEX_MODEL:-}" ] && options+=(--model "$CODEX_MODEL")
[ -n "${CODEX_EFFORT:-}" ] && options+=(-c "model_reasoning_effort=\"$CODEX_EFFORT\"")
server="LB_CTX=\"$tmp/ctx.json\",LB_ROOT=\"$PWD\",LB_LOG=\"${LB_LOG:-}\",LEANBOOST_SESSION_DIR=\"${LEANBOOST_SESSION_DIR:-}\""
# Without API keys codex uses its own login, never a metered key that happens to be set.
env -u OPENAI_API_KEY -u CODEX_API_KEY codex exec --sandbox read-only --skip-git-repo-check ${options[@]+"${options[@]}"} \
  -c "mcp_servers.leanboost.command=\"$python\"" -c "mcp_servers.leanboost.args=[\"$here/discover_mcp.py\"]" \
  -c "mcp_servers.leanboost.env={$server}" \
  -c 'mcp_servers.leanboost.default_tools_approval_mode="approve"' -c mcp_servers.leanboost.tool_timeout_sec=400 \
  --output-schema "$tmp/schema.json" -o "$tmp/reply" - < "$tmp/prompt.txt" > "$tmp/log" 2>&1
rc=$?
if [ ! -s "$tmp/reply" ]; then  # such as out of quota: a proposer error, so the loop keeps the target and stops after a few
  echo "codex exited $rc: $(grep -m1 -i error "$tmp/log" | cut -c1-200)" >&2
  exit 75
fi
cat "$tmp/reply"
