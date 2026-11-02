#!/usr/bin/env bash
# Offline test (mock model) of `lung-agent`, the interpreter over the proved machine (decision 0007): one model reply carries
# three tool calls (two runnable, one for a tool that does not exist); the machine runs the two as one batch, answers the third
# itself (refused: unknown tool), pairs all three in call order, and the next request carries them; the run then finishes.
set -euo pipefail
cd "$(dirname "$0")/.."
T=$(mktemp -d); trap 'kill $srv 2>/dev/null || true; rm -rf "$T"' EXIT
port=$((24000 + RANDOM % 1000))
MOCK_LOG="$T/mock.log" python3 scripts/mock_llm.py "$port" '{"replies":[{"tool_calls":[{"name":"python","arguments":{"code":"print(1+1)"}},{"name":"python","arguments":{"code":"print(\"bee\")"}},{"name":"rm","arguments":{"path":"/"}}]},"done: two and bee"]}' & srv=$!
sleep 1
LUNG_HOME="$T/home" LUNG_BASE_URL="http://127.0.0.1:$port/v1" LUNG_MODEL=mock LUNG_API_KEY=x LUNG_CALLS_PER_HOUR=1000 \
  LUNG_JOURNAL="$T/j" LUNG_WORKDIR="$T" LUNG_PY_STATE="$T/state" timeout 60 .lake/build/bin/lung-agent "Compute two things." > "$T/out" 2>&1 || { cat "$T/out" >&2; exit 1; }
fail() { echo "tier1: core: $1" >&2; cat "$T/out" >&2; exit 1; }
grep -q "python call 0 -> 1 chars" "$T/out" || fail "call 0 did not run"
grep -q "python call 1 -> 3 chars" "$T/out" || fail "call 1 did not run"
grep -q "python call 2" "$T/out" && fail "the unknown tool was run"
[ "$(grep -c 'LLM call' "$T/out")" = 2 ] || fail "expected exactly two model calls"
grep -q "LLM call -> mock (5 blocks)" "$T/out" || fail "the second request must carry prompt, the call turn and three paired results (5 blocks)"
grep -q "report from agent: done: two and bee" "$T/out" || fail "no final report"
echo "core: the proved machine drives a real tool turn (a held reply, a refused call answered by the machine, one batch, results paired in call order, the loop continues): ok"
