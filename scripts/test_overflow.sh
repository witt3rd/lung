#!/usr/bin/env bash
# Offline test (mock model) of provider overflow recovery in `lung-agent` (decision 0004): the provider refuses a prompt that is too big;
# the agent believes it, lowers its own limit to three quarters of the context it sent, elides, and the run finishes. The context
# grows through real tool results (the python tool), so the overflow comes from a real long run.
set -euo pipefail
cd "$(dirname "$0")/.."
port=$((18000 + RANDOM % 1000))
log=$(mktemp); out=$(mktemp); T=$(mktemp -d)
call='{"tool_calls":[{"name":"python","arguments":{"code":"print(\"x\" * 1500)"}}]}'
MOCK_LOG=$log python3 scripts/mock_llm.py "$port" "{\"overflow_over_chars\": 9000, \"replies\": [$call,$call,$call,$call,$call,$call,$call,$call,$call,$call,\"All done.\"]}" &
srv=$!
trap 'kill $srv 2>/dev/null; rm -rf "$log" "$out" "$T"' EXIT
sleep 1
LUNG_HOME="$T/home" LUNG_BASE_URL="http://127.0.0.1:$port/v1" LUNG_MODEL=mock LUNG_API_KEY=x LUNG_CALLS_PER_HOUR=1000 LUNG_WORKDIR="$T" LUNG_PY_STATE="$T/state" \
  LUNG_JOURNAL="$T/j" timeout 90 .lake/build/bin/lung-agent "Print some pages." > "$out" 2>&1 || true
if grep -q "overflow" "$log" && grep -q "epoch 1" "$out" && grep -q "report from agent: All done." "$out"; then
  echo "overflow recovery: refused once, recovered, finished: ok"
else
  echo "tier1: overflow recovery failed" >&2; cat "$out" >&2; cat "$log" >&2; exit 1
fi
