#!/usr/bin/env bash
# Offline test (mock model): a long reply arrives as a stream of small events and is folded into one answer with no cap, and
# a reply the provider cut off (finish_reason length) is reported to the agent instead of being treated as complete.
set -euo pipefail
cd "$(dirname "$0")/.."
port=$((19000 + RANDOM % 1000))
out=$(mktemp)
# 330,000 characters in 3-character deltas (110,000 events)
MOCK_LOG=/dev/null python3 scripts/mock_llm.py "$port" '{"replies": [{"repeat": "0123456789 ", "times": 30000}], "delta_chars": 3}' &
srv=$!
trap 'kill $srv 2>/dev/null; rm -f "$out"' EXIT
sleep 1
LUNG_HOME=$(mktemp -d) LUNG_BASE_URL="http://127.0.0.1:$port/v1" LUNG_MODEL=mock LUNG_API_KEY=x LUNG_JOURNAL=/tmp/test-stream.journal \
  timeout 120 .lake/build/bin/lung-agent "Say a lot." > "$out" 2>&1 || true
n=$(grep -c "0123456789 " "$out" || true)
len=$(grep "^report from agent:" "$out" | head -1 | wc -c)
if [ "$len" -gt 300000 ]; then
  echo "streaming: a 330,000-character streamed reply arrived whole ($len bytes): ok"
else
  echo "tier1: streaming test failed (report $len bytes)" >&2; tail -c 600 "$out" >&2; exit 1
fi

# a reply cut off by the provider is not taken as complete: the agent is told and goes on
kill $srv 2>/dev/null
port=$((20000 + RANDOM % 1000))
MOCK_LOG=/dev/null python3 scripts/mock_llm.py "$port" '{"replies": ["a partial answ", "the complete answer"], "finish_reasons": ["length", "stop"]}' &
srv=$!
sleep 1
LUNG_HOME=$(mktemp -d) LUNG_BASE_URL="http://127.0.0.1:$port/v1" LUNG_MODEL=mock LUNG_API_KEY=x LUNG_JOURNAL=/tmp/test-stream2.journal \
  timeout 60 .lake/build/bin/lung-agent "Answer." > "$out" 2>&1 || true
if grep -q "cut the reply off" "$out" && grep -q "report from agent: the complete answer" "$out"; then
  echo "streaming: a reply cut off by the provider is reported to the agent, which carries on: ok"
else
  echo "tier1: the cut-off test failed" >&2; tail -c 600 "$out" >&2; exit 1
fi
