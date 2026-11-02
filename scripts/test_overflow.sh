#!/usr/bin/env bash
# Offline test (mock model, no network, no spend): a provider context-overflow error makes the agent lower its own limit,
# elide or hand off, and re-issue, instead of failing (spec: overflowRecover).
set -euo pipefail
cd "$(dirname "$0")/.."
port=$((18000 + RANDOM % 1000))
log=$(mktemp); out=$(mktemp)
MOCK_LOG=$log python3 scripts/mock_llm.py "$port" '{"overflow_over_chars": 9000, "replies": ["TOOL read_file docs/studies/loop-coverage.md 0", "TOOL read_file docs/studies/loop-coverage.md 1", "TOOL read_file docs/studies/loop-coverage.md 2", "TOOL read_file docs/studies/loop-coverage.md 3", "All done."]}' &
srv=$!
trap 'kill $srv 2>/dev/null; rm -f "$log" "$out"' EXIT
sleep 1
LUNG_HOME=$(mktemp -d) LUNG_BASE_URL="http://127.0.0.1:$port/v1" LUNG_MODEL=mock LUNG_API_KEY=x LUNG_TOOLS=1 \
  LUNG_JOURNAL=/tmp/test-overflow.journal timeout 90 .lake/build/bin/lung-agent "Read pages of the file." > "$out" 2>&1 || true
if grep -q "overflow" "$log" && grep -q "epoch 1" "$out" && grep -q "report from agent: All done." "$out"; then
  echo "overflow recovery: refused once, recovered, finished: ok"
else
  echo "tier1: overflow recovery failed" >&2; cat "$out" >&2; cat "$log" >&2; exit 1
fi
