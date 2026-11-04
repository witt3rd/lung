#!/usr/bin/env bash
# Offline test (mock model) of the limits resolution (docs/limits.md): the window comes from the environment first, then from the
# provider's model list, then a fallback; the derived caps follow from it; no max_tokens is invented.
set -euo pipefail
cd "$(dirname "$0")/.."
T=$(mktemp -d); trap 'kill $srv 2>/dev/null || true; rm -rf "$T"' EXIT
port=$((31000 + RANDOM % 1000))
MOCK_LOG=/dev/null python3 scripts/mock_llm.py "$port" '{"replies":["x"]}' & srv=$!
sleep 1
lim() { env -u LUNG_WINDOW -u LUNG_LIMIT -u LUNG_BUDGET -u LUNG_MAX_TOKENS LUNG_HOME="$T/home" LUNG_BASE_URL="$1" LUNG_MODEL=mock LUNG_API_KEY=x "${@:2}" .lake/build/bin/lung-agent limits 2>&1; }
out=$(lim "http://127.0.0.1:$port/v1" env)
echo "$out" | grep -q "context window    : 1000000 tokens (the provider's model list)" || { echo "tier1: limits: the provider's window was not used: $out" >&2; exit 1; }
echo "$out" | grep -q "admission cap     : 250000 tokens" || { echo "tier1: limits: the admission cap is not a quarter of the window: $out" >&2; exit 1; }
echo "$out" | grep -q "none sent: the model decides" || { echo "tier1: limits: a max_tokens was invented: $out" >&2; exit 1; }
out=$(lim "http://127.0.0.1:$port/v1" env LUNG_WINDOW=50000 LUNG_BUDGET=777000 LUNG_MAX_TOKENS=4000)
echo "$out" | grep -q "context window    : 50000 tokens (LUNG_WINDOW)" || { echo "tier1: limits: the environment did not win: $out" >&2; exit 1; }
echo "$out" | grep -q "admission cap     : 12500 tokens" && echo "$out" | grep -q "budget            : 777000" && echo "$out" | grep -q "4000 (LUNG_MAX_TOKENS)" \
  || { echo "tier1: limits: the derived values or overrides are wrong: $out" >&2; exit 1; }
out=$(lim "http://127.0.0.1:$port/v1" env)
echo "$out" | grep -q "follow-up queue   : 16 at once" || { echo "tier1: limits: the follow-up bound is not printed (default 16): $out" >&2; exit 1; }
out=$(lim "http://127.0.0.1:$port/v1" env LUNG_FOLLOW_CAP=3)
echo "$out" | grep -q "follow-up queue   : 3 at once" && ! echo "$out" | grep -q "follow-up queue   : 16 at once" \
  || { echo "tier1: limits: LUNG_FOLLOW_CAP did not change the printed follow-up bound: $out" >&2; exit 1; }
out=$(lim "http://127.0.0.1:9/v1" env)
echo "$out" | grep -q "fallback: the provider did not say" || { echo "tier1: limits: no fallback when the provider is unreachable: $out" >&2; exit 1; }
echo "limits: window from the environment, then the provider, then a fallback; caps derived from it; no max_tokens invented: ok"
