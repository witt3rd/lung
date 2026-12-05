#!/usr/bin/env bash
# Offline test (mock model) of the limits resolution (docs/limits.md): the window comes from the environment first, then from the
# provider's model list, and if neither names one it is a typed usage refusal naming LUNG_WINDOW; the derived caps follow from it; no max_tokens is invented.
set -euo pipefail
cd "$(dirname "$0")/.."
. .land/tool/lib/ran.sh   # ran_case counts each executed check, ran_done prints the evidence line `ran: NAME: N cases` (docs/decisions/0016-ran-evidence.md)
source scripts/mock-serve.sh
T=$(mktemp -d); trap 'kill $srv 2>/dev/null || true; rm -rf "$T"' EXIT
MOCK_LOG=/dev/null mock_serve '{"replies":["x"]}'
lim() { env -u LUNG_WINDOW -u LUNG_LIMIT -u LUNG_BUDGET -u LUNG_MAX_TOKENS -u LUNG_CTX_BUDGET -u LUNG_EXCERPT_BYTES LUNG_HOME="$T/home" LUNG_BASE_URL="$1" LUNG_MODEL=mock LUNG_API_KEY=x "${@:2}" .lake/build/bin/lung-agent limits 2>&1; }
out=$(lim "http://127.0.0.1:$port/v1" env)
grep -q "context window    : 1000000 tokens (the provider's model list)" <<<"$out" && ran_case || { echo "tier1: limits: the provider's window was not used: $out" >&2; exit 1; }
grep -q "admission cap     : 250000 tokens" <<<"$out" && grep -q "excerpt size      : 749700 bytes" <<<"$out" && ran_case || { echo "tier1: limits: a 1,000,000-token window did not give a quarter of it as the admission cap, or the excerpt is not the admission cap in bytes: $out" >&2; exit 1; }
grep -q "working context   : 1000000 tokens" <<<"$out" && grep -q "the prompt limit is 1000000" <<<"$out" && ran_case || { echo "tier1: limits: the unset working context is not the model's window (prompt limit = window): $out" >&2; exit 1; }
grep -q "none sent: the model decides" <<<"$out" && ran_case || { echo "tier1: limits: a max_tokens was invented: $out" >&2; exit 1; }
out=$(lim "http://127.0.0.1:$port/v1" env LUNG_WINDOW=50000 LUNG_BUDGET=777000 LUNG_MAX_TOKENS=4000)
grep -q "context window    : 50000 tokens (LUNG_WINDOW)" <<<"$out" && ran_case || { echo "tier1: limits: the environment did not win: $out" >&2; exit 1; }
grep -q "admission cap     : 12500 tokens" <<<"$out" && grep -q "budget            : 777000" <<<"$out" && grep -q "4000 (LUNG_MAX_TOKENS)" <<<"$out" \
  && ran_case || { echo "tier1: limits: the derived values or overrides are wrong: $out" >&2; exit 1; }
# the window is the limit: a small one lowers the derived numbers, a large one raises them
out=$(lim "http://127.0.0.1:$port/v1" env LUNG_WINDOW=4000)
grep -q "admission cap     : 1000 tokens" <<<"$out" && grep -q "the prompt limit is 4000" <<<"$out" && ran_case || { echo "tier1: limits: a small window is not the ceiling: $out" >&2; exit 1; }
out=$(lim "http://127.0.0.1:$port/v1" env LUNG_WINDOW=9000000)
grep -q "admission cap     : 2250000 tokens" <<<"$out" && grep -q "the prompt limit is 9000000" <<<"$out" && ran_case || { echo "tier1: limits: a huge window is not the limit (the prompt limit is the window, the admission cap a quarter of it): $out" >&2; exit 1; }
# the fixed budgets are config values with defaults
out=$(lim "http://127.0.0.1:$port/v1" env LUNG_CTX_BUDGET=32000 LUNG_EXCERPT_BYTES=4096)
grep -q "working context   : 32000 tokens" <<<"$out" && grep -q "excerpt size      : 4096 bytes" <<<"$out" && grep -q "the prompt limit is 64000" <<<"$out" && grep -q "admission cap     : 16000 tokens" <<<"$out" && ran_case || { echo "tier1: limits: LUNG_CTX_BUDGET / LUNG_EXCERPT_BYTES did not set the fixed budgets: $out" >&2; exit 1; }
out=$(lim "http://127.0.0.1:$port/v1" env)
grep -q "follow-up queue   : 16 at once" <<<"$out" && ran_case || { echo "tier1: limits: the follow-up bound is not printed (default 16): $out" >&2; exit 1; }
out=$(lim "http://127.0.0.1:$port/v1" env LUNG_FOLLOW_CAP=3)
grep -q "follow-up queue   : 3 at once" <<<"$out" && ! grep -q "follow-up queue   : 16 at once" <<<"$out" \
  && ran_case || { echo "tier1: limits: LUNG_FOLLOW_CAP did not change the printed follow-up bound: $out" >&2; exit 1; }
rc=0; out=$(lim "http://127.0.0.1:9/v1" env) || rc=$?
[ "$rc" = 2 ] && grep -q "LUNG_WINDOW" <<<"$out" && ran_case || { echo "tier1: limits: unknown window was not refused naming LUNG_WINDOW (exit $rc): $out" >&2; exit 1; }
ran_done test_limits
echo "limits: window from the environment, then the provider, else typed refusal naming LUNG_WINDOW; caps derived from it; no max_tokens invented: ok"
