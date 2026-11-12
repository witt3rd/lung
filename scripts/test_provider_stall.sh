#!/usr/bin/env bash
# Offline test (the real agent against a mock model that never answers) of the provider stall: a model route that takes a connection and never sends a byte ends the run as the typed
# `providerStall` after the call deadline (LUNG_TIMEOUT_MS, 90 s by default) and ONE retry, so a worker is freed in minutes and not at the wall limit; and the deadline is a SILENCE deadline, so a slow
# stream that keeps sending data events is not cut (SSE comment keepalives are not data: a route that sends only those stalls too). The pool maps the typed end to blocked(providerStall) (pool/claim).
set -euo pipefail
cd "$(dirname "$0")/.."
. .land/tool/lib/ran.sh
source scripts/mock-serve.sh
srv=
stopmock() { [ -z "$srv" ] || kill "$srv" 2>/dev/null || true; }
T=$(mktemp -d); trap 'stopmock; rm -rf "$T"' EXIT
fail() { echo "tier1: provider stall: $1" >&2; cut -c1-300 "$T/out" >&2; exit 1; }
run() {  # run SCRIPT-JSON [ENV...]: the agent on the mock, a 2 s call deadline
  local R=$1; shift
  stopmock; rm -rf "$T/work"; mkdir -p "$T/work"; mock_serve "$R"
  env LUNG_HOME="$T/home" LUNG_BASE_URL="http://127.0.0.1:$port/v1" LUNG_MODEL=mock LUNG_API_KEY=x LUNG_CALLS_PER_HOUR=1000 LUNG_TIMEOUT_MS=2000 \
    LUNG_JOURNAL="$T/j" LUNG_WORKDIR="$T/work" LUNG_PY_STATE="$T/state" "$@" timeout 60 .lake/build/bin/lung-agent "Do it." > "$T/out" 2>&1 || true
  rm -f "$T/j"*
}
# A: a route that never answers (the answer is a long way off): two calls (the call and its one retry), then the typed end; well inside the timeout above
t0=$(date +%s)
run '{"delay_ms":600000,"replies":["never"]}'
t1=$(date +%s)
[ "$(grep -c 'LLM call' "$T/out")" = 2 ] && grep -q "report from agent: \[failed: LungSpec.FailureKind.providerStall\]" "$T/out" && [ $((t1 - t0)) -lt 30 ] && ran_case \
  || fail "A: a route that never answers did not end as providerStall after two calls and quickly"
# B: with the typed outcomes on, the end is blocked(providerStall), with the words of what to do
run '{"delay_ms":600000,"replies":["never"]}' LUNG_OUTCOMES=1
grep -q "report from agent: \[blocked(providerStall): the run failed: providerStall: the model route did not answer.*What to do: retry the item later" "$T/out" && ran_case \
  || fail "B: with LUNG_OUTCOMES=1 the end was not blocked(providerStall)"
# C: a slow stream that keeps sending bytes (6 pieces, 0.7 s apart: over 4 s in all, over the 2 s deadline) is NOT cut: one call, answered
run '{"pace_ms":700,"replies":["abcdefghijklmnopqr"]}'
[ "$(grep -c 'LLM call' "$T/out")" = 1 ] && grep -q "report from agent: abcdefghijklmnopqr" "$T/out" && ran_case || fail "C: a slow stream that kept sending was cut by the silence deadline"
# D: a route that keeps the connection warm with SSE comment lines (": OPENROUTER PROCESSING", every 0.2 s) and never sends a data event is no progress: the same two calls, the typed end, in about the deadline
t0=$(date +%s)
run '{"keepalive_ms":200,"replies":["never"]}'
t1=$(date +%s)
[ "$(grep -c 'LLM call' "$T/out")" = 2 ] && grep -q "report from agent: \[failed: LungSpec.FailureKind.providerStall\]" "$T/out" && [ $((t1 - t0)) -lt 30 ] && ran_case \
  || fail "D: a keepalive-only stream (no data event) did not end as providerStall after two calls and quickly"
# E: comment lines for 1 s (under the deadline), then a slow stream of data events (over 4 s in all): not cut
run '{"keepalive_ms":200,"keepalive_for_ms":1000,"pace_ms":700,"replies":["abcdefghijklmnopqr"]}'
[ "$(grep -c 'LLM call' "$T/out")" = 1 ] && grep -q "report from agent: abcdefghijklmnopqr" "$T/out" && ran_case || fail "E: keepalives then a slow data stream was cut"
ran_done test_provider_stall
echo "provider stall: a silent route ends the run as providerStall after one retry; a slow stream is not cut: ok"
