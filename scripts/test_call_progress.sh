#!/usr/bin/env bash
# Offline test (the real agent against a mock model and a mock judge, NO PAID CALL) of the call-progress decision (`LungSpec.CallProgress`, `Lung.Llm.chatReplyW`): with LUNG_CALL_PROGRESS=1 a provider that has gone quiet is not
# a timer's verdict. A: a model silent for a long time (much longer than the 1 s fixed deadline LUNG_TIMEOUT_MS is set to, and than any call before it) and then answering is WAITED for: the run completes, the judge was asked,
# the call was sent once. B: a model that never answers ends only at the runaway ceiling (here the test's own `timeout`), never as providerStall, and never sent again while the judge says progressing or is unreachable.
# C: a judge that says stuck: the call is abandoned and the SAME request is sent again on the SAME session, byte for byte (the cache prefix), and the run completes; the trail has the typed record. D: OFF (the key unset) is today's
# behaviour: the same silent model ends as providerStall after the fixed deadline and one retry.
set -euo pipefail
cd "$(dirname "$0")/.."
. .land/tool/lib/ran.sh
source scripts/mock-serve.sh
srv=
stopmock() { [ -z "$srv" ] || kill "$srv" 2>/dev/null || true; srv=; }
T=$(mktemp -d); trap 'stopmock; rm -rf "$T"' EXIT
fail() { echo "tier1: call progress: $1" >&2; cut -c1-300 "$T/out" >&2; exit 1; }
TOOL='{"tool_calls":[{"name":"python","arguments":{"code":"print(1)"}}]}'
FIN_WAIT='{"tool_calls":[{"name":"finish","arguments":{"outcome":"done_with_assumptions","assumptions":["waited"]}}]}'
FIN_RES='{"tool_calls":[{"name":"finish","arguments":{"outcome":"done_with_assumptions","assumptions":["resumed"]}}]}'
FIN_REC='{"tool_calls":[{"name":"finish","arguments":{"outcome":"done_with_assumptions","assumptions":["recovered"]}}]}'
FIN_WAIT='{"tool_calls":[{"name":"finish","arguments":{"outcome":"done_with_assumptions","assumptions":["waited"]}}]}'
FIN_RES='{"tool_calls":[{"name":"finish","arguments":{"outcome":"done_with_assumptions","assumptions":["resumed"]}}]}'
FIN_REC='{"tool_calls":[{"name":"finish","arguments":{"outcome":"done_with_assumptions","assumptions":["recovered"]}}]}'
FIN_WAIT='{"tool_calls":[{"name":"finish","arguments":{"outcome":"done_with_assumptions","assumptions":["waited"]}}]}'
FIN_RES='{"tool_calls":[{"name":"finish","arguments":{"outcome":"done_with_assumptions","assumptions":["resumed"]}}]}'
FIN_REC='{"tool_calls":[{"name":"finish","arguments":{"outcome":"done_with_assumptions","assumptions":["recovered"]}}]}'
run() {  # run SCRIPT-JSON SECONDS [ENV...]: the agent on the mock (the chat route and the judge are the one mock), the fixed deadline 1 s
  local R=$1 S=$2; shift 2
  stopmock; rm -rf "$T/work" "$T/home" "$T/bodies"; mkdir -p "$T/work"; : > "$T/mock.log"
  MOCK_LOG="$T/mock.log" MOCK_BODIES="$T/bodies" mock_serve "$R"
  env LUNG_HOME="$T/home" LUNG_BASE_URL="http://127.0.0.1:$port/v1" LUNG_MODEL=mock LUNG_API_KEY=x LUNG_CALLS_PER_HOUR=1000 LUNG_TIMEOUT_MS=1000 \
    LUNG_JUDGE_URL="http://127.0.0.1:$port/api/alpha/decisions" OPENROUTER_API_KEY=k \
    LUNG_JOURNAL="$T/j" LUNG_WORKDIR="$T/work" LUNG_PY_STATE="$T/state" "$@" timeout "$S" .lake/build/bin/lung-agent "Do it." > "$T/out" 2>&1 || true
  rm -f "$T/j"*
}
asked() { grep -c 'decisions asked=call_progress' "$T/mock.log" || true; }
sent() { grep -l '"messages"' "$T"/bodies/*.json 2>/dev/null | wc -l; }   # chat requests that ARRIVED (the mock saves each body on arrival, before its delay; a judge's request has no messages)
chat() { grep -l '"messages"' "$T"/bodies/*.json | sort -V | sed -n "$1p"; }   # the N-th chat request's saved body
# A: a fast first call (the history), then a call silent for 4 s (over the 1 s fixed deadline): waited for, the judge says progressing
run "{\"delays_ms\":[0,4000],\"decisions\":{\"call_progress\":0.9},\"replies\":[$TOOL,$FIN_WAIT]}" 60 LUNG_CALL_PROGRESS=1
grep -q "report from agent: \[done with assumptions: waited\]" "$T/out" && [ "$(sent)" = 2 ] && [ "$(asked)" -ge 1 ] && ! grep -q providerStall "$T/out" && ran_case \
  || fail "A: a model silent past the fixed deadline and then answering was not waited for"
# A2: the same with a judge that cannot be reached (no key: no call is made): an unreachable judge is not evidence of a dead provider: waited for, sent once
run "{\"delays_ms\":[0,4000],\"replies\":[$TOOL,$FIN_WAIT]}" 60 LUNG_CALL_PROGRESS=1 OPENROUTER_API_KEY=
grep -q "report from agent: \[done with assumptions: waited\]" "$T/out" && [ "$(sent)" = 2 ] && ! grep -q providerStall "$T/out" && ran_case \
  || fail "A2: an unreachable judge did not wait"
# B: a model that never answers: only the runaway ceiling (the test's timeout) ends it; no providerStall, the second call sent once (never again)
run "{\"delays_ms\":[0,600000],\"decisions\":{\"call_progress\":0.9},\"replies\":[$TOOL,\"never\"]}" 8 LUNG_CALL_PROGRESS=1
! grep -q providerStall "$T/out" && ! grep -q "report from agent" "$T/out" && [ "$(sent)" = 2 ] && ran_case \
  || fail "B: a model that never answers was ended by something other than the runaway ceiling"
# C: the judge says stuck: the call is abandoned and the SAME request is sent again; the run completes
run "{\"delays_ms\":[0,600000,0],\"decisions\":{\"call_progress\":0.05},\"replies\":[$TOOL,\"never\",$FIN_RES]}" 60 LUNG_CALL_PROGRESS=1
grep -q "report from agent: \[done with assumptions: resumed\]" "$T/out" && [ "$(sent)" = 3 ] && [ "$(asked)" -ge 1 ] && cmp -s "$(chat 2)" "$(chat 3)" && ran_case \
  || fail "C: a stuck verdict did not send the same request again on the same session"
grep -q '"call_progress"' "$T/home/judgments.jsonl" && grep -q '"action":"resume"' "$T/home/judgments.jsonl" && ran_case \
  || fail "C2: the judged moment left no typed record"
# D: OFF is today's behaviour: the silent model is a stall after the fixed deadline and one retry
run "{\"delays_ms\":[0,600000],\"replies\":[$TOOL,\"never\"]}" 60
grep -q "providerStall" "$T/out" && [ "$(asked)" = 0 ] && ran_case || fail "D: with the key off a silent model was not ended by the fixed deadline"
# E: a transient transport failure (connection reset mid-run) resumes the same session and completes
run "{\"replies\":[$TOOL,{\"reset\":true},$FIN_REC]}" 60 LUNG_CALL_PROGRESS=1
grep -q "report from agent: \[done with assumptions: recovered\]" "$T/out" && [ "$(sent)" = 3 ] && cmp -s "$(chat 2)" "$(chat 3)" \
  && grep -q '"transport_resume"' "$T/home/judgments.jsonl" && grep -q '"consecutive_transport_failures":1' "$T/home/judgments.jsonl" && ran_case \
  || fail "E: a transient transport reset mid-run did not resume the same session and complete"
# F: a provider that always resets ends only at the runaway ceiling (timeout), never as runFailed, recording consecutive transport failures
run "{\"replies\":[$TOOL,{\"reset\":true}]}" 10 LUNG_CALL_PROGRESS=1
! grep -q "runFailed" "$T/out" && ! grep -q "report from agent" "$T/out" && [ "$(sent)" -ge 3 ] \
  && grep -q '"consecutive_transport_failures":2' "$T/home/judgments.jsonl" && ran_case \
  || fail "F: a provider that always resets did not keep resuming until the runaway ceiling"
# G: an HTTP 200 with an empty completion (empty reply) is classified as transient (.output), resumes the same session with backoff, and completes
run "{\"replies\":[$TOOL,\"\",$FIN_REC]}" 60 LUNG_CALL_PROGRESS=1
grep -q "report from agent: \[done with assumptions: recovered\]" "$T/out" && [ "$(sent)" = 3 ] && cmp -s "$(chat 2)" "$(chat 3)" \
  && grep -q '"transport_resume"' "$T/home/judgments.jsonl" && grep -q '"failure_kind":"LungSpec.ProviderClass.output"' "$T/home/judgments.jsonl" \
  && grep -q '"consecutive_transport_failures":1' "$T/home/judgments.jsonl" && ran_case \
  || fail "G: an empty reply mid-run did not resume the same session and complete"
ran_done test_call_progress
echo "call progress: a quiet provider is a progress decision (waited for, never killed by a timer, resent on stuck); transport reset and empty reply resume; off is today's: ok"
