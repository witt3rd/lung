#!/usr/bin/env bash
# Boundary check (mock model at the HTTP edge, the real binary, real clocks) of the per-call numbers (decision 0020, `LungSpec.CallNumbers`): a run of two model calls, the first with two tool
# calls, the mock answering each after 200 ms. `lung-agent usage JOURNAL` must show one row for each call with a model latency that is at least the mock's delay and under a minute
# (sane, not exact: the clocks are real), the tool calls counted, the two tools that ran between the calls named with their time on the second row, the route the mock names on each row, a share of wall time in model inference between 0 and 100, and the journal must still verify (the records are beside the chain).
set -euo pipefail
export LC_ALL=C
cd "$(dirname "$0")/.."
. .land/tool/lib/ran.sh
source scripts/mock-serve.sh
T=$(mktemp -d); trap 'kill $srv 2>/dev/null || true; rm -rf "$T"' EXIT
MOCK_LOG="$T/mock.log" mock_serve '{"delay_ms":200,"provider":"MockRoute","replies":[{"tool_calls":[{"name":"python","arguments":{"code":"print(1+1)"}},{"name":"python","arguments":{"code":"print(2+2)"}}]},{"tool_calls":[{"name":"finish","arguments":{"outcome":"done_with_assumptions","assumptions":["numbers"]}}]}]}'
LUNG_HOME="$T/home" LUNG_BASE_URL="http://127.0.0.1:$port/v1" LUNG_MODEL=mock LUNG_API_KEY=x LUNG_CALLS_PER_HOUR=1000 \
  LUNG_JOURNAL="$T/j" LUNG_WORKDIR="$T" LUNG_PY_STATE="$T/state" timeout 60 .lake/build/bin/lung-agent "Compute." > "$T/out" 2>&1 || { cat "$T/out" >&2; exit 1; }
fail() { echo "tier1: percall: $1" >&2; cat "$T/out" "$T/use" >&2; exit 1; }
LUNG_HOME="$T/home" .lake/build/bin/lung-agent usage "$T/j" > "$T/use" 2>&1 || fail "usage exited non-zero"
rows=$(awk '$1 ~ /^[0-9]+$/ && NF >= 13' "$T/use")
[ "$(printf '%s\n' "$rows" | wc -l)" = 2 ] && ran_case || fail "expected one row for each of the two model calls"
printf '%s\n' "$rows" | awk '{ if ($8 < 150 || $8 > 60000) exit 1 }' && ran_case || fail "model latency of a call is under the mock's 200 ms delay or over a minute"
[ "$(printf '%s\n' "$rows" | awk 'NR == 1 { print $12 }')" = 2 ] && ran_case || fail "the first reply's two tool calls are not counted"
printf '%s\n' "$rows" | awk 'NR == 1 { if ($2 <= 0) exit 1 } NR == 2 { if ($9 < 0 || $9 > 60000 || $16 !~ /^python:[0-9]+,python:[0-9]+$/) exit 1 }' && ran_case || fail "prompt tokens of the first call, or the two python tools that ran before the second call and their time, are not recorded"
printf '%s\n' "$rows" | awk '{ if ($15 != "MockRoute" || $14 < 0) exit 1 }' && ran_case || fail "the route the mock named (provider) is not on each row"
grep -q "^tool calls 3, " "$T/use" && ran_case || fail "the totals do not count two tool calls"
share=$(sed -n 's/^share of wall time in model inference: \([0-9]*\)\.[0-9]%$/\1/p' "$T/use")
{ [ -n "$share" ] && [ "$share" -ge 1 ] && [ "$share" -le 100 ]; } && ran_case || fail "no sane share of wall time in model inference"
grep -q "^the rest:" "$T/use" && ran_case || fail "the split of the rest is missing"
LUNG_HOME="$T/home" .lake/build/bin/lung-agent verify-journal "$T/j" > "$T/ver" 2>&1 || true
grep -q "chain ok" "$T/ver" && ran_case || fail "the journal with the numbers beside the chain no longer verifies"
ran_done test_percall
echo "percall: two model calls leave two rows of numbers in the journal, with real latencies, the tool calls counted and a share of wall time; the chain still verifies: ok"
