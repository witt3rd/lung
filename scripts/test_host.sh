#!/usr/bin/env bash
# Offline test of the host layer (decision 0007 addendum A.1): a running agent is listed as running, `stop` reaches it and the machine records a
# cancel with the stop item's id and the reason, the instance stays listed as stopped, stop is refused for a stopped instance, and `watch`
# reads the journal without the writer's lock.
set -euo pipefail
cd "$(dirname "$0")/.."
. .land/tool/lib/ran.sh   # ran_case counts each executed check, ran_done prints the evidence line `ran: NAME: N cases` (docs/decisions/0016-ran-evidence.md)
source scripts/mock-serve.sh
T=$(mktemp -d); trap 'kill $srv $ag 2>/dev/null || true; rm -rf "$T"' EXIT
MOCK_LOG="$T/mock.log" mock_serve '{"delay_ms":2500,"replies":[{"tool_calls":[{"name":"python","arguments":{"code":"print(1)"}}]},"done"]}'
export LUNG_HOME="$T/home" LUNG_BASE_URL="http://127.0.0.1:$port/v1" LUNG_MODEL=mock LUNG_API_KEY=x LUNG_CALLS_PER_HOUR=1000 LUNG_WORKDIR="$T" LUNG_PY_STATE="$T/state" LUNG_JOURNAL="$T/j"
fail() { echo "tier1: host: $1" >&2; cat "$T/out" 2>/dev/null >&2; exit 1; }
A=.lake/build/bin/lung-agent
timeout 60 $A "Compute." > "$T/out" 2>&1 & ag=$!
for _ in $(seq 1 40); do $A ls | grep running >/dev/null && break; sleep 0.25; done
id=$($A ls | awk '$2=="running"{print $1}')
[ -n "$id" ] && ran_case || fail "a running agent is not listed as running"
$A stop "$id" "enough for today" > "$T/stopout" && ran_case || fail "stop was refused for a running instance"
wait $ag || true
grep -q "\[stop\] halt-" "$T/out" && ran_case || fail "the agent did not read the stop request"
grep -q '"src":"halt-' "$T/j" && ran_case || fail "the stop was not journaled with the id of the item that asked"
grep -q 'stop requested: enough for today' "$T/j" && ran_case || fail "the reason was not recorded"
grep -q '"e":{"k":"cancel"},"k":"ev","src":"halt-' "$T/j" && ran_case || fail "the stop was not taken as a cancel"
$A ls | grep "$id.*stopped" >/dev/null && ran_case || fail "a stopped instance must stay listed, as stopped"
if $A stop "$id" "again" 2>/dev/null; then fail "stop must be refused for a stopped instance"; fi
$A watch "$id" | grep "stop requested" >/dev/null && ran_case || fail "watch cannot read the journal"
ran_done test_host
echo "host layer: a running agent is indexed, stop is a recorded cancel with its reason, a stopped instance stays listed, watch is read-only: ok"
