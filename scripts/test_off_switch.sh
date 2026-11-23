#!/usr/bin/env bash
# The incident on chef (the off switch missed a running tick): `queue.off` was read at the START of a tick only, so a tick already running went on calling the model. Offline (a mock model that
# answers every call with a tool call, so the agent never stops of its own accord): an agent is mid-run, calling the model in a loop; the owner touches $LUNG_HOME/queue.off; then (LungSpec.Off, read at
# every call boundary)
#  1. no call is sent past the one already in flight;
#  2. the agent ends, typed: its report is `[failed: LungSpec.FailureKind.off]` and it says the switch is set;
#  3. its exit code is the run's (0: a report was made), and no member is left running.
# A control run without the file shows the same agent keeps calling (the loop is real), so the test can fail. And `lung-agent stop-all DIR` (the owner's stop, filed as an envelope in each member's
# recorded inbox) ends it typed-cancelled, and a second stop-all finds nobody. (The chief and steward this test used to run in pairs were retired: decision 0049; the property is the agent's.)
export LC_ALL=C
set -uo pipefail
cd "$(dirname "$0")/.."
. .land/tool/lib/ran.sh
T=$(mktemp -d); pids=(); trap 'kill "${pids[@]}" 2>/dev/null || true; rm -rf "$T"' EXIT
AGENT=.lake/build/bin/lung-agent
bad() { echo "tier1: $1" >&2; [ -z "${2:-}" ] || cat "$2" >&2; exit 1; }
cnt() { local n; n=$(grep -c "model=$2\$" "$1" 2>/dev/null) || n=0; echo "$n"; }
# wait (bounded, 20 s) until the mock's log holds at least $3 requests of model $2
waitcalls() { for _ in $(seq 400); do [ "$(cnt "$1" "$2")" -ge "$3" ] && return 0; sleep 0.05; done; return 1; }
alive() { LUNG_HOME="$D/home" "$AGENT" ls 2>/dev/null | awk -F'\t' '$3=="alive"' | wc -l; }
script='{"delay_ms": 150, "by_model": {"mock": {"replies": [{"tool_calls":[{"name":"python","arguments":{"code":"print(1)"}}]}]}}, "replies": ["FALLBACK"]}'
run_agent() {   # $1 = name; leaves $D, $port, $pid, $srv: an agent calling the mock in a loop
  D="$T/$1"; mkdir -p "$D/home"
  MOCK_LOG="$D/mock.log" python3 scripts/mock_llm.py 0 "$script" > "$D/port" & srv=$!; pids+=("$srv")
  for _ in $(seq 100); do grep -q '^PORT ' "$D/port" && break; sleep 0.05; done
  port=$(sed -n 's/^PORT //p' "$D/port"); [ -n "$port" ] && ran_case || bad "the mock server printed no port"
  env LUNG_HOME="$D/home" LUNG_BASE_URL="http://127.0.0.1:$port/v1" LUNG_MODEL=mock LUNG_API_KEY=x LUNG_CALLS_PER_HOUR=100000 LUNG_WORKDIR="$D" LUNG_PY_STATE="$D/state" LUNG_JOURNAL="$D/agent.journal" \
    timeout 40 $AGENT "Keep working." > "$D/out" 2>&1 & pid=$!; pids+=("$pid")
  waitcalls "$D/mock.log" mock 3 && ran_case || bad "the agent was not calling the model" "$D/out"
}
# --- the incident ---
run_agent incident
touch "$D/home/queue.off"
c0=$(cnt "$D/mock.log" mock)
wait "$pid"; rc=$?
for _ in $(seq 200); do [ "$(alive)" = 0 ] && break; sleep 0.1; done
sleep 0.5
c1=$(cnt "$D/mock.log" mock)
[ "$rc" = 0 ] && ran_case || bad "the agent did not end with its report (exit $rc)" "$D/out"
[ $((c1 - c0)) -le 1 ] && ran_case || bad "the agent sent $((c1 - c0)) calls after the switch (one was in flight at most)" "$D/out"
grep -q "report from agent: \[blocked(runFailed): the run failed: off\]" "$D/out" && ran_case || bad "the report is not the typed off failure" "$D/out"
grep -q "the off switch is set" "$D/out" && ran_case || bad "the refusal was not said" "$D/out"
[ "$(alive)" = 0 ] && ran_case || bad "a member is still alive after the switch"
kill "$srv" 2>/dev/null || true
# --- the control: no file, the same agent keeps calling, so the test above could fail ---
run_agent control
a=$(cnt "$D/mock.log" mock)
waitcalls "$D/mock.log" mock $((a + 3)) && ran_case || bad "without the switch the agent did not keep calling"
# --- stop-all: the owner's stop to every unretired member below DIR: it ends typed-cancelled ---
[ "$(alive)" -ge 1 ] && ran_case || bad "the agent is not alive before stop-all: $(LUNG_HOME="$D/home" "$AGENT" ls 2>&1)"
sa=$(LUNG_HOME="$D/home" "$AGENT" stop-all "$D" 2>&1); src=$?
[ "$src" = 0 ] && grep -q "stop requested for 1 member(s)" <<<"$sa" && ran_case || bad "stop-all did not ask the member to stop (exit $src): $sa"
wait "$pid"; rc=$?
for _ in $(seq 200); do [ "$(alive)" = 0 ] && break; sleep 0.1; done
[ "$rc" = 0 ] && grep -q "report from agent: \[blocked(runFailed): the run failed: interrupted\]" "$D/out" && ran_case || bad "the agent did not end typed-cancelled (exit $rc)" "$D/out"
[ "$(alive)" = 0 ] && ran_case || bad "the member is still alive after stop-all"
sa2=$(LUNG_HOME="$D/home" "$AGENT" stop-all "$D" 2>&1); [ "$sa2" = "stop requested for 0 member(s)" ] && ran_case || bad "a second stop-all found somebody: $sa2"
kill "$srv" 2>/dev/null || true
ran_done test_off_switch
echo "off switch: a running agent stops at the next call boundary, typed, with at most the in-flight call; stop-all ends it typed-cancelled: ok"
