#!/usr/bin/env bash
# The incident on chef (the off switch missed a running tick): `queue.off` was read at the START of a tick only, so a tick already running, and the steward it had started,
# went on calling the model. Offline (mock model, stub nothing: a real chief starts a real steward, both against the mock): a chief and its steward are mid-run, each calling the
# model in a loop; the owner touches $LUNG_HOME/queue.off; then (LungSpec.Off, read at every call boundary)
#  1. no call is sent past the one already in flight, by either agent;
#  2. both end, typed: the steward's journal holds the failure `off`, the chief's own report is `[failed: LungSpec.FailureKind.off]`;
#  3. the chief's exit code is the run's (0: a report was made), and no member is left running.
# And `lung-agent stop-all CHIEF_DIR` (the owner's stop, filed as an envelope in each member's RECORDED inbox: a steward's inbox is its LUNG_INBOX, which `stop` used to miss, leaving
# "stop requested" for a steward that never read it) ends the chief and its steward typed-cancelled. A control run without the file shows the same agents keep calling (the loop is real), so the test can fail.
export LC_ALL=C
set -uo pipefail
cd "$(dirname "$0")/.."
. .land/tool/lib/ran.sh
. scripts/git-hermetic.sh   # hermetic git: no ambient config, explicit identity and branch (scripts/lint-git-hermetic.sh)
T=$(mktemp -d); pids=(); trap 'kill "${pids[@]}" 2>/dev/null || true; rm -rf "$T"' EXIT
AGENT=.lake/build/bin/lung-agent
bad() { echo "tier1: $1" >&2; [ -z "${2:-}" ] || cat "$2" >&2; exit 1; }
cnt() { local n; n=$(grep -c "model=$2\$" "$1" 2>/dev/null) || n=0; echo "$n"; }
# wait (bounded, 20 s) until the mock's log holds at least $3 requests of model $2
waitcalls() { for _ in $(seq 400); do [ "$(cnt "$1" "$2")" -ge "$3" ] && return 0; sleep 0.05; done; return 1; }
script='{"delay_ms": 150, "by_model": {
  "mock-chief":   {"replies": [{"tool_calls":[{"name":"take_ask","arguments":{"issue":1}}]}, {"tool_calls":[{"name":"start_steward","arguments":{"issue":1}}]}, {"tool_calls":[{"name":"list_items"}]}]},
  "mock-steward": {"replies": [{"tool_calls":[{"name":"list_tasks"}]}]}},
  "replies": ["FALLBACK"]}'
run_pair() {   # $1 = name, $2 = "off" (touch queue.off once both are calling) or "ctl"; leaves $D, $port, $pid
  D="$T/$1"; mkdir -p "$D/ledger/asks" "$D/chief" "$D/home"
  echo '{"issue":1,"title":"Loop","intent":"Do the thing.","done_when":"it is done","open":true}' > "$D/ledger/asks/1.json"
  git init -q -b main "$D/repo" 2>/dev/null
  MOCK_LOG="$D/mock.log" python3 scripts/mock_llm.py 0 "$script" > "$D/port" & srv=$!; pids+=("$srv")
  for _ in $(seq 100); do grep -q '^PORT ' "$D/port" && break; sleep 0.05; done
  port=$(sed -n 's/^PORT //p' "$D/port"); [ -n "$port" ] && ran_case || bad "the mock server printed no port"
  env LUNG_ROLE=chief LUNG_VALIDATE_CMD="$D/repo/scripts/validate_repo" LUNG_CREW_CMD="$D/repo/scripts/task" LUNG_TASK_VALIDATE_CMD="$D/repo/scripts/validate" LUNG_LAND_CMD="$D/repo/scripts/land-direct" LUNG_DELIVER_CMD="$D/repo/scripts/deliver-pr" LUNG_MAX_ITEMS=5 LUNG_CHIEF_DIR="$D/chief" LUNG_LEDGER="file:$D/ledger" LUNG_REPO="$D/repo" LUNG_HOME="$D/home" \
    LUNG_BASE_URL="http://127.0.0.1:$port/v1" LUNG_MODEL=mock-fleet LUNG_MODEL_CHIEF=mock-chief LUNG_MODEL_STEWARD=mock-steward LUNG_API_KEY=x \
    LUNG_JOURNAL="$D/chief/chief.journal" LUNG_CALLS_PER_HOUR=100000 timeout 40 $AGENT "Work the ledger." > "$D/out" 2>&1 & pid=$!; pids+=("$pid")
  waitcalls "$D/mock.log" mock-steward 3 && ran_case || bad "the steward was not calling the model" "$D/out"
  waitcalls "$D/mock.log" mock-chief 5 && ran_case || bad "the chief was not calling the model" "$D/out"
}
# --- the incident ---
run_pair incident off
touch "$D/home/queue.off"
c0=$(cnt "$D/mock.log" mock-chief); s0=$(cnt "$D/mock.log" mock-steward)
wait "$pid"; rc=$?
for _ in $(seq 200); do
  [ -z "$(LUNG_HOME="$D/home" "$AGENT" ls 2>/dev/null | awk -F'\t' '$3=="alive"')" ] && break; sleep 0.1
done
sleep 0.5
c1=$(cnt "$D/mock.log" mock-chief); s1=$(cnt "$D/mock.log" mock-steward)
[ "$rc" = 0 ] && ran_case || bad "the chief did not end with its report (exit $rc)" "$D/out"
[ $((c1 - c0)) -le 1 ] && ran_case || bad "the chief sent $((c1 - c0)) calls after the switch (one was in flight at most)" "$D/out"
[ $((s1 - s0)) -le 1 ] && ran_case || bad "the steward sent $((s1 - s0)) calls after the switch (one was in flight at most)" "$D/out"
grep -q "report from agent: \[failed: LungSpec.FailureKind.off\]" "$D/out" && ran_case || bad "the chief's report is not the typed off failure" "$D/out"
grep -q "the off switch is set" "$D/out" && ran_case || bad "the refusal was not said" "$D/out"
[ -f "$D/chief/steward-1.journal" ] && grep -q '"off"' "$D/chief/steward-1.journal" && ran_case || bad "the steward's journal holds no off failure" "$D/chief/steward-1.journal"
[ -z "$(LUNG_HOME="$D/home" "$AGENT" ls 2>/dev/null | awk -F'\t' '$3=="alive"')" ] && ran_case || bad "a member is still alive after the switch"
kill "$srv" 2>/dev/null || true
# --- the control: no file, the same pair keeps calling, so the test above could fail ---
run_pair control ctl
a=$(cnt "$D/mock.log" mock-steward); b=$(cnt "$D/mock.log" mock-chief)
waitcalls "$D/mock.log" mock-steward $((a + 3)) && waitcalls "$D/mock.log" mock-chief $((b + 3)) && ran_case || bad "without the switch the pair did not keep calling"
kill "$srv" 2>/dev/null || true; wait "$pid" 2>/dev/null
# --- stop-all: the owner's stop to every unretired member of the chief directory: both end, typed-cancelled (the owner-stamped envelope is a cancel) ---
run_pair stopall ctl
alive() { LUNG_HOME="$D/home" "$AGENT" ls 2>/dev/null | awk -F'\t' '$3=="alive"' | wc -l; }
[ "$(alive)" -ge 2 ] && ran_case || bad "the chief and its steward are not both alive before stop-all: $(LUNG_HOME="$D/home" "$AGENT" ls 2>&1)"
sa=$(LUNG_HOME="$D/home" LUNG_CHIEF_DIR="$D/chief" "$AGENT" stop-all 2>&1); src=$?
[ "$src" = 0 ] && grep -q "stop requested for 2 member(s)" <<<"$sa" && ran_case || bad "stop-all did not ask both members to stop (exit $src): $sa"
wait "$pid"; rc=$?
for _ in $(seq 200); do [ "$(alive)" = 0 ] && break; sleep 0.1; done
[ "$rc" = 0 ] && grep -q "report from agent: \[failed: LungSpec.FailureKind.interrupted\]" "$D/out" && ran_case || bad "the chief did not end typed-cancelled (exit $rc)" "$D/out"
[ "$(alive)" = 0 ] && ran_case || bad "a member is still alive after stop-all"
grep -q '"k":"cancel"' "$D/chief/steward-1.journal" && ran_case || bad "the steward's journal holds no cancel (the owner's stop did not reach it)" "$D/chief/steward-1.journal"
sa2=$(LUNG_HOME="$D/home" LUNG_CHIEF_DIR="$D/chief" "$AGENT" stop-all 2>&1); [ "$sa2" = "stop requested for 0 member(s)" ] && ran_case || bad "a second stop-all found members: $sa2"
kill "$srv" 2>/dev/null || true
# --- the spawn boundary: the switch is set while the chief's call is in flight; its reply asks for a steward; the verb is refused whole, nothing is started ---
D="$T/spawn"; mkdir -p "$D/ledger/asks" "$D/chief" "$D/home"
echo '{"issue":1,"title":"Loop","intent":"Do the thing.","done_when":"it is done","open":true}' > "$D/ledger/asks/1.json"; git init -q -b main "$D/repo" 2>/dev/null
sscript='{"delay_ms": 700, "by_model": {"mock-chief": {"replies": [{"tool_calls":[{"name":"take_ask","arguments":{"issue":1}}]}, {"tool_calls":[{"name":"start_steward","arguments":{"issue":1}}]}, "done"]}}, "replies": ["FALLBACK"]}'
MOCK_ARRIVE="$D/arrive" MOCK_LOG="$D/mock.log" python3 scripts/mock_llm.py 0 "$sscript" > "$D/port" & srv=$!; pids+=("$srv")
for _ in $(seq 100); do grep -q '^PORT ' "$D/port" && break; sleep 0.05; done
port=$(sed -n 's/^PORT //p' "$D/port"); [ -n "$port" ] && ran_case || bad "the mock server printed no port"
env LUNG_ROLE=chief LUNG_VALIDATE_CMD="$D/repo/scripts/validate_repo" LUNG_CREW_CMD="$D/repo/scripts/task" LUNG_TASK_VALIDATE_CMD="$D/repo/scripts/validate" LUNG_LAND_CMD="$D/repo/scripts/land-direct" LUNG_DELIVER_CMD="$D/repo/scripts/deliver-pr" LUNG_MAX_ITEMS=5 LUNG_CHIEF_DIR="$D/chief" LUNG_LEDGER="file:$D/ledger" LUNG_REPO="$D/repo" LUNG_HOME="$D/home" \
  LUNG_BASE_URL="http://127.0.0.1:$port/v1" LUNG_MODEL=mock-fleet LUNG_MODEL_CHIEF=mock-chief LUNG_MODEL_STEWARD=mock-steward LUNG_API_KEY=x \
  LUNG_JOURNAL="$D/chief/chief.journal" LUNG_CALLS_PER_HOUR=100000 timeout 40 $AGENT "Work the ledger." > "$D/out" 2>&1 & pid=$!; pids+=("$pid")
for _ in $(seq 400); do [ -f "$D/arrive" ] && [ "$(wc -l < "$D/arrive")" -ge 2 ] && break; sleep 0.05; done
touch "$D/home/queue.off"                       # the second call (start_steward) is in flight: it was sent before the switch, its reply arrives after
wait "$pid"; rc=$?
[ "$rc" = 0 ] && ran_case || bad "the chief did not end (exit $rc)" "$D/out"
grep -q "start_steward -> \[refused: the off switch is set" "$D/out" && ran_case || bad "the spawn was not refused" "$D/out"
[ ! -e "$D/chief/steward-1.journal" ] && [ "$(cnt "$D/mock.log" mock-steward)" = 0 ] && ran_case || bad "a steward was started under the switch" "$D/out"
kill "$srv" 2>/dev/null || true
ran_done test_off_switch
echo "off switch: a running tick and its steward stop at the next call boundary, typed, with at most the in-flight call: ok"
