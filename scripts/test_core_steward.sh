#!/usr/bin/env bash
# Offline test (mock model, stub crew and validator) of the steward role in `lung-agent`: the same machine as every other agent, a
# different profile (the fleet verbs as tools). delegate -> the crew's report arrives through the inbox -> validate_task -> the
# validator's PASS arrives -> land_task is refused without the principal's authority -> the steward finishes (the finish gate checks
# that no task is still open).
set -euo pipefail
cd "$(dirname "$0")/.."
T=$(mktemp -d); trap 'kill $srv 2>/dev/null || true; rm -rf "$T"' EXIT
mkdir -p "$T/repo/scripts" "$T/fleet"
printf '#!/usr/bin/env bash\necho "VERDICT: PASS"\n' > "$T/repo/scripts/validate"; chmod +x "$T/repo/scripts/validate"
printf '#!/usr/bin/env bash\necho "task: worktree /tmp/stub-wt"\necho "committed on agent/t1"\n' > "$T/crew"; chmod +x "$T/crew"
port=$((30000 + RANDOM % 500))
R='{"delay_ms":700,"replies":[
 {"tool_calls":[{"name":"delegate","arguments":{"goal":"Add the thing","done_when":"the thing exists","delivery":"branch","autonomy":"edit_and_commit"}}]},
 {"tool_calls":[{"name":"list_tasks"}]},
 {"tool_calls":[{"name":"validate_task","arguments":{"task":1}}]},
 {"tool_calls":[{"name":"list_tasks"}]},
 {"tool_calls":[{"name":"land_task","arguments":{"task":1}}]},
 "Task 1 is done and validated; landing needs your authority."]}'
MOCK_LOG=/dev/null python3 scripts/mock_llm.py "$port" "$R" & srv=$!
sleep 1
LUNG_ROLE=steward LUNG_FLEET_DIR="$T/fleet" LUNG_REPO="$T/repo" LUNG_PROJECT=1 LUNG_REQUEST=1 LUNG_CREW_CMD="$T/crew" LUNG_HOME="$T/home" \
  LUNG_BASE_URL="http://127.0.0.1:$port/v1" LUNG_MODEL=mock LUNG_API_KEY=x LUNG_JOURNAL="$T/j" LUNG_CALLS_PER_HOUR=1000 \
  timeout 90 .lake/build/bin/lung-agent "Add the thing to the project." > "$T/out" 2>&1 || true
fail() { echo "tier1: core steward: $1" >&2; cat "$T/out" >&2; exit 1; }
grep -q "\[fleet\] delegate -> \[task 1 assigned" "$T/out" || fail "delegate did not assign a task"
grep -q "the crew coder finished and committed" "$T/out" || fail "the crew's report did not arrive as a message"
grep -q "validator PASSED it" "$T/out" || fail "the validator's verdict did not arrive"
grep -q "\[fleet\] land_task -> .*authority" "$T/out" || fail "land_task must be refused without the principal's authority"
grep -q "report from agent: Task 1 is done and validated" "$T/out" || fail "no final report"
# B: rework, read and stop (the verbs the first run does not reach)
kill $srv 2>/dev/null || true; rm -rf "$T/fleet2"; mkdir -p "$T/fleet2"
port=$((30600 + RANDOM % 300))
R2='{"delay_ms":600,"replies":[
 {"tool_calls":[{"name":"delegate","arguments":{"goal":"Do it","done_when":"done","delivery":"branch","autonomy":"edit"}}]},
 {"tool_calls":[{"name":"list_tasks"}]},
 {"tool_calls":[{"name":"rework_task","arguments":{"task":1,"instructions":"fix the thing"}}]},
 {"tool_calls":[{"name":"read_task","arguments":{"task":1}}]},
 {"tool_calls":[{"name":"stop_task","arguments":{"task":1}}]},
 {"tool_calls":[{"name":"read_task","arguments":{"task":1}}]},
 "Stopped."]}'
MOCK_LOG=/dev/null python3 scripts/mock_llm.py "$port" "$R2" & srv=$!
sleep 1
LUNG_ROLE=steward LUNG_FLEET_DIR="$T/fleet2" LUNG_REPO="$T/repo" LUNG_PROJECT=1 LUNG_REQUEST=2 LUNG_CREW_CMD="$T/crew" LUNG_HOME="$T/home" \
  LUNG_BASE_URL="http://127.0.0.1:$port/v1" LUNG_MODEL=mock LUNG_API_KEY=x LUNG_JOURNAL="$T/j2" LUNG_CALLS_PER_HOUR=1000 \
  timeout 90 .lake/build/bin/lung-agent "Do it." > "$T/out" 2>&1 || true
grep -q "\[fleet\] rework_task -> \[task 1 sent back to its crew coder" "$T/out" || fail "rework_task did not send the task back"
grep -q "\[fleet\] stop_task -> \[task 1 stopped and recorded as failed" "$T/out" || fail "stop_task did not stop the task"
grep -q "task 1 (failed)" "$T/out" || fail "read_task did not show the stopped task as failed"
# C: a steward process dies with a task in flight; a fresh one reconciles its record with the world and is told the task is an orphan
kill $srv 2>/dev/null || true; rm -rf "$T/fleet3"; mkdir -p "$T/fleet3"
printf '#!/usr/bin/env bash\nexec sleep 6\n' > "$T/slowcrew"; chmod +x "$T/slowcrew"
port=$((30900 + RANDOM % 300))
R3='{"delay_ms":500,"replies":[{"tool_calls":[{"name":"delegate","arguments":{"goal":"Slow","done_when":"done","delivery":"branch","autonomy":"edit"}}]},"working"]}'
MOCK_LOG=/dev/null python3 scripts/mock_llm.py "$port" "$R3" & srv=$!
sleep 1
envC() { env LUNG_ROLE=steward LUNG_FLEET_DIR="$T/fleet3" LUNG_REPO="$T/repo" LUNG_PROJECT=1 LUNG_REQUEST=3 LUNG_CREW_CMD="$T/slowcrew" LUNG_HOME="$T/home" LUNG_BASE_URL="http://127.0.0.1:$port/v1" LUNG_MODEL=mock LUNG_API_KEY=x LUNG_CALLS_PER_HOUR=1000 "$@"; }
envC LUNG_JOURNAL="$T/j3" timeout 4 .lake/build/bin/lung-agent "Go slow." > "$T/out" 2>&1 || true
grep -q "task 1 assigned" "$T/out" || fail "C: the first process did not start the task"
kill $srv 2>/dev/null || true; sleep 1
R4='{"delay_ms":300,"replies":[{"tool_calls":[{"name":"stop_task","arguments":{"task":1}}]},"stopped it"]}'
MOCK_LOG=/dev/null python3 scripts/mock_llm.py "$port" "$R4" & srv=$!
sleep 1
envC LUNG_JOURNAL="$T/j4" timeout 60 .lake/build/bin/lung-agent "Carry on." > "$T/out" 2>&1 || true
grep -q "\[recovered: task #1 is " "$T/j4" || fail "C: the fresh process was not told the task in its record is an orphan"
echo "core steward: the fleet verbs run as tools of the same machine; members' reports arrive through the inbox; landing is refused without authority: ok"
