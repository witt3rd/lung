#!/usr/bin/env bash
# Offline test (mock model, stub crew and validator) of the steward role in `lung-agent`: the same machine as every other agent, a
# different profile (the fleet verbs as tools). delegate -> the crew's report arrives through the inbox -> validate_task -> the
# validator's PASS arrives -> deliver_task opens the PR (stub scripts/deliver-pr; the PR url is recorded in the task and a second delivery is
# refused) -> land_task is refused without the principal's authority -> the steward finishes and its report names the PR (the finish gate
# checks that no task is still open).
set -euo pipefail
cd "$(dirname "$0")/.."
. .land/tool/lib/ran.sh   # ran_case counts each executed check, ran_done prints the evidence line `ran: NAME: N cases` (docs/decisions/0016-ran-evidence.md)
. scripts/git-hermetic.sh   # hermetic git: no ambient config, explicit identity and branch (scripts/lint-git-hermetic.sh)
source scripts/mock-serve.sh
T=$(mktemp -d); trap 'kill $srv 2>/dev/null || true; rm -rf "$T"' EXIT
mkdir -p "$T/repo/scripts" "$T/fleet"
printf '#!/usr/bin/env bash\necho "VERDICT: PASS"\n' > "$T/repo/scripts/validate"; chmod +x "$T/repo/scripts/validate"
mkdir -p "$T/wt" && git -C "$T/wt" init -q -b agent/t1
printf '#!/usr/bin/env bash\necho "$1" >> %s/crew.ids\necho "task: worktree %s"\necho "committed on agent/t1"\n' "$T" "$T/wt" > "$T/crew"; chmod +x "$T/crew"
printf '#!/usr/bin/env bash\necho "$PWD $1 $2 $DELIVER_VERDICT" > "%s"\necho "PR: https://example.test/pull/1"\n' "$T/deliver.args" > "$T/repo/scripts/deliver-pr"; chmod +x "$T/repo/scripts/deliver-pr"
R='{"delay_ms":700,"replies":[
 {"tool_calls":[{"name":"delegate","arguments":{"goal":"Add the thing","done_when":"the thing exists","delivery":"branch","autonomy":"edit_and_commit","files":"docs/x.md"}}]},
 {"tool_calls":[{"name":"list_tasks"}]},
 {"tool_calls":[{"name":"validate_task","arguments":{"task":1}}]},
 {"tool_calls":[{"name":"list_tasks"}]},
 {"tool_calls":[{"name":"deliver_task","arguments":{"task":1}}]},
 {"tool_calls":[{"name":"read_task","arguments":{"task":1}}]},
 {"tool_calls":[{"name":"deliver_task","arguments":{"task":1}}]},
 {"tool_calls":[{"name":"land_task","arguments":{"task":1}}]},
 "Task 1 is done and validated and delivered as https://example.test/pull/1; landing needs your authority."]}'
MOCK_LOG=/dev/null mock_serve "$R"
LUNG_ROLE=steward LUNG_FLEET_DIR="$T/fleet" LUNG_REPO="$T/repo" LUNG_PROJECT=1 LUNG_REQUEST=1 LUNG_TASK_VALIDATE_CMD="$T/repo/scripts/validate" LUNG_LAND_CMD="$T/repo/scripts/land-direct" LUNG_DELIVER_CMD="$T/repo/scripts/deliver-pr" LUNG_CREW_CMD="$T/crew" LUNG_HOME="$T/home" \
  LUNG_BASE_URL="http://127.0.0.1:$port/v1" LUNG_MODEL=mock LUNG_API_KEY=x LUNG_JOURNAL="$T/j" LUNG_CALLS_PER_HOUR=1000 \
  timeout 90 .lake/build/bin/lung-agent "Add the thing to the project." > "$T/out" 2>&1 || true
fail() { echo "tier1: core steward: $1" >&2; cat "$T/out" >&2; exit 1; }
grep -q "\[fleet\] delegate -> \[task 1 assigned" "$T/out" && ran_case || fail "delegate did not assign a task"
grep -q "the crew coder finished and committed" "$T/out" && ran_case || fail "the crew's report did not arrive as a message"
[ "$(head -1 "$T/crew.ids")" = "1-t1" ] && ran_case || fail "the crew's task id is not <request>-t<n> (got: $(cat "$T/crew.ids"))"
grep -q "validator PASSED it" "$T/out" && ran_case || fail "the validator's verdict did not arrive"
grep -q "\[fleet\] deliver_task -> \[delivering task 1" "$T/out" && ran_case || fail "deliver_task did not start the delivery"
grep -q "task 1: delivered as a pull request. PR: https://example.test/pull/1" "$T/out" && ran_case || fail "the delivery's PR did not arrive as a message"
grep -aq 'verdict: VERDICT: PASS.*pr: https://example.test/pull/1' "$T/j" && ran_case || fail "read_task does not show the PR in the task record"
grep -q "\[fleet\] deliver_task -> \[refused: task 1 has already been delivered" "$T/out" && ran_case || fail "a second deliver_task must be refused"
[ "$(cat "$T/deliver.args")" = "$T/wt agent/t1 1-t1 VERDICT: PASS" ] && ran_case || fail "deliver-pr was not run in the task's worktree with its branch, task and verdict: $(cat "$T/deliver.args")"
grep -q "\[fleet\] land_task -> .*authority" "$T/out" && ran_case || fail "land_task must be refused without the principal's authority"
grep -q "report from agent: Task 1 is done and validated and delivered as https://example.test/pull/1" "$T/out" && ran_case || fail "no final report naming the PR"
# B: rework, read and stop (the verbs the first run does not reach)
kill $srv 2>/dev/null || true; rm -rf "$T/fleet2"; mkdir -p "$T/fleet2"
R2='{"delay_ms":600,"replies":[
 {"tool_calls":[{"name":"delegate","arguments":{"goal":"Do it","done_when":"done","delivery":"branch","autonomy":"edit","files":"docs/x.md"}}]},
 {"tool_calls":[{"name":"list_tasks"}]},
 {"tool_calls":[{"name":"rework_task","arguments":{"task":1,"instructions":"fix the thing"}}]},
 {"tool_calls":[{"name":"read_task","arguments":{"task":1}}]},
 {"tool_calls":[{"name":"stop_task","arguments":{"task":1}}]},
 {"tool_calls":[{"name":"read_task","arguments":{"task":1}}]},
 "Stopped."]}'
MOCK_LOG=/dev/null mock_serve "$R2"
LUNG_ROLE=steward LUNG_FLEET_DIR="$T/fleet2" LUNG_REPO="$T/repo" LUNG_PROJECT=1 LUNG_REQUEST=2 LUNG_TASK_VALIDATE_CMD="$T/repo/scripts/validate" LUNG_LAND_CMD="$T/repo/scripts/land-direct" LUNG_DELIVER_CMD="$T/repo/scripts/deliver-pr" LUNG_CREW_CMD="$T/crew" LUNG_HOME="$T/home" \
  LUNG_BASE_URL="http://127.0.0.1:$port/v1" LUNG_MODEL=mock LUNG_API_KEY=x LUNG_JOURNAL="$T/j2" LUNG_CALLS_PER_HOUR=1000 \
  timeout 90 .lake/build/bin/lung-agent "Do it." > "$T/out" 2>&1 || true
grep -q "\[fleet\] rework_task -> \[task 1 sent back to its crew coder" "$T/out" && ran_case || fail "rework_task did not send the task back"
grep -q "\[fleet\] stop_task -> \[task 1 stopped and recorded as failed" "$T/out" && ran_case || fail "stop_task did not stop the task"
grep -q "task 1 (failed)" "$T/out" && ran_case || fail "read_task did not show the stopped task as failed"
# C: a steward process dies with a task in flight; a fresh one reconciles its record with the world and is told the task is an orphan
kill $srv 2>/dev/null || true; rm -rf "$T/fleet3"; mkdir -p "$T/fleet3"
printf '#!/usr/bin/env bash\nexec sleep 6\n' > "$T/slowcrew"; chmod +x "$T/slowcrew"
R3='{"delay_ms":500,"replies":[{"tool_calls":[{"name":"delegate","arguments":{"goal":"Slow","done_when":"done","delivery":"branch","autonomy":"edit","files":"docs/x.md"}}]},"working"]}'
MOCK_LOG=/dev/null mock_serve "$R3"
envC() { ${CE:-} env LUNG_ROLE=steward LUNG_FLEET_DIR="$T/fleet3" LUNG_REPO="$T/repo" LUNG_PROJECT=1 LUNG_REQUEST=3 LUNG_TASK_VALIDATE_CMD="$T/repo/scripts/validate" LUNG_LAND_CMD="$T/repo/scripts/land-direct" LUNG_DELIVER_CMD="$T/repo/scripts/deliver-pr" LUNG_CREW_CMD="$T/slowcrew" LUNG_HOME="$T/home" LUNG_BASE_URL="http://127.0.0.1:$port/v1" LUNG_MODEL=mock LUNG_API_KEY=x LUNG_CALLS_PER_HOUR=1000 "$@"; }
( CE=exec; envC LUNG_JOURNAL="$T/j3" timeout 60 .lake/build/bin/lung-agent "Go slow." ) > "$T/out" 2>&1 & p3=$!      # CE=exec: $p3 is the timeout itself, not a subshell around it
for _ in $(seq 1200); do grep -q "task 1 assigned" "$T/out" && break; sleep 0.05; done     # the task is in flight: that is the moment to die, not a fixed 4 s
kill $p3 2>/dev/null || true; wait $p3 2>/dev/null || true       # TERM, as the old timeout did
grep -q "task 1 assigned" "$T/out" && ran_case || fail "C: the first process did not start the task"
kill $srv 2>/dev/null || true; sleep 1
R4='{"delay_ms":300,"replies":[{"tool_calls":[{"name":"stop_task","arguments":{"task":1}}]},"stopped it"]}'
MOCK_LOG=/dev/null mock_serve "$R4"
envC LUNG_JOURNAL="$T/j4" timeout 60 .lake/build/bin/lung-agent "Carry on." > "$T/out" 2>&1 || true
grep -q "\[recovered: task #1 is " "$T/j4" && ran_case || fail "C: the fresh process was not told the task in its record is an orphan"
ran_done test_core_steward
echo "core steward: the fleet verbs run as tools of the same machine; members' reports arrive through the inbox; delivery opens one PR, recorded in the task; landing is refused without authority: ok"
