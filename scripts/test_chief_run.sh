#!/usr/bin/env bash
# Tier 1: scripts/chief-run, the standing queue's tick (docs/queue.md). Mock model, file and gh-shim ledgers, stub steward: no network, no spend.
#  1. an empty ledger: exit 0 and ZERO model calls (the mock's log is empty, the agent was never started);
#  2. one open ask: exactly one chief run, with the role, the caps and the prompt; once the ask is held for the principal nothing is in flight
#     and the next tick is idle again (zero new calls); a resolution of the hold wakes exactly one more run;
#  3. a second runner while one is live exits at once (0) and starts nothing; a run past its timeout is killed (non-zero);
#  4. the gh ledger: only open, well-formed sub-issues count (closed and Done-when-less ones do not); a broken ledger fails closed (no run);
#  5. liveness (decision 0010): the chief dir's previous run left a dead (SIGKILLed) or unknown (no beat) chief that nobody retired => the runner REFUSES,
#     exits non-zero, says "chief X dead since T" and writes it to $dir/status (for a dead-man timer), and starts nothing; retired, or a clean end => it runs;
#  7. the OFF switch (LUNG_QUEUE=off, or the file $LUNG_HOME/queue.off): an open ask and no run, no model call, no runs.log line, status "ok: off", exit 0; lifted, it runs;
#  6. every run appends exactly one outcome line to $dir/runs.log (issue, agent result, validator verdict, PR url, merged or not, calls); idle ticks and refusals add none.
set -euo pipefail
cd "$(dirname "$0")/.."
. .land/tool/lib/ran.sh   # ran_case counts each executed check, ran_done prints the evidence line `ran: NAME: N cases` (docs/decisions/0016-ran-evidence.md)
. scripts/git-hermetic.sh   # hermetic git: no ambient config, explicit identity and branch (scripts/lint-git-hermetic.sh)
run_script=$(pwd)/scripts/chief-run
fail() { echo "tier1: chief-run: $*" >&2; exit 1; }
T=$(mktemp -d); srv=""; bg=""; srv6=""; ag6=""
trap '[ -z "$srv" ] || kill "$srv" 2>/dev/null || true; [ -z "$bg" ] || kill "$bg" 2>/dev/null || true; [ -z "$srv6" ] || kill "$srv6" 2>/dev/null || true; [ -z "$ag6" ] || kill -9 "$ag6" 2>/dev/null || true; rm -rf "$T"' EXIT
mkdir -p "$T/ledger/asks" "$T/chief"
git init -q -b main "$T/repo" && git -C "$T/repo" -c user.name=t -c user.email=t@t commit -q --allow-empty -m init
# a recording stand-in for the agent binary: one line per start (role, caps, args), then exec the real one (or the given command)
cat > "$T/agent" <<SH
#!/usr/bin/env bash
if [ "\${1:-}" = ls ]; then exec "$(pwd)/.lake/build/bin/lung-agent" ls; fi      # the runner's liveness read is not a run
if [ "\${1:-}" = wake ]; then                                                   # the shadow question (slice W3) is not a run either: the real answer, or a scripted one
  env | LC_ALL=C sort > "$T/wake.env"
  if [ -n "\${SHADOW_FAKE:-}" ]; then echo "\$SHADOW_FAKE"; exit 0; fi
  exec "$(pwd)/.lake/build/bin/lung-agent" wake
fi
echo "role=\$LUNG_ROLE items=\$LUNG_MAX_ITEMS tasks=\$LUNG_MAX_TASKS calls=\$LUNG_CALLS_PER_HOUR budget=\$LUNG_BUDGET args=\$*" >> "$T/agent.runs"
if [ -n "\${AGENT_THEN:-}" ]; then exec \$AGENT_THEN; fi
exec "$(pwd)/.lake/build/bin/lung-agent" "\$@"
SH
chmod +x "$T/agent"
printf '#!/usr/bin/env bash\necho "stub steward: done"\n' > "$T/steward"; chmod +x "$T/steward"
printf '#!/usr/bin/env bash\necho "VERDICT: PASS"\n' > "$T/validator"; chmod +x "$T/validator"
export MOCK_LOG="$T/mock.log"
start_mock() {   # $1 = scripted replies; port 0, ready when it prints PORT
  : > "$T/mock.out"   # truncate HERE, not in the background child: a second start_mock reuses this file, and its stale "PORT <old>" line would satisfy the wait below before the child truncates it (port empty: "mock server not ready")
  python3 scripts/mock_llm.py 0 "{\"delay_ms\": 100, \"replies\": $1}" > "$T/mock.out" & srv=$!
  for _ in $(seq 100); do grep -q '^PORT ' "$T/mock.out" 2>/dev/null && break; sleep 0.1; done
  port=$(sed -n 's/^PORT //p' "$T/mock.out"); [ -n "$port" ] && ran_case || fail "mock server not ready"
}
env_run() {   # the runner's environment: file ledger, scratch chief dir, stubs, the mock
  env LUNG_LEDGER="file:$T/ledger" LUNG_CHIEF_DIR="$T/chief" LUNG_AGENT="$T/agent" LUNG_REPO="$T/repo" LUNG_HOME="$T/home" \
    LUNG_STEWARD_CMD="$T/steward" LUNG_VALIDATE_CMD="$T/validator" LUNG_BASE_URL="http://127.0.0.1:${port:-1}/v1" LUNG_MODEL=mock LUNG_API_KEY=x \
    LUNG_JOURNAL="$T/run.journal" "$@"
}
runs() { [ -e "$T/agent.runs" ] && wc -l < "$T/agent.runs" || echo 0; }
calls() { [ -e "$MOCK_LOG" ] && wc -l < "$MOCK_LOG" || echo 0; }
[ -x "$run_script" ] && ran_case || fail "scripts/chief-run is missing"
start_mock '[{"tool_calls":[{"name":"take_ask","arguments":{"issue":1}}]},{"tool_calls":[{"name":"start_steward","arguments":{"issue":1}}]},{"tool_calls":[{"name":"read_item","arguments":{"issue":1}}]},{"tool_calls":[{"name":"ask_principal","arguments":{"issue":1,"question":"Merge it?","options":"yes or no","recommendation":"yes"}}]},"Ask 1 is held for the principal."]'
# 1. empty charter
env_run "$run_script" > "$T/out" 2>&1 && ran_case || fail "an empty ledger did not exit 0: $(cat "$T/out")"
[ "$(runs)" = 0 ] && [ "$(calls)" = 0 ] && ran_case || fail "an empty ledger started the agent or called the model"
grep -q "idle" "$T/out" && ran_case || fail "the idle tick says nothing: $(cat "$T/out")"
# 2. one ask: one chief run
echo '{"issue":1,"title":"Add the thing","intent":"Add the thing.","done_when":"the thing exists","open":true}' > "$T/ledger/asks/1.json"
env_run timeout 120 "$run_script" > "$T/out" 2>&1 && ran_case || fail "the run with one ask failed: $(cat "$T/out")"
[ "$(runs)" = 1 ] && ran_case || fail "one ask must start exactly one chief run, started $(runs)"
grep -q "role=chief items=[0-9]* tasks=[0-9]* calls=[0-9]* budget=[0-9]* args=Work the ledger\.$" "$T/agent.runs" && ran_case || fail "the run lacks the role, the caps or the prompt: $(cat "$T/agent.runs")"
grep -q "Ask 1 is held" "$T/out" && ran_case || fail "the chief did not work the ask: $(cat "$T/out")"
c=$(calls); [ "$c" -ge 1 ] && ran_case || fail "the chief made no model call"
log=$T/chief/runs.log
[ "$(wc -l < "$log")" = 1 ] && ran_case || fail "one run must append exactly one outcome line to runs.log: $(cat "$log" 2>/dev/null)"
grep -qE '^[0-9]{4}-[0-9]{2}-[0-9]{2}T[0-9:]{8}Z run issue=1 agent=ok verdict=[^ ]+ pr=[^ ]+ merged=no calls=[1-9][0-9]*$' "$log" && ran_case || fail "the outcome line lacks a field: $(cat "$log")"
grep -q "ok" "$T/chief/status" && ran_case || fail "the status file does not record the tick: $(cat "$T/chief/status" 2>/dev/null)"
env_run "$run_script" > "$T/out" 2>&1 && ran_case || fail "the idle tick after the hold failed"
[ "$(runs)" = 1 ] && [ "$(calls)" = "$c" ] && ran_case || fail "a held ask (no resolution) woke the chief"
[ "$(wc -l < "$log")" = 1 ] && ran_case || fail "an idle tick appended an outcome line"
env_run LUNG_CHIEF_DIR="$T/chief" "$(pwd)/.lake/build/bin/lung-agent" resolve 1 yes > /dev/null
kill "$srv"; srv=""; start_mock '["Decision noted."]'
env_run timeout 120 "$run_script" > "$T/out" 2>&1 && ran_case || fail "the run for a resolved hold failed: $(cat "$T/out")"
[ "$(runs)" = 2 ] && ran_case || fail "a resolved hold must wake exactly one run, runs=$(runs)"
[ "$(wc -l < "$log")" = 2 ] && ran_case || fail "the second run must append exactly one more line: $(cat "$log")"
# 3. a second runner exits while one is live; a run over its timeout is killed
echo '{"issue":2,"title":"Two","intent":"Do two.","done_when":"two is done","open":true}' > "$T/ledger/asks/2.json"
printf '#!/usr/bin/env bash\nfor _ in $(seq 200); do [ -e "%s/release" ] && exit 0; sleep 0.1; done\nexit 9\n' "$T" > "$T/slow"; chmod +x "$T/slow"
env_run AGENT_THEN="$T/slow" "$run_script" > "$T/out1" 2>&1 & bg=$!
for _ in $(seq 100); do [ "$(runs)" = 3 ] && break; sleep 0.1; done
[ "$(runs)" = 3 ] && ran_case || fail "the first runner did not start"
env_run AGENT_THEN="$T/slow" timeout 20 "$run_script" > "$T/out2" 2>&1 && ran_case || fail "a second runner while one is live did not exit 0: $(cat "$T/out2")"
[ "$(runs)" = 3 ] && ran_case || fail "a second runner started a second chief"
grep -q "already running" "$T/out2" && ran_case || fail "the second runner does not say why it left: $(cat "$T/out2")"
touch "$T/release"; wait "$bg" && ran_case || fail "the first runner failed: $(cat "$T/out1")"; bg=""
rm -f "$T/release"
printf '#!/usr/bin/env bash\nexec sleep 30\n' > "$T/hang"; chmod +x "$T/hang"
SECONDS=0; env_run AGENT_THEN="$T/hang" CHIEF_RUN_TIMEOUT=1 "$run_script" > "$T/out" 2>&1 && fail "a run over its timeout reported success"
[ "$SECONDS" -lt 20 ] && ran_case || fail "the timeout did not stop the run"
[ "$(wc -l < "$log")" = 4 ] && tail -1 "$log" | grep "agent=timeout" >/dev/null && ran_case || fail "a run over its timeout must append one line saying so: $(cat "$log")"
# 4. the gh ledger through a shim; a ledger that cannot be read fails closed
mkdir -p "$T/chief4"; : > "$T/agent.runs"
cat > "$T/gh" <<'SH'
#!/usr/bin/env bash
[ -z "${GH_FAIL:-}" ] || { echo "boom" >&2; exit 1; }
echo '[{"number":42,"state":"closed","body":"## Intent\nx\nDone when: y"},{"number":43,"state":"open","body":"## Intent\nNo criterion."}]'
echo '[{"number":44,"state":"open","body":"## Intent\nFix it.\nDone when: it is fixed"}]'
SH
chmod +x "$T/gh"
gh_run() { env_run LUNG_LEDGER="gh:o/r#1" LUNG_CHIEF_DIR="$T/chief4" GH="$T/gh" AGENT_THEN=true "$@" "$run_script"; }
gh_run > "$T/out" 2>&1 && ran_case || fail "gh ledger run failed: $(cat "$T/out")"
[ "$(runs)" = 1 ] && ran_case || fail "one open well-formed sub-issue (of three, over two pages) must start one run, started $(runs)"
gh_run GH_FAIL=1 > "$T/out" 2>&1 && fail "a broken ledger did not fail"
[ "$(runs)" = 1 ] && ran_case || fail "a broken ledger started the agent"
# an item left in flight (assigned/active/stalled) wakes a run with no new ask; a settled one (done, retired) does not (the record is read, not verified: the chief verifies it)
mkdir -p "$T/chief5" "$T/ledger5"; : > "$T/agent.runs"
rec() { printf '{"k":"rec","kind":"item","j":"{\\"issue\\":%s,\\"stage\\":\\"%s\\"}","c":"x"}\n' "$1" "$2" >> "$T/chief5/queue.journal"; }
fl_run() { env_run LUNG_LEDGER="file:$T/ledger5" LUNG_CHIEF_DIR="$T/chief5" AGENT_THEN=true "$run_script" > "$T/out" 2>&1; }
rec 5 done; rec 6 retired; fl_run; [ "$(runs)" = 0 ] && ran_case || fail "settled items woke the chief"
rec 5 stalled; fl_run; [ "$(runs)" = 1 ] && ran_case || fail "an item in flight did not wake the chief"
rec 5 done; fl_run; [ "$(runs)" = 1 ] && ran_case || fail "the last record of an item must win"
# the cap counts items IN FLIGHT, not the record (issue 140): a record full of settled or held items still takes a new ask; a full cap does not
mkdir -p "$T/ledger5/asks"; echo '{"issue":7,"title":"Seven","intent":"Do seven.","done_when":"seven is done","open":true}' > "$T/ledger5/asks/7.json"
rec 8 held; rec 9 failed
fl_run; [ "$(runs)" = 2 ] && ran_case || fail "a new ask woke no chief though the record's 4 items (done, retired, held, failed) are none in flight and LUNG_MAX_ITEMS=2"
grep -q "1 new asks, 0 in flight" "$T/out" && ran_case || fail "the pre-check does not count the ask as takable: $(cat "$T/out")"
rec 5 active; rec 6 stalled                         # two in flight: the cap (2) is full, so the ask is over it (the in-flight items alone wake the run)
fl_run; grep -q "0 new asks, 2 in flight, 0 resolved holds, 1 asks over the item cap 2" "$T/out" && ran_case || fail "a full cap (2 in flight) still counts the ask as takable: $(cat "$T/out")"
rec 5 held; fl_run; grep -q "1 new asks, 1 in flight" "$T/out" && ran_case || fail "a hold did not free a slot under the cap: $(cat "$T/out")"
rec 5 done; rec 6 done                                # nothing in flight, ask 7 already in the record would not be fresh: take it into the record, then it is idle
rec 7 held; fl_run; [ "$(runs)" = 4 ] && grep -q "(idle)" "$T/out" && ran_case || fail "a record of settled items and nothing new woke the chief: $(cat "$T/out")"
echo '{"issue":10,"title":"Ten","intent":"Do ten.","done_when":"ten is done","open":true}' > "$T/ledger5/asks/10.json"; n0=$(runs)
env_run LUNG_LEDGER="file:$T/ledger5" LUNG_CHIEF_DIR="$T/chief5" LUNG_MAX_ITEMS=0 AGENT_THEN=true "$run_script" > "$T/out" 2>&1; [ "$(runs)" = "$n0" ] && ran_case || fail "LUNG_MAX_ITEMS=0 (nothing may be taken) woke the chief"
# 5. liveness: a chief that died (a real SIGKILL) and was never retired is not run over; the refusal is plain, printed and written to the status file
python3 scripts/mock_llm.py 0 '{"delay_ms": 5000, "replies": ["x"]}' > "$T/mock6.out" & srv6=$!
for _ in $(seq 100); do grep -q '^PORT ' "$T/mock6.out" 2>/dev/null && break; sleep 0.1; done
port6=$(sed -n 's/^PORT //p' "$T/mock6.out"); [ -n "$port6" ] && ran_case || fail "mock server (liveness) not ready"
mkdir -p "$T/chief6"; : > "$T/agent.runs"
L6=(LUNG_HOME="$T/home6" LUNG_JOURNAL="$T/chief6/run.journal" LUNG_BEAT_MS=200 LUNG_DEAD_MS=1500 LUNG_STALL_MS=60000 LUNG_CALLS_PER_HOUR=1000)
live6() { env "${L6[@]}" "$@"; }
env "${L6[@]}" LUNG_BASE_URL="http://127.0.0.1:$port6/v1" LUNG_MODEL=mock LUNG_API_KEY=x LUNG_WORKDIR="$T" LUNG_PY_STATE="$T/state6" "$(pwd)/.lake/build/bin/lung-agent" "hi" > "$T/out6" 2>&1 & ag6=$!
for _ in $(seq 100); do live6 "$(pwd)/.lake/build/bin/lung-agent" ls 2>/dev/null | grep -E $'\talive\t' >/dev/null && break; sleep 0.1; done
live6 "$(pwd)/.lake/build/bin/lung-agent" ls 2>/dev/null | grep -E $'\talive\t' >/dev/null && ran_case || fail "the chief to be killed never showed as alive: $(cat "$T/out6")"
kill -9 "$ag6"; wait "$ag6" 2>/dev/null || true; ag6=""; sleep 2          # past the dead bound (1.5 s)
dead_run() { env_run LUNG_LEDGER="file:$T/ledger" LUNG_CHIEF_DIR="$T/chief6" LUNG_HOME="$T/home6" LUNG_JOURNAL="$T/chief6/run.journal" LUNG_DEAD_MS=1500 LUNG_STALL_MS=60000 "$@" "$run_script"; }
set +e; dead_run > "$T/out" 2>&1; rc=$?; set -e
[ "$rc" -ne 0 ] && ran_case || fail "a runner over a dead, unretired chief exited 0 (it must refuse): $(cat "$T/out")"
grep -qE '^chief-run: chief [A-Za-z0-9_-]+ dead since [0-9]{4}-[0-9]{2}-[0-9]{2}T[0-9:]{8}Z' "$T/out" && ran_case || fail "the refusal is not the plain 'chief X dead since T': $(cat "$T/out")"
grep -qE 'chief [A-Za-z0-9_-]+ dead since [0-9]{4}-' "$T/chief6/status" && ran_case || fail "the refusal is not in the status file: $(cat "$T/chief6/status" 2>/dev/null)"
[ "$(runs)" = 0 ] && [ ! -e "$T/chief6/runs.log" ] && ran_case || fail "a refused tick started the agent or logged a run"
# unknown (no beat at all) is dead too
mv "$T/chief6/run.journal.beat" "$T/beat.saved"
set +e; dead_run > "$T/out" 2>&1; rc=$?; set -e
[ "$rc" -ne 0 ] && grep -q "chief .* dead since" "$T/out" && ran_case || fail "a chief with no beat must be refused as dead: $(cat "$T/out")"
mv "$T/beat.saved" "$T/chief6/run.journal.beat"
# the owner retires it: the next tick runs
id=$(env LUNG_HOME="$T/home6" "$(pwd)/.lake/build/bin/lung-agent" ls | awk '{print $1; exit}' || true); [ -n "$id" ] && ran_case || fail "no member to retire"
env LUNG_HOME="$T/home6" "$(pwd)/.lake/build/bin/lung-agent" retire "$id" > /dev/null
dead_run AGENT_THEN=true > "$T/out" 2>&1 && ran_case || fail "a retired chief must not stop the queue: $(cat "$T/out")"
[ "$(runs)" = 1 ] && [ "$(wc -l < "$T/chief6/runs.log")" = 1 ] && ran_case || fail "after the owner retired it, exactly one run and one line were expected"
grep -q "ok" "$T/chief6/status" && ! grep -q "dead since" "$T/chief6/status" && ran_case || fail "the status file still says dead after a good tick: $(cat "$T/chief6/status")"
# 7. the OFF switch: an open ask, yet nothing runs while LUNG_QUEUE=off or $LUNG_HOME/queue.off exists; the tick still writes "ok: off" to the status file
mkdir -p "$T/chief7" "$T/home7"; : > "$T/agent.runs"
off_run() { env_run LUNG_LEDGER="file:$T/ledger" LUNG_CHIEF_DIR="$T/chief7" LUNG_HOME="$T/home7" LUNG_JOURNAL="$T/chief7/run.journal" AGENT_THEN=true "$@" "$run_script" > "$T/out" 2>&1; }
c0=$(calls)
off_run LUNG_QUEUE=off && ran_case || fail "LUNG_QUEUE=off must exit 0: $(cat "$T/out")"
grep -q "queue off" "$T/out" && grep -q "ok: off" "$T/chief7/status" && ran_case || fail "LUNG_QUEUE=off: no 'queue off' / 'ok: off': $(cat "$T/out" "$T/chief7/status" 2>/dev/null)"
[ "$(runs)" = 0 ] && [ "$(calls)" = "$c0" ] && [ ! -e "$T/chief7/runs.log" ] && ran_case || fail "LUNG_QUEUE=off started the agent, called the model or logged a run"
touch "$T/home7/queue.off"
off_run && ran_case || fail "queue.off must exit 0: $(cat "$T/out")"
grep -q "queue off" "$T/out" && [ "$(runs)" = 0 ] && [ ! -e "$T/chief7/runs.log" ] && ran_case || fail "queue.off did not stop the tick: $(cat "$T/out")"
off_run LUNG_QUEUE=on && ran_case || fail "queue.off with LUNG_QUEUE=on must still be off: $(cat "$T/out")"
[ "$(runs)" = 0 ] && ran_case || fail "queue.off is the file's word: LUNG_QUEUE=on must not override it"
rm "$T/home7/queue.off"
off_run && ran_case || fail "the lifted switch must run: $(cat "$T/out")"
[ "$(runs)" = 1 ] && grep -q "ran, agent ok" "$T/chief7/status" && ran_case || fail "the lifted switch did not run the chief once: $(cat "$T/out")"
# 8. the end is always recorded: the agent exiting non-zero, being killed by the timeout, chief-run failing in its own code after it, each leave an `ended` beat and `ls` reports
#    the chief not live (no alarm: retired); a chief still alive (lock held) is NEVER ended by the runner, and the runner's exit code is the agent's, or its own failure's.
cat > "$T/wrap8" <<SH
#!/usr/bin/env bash
# start the real agent on the slow mock, wait for its first beat, then: WRAP_MODE=die: SIGKILL it and exit \$WRAP_RC; WRAP_MODE=leave: leave it running and exit \$WRAP_RC; WRAP_MODE=exec: be the agent
if [ "\$WRAP_MODE" = exec ]; then exec "$(pwd)/.lake/build/bin/lung-agent" hi; fi
"$(pwd)/.lake/build/bin/lung-agent" hi > /dev/null 2>&1 & a=\$!
echo \$a > "$T/wrap8.pid"
for _ in \$(seq 100); do [ -e "\$LUNG_JOURNAL.beat" ] && break; sleep 0.1; done
[ "\$WRAP_MODE" = die ] && { kill -9 \$a; wait \$a 2>/dev/null; }
exit \$WRAP_RC
SH
chmod +x "$T/wrap8"
n8=0; bad8=
mock8() { python3 scripts/mock_llm.py 0 '{"delay_ms": 300000, "replies": ["x"]}' > "$T/mock8.out" & bg=$!      # a fresh mock per scenario (it serves one request at a time) that never answers: only a kill ends the agent
  for _ in $(seq 100); do grep -q '^PORT ' "$T/mock8.out" 2>/dev/null && break; sleep 0.1; done
  port8=$(sed -n 's/^PORT //p' "$T/mock8.out"); [ -n "$port8" ] && ran_case || fail "mock server (end beat) not ready"; }
run8() {   # $1 = mode, $2 = the wrapper's exit code; the rest: extra env. Sets rc8; the chief dir is chief8N, its home home8N
  n8=$((n8 + 1)); d8="$T/chief8$n8"; h8="$T/home8$n8"; mkdir -p "$d8" "$h8"; mock8; [ -z "${bad8:-}" ] || mkdir "$d8/runs.log"; m8=$1; r8=$2; shift 2
  set +e
  env_run LUNG_LEDGER="file:$T/ledger" LUNG_CHIEF_DIR="$d8" LUNG_HOME="$h8" LUNG_JOURNAL="$d8/run.journal" LUNG_BEAT_MS=200 LUNG_DEAD_MS=1500 LUNG_STALL_MS=60000 \
    LUNG_BASE_URL="http://127.0.0.1:$port8/v1" LUNG_CALLS_PER_HOUR=1000 LUNG_WORKDIR="$T" LUNG_PY_STATE="$T/state8$n8" WRAP_MODE="$m8" WRAP_RC="$r8" AGENT_THEN="$T/wrap8" "$@" "$run_script" > "$T/out" 2>&1; rc8=$?
  set -e; kill "$bg" 2>/dev/null || true; bg=""
}
ended8() { [ "$(awk '{print $6}' "$d8/run.journal.beat")" = "$1" ]; }
notlive8() { env LUNG_HOME="$h8" LUNG_DEAD_MS=1500 "$(pwd)/.lake/build/bin/lung-agent" ls > "$T/ls8" 2>&1 && grep -q $'\tretired\t' "$T/ls8"; }
run8 die 1;  [ "$rc8" = 1 ] && ran_case || fail "agent exit 1: chief-run exited $rc8, not 1: $(cat "$T/out")"
ended8 1 && notlive8 && ran_case || fail "agent exit 1 left no ended beat / ls still alarms: $(cat "$d8/run.journal.beat" "$T/ls8")"
grep -q "agent=exit1" "$d8/runs.log" && ran_case || fail "the outcome line changed: $(cat "$d8/runs.log")"
run8 exec 0 CHIEF_RUN_TIMEOUT=8; [ "$rc8" = 124 ] && ran_case || fail "timeout: chief-run exited $rc8, not 124: $(cat "$T/out")"
ended8 1 && notlive8 && ran_case || fail "a timeout left no ended beat / ls still alarms: $(cat "$d8/run.journal.beat" "$T/ls8")"
bad8=1; run8 die 0;       # chief-run's own failure after the run: the runs.log write fails (set -e)
bad8= [ "$rc8" != 0 ] && ran_case || fail "a failing runs.log write must fail chief-run"
ended8 1 && notlive8 && ran_case || fail "chief-run's own failure left no ended beat / ls still alarms: $(cat "$d8/run.journal.beat" "$T/ls8")"
# TERM from outside (the unit's stop): chief-run dies by the signal, the end is still recorded
n8=$((n8 + 1)); d8="$T/chief8$n8"; h8="$T/home8$n8"; mkdir -p "$d8" "$h8"; mock8
env_run LUNG_LEDGER="file:$T/ledger" LUNG_CHIEF_DIR="$d8" LUNG_HOME="$h8" LUNG_JOURNAL="$d8/run.journal" LUNG_BEAT_MS=200 LUNG_DEAD_MS=1500 LUNG_STALL_MS=60000 \
  LUNG_BASE_URL="http://127.0.0.1:$port8/v1" LUNG_CALLS_PER_HOUR=1000 LUNG_WORKDIR="$T" LUNG_PY_STATE="$T/state8$n8" WRAP_MODE=exec CHIEF_RUN_TIMEOUT=6 AGENT_THEN="$T/wrap8" bash -c 'echo $$ > "$1"; exec "$2"' _ "$T/cr8.pid" "$run_script" > "$T/out" 2>&1 & bg8=$!
for _ in $(seq 100); do [ -e "$d8/run.journal.beat" ] && break; sleep 0.1; done
kill -TERM "$(cat "$T/cr8.pid")"; set +e; wait "$bg8"; rc8=$?; set -e; kill "$bg" 2>/dev/null || true; bg=""
[ "$rc8" != 0 ] && ran_case || fail "a TERMed chief-run exited 0"
ended8 1 && notlive8 && ran_case || fail "a TERM left no ended beat / ls still alarms: $(cat "$d8/run.journal.beat" "$T/ls8")"
run8 leave 1; r_beat=$(cat "$d8/run.journal.beat"); kill "$(cat "$T/wrap8.pid")" 2>/dev/null || true   # the agent was LEFT ALIVE (lock held) when chief-run exited: it must not be ended
[ "$rc8" = 1 ] && [ "$(echo "$r_beat" | awk '{print $6}')" = 0 ] && ran_case || fail "a still-live agent's beat was ended by the runner (rc $rc8): $r_beat"
# 9. SHADOW (slice W3): LUNG_WAKE_SHADOW=1 makes the tick ask `lung-agent wake` the same question after it has decided, and log one line; it changes nothing the tick does, and it is OFF by default
mkdir -p "$T/chief9" "$T/ledger9/asks"; : > "$T/agent.runs"
sh_run() { env_run LUNG_LEDGER="file:$T/ledger9" LUNG_CHIEF_DIR="$T/chief9" LUNG_MAX_ITEMS=2 AGENT_THEN=true "$@" "$run_script" > "$T/out" 2>&1; }
sh_log=$T/chief9/wake-shadow.log
sh_run || fail "an idle tick failed"; [ ! -e "$sh_log" ] && ran_case || fail "the shadow wrote a log with LUNG_WAKE_SHADOW unset (it is off by default)"
sh_run LUNG_WAKE_SHADOW=1 || fail "an idle tick with the shadow on failed: $(cat "$T/out")"
grep -q ' same old=\[idle: 0 new asks, 0 in flight, 0 resolved holds (idle)\] new=\[idle: 0 new asks, 0 in flight, 0 resolved holds (idle)\]$' "$sh_log" && ran_case || fail "the shadow of an idle tick is not 'same': $(cat "$sh_log" 2>/dev/null)"
[ "$(runs)" = 0 ] && ran_case || fail "the shadow started the agent"
echo '{"issue":3,"title":"Three","intent":"Do three.","done_when":"three is done","open":true}' > "$T/ledger9/asks/3.json"
sh_run LUNG_WAKE_SHADOW=1 || fail "a working tick with the shadow on failed: $(cat "$T/out")"
[ "$(runs)" = 1 ] && ran_case || fail "the shadow changed what the tick does: $(runs) runs, not 1"
last=$(tail -1 "$sh_log"); grep -q ' same old=\[wake: 1 new asks, 0 in flight, 0 resolved holds\] new=\[wake: 1 new asks, 0 in flight, 0 resolved holds\]$' <<<"$last" && ran_case || fail "the shadow of a working tick is not 'same': $(tail -1 "$sh_log")"
sh_run LUNG_WAKE_SHADOW=1 SHADOW_FAKE="idle: 9 new asks" || fail "a tick whose shadow disagrees failed"
last=$(tail -1 "$sh_log"); grep -q ' DIFF old=\[wake: 1 new asks.*\] new=\[idle: 9 new asks\]$' <<<"$last" && ran_case || fail "a disagreeing shadow is not logged as DIFF: $(tail -1 "$sh_log")"
[ "$(runs)" = 2 ] && ran_case || fail "a disagreeing shadow changed what the tick does ($(runs) runs)"
# the shadow cannot spend: no provider, no key, whatever the caller exported (an old binary would read `wake` as a prompt)
grep -qx 'LUNG_BASE_URL=http://127.0.0.1:9/v1' "$T/wake.env" && grep -qx 'LUNG_API_KEY=' "$T/wake.env" && grep -qx 'LUNG_WAKE_HELD=1' "$T/wake.env" && ran_case || fail "the shadow call's environment: $(grep LUNG_ "$T/wake.env")"
# rotation: the log keeps the last LUNG_WAKE_SHADOW_KEEP lines (default 10000), newest last
for i in $(seq 1 30); do echo "2026-01-01T00:00:00Z same old=[x$i] new=[x$i]" >> "$sh_log"; done
sh_run LUNG_WAKE_SHADOW=1 LUNG_WAKE_SHADOW_KEEP=10
[ "$(wc -l < "$sh_log")" -le 10 ] && ran_case || fail "the shadow log was not cut to the last 10 lines: $(wc -l < "$sh_log")"
last=$(tail -1 "$sh_log"); grep -q ' same old=\[wake: ' <<<"$last" && ran_case || fail "the newest shadow line was lost in the rotation: $last"
# a refusal and the off switch are shadowed too (same words as the new command's)
sh_run LUNG_WAKE_SHADOW=1 LUNG_QUEUE=off || fail "an off tick failed"
last=$(tail -1 "$sh_log"); grep -q ' same old=\[off\] new=\[off\]$' <<<"$last" && ran_case || fail "the shadow of the off switch: $(tail -1 "$sh_log")"
mkdir -p "$T/home9"; : > "$T/chief9/run.journal"; rm -f "$T/ledger9/asks/3.json"
sh_run LUNG_WAKE_SHADOW=1 LUNG_HOME="$T/home9" && fail "a dead unretired chief was not refused"
last=$(tail -1 "$sh_log"); grep -q ' same old=\[refused: chief .* dead since .* (not in the instance index: nothing to retire it with)\] new=\[refused: ' <<<"$last" && ran_case || fail "the shadow of a refusal: $(tail -1 "$sh_log")"
ran_done test_chief_run
echo "tier1: chief-run: ok"
