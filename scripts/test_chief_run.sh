#!/usr/bin/env bash
# Tier 1: scripts/chief-run, the standing queue's tick (docs/queue.md). Mock model, file and gh-shim ledgers, stub steward: no network, no spend.
#  1. an empty ledger: exit 0 and ZERO model calls (the mock's log is empty, the agent was never started);
#  2. one open ask: exactly one chief run, with the role, the caps and the prompt; once the ask is held for the principal nothing is in flight
#     and the next tick is idle again (zero new calls); a resolution of the hold wakes exactly one more run;
#  3. a second runner while one is live exits at once (0) and starts nothing; a run past its timeout is killed (non-zero);
#  4. the gh ledger: only open, well-formed sub-issues count (closed and Done-when-less ones do not); a broken ledger fails closed (no run).
set -euo pipefail
cd "$(dirname "$0")/.."
run_script=$(pwd)/scripts/chief-run
fail() { echo "tier1: chief-run: $*" >&2; exit 1; }
T=$(mktemp -d); srv=""; bg=""
trap '[ -z "$srv" ] || kill "$srv" 2>/dev/null || true; [ -z "$bg" ] || kill "$bg" 2>/dev/null || true; rm -rf "$T"' EXIT
mkdir -p "$T/ledger/asks" "$T/chief"
git init -q -b main "$T/repo" && git -C "$T/repo" -c user.name=t -c user.email=t@t commit -q --allow-empty -m init
# a recording stand-in for the agent binary: one line per start (role, caps, args), then exec the real one (or the given command)
cat > "$T/agent" <<SH
#!/usr/bin/env bash
echo "role=\$LUNG_ROLE items=\$LUNG_MAX_ITEMS tasks=\$LUNG_MAX_TASKS calls=\$LUNG_CALLS_PER_HOUR budget=\$LUNG_BUDGET args=\$*" >> "$T/agent.runs"
if [ -n "\${AGENT_THEN:-}" ]; then exec \$AGENT_THEN; fi
exec "$(pwd)/.lake/build/bin/lung-agent" "\$@"
SH
chmod +x "$T/agent"
printf '#!/usr/bin/env bash\necho "stub steward: done"\n' > "$T/steward"; chmod +x "$T/steward"
printf '#!/usr/bin/env bash\necho "VERDICT: PASS"\n' > "$T/validator"; chmod +x "$T/validator"
export MOCK_LOG="$T/mock.log"
start_mock() {   # $1 = scripted replies; port 0, ready when it prints PORT
  python3 scripts/mock_llm.py 0 "{\"delay_ms\": 100, \"replies\": $1}" > "$T/mock.out" & srv=$!
  for _ in $(seq 100); do grep -q '^PORT ' "$T/mock.out" 2>/dev/null && break; sleep 0.1; done
  port=$(sed -n 's/^PORT //p' "$T/mock.out"); [ -n "$port" ] || fail "mock server not ready"
}
env_run() {   # the runner's environment: file ledger, scratch chief dir, stubs, the mock
  env LUNG_LEDGER="file:$T/ledger" LUNG_CHIEF_DIR="$T/chief" LUNG_AGENT="$T/agent" LUNG_REPO="$T/repo" LUNG_HOME="$T/home" \
    LUNG_STEWARD_CMD="$T/steward" LUNG_VALIDATE_CMD="$T/validator" LUNG_BASE_URL="http://127.0.0.1:${port:-1}/v1" LUNG_MODEL=mock LUNG_API_KEY=x \
    LUNG_JOURNAL="$T/run.journal" "$@"
}
runs() { [ -e "$T/agent.runs" ] && wc -l < "$T/agent.runs" || echo 0; }
calls() { [ -e "$MOCK_LOG" ] && wc -l < "$MOCK_LOG" || echo 0; }
[ -x "$run_script" ] || fail "scripts/chief-run is missing"
start_mock '[{"tool_calls":[{"name":"take_ask","arguments":{"issue":1}}]},{"tool_calls":[{"name":"start_steward","arguments":{"issue":1}}]},{"tool_calls":[{"name":"read_item","arguments":{"issue":1}}]},{"tool_calls":[{"name":"ask_principal","arguments":{"issue":1,"question":"Merge it?","options":"yes or no","recommendation":"yes"}}]},"Ask 1 is held for the principal."]'
# 1. empty charter
env_run "$run_script" > "$T/out" 2>&1 || fail "an empty ledger did not exit 0: $(cat "$T/out")"
[ "$(runs)" = 0 ] && [ "$(calls)" = 0 ] || fail "an empty ledger started the agent or called the model"
grep -q "idle" "$T/out" || fail "the idle tick says nothing: $(cat "$T/out")"
# 2. one ask: one chief run
echo '{"issue":1,"title":"Add the thing","intent":"Add the thing.","done_when":"the thing exists","open":true}' > "$T/ledger/asks/1.json"
env_run timeout 120 "$run_script" > "$T/out" 2>&1 || fail "the run with one ask failed: $(cat "$T/out")"
[ "$(runs)" = 1 ] || fail "one ask must start exactly one chief run, started $(runs)"
grep -q "role=chief items=[0-9]* tasks=[0-9]* calls=[0-9]* budget=[0-9]* args=Work the ledger\.$" "$T/agent.runs" || fail "the run lacks the role, the caps or the prompt: $(cat "$T/agent.runs")"
grep -q "Ask 1 is held" "$T/out" || fail "the chief did not work the ask: $(cat "$T/out")"
c=$(calls); [ "$c" -ge 1 ] || fail "the chief made no model call"
env_run "$run_script" > "$T/out" 2>&1 || fail "the idle tick after the hold failed"
[ "$(runs)" = 1 ] && [ "$(calls)" = "$c" ] || fail "a held ask (no resolution) woke the chief"
env_run LUNG_CHIEF_DIR="$T/chief" "$(pwd)/.lake/build/bin/lung-agent" resolve 1 yes > /dev/null
kill "$srv"; srv=""; start_mock '["Decision noted."]'
env_run timeout 120 "$run_script" > "$T/out" 2>&1 || fail "the run for a resolved hold failed: $(cat "$T/out")"
[ "$(runs)" = 2 ] || fail "a resolved hold must wake exactly one run, runs=$(runs)"
# 3. a second runner exits while one is live; a run over its timeout is killed
echo '{"issue":2,"title":"Two","intent":"Do two.","done_when":"two is done","open":true}' > "$T/ledger/asks/2.json"
printf '#!/usr/bin/env bash\nfor _ in $(seq 200); do [ -e "%s/release" ] && exit 0; sleep 0.1; done\nexit 9\n' "$T" > "$T/slow"; chmod +x "$T/slow"
env_run AGENT_THEN="$T/slow" "$run_script" > "$T/out1" 2>&1 & bg=$!
for _ in $(seq 100); do [ "$(runs)" = 3 ] && break; sleep 0.1; done
[ "$(runs)" = 3 ] || fail "the first runner did not start"
env_run AGENT_THEN="$T/slow" timeout 20 "$run_script" > "$T/out2" 2>&1 || fail "a second runner while one is live did not exit 0: $(cat "$T/out2")"
[ "$(runs)" = 3 ] || fail "a second runner started a second chief"
grep -q "already running" "$T/out2" || fail "the second runner does not say why it left: $(cat "$T/out2")"
touch "$T/release"; wait "$bg" || fail "the first runner failed: $(cat "$T/out1")"; bg=""
rm -f "$T/release"
printf '#!/usr/bin/env bash\nexec sleep 30\n' > "$T/hang"; chmod +x "$T/hang"
SECONDS=0; env_run AGENT_THEN="$T/hang" CHIEF_RUN_TIMEOUT=1 "$run_script" > "$T/out" 2>&1 && fail "a run over its timeout reported success"
[ "$SECONDS" -lt 20 ] || fail "the timeout did not stop the run"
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
gh_run > "$T/out" 2>&1 || fail "gh ledger run failed: $(cat "$T/out")"
[ "$(runs)" = 1 ] || fail "one open well-formed sub-issue (of three, over two pages) must start one run, started $(runs)"
gh_run GH_FAIL=1 > "$T/out" 2>&1 && fail "a broken ledger did not fail"
[ "$(runs)" = 1 ] || fail "a broken ledger started the agent"
# an item left in flight (assigned/active/stalled) wakes a run with no new ask; a settled one (done, retired) does not (the record is read, not verified: the chief verifies it)
mkdir -p "$T/chief5" "$T/ledger5"; : > "$T/agent.runs"
rec() { printf '{"k":"rec","kind":"item","j":"{\\"issue\\":%s,\\"stage\\":\\"%s\\"}","c":"x"}\n' "$1" "$2" >> "$T/chief5/queue.journal"; }
fl_run() { env_run LUNG_LEDGER="file:$T/ledger5" LUNG_CHIEF_DIR="$T/chief5" AGENT_THEN=true "$run_script" > "$T/out" 2>&1; }
rec 5 done; rec 6 retired; fl_run; [ "$(runs)" = 0 ] || fail "settled items woke the chief"
rec 5 stalled; fl_run; [ "$(runs)" = 1 ] || fail "an item in flight did not wake the chief"
rec 5 done; fl_run; [ "$(runs)" = 1 ] || fail "the last record of an item must win"
echo "tier1: chief-run: ok"
