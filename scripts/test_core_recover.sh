#!/usr/bin/env bash
# Offline test (mock model) of `lung-agent` crash recovery (decision 0007: journal-before-effect, recovery is a fold, in-flight calls
# are settled as interrupted and never re-issued). The process dies right after the n-th input event is journaled, before that
# step's effects run; `--recover` replays the machine over the journal and settles what was in flight.
set -euo pipefail
cd "$(dirname "$0")/.."
T=$(mktemp -d); trap 'kill $srv 2>/dev/null || true; rm -rf "$T"' EXIT
port=$((25000 + RANDOM % 1000))
MOCK_LOG="$T/mock.log" python3 scripts/mock_llm.py "$port" '{"replies":[{"tool_calls":[{"name":"python","arguments":{"code":"print(1+1)"}}]},"done"]}' & srv=$!
sleep 1
env_() { env LUNG_HOME="$T/home" LUNG_BASE_URL="http://127.0.0.1:$port/v1" LUNG_MODEL=mock LUNG_API_KEY=x LUNG_CALLS_PER_HOUR=1000 LUNG_WORKDIR="$T" LUNG_PY_STATE="$T/state" "$@"; }
fail() { echo "tier1: core recover: $1" >&2; cat "$T/out1" "$T/out2" 2>/dev/null >&2; exit 1; }
calls() { if [ -f "$T/mock.log" ]; then wc -l < "$T/mock.log"; else echo 0; fi; }

# A: die after the first event (the prompt) is journaled, before the model call is made
rm -f "$T/mock.log"
env_ LUNG_JOURNAL="$T/ja" LUNG_CRASH_AFTER=1 timeout 60 .lake/build/bin/lung-agent "Compute." > "$T/out1" 2>&1 && fail "A: the simulated crash did not happen"
[ "$(calls)" = 0 ] || fail "A: a model call was made before the crash"
env_ timeout 60 .lake/build/bin/lung-agent --recover "$T/ja" > "$T/out2" 2>&1 || fail "A: recovery failed"
grep -q "settled as interrupted; none is run again" "$T/out2" || fail "A: the in-flight call was not settled"
[ "$(calls)" = 0 ] || fail "A: recovery re-issued the model call"
grep -q "interrupted" "$T/out2" || fail "A: the agent did not report interrupted"

# B: die after the model's reply (with a tool call) is journaled, before the tool runs
rm -f "$T/mock.log"
env_ LUNG_JOURNAL="$T/jb" LUNG_CRASH_AFTER=2 timeout 60 .lake/build/bin/lung-agent "Compute." > "$T/out1" 2>&1 && fail "B: the simulated crash did not happen"
grep -q "python call" "$T/out1" && fail "B: the tool ran before the crash"
[ "$(calls)" = 1 ] || fail "B: expected exactly one model call before the crash"
env_ timeout 60 .lake/build/bin/lung-agent --recover "$T/jb" > "$T/out2" 2>&1 || fail "B: recovery failed"
grep -q "settled as interrupted" "$T/out2" || fail "B: the held tool turn was not settled"
grep -q "python call" "$T/out2" && fail "B: recovery re-ran the tool"
[ "$(calls)" = 1 ] || fail "B: recovery made another model call (a cancelled turn must not continue)"

# C: a finished run has nothing in flight
rm -f "$T/mock.log"
env_ LUNG_JOURNAL="$T/jc" timeout 60 .lake/build/bin/lung-agent "Compute." > "$T/out1" 2>&1 || fail "C: the run failed"
env_ timeout 60 .lake/build/bin/lung-agent --recover "$T/jc" > "$T/out2" 2>&1 || fail "C: recovery failed"
grep -q "nothing in flight" "$T/out2" || fail "C: a finished run showed something in flight"
echo "core recovery: a crash before the call, a crash with a tool turn held, and a finished run all recover by replay; in-flight work is settled as interrupted and never re-run: ok"
