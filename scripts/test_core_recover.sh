#!/usr/bin/env bash
# Offline test (mock model) of `lung-agent` crash recovery (decision 0007: journal-before-effect, recovery is a fold, in-flight calls
# are settled as interrupted and never re-issued). The process dies right after the n-th input event is journaled, before that
# step's effects run; `--recover` replays the machine over the journal and settles what was in flight.
set -euo pipefail
cd "$(dirname "$0")/.."
. .land/tool/lib/ran.sh   # ran_case counts each executed check, ran_done prints the evidence line `ran: NAME: N cases` (docs/decisions/0016-ran-evidence.md)
source scripts/mock-serve.sh
T=$(mktemp -d); trap 'kill $srv 2>/dev/null || true; rm -rf "$T"' EXIT
MOCK_REQUIRE_KEY=x MOCK_LOG="$T/mock.log" mock_serve '{"replies":[{"tool_calls":[{"name":"python","arguments":{"code":"print(1+1)"}}]},"done"]}'
env_() { env LUNG_HOME="$T/home" LUNG_BASE_URL="http://127.0.0.1:$port/v1" LUNG_MODEL=mock LUNG_API_KEY=x LUNG_CALLS_PER_HOUR=1000 LUNG_WORKDIR="$T" LUNG_PY_STATE="$T/state" "$@"; }
fail() { echo "tier1: core recover: $1" >&2; cat "$T/out1" "$T/out2" 2>/dev/null >&2; exit 1; }
calls() { if [ -f "$T/mock.log" ]; then wc -l < "$T/mock.log"; else echo 0; fi; }

# A: die after the first event (the prompt) is journaled, before the model call is made
rm -f "$T/mock.log"
env_ LUNG_JOURNAL="$T/ja" LUNG_CRASH_AFTER=1 timeout 60 .lake/build/bin/lung-agent "Compute." > "$T/out1" 2>&1 && fail "A: the simulated crash did not happen"
[ "$(calls)" = 0 ] && ran_case || fail "A: a model call was made before the crash"
env_ timeout 60 .lake/build/bin/lung-agent --recover "$T/ja" > "$T/out2" 2>&1 && ran_case || fail "A: recovery failed"
grep -q "settled as interrupted; none is run again" "$T/out2" && ran_case || fail "A: the in-flight call was not settled"
[ "$(calls)" = 0 ] && ran_case || fail "A: recovery re-issued the model call"
grep -q "interrupted" "$T/out2" && ran_case || fail "A: the agent did not report interrupted"

# B: die after the model's reply (with a tool call) is journaled, before the tool runs
rm -f "$T/mock.log"
env_ LUNG_JOURNAL="$T/jb" LUNG_CRASH_AFTER=2 timeout 60 .lake/build/bin/lung-agent "Compute." > "$T/out1" 2>&1 && fail "B: the simulated crash did not happen"
grep -q "python call" "$T/out1" && fail "B: the tool ran before the crash"
[ "$(calls)" = 1 ] && ran_case || fail "B: expected exactly one model call before the crash"
env_ timeout 60 .lake/build/bin/lung-agent --recover "$T/jb" > "$T/out2" 2>&1 && ran_case || fail "B: recovery failed"
grep -q "settled as interrupted" "$T/out2" && ran_case || fail "B: the held tool turn was not settled"
grep -q "python call" "$T/out2" && fail "B: recovery re-ran the tool"
[ "$(calls)" = 1 ] && ran_case || fail "B: recovery made another model call (a cancelled turn must not continue)"

# C: a finished run has nothing in flight
rm -f "$T/mock.log"
env_ LUNG_JOURNAL="$T/jc" timeout 60 .lake/build/bin/lung-agent "Compute." > "$T/out1" 2>&1 && ran_case || fail "C: the run failed"
env_ timeout 60 .lake/build/bin/lung-agent --recover "$T/jc" > "$T/out2" 2>&1 && ran_case || fail "C: recovery failed"
grep -q "nothing in flight" "$T/out2" && ran_case || fail "C: a finished run showed something in flight"
# D: one live writer per journal: while a run is in flight, a second process on the same journal is refused and does not touch it
rm -f "$T/mock.log"; kill $srv 2>/dev/null || true
MOCK_ARRIVE="$T/arrive" MOCK_LOG="$T/mock.log" mock_serve '{"delay_ms":3000,"replies":["slow answer"]}'
env_() { env LUNG_HOME="$T/home" LUNG_BASE_URL="http://127.0.0.1:$port/v1" LUNG_MODEL=mock LUNG_API_KEY=x LUNG_CALLS_PER_HOUR=1000 LUNG_WORKDIR="$T" LUNG_PY_STATE="$T/state" "$@"; }
env_ LUNG_WINDOW=100000 LUNG_JOURNAL="$T/jd" timeout 60 .lake/build/bin/lung-agent "Slow." > "$T/out1" 2>&1 & first=$!
mock_wait_arrivals "$T/arrive" 1 && ran_case || fail "D: the first run never called the model"      # its call is in flight: it holds the journal's lock
size_before=$(wc -c < "$T/jd")
env_ LUNG_WINDOW=100000 LUNG_JOURNAL="$T/jd" timeout 30 .lake/build/bin/lung-agent "Second." > "$T/out2" 2>&1 && fail "D: a second writer was let in"
grep -q "another live process holds" "$T/out2" && ran_case || fail "D: the refusal must say why"
[ "$(wc -c < "$T/jd")" -ge "$size_before" ] && ran_case || fail "D: the refused process damaged the live journal"
wait $first && ran_case || fail "D: the first run did not finish"
grep -q "report from agent: slow answer" "$T/out1" && ran_case || fail "D: the first run lost its answer"
ran_done test_core_recover
echo "core recovery: a crash before the call, a crash with a tool turn held, and a finished run all recover by replay; in-flight work is settled as interrupted and never re-run: ok"
