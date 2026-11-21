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

# E-H: automatic memory recall (`LUNG_MEMORY=1`, slice 7 of the Prospecta-as-lung-memory plan), against the mock provider of scripts/mock_llm.py (a `memory` script: the provider and the model share one server, and its log
# tells the provider's lines from the model's). The recalled block is journaled BEFORE the first model call; a replay and `--recover` never ask the provider; a provider that is down is one fixed line and the turn goes on;
# the switch off (or no bank attached) is today's run, request and journal alike.
kill $srv 2>/dev/null || true; rm -f "$T/mock.log"
MOCK_BODIES="$T/bodies" MOCK_LOG="$T/mock.log" mock_serve '{"replies":["done"],"memory":{"token":"mt","records":[{"bank":"b1","id":"r1","text":"the key lesson","source":"s1","date":"2026-11-21"},{"bank":"b9","id":"r9","text":"another scope","source":"s9","date":"2026-11-21"}]}}'
env_() { env LUNG_HOME="$T/home" LUNG_BASE_URL="http://127.0.0.1:$port/v1" LUNG_MODEL=mock LUNG_API_KEY=x LUNG_CALLS_PER_HOUR=1000 LUNG_WORKDIR="$T" LUNG_PY_STATE="$T/state" "$@"; }
mem_profile() { printf '{"memory_url":"http://127.0.0.1:%s/memory","memory_token_env":"MEM_TEST_TOKEN","memory_timeout_ms":5000,"memory_banks":%s,"memory_zdr":false}' "$1" "${2:-[\"b1\"]}"; }
memenv() { env_ LUNG_MEMORY=1 LUNG_MEMORY_PROFILE="$(mem_profile "$port")" MEM_TEST_TOKEN=mt "$@"; }
count() { local n; n=$(grep -c "$1" "$T/mock.log" 2>/dev/null || true); echo "${n:-0}"; }     # the provider's lines start `memory `, the model's do not
lineof() { grep -n "$1" "$2" | head -1 | cut -d: -f1; }
# shape JOURNAL: the records that say what the run was and did (limits, stored texts, events), without the hash chain
shape() { python3 - "$1" <<'PY'
import json, sys
for l in open(sys.argv[1]):
    r = json.loads(l)
    if r["k"] in ("meta", "put", "ev"):
        r.pop("c", None); print(json.dumps(r, sort_keys=True))
PY
}
# the context the model was shown, by role: the system text apart, then the user blocks in order
users() { python3 - "$1" <<'PY'
import json, sys
for x in json.load(open(sys.argv[1]))["messages"]:
    if x["role"] == "user": print(json.dumps(x["content"]))
PY
}

# E: die after the delivery that follows the recall's record (the recall is journaled, the model is not yet called); recovery never asks the provider again
memenv LUNG_JOURNAL="$T/je" LUNG_CRASH_AFTER=2 timeout 60 .lake/build/bin/lung-agent "Compute." > "$T/out1" 2>&1 && fail "E: the simulated crash did not happen"
[ "$(count '^memory ')" = 1 ] && ran_case || fail "E: expected exactly one provider call before the crash"
[ "$(count ' ok')" = 0 ] && ran_case || fail "E: a model call was made before the crash"
grep -q "\[memory\] recalled 1 record" "$T/out1" && ran_case || fail "E: the recall was not said"
a=$(lineof 'memory: quoted records' "$T/je"); b=$(lineof '"k":"memory_reply"' "$T/je"); c=$(lineof '"k":"deliver"' "$T/je")
[ -n "$a" ] && [ -n "$b" ] && [ -n "$c" ] && [ "$a" -lt "$b" ] && [ "$b" -lt "$c" ] && ran_case || fail "E: the journal must hold the stored block, then its event, then the delivery ($a $b $c)"
grep -q "the key lesson" "$T/je" && ran_case || fail "E: the recalled record is not in the journal"
grep -q "another scope" "$T/je" && fail "E: a record of a bank that was not asked is in the journal"
memenv timeout 60 .lake/build/bin/lung-agent --recover "$T/je" > "$T/out2" 2>&1 && ran_case || fail "E: recovery failed"
grep -q "settled as interrupted; none is run again" "$T/out2" && ran_case || fail "E: the in-flight call was not settled"
[ "$(count '^memory ')" = 1 ] && ran_case || fail "E: recovery asked the provider again"
[ "$(count ' ok')" = 0 ] && ran_case || fail "E: recovery made a model call"

# F: a whole run with the recall: the model's first request holds the block, before the brief; the provider was asked once, for the attached bank only
memenv LUNG_JOURNAL="$T/jf" timeout 60 .lake/build/bin/lung-agent "Compute." > "$T/out1" 2>&1 && ran_case || fail "F: the run failed"
grep -q "report from agent: done" "$T/out1" && ran_case || fail "F: the run lost its answer"
[ "$(count '^memory recall b1$')" = 2 ] && ran_case || fail "F: the provider must be asked for bank b1 once per run"
users "$T/bodies/1.json" > "$T/ctx" ; [ "$(wc -l < "$T/ctx")" = 2 ] && grep -q "the key lesson" <(sed -n 1p "$T/ctx") && [ "$(sed -n 2p "$T/ctx")" = '"Compute."' ] && ran_case || fail "F: the request must hold the block, then the brief: $(cat "$T/ctx")"
grep -q "another scope" "$T/bodies/1.json" && fail "F: another scope's record reached the model"
# the replay of a finished run's journal asks nobody and finds the block in the journal
env_ timeout 60 .lake/build/bin/lung-agent --recover "$T/jf" > "$T/out2" 2>&1 && grep -q "nothing in flight" "$T/out2" && [ "$(count '^memory ')" = 2 ] && ran_case || fail "F: recovering a finished run asked the provider"

# G: a provider that is down is one fixed line in the context, and the turn goes on
env_ LUNG_MEMORY=1 LUNG_MEMORY_PROFILE="$(mem_profile 1)" MEM_TEST_TOKEN=mt LUNG_JOURNAL="$T/jg" timeout 60 .lake/build/bin/lung-agent "Compute." > "$T/out1" 2>&1 && ran_case || fail "G: a provider that is down stopped the run"
grep -q "\[memory\] not consulted: transport" "$T/out1" && grep -q "report from agent: done" "$T/out1" && ran_case || fail "G: the unavailable line, or the answer, is missing"
users "$T/bodies/2.json" > "$T/ctx"; [ "$(sed -n 1p "$T/ctx")" = '"(memory was not consulted: transport)"' ] && [ "$(sed -n 2p "$T/ctx")" = '"Compute."' ] && ran_case || fail "G: the request must hold the fixed line, then the brief: $(cat "$T/ctx")"

# H: OFF IS TODAY. The switch unset, `0`, or on with no bank attached: the same request bytes and the same journal records as a run that never heard of memory, no provider call, no memory event
before=$(count '^memory ')
env_ LUNG_JOURNAL="$T/h0" timeout 60 .lake/build/bin/lung-agent "Compute." > "$T/out1" 2>&1 || fail "H: the plain run failed"
env_ LUNG_MEMORY=0 LUNG_MEMORY_PROFILE="$(mem_profile "$port")" MEM_TEST_TOKEN=mt LUNG_JOURNAL="$T/h1" timeout 60 .lake/build/bin/lung-agent "Compute." > "$T/out1" 2>&1 || fail "H: the switch at 0 failed"
env_ LUNG_MEMORY=1 LUNG_MEMORY_PROFILE="$(mem_profile "$port" '[]')" MEM_TEST_TOKEN=mt LUNG_JOURNAL="$T/h2" timeout 60 .lake/build/bin/lung-agent "Compute." > "$T/out1" 2>&1 || fail "H: the switch on with no bank failed"
[ "$(count '^memory ')" = "$before" ] && ran_case || fail "H: the provider was asked with the switch off or no bank attached"
n=$(ls "$T/bodies" | wc -l)      # the last three request bodies are those of h0, h1, h2
cmp -s "$T/bodies/$((n-2)).json" "$T/bodies/$((n-1)).json" && cmp -s "$T/bodies/$((n-2)).json" "$T/bodies/$n.json" && ran_case || fail "H: the request bytes differ with the switch off"
shape "$T/h0" > "$T/s0"; shape "$T/h1" > "$T/s1"; shape "$T/h2" > "$T/s2"
cmp -s "$T/s0" "$T/s1" && cmp -s "$T/s0" "$T/s2" && ran_case || fail "H: the journal records differ with the switch off"
grep -q "memory_reply" "$T/h0" "$T/h1" "$T/h2" && fail "H: a memory event is in a journal of a run that recalled nothing"
[ "$(wc -l < "$T/s0")" = 6 ] && ran_case || fail "H: today's journal has meta, three stored texts (system, brief, reply) and two events (delivery, reply): $(wc -l < "$T/s0") records"

# I: a switch that is on and cannot be run is refused before any effect, in the spec's words; a value outside the set is refused too
rm -f "$T/ji"
env_ LUNG_MEMORY=1 LUNG_JOURNAL="$T/ji" timeout 60 .lake/build/bin/lung-agent "Compute." > "$T/out1" 2>&1 && fail "I: a switch with no profile ran"
grep -q "LUNG_MEMORY_PROFILE" "$T/out1" && [ ! -e "$T/ji" ] && ran_case || fail "I: the refusal must name the profile and write nothing"
env_ LUNG_MEMORY=banana LUNG_JOURNAL="$T/ji" timeout 60 .lake/build/bin/lung-agent "Compute." > "$T/out1" 2>&1 && fail "I: a value outside the set ran"
grep -q "LUNG_MEMORY=" "$T/out1" && [ ! -e "$T/ji" ] && ran_case || fail "I: the refusal must name the switch and write nothing"
[ "$(count '^memory ')" = "$before" ] && ran_case || fail "I: a refused run asked the provider"
ran_done test_core_recover
echo "core recovery: a crash before the call, a crash with a tool turn held, and a finished run all recover by replay; in-flight work is settled as interrupted and never re-run; the memory recall is journaled before the call, never asked again by a recovery, one fixed line when the provider is down, and off is today: ok"
