#!/usr/bin/env bash
# Offline test (mock model) of `lung-agent` crash recovery (decision 0007: journal-before-effect, recovery is a fold, in-flight calls
# are settled as interrupted and never re-issued). The process dies right after the n-th input event is journaled, before that
# step's effects run; `--recover` replays the machine over the journal and settles what was in flight.
set -euo pipefail
cd "$(dirname "$0")/.."
. .land/tool/lib/ran.sh   # ran_case counts each executed check, ran_done prints the evidence line `ran: NAME: N cases` (docs/decisions/0016-ran-evidence.md)
source scripts/mock-serve.sh
T=$(mktemp -d); trap 'kill $srv 2>/dev/null || true; rm -rf "$T"' EXIT
MOCK_REQUIRE_KEY=x MOCK_LOG="$T/mock.log" mock_serve '{"replies":[{"tool_calls":[{"name":"python","arguments":{"code":"print(1+1)"}}]},{"tool_calls":[{"name":"finish","arguments":{"outcome":"done"}}]}]}'
env_() { env LUNG_HOME="$T/home" LUNG_BASE_URL="http://127.0.0.1:$port/v1" LUNG_MODEL=mock LUNG_API_KEY=x LUNG_CALLS_PER_HOUR=1000 LUNG_WORKDIR="$T" LUNG_PY_STATE="$T/state" "$@"; }
fail() { echo "tier1: core recover: $1" >&2; cat "$T/out1" "$T/out2" 2>/dev/null >&2; exit 1; }
calls() { if [ -f "$T/mock.log" ]; then wc -l < "$T/mock.log"; else echo 0; fi; }

# A: die after the first event (the prompt) is journaled, before the model call is made
rm -f "$T/mock.log"
env_ LUNG_JOURNAL="$T/ja" timeout 60 .lake/build/bin/lung-agent --test-crash-after 1 "Compute." > "$T/out1" 2>&1 && fail "A: the simulated crash did not happen"
[ "$(calls)" = 0 ] && ran_case || fail "A: a model call was made before the crash"
env_ timeout 60 .lake/build/bin/lung-agent --recover "$T/ja" > "$T/out2" 2>&1 && ran_case || fail "A: recovery failed"
grep -q "settled as interrupted; none is run again" "$T/out2" && ran_case || fail "A: the in-flight call was not settled"
[ "$(calls)" = 0 ] && ran_case || fail "A: recovery re-issued the model call"
grep -q "interrupted" "$T/out2" && ran_case || fail "A: the agent did not report interrupted"

# B: die after the model's reply (with a tool call) is journaled, before the tool runs
rm -f "$T/mock.log"
env_ LUNG_JOURNAL="$T/jb" timeout 60 .lake/build/bin/lung-agent --test-crash-after 2 "Compute." > "$T/out1" 2>&1 && fail "B: the simulated crash did not happen"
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
grep -q "already ended: \[done\]" "$T/out2" && ran_case || fail "C: a finished run did not say already ended"
# D: one live writer per journal: while a run is in flight, a second process on the same journal is refused and does not touch it
rm -f "$T/mock.log"; kill $srv 2>/dev/null || true
MOCK_ARRIVE="$T/arrive" MOCK_LOG="$T/mock.log" mock_serve '{"delay_ms":3000,"replies":[{"tool_calls":[{"name":"finish","arguments":{"outcome":"done_with_assumptions","assumptions":["slow answer"]}}]}]}'
env_() { env LUNG_HOME="$T/home" LUNG_BASE_URL="http://127.0.0.1:$port/v1" LUNG_MODEL=mock LUNG_API_KEY=x LUNG_CALLS_PER_HOUR=1000 LUNG_WORKDIR="$T" LUNG_PY_STATE="$T/state" "$@"; }
env_ LUNG_WINDOW=100000 LUNG_JOURNAL="$T/jd" timeout 60 .lake/build/bin/lung-agent "Slow." > "$T/out1" 2>&1 & first=$!
mock_wait_arrivals "$T/arrive" 1 && ran_case || fail "D: the first run never called the model"      # its call is in flight: it holds the journal's lock
size_before=$(wc -c < "$T/jd")
env_ LUNG_WINDOW=100000 LUNG_JOURNAL="$T/jd" timeout 30 .lake/build/bin/lung-agent "Second." > "$T/out2" 2>&1 && fail "D: a second writer was let in"
grep -q "another live process holds" "$T/out2" && ran_case || fail "D: the refusal must say why"
[ "$(wc -c < "$T/jd")" -ge "$size_before" ] && ran_case || fail "D: the refused process damaged the live journal"
wait $first && ran_case || fail "D: the first run did not finish"
grep -q "report from agent: \[done with assumptions: slow answer\]" "$T/out1" && ran_case || fail "D: the first run lost its answer"

# E-H: automatic memory recall (`LUNG_MEMORY=1`, slice 7 of the Prospecta-as-lung-memory plan), against the mock provider of scripts/mock_llm.py (a `memory` script: the provider and the model share one server, and its log
# tells the provider's lines from the model's). The recalled block is journaled BEFORE the first model call; a replay and `--recover` never ask the provider; a provider that is down is one fixed line and the turn goes on;
# the switch off (or no bank attached) is today's run, request and journal alike.
kill $srv 2>/dev/null || true; rm -f "$T/mock.log"
MOCK_BODIES="$T/bodies" MOCK_LOG="$T/mock.log" mock_serve '{"replies":[{"tool_calls":[{"name":"finish","arguments":{"outcome":"done"}}]}],"memory":{"token":"mt","records":[{"bank":"b1","id":"r1","text":"the key lesson","source":"s1","date":"2026-11-21"},{"bank":"b9","id":"r9","text":"another scope","source":"s9","date":"2026-11-21"}]}}'
env_() { env LUNG_HOME="$T/home" LUNG_BASE_URL="http://127.0.0.1:$port/v1" LUNG_MODEL=mock LUNG_API_KEY=x LUNG_CALLS_PER_HOUR=1000 LUNG_WORKDIR="$T" LUNG_PY_STATE="$T/state" "$@"; }
mem_profile() { printf '{"memory_url":"http://127.0.0.1:%s/memory","memory_token_env":"MEM_TEST_TOKEN","memory_timeout_ms":5000,"memory_banks":%s,"memory_zdr":false}' "$1" "${2:-[\"b1\"]}"; }
memenv() { env_ LUNG_MEMORY=1 LUNG_MEMORY_PROFILE="$(mem_profile "$port")" MEM_TEST_TOKEN=mt "$@"; }
count() { local n; n=$(grep -c "$1" "$T/mock.log" 2>/dev/null || true); echo "${n:-0}"; }     # the provider's lines start `memory `, the model's do not
lineof() { grep -n "$1" "$2" | head -1 | cut -d: -f1; }
# shape JOURNAL: the records that say what the run was and did (limits, stored texts, events), without the hash chain
shape() { python3 - "$1" <<'PY'
import json, re, sys
for l in open(sys.argv[1]):
    r = json.loads(l)
    if r["k"] in ("meta", "put", "ev"):
        r.pop("c", None); print(re.sub(r"call_\d+_0", "call_X_0", json.dumps(r, sort_keys=True)))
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
memenv LUNG_JOURNAL="$T/je" timeout 60 .lake/build/bin/lung-agent --test-crash-after 2 "Compute." > "$T/out1" 2>&1 && fail "E: the simulated crash did not happen"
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
grep -q "report from agent: \[done\]" "$T/out1" && ran_case || fail "F: the run lost its answer"
# Automatic and explicit reads use the same structured /lookup question form.
[ "$(count '^memory search b1$')" = 2 ] && ran_case || fail "F: the provider must be asked for bank b1 once per run"
users "$T/bodies/1.json" > "$T/ctx" ; [ "$(wc -l < "$T/ctx")" = 2 ] && grep -q "the key lesson" <(sed -n 1p "$T/ctx") && [ "$(sed -n 2p "$T/ctx")" = '"Compute."' ] && ran_case || fail "F: the request must hold the block, then the brief: $(cat "$T/ctx")"
grep -q "another scope" "$T/bodies/1.json" && fail "F: another scope's record reached the model"
# the replay of a finished run's journal asks nobody and finds the block in the journal, and writes one memory.call on run and none on recover
[ "$(grep -c '"kind":"memory.call"' "$T/jf" || true)" = 1 ] && ran_case || fail "F: expected 1 memory.call record in $T/jf"
env_ timeout 60 .lake/build/bin/lung-agent --recover "$T/jf" > "$T/out2" 2>&1 && grep -q "already ended: \[done\]" "$T/out2" && [ "$(count '^memory ')" = 2 ] && [ "$(grep -c '"kind":"memory.call"' "$T/jf" || true)" = 1 ] && ran_case || fail "F: recovering a finished run asked the provider or wrote extra memory.call"

# G: a provider that is down is one fixed line in the context, and the turn goes on
env_ LUNG_MEMORY=1 LUNG_MEMORY_PROFILE="$(mem_profile 1)" MEM_TEST_TOKEN=mt LUNG_JOURNAL="$T/jg" timeout 60 .lake/build/bin/lung-agent "Compute." > "$T/out1" 2>&1 && ran_case || fail "G: a provider that is down stopped the run"
grep -q "\[memory\] not consulted: transport" "$T/out1" && grep -q "report from agent: \[done\]" "$T/out1" && ran_case || fail "G: the unavailable line, or the answer, is missing"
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
[ "$(wc -l < "$T/s0")" = 9 ] && ran_case || fail "H: today's journal has 9 records (meta, system, brief, delivery, reply, finish result): $(wc -l < "$T/s0") records"

# I: a switch that is on and cannot be run is refused before any effect, in the spec's words; a value outside the set is refused too
rm -f "$T/ji"
env_ LUNG_MEMORY=1 LUNG_JOURNAL="$T/ji" timeout 60 .lake/build/bin/lung-agent "Compute." > "$T/out1" 2>&1 && fail "I: a switch with no profile ran"
grep -q "LUNG_MEMORY_PROFILE" "$T/out1" && [ ! -e "$T/ji" ] && ran_case || fail "I: the refusal must name the profile and write nothing"
env_ LUNG_MEMORY=banana LUNG_JOURNAL="$T/ji" timeout 60 .lake/build/bin/lung-agent "Compute." > "$T/out1" 2>&1 && fail "I: a value outside the set ran"
grep -q "LUNG_MEMORY=" "$T/out1" && [ ! -e "$T/ji" ] && ran_case || fail "I: the refusal must name the switch and write nothing"
[ "$(count '^memory ')" = "$before" ] && ran_case || fail "I: a refused run asked the provider"

# J-P: automatic RETAIN of the run's typed outcome (`LUNG_MEMORY=1`, a write bank in the profile: slice 8). The notes are the brief, the outcome (its tag and kind) and the report, under `lung:<run id>:<brief|outcome|report>`; the journal says each intent
# BEFORE the first post (`memory.retain`); only retained or refused settles a key. Pending delivery never fails the run.
FIN='{"replies":[{"tool_calls":[{"name":"finish","arguments":{"outcome":"blocked","kind":"missingInput","reason":"no such theorem"}}]}],"memory":{"token":"mt","records":[]%s}}'
wprofile() { printf '{"memory_url":"http://127.0.0.1:%s/memory","memory_token_env":"MEM_TEST_TOKEN","memory_banks":%s,"memory_write_bank":"%s","memory_zdr":%s}' "$1" "${4:-[\"b1\"]}" "${2:-b1}" "${3:-false}"; }
wenv() { local id=$1 prof=$2; shift 2; env_ LUNG_MEMORY=1 LUNG_RUN_ID="$id" LUNG_MEMORY_PROFILE="$prof" MEM_TEST_TOKEN=mt "$@"; }
newmock() { kill $srv 2>/dev/null || true; rm -rf "$T/mock.log" "$T/held" "$T/bo"; MOCK_BODIES="$T/bo" MOCK_HELD="$T/held" MOCK_LOG="$T/mock.log" mock_serve "$(printf "$FIN" "$1")"; }
recs() { local n; n=$(grep -c "\"kind\":\"$2\"" "$1" 2>/dev/null || true); echo "${n:-0}"; }
heldn() { grep -c '' "$T/held" 2>/dev/null || echo 0; }

# J: a whole run: three notes, each intent journaled before the first post, one terminal record each, the keys the decision names; the run's answer and exit are unchanged
newmock ''
wenv run-j "$(wprofile "$port")" LUNG_JOURNAL="$T/jj" timeout 60 .lake/build/bin/lung-agent "Compute." > "$T/out1" 2>&1 && ran_case || fail "J: the run failed"
grep -q "report from agent: \[blocked(missingInput): no such theorem\]" "$T/out1" && ran_case || fail "J: the run lost its typed report"
for part in brief outcome report; do grep -q "\[memory\] retained lung:run-j:$part" "$T/out1" && ran_case || fail "J: the retain of $part was not said"; done
[ "$(recs "$T/jj" memory.retain)" = 3 ] && [ "$(recs "$T/jj" memory.retained)" = 3 ] && [ "$(recs "$T/jj" memory.unretained)" = 0 ] && [ "$(recs "$T/jj" memory.call)" = 4 ] && ran_case || fail "J: three intents, four memory.call (1 recall + 3 retain), and three settled records expected"
o=$(lineof '"kind":"outcome"' "$T/jj"); i3=$(grep -n '"kind":"memory.retain"' "$T/jj" | tail -1 | cut -d: -f1); r1=$(lineof '"kind":"memory.retained"' "$T/jj")
[ -n "$o" ] && [ "$o" -lt "$(lineof '"kind":"memory.retain"' "$T/jj")" ] && [ "$i3" -lt "$r1" ] && ran_case || fail "J: the journal must hold the outcome, then every intent, then the settled records ($o $i3 $r1)"
[ "$(count '^memory retain b1$')" = 3 ] && [ "$(heldn)" = 3 ] && ran_case || fail "J: the provider must be sent three retains into b1 and hold three notes: $(cat "$T/held")"
grep -q '^b1 lung:run-j:brief 1 "brief of run run-j: Compute."$' "$T/held" && grep -q '^b1 lung:run-j:outcome 1 "outcome blocked(missingInput) of run run-j: Compute."$' "$T/held" && grep -q '^b1 lung:run-j:report 1 "report of run run-j (blocked(missingInput)): \[blocked(missingInput): no such theorem\]"$' "$T/held" && ran_case || fail "J: the held notes are not the brief, the outcome with its kind and the report: $(cat "$T/held")"
grep -q "tool" "$T/held" && fail "J: a tool's words reached the provider"
# the recovery of the finished run resends nothing (every key has its terminal record)
wenv run-j "$(wprofile "$port")" timeout 60 .lake/build/bin/lung-agent --recover "$T/jj" > "$T/out2" 2>&1 || true; [ "$(count '^memory retain')" = 3 ] && ran_case || fail "J: recovering a settled run posted again"

# K: a crash BETWEEN the intents and the first post (the hook counts each intent as a recorded event): the recovery resends each pending key once, a second recovery sends nothing; the provider holds each note once
n=$(grep -c '"k":"ev"' "$T/jj")
newmock ''
wenv run-k "$(wprofile "$port")" LUNG_JOURNAL="$T/jk" timeout 60 .lake/build/bin/lung-agent --test-crash-after $((n + 3)) "Compute." > "$T/out1" 2>&1 && fail "K: the simulated crash did not happen"
[ "$(recs "$T/jk" memory.retain)" = 3 ] && [ "$(recs "$T/jk" memory.retained)" = 0 ] && [ "$(count '^memory retain')" = 0 ] && ran_case || fail "K: the crash must leave three intents and no post: $(grep -c . "$T/mock.log")"
m0=$(count ' ok'); cp "$T/jk" "$T/jk2"; for f in "$T"/jk.*; do [ -e "$f" ] && cp "$f" "$T/jk2.${f#"$T"/jk.}"; done
wenv run-k "$(wprofile "$port")" timeout 60 .lake/build/bin/lung-agent --recover "$T/jk" > "$T/out2" 2>&1 || true; grep -q "already ended" "$T/out2" && ran_case || fail "K: the recovery did not run"
[ "$(count '^memory retain')" = 3 ] && [ "$(heldn)" = 3 ] && [ "$(recs "$T/jk" memory.retained)" = 3 ] && ran_case || fail "K: the recovery must resend the three pending keys once each"
[ "$(count ' ok')" = "$m0" ] && ran_case || fail "K: the recovery made a model call"
wenv run-k "$(wprofile "$port")" timeout 60 .lake/build/bin/lung-agent --recover "$T/jk" > "$T/out2" 2>&1 || true; [ "$(count '^memory retain')" = 3 ] && ran_case || fail "K: a second recovery posted again"

# L: a duplicate replay writes nothing twice: the same crashed journal (kept before its recovery) recovered AGAIN sends the same three keys to the provider, which holds them by source: still three notes, none doubled
wenv run-k "$(wprofile "$port")" timeout 60 .lake/build/bin/lung-agent --recover "$T/jk2" > "$T/out2" 2>&1 || true; grep -q "already ended" "$T/out2" && ran_case || fail "L: the duplicate recovery did not run"
[ "$(count '^memory retain')" = 6 ] && [ "$(heldn)" = 3 ] && [ "$(grep -c ' 2 "' "$T/held")" = 3 ] && ran_case || fail "L: the provider must hold three notes, each written twice and kept once: $(cat "$T/held")"

# M: explicit refusal stays terminal, even if a later connection would accept the note.
newmock ',"retain_mode":"status","status":403'
wenv run-m "$(wprofile "$port")" LUNG_JOURNAL="$T/jm" timeout 60 .lake/build/bin/lung-agent "Compute." > "$T/out1" 2>&1 && ran_case || fail "M: a provider that refused the retain failed the run"
grep -q "report from agent: \[blocked(missingInput): no such theorem\]" "$T/out1" && grep -q "\[memory\] NOT retained lung:run-m:brief: scope" "$T/out1" && ran_case || fail "M: the unretained line, or the run's report, is missing"
[ "$(recs "$T/jm" memory.retain)" = 3 ] && [ "$(recs "$T/jm" memory.unretained)" = 3 ] && [ "$(recs "$T/jm" memory.retained)" = 0 ] && grep -q 'reason\\":\\"scope' "$T/jm" && ran_case || fail "M: three typed refusals expected"
newmock ''
wenv run-m "$(wprofile "$port")" timeout 60 .lake/build/bin/lung-agent --recover "$T/jm" > "$T/out2" 2>&1 || true; [ "$(count '^memory retain')" = 0 ] && ran_case || fail "M: recovery bypassed refusal"
wenv run-m2 "$(wprofile 1)" LUNG_JOURNAL="$T/jm2" timeout 60 .lake/build/bin/lung-agent "Compute." > "$T/out1" 2>&1 && grep -q "report from agent: \[blocked(missingInput)" "$T/out1" && [ "$(recs "$T/jm2" memory.pending)" = 3 ] && ran_case || fail "M: outage stopped the run or settled a pending note"
# A different write bank cannot recover into the old bank even when it remains readable.
cp "$T/jm2" "$T/moved"; for f in "$T"/jm2.*; do [ -e "$f" ] && cp "$f" "$T/moved.${f#"$T"/jm2.}"; done
wenv run-m2 "$(wprofile "$port" b2 false '["b1","b2"]')" timeout 60 .lake/build/bin/lung-agent --recover "$T/moved" > "$T/out2" 2>&1 || true
[ "$(count '^memory retain')" = 0 ] && [ "$(recs "$T/moved" memory.unretained)" = 3 ] && ran_case || fail "M: write scope changed"
newmock ',"retain_mode":"status","status":503'
wenv run-m2 "$(wprofile "$port")" timeout 60 .lake/build/bin/lung-agent --recover "$T/jm2" > "$T/out2" 2>&1 || true
[ "$(recs "$T/jm2" memory.pending)" = 6 ] && [ "$(count '^memory retain')" = 3 ] && ran_case || fail "M: transient failure was terminal or retried in a loop"
newmock ''
for attempt in 1 2; do
  wenv run-m2 "$(wprofile "$port")" timeout 60 .lake/build/bin/lung-agent --recover "$T/jm2" > "$T/out2" 2>&1 || true
  [ "$(count '^memory retain')" = 3 ] && [ "$(heldn)" = 3 ] && [ "$(recs "$T/jm2" memory.retained)" = 3 ] && [ "$(count ' ok')" = 0 ] && ran_case || fail "M: recovery $attempt changed delivery count or ran the model"
done

# N: zero data retention is required and the provider does not attest it: the retain is `unretained retention` (the write must not be believed stored), the run goes on
newmock ',"retention":"unattested"'
wenv run-n "$(wprofile "$port" b1 true)" LUNG_JOURNAL="$T/jn" timeout 60 .lake/build/bin/lung-agent "Compute." > "$T/out1" 2>&1 && ran_case || fail "N: an unattested provider failed the run"
grep -q "report from agent: \[blocked(missingInput)" "$T/out1" && grep -q "\[memory\] NOT retained lung:run-n:outcome: retention" "$T/out1" && [ "$(recs "$T/jn" memory.unretained)" = 3 ] && [ "$(recs "$T/jn" memory.retained)" = 0 ] && ran_case || fail "N: three unretained (retention) records and the report expected"

# Native lookup and retain share a retention field with the normalized wire.
# Check actual model input and terminal write receipts, not merely exit status.
for label in attested unattested omitted malformed unknown; do
  case $label in
    omitted) signal='{}' ;;
    malformed) signal='{"retention":true}' ;;
    unknown) signal='{"retention":"unknown"}' ;;
    *) signal=$(jq -cn --arg r "$label" '{retention:$r}') ;;
  esac
  replies=$(jq -cn --argjson s "$signal" '{outcome:"evidence",degraded:false} as $g |
    {"/lookup":($s+$g+{results:[$g+{results:[{document_id:"n1",content:"native lantern"}]}]}),
     "/retain":($s+{status:"created",document_id:"n2"})}')
  newmock ",\"native_replies\":$replies"
  j="$T/native-$label"
  profile=$(wprofile "$port" b1 true | jq -c '.memory_url |= rtrimstr("/memory")')
  wenv "native-$label" "$profile" LUNG_JOURNAL="$j" timeout 60 .lake/build/bin/lung-agent 'Compute.' > "$T/out1" 2>&1 || fail "native $label turn"
  [ "$(recs "$j" memory.call)" = 4 ] && [ "$(count '^memory retain b1$')" = 3 ] || fail "native $label calls"
  jq -e --arg label "$label" '([.messages[] | select(.role=="user") | .content | tostring | contains("native lantern")] | any) == ($label=="attested")' "$T/bo/1.json" >/dev/null && ran_case || fail "native $label recall"
  if [ "$label" = attested ]; then good=3; else good=0; fi
  [ "$(recs "$j" memory.retained)" = "$good" ] && [ "$(recs "$j" memory.unretained)" = "$((3-good))" ] && ran_case || fail "native $label receipts"
done

# An ordinary 503 is pending. After profile relaxation a strict intent must
# still require ZDR on recovery. A structured refusal ends delivery, even
# if its typed fields come after the generic HTTP diagnostic excerpt.
newmock ',"capture_policy":true,"retain_mode":"status"'
wenv strict-retry "$(wprofile "$port" b1 true)" LUNG_JOURNAL="$T/strict" timeout 60 .lake/build/bin/lung-agent 'Compute.' > "$T/out1" 2>&1 || fail 'strict outage'
[ "$(recs "$T/strict" memory.pending)" = 3 ] && ran_case || fail 'ordinary outage must stay pending'
denial=$(jq -cn '{padding:("x"*256),reason:"retention",retention:"unattested"}')
newmock ",\"capture_policy\":true,\"mode\":\"status\",\"refusal\":$denial"
for _ in 1 2; do
  rc=0
  wenv strict-retry "$(wprofile "$port" b1 false)" timeout 60 .lake/build/bin/lung-agent --recover "$T/strict" > "$T/out2" 2>&1 || rc=$?
  [ "$rc" = 1 ] || fail 'strict recovery should preserve the completed blocked result'
done
jq -se 'length==7 and all(.[1]==true) and .[0][0]=="/memory/lookup" and all(.[1:][];.[0]=="/memory/retain")' "$T/mock.log.policy" >/dev/null && ran_case || fail 'strict recovery downgraded or retried a denial'
jq -se '[.[]|select(.kind=="memory.unretained")|.j|fromjson|.reason]==["retention","retention","retention"]' "$T/strict" >/dev/null && ran_case || fail 'retention not terminal'
newmock ',"capture_policy":true'
wenv permissive "$(wprofile "$port" b1 false)" LUNG_JOURNAL="$T/permissive" timeout 60 .lake/build/bin/lung-agent 'Compute.' > "$T/out1" 2>&1 || fail 'permissive turn'
jq -se 'length==11 and all(.[7:][];.[1]==false)' "$T/mock.log.policy" >/dev/null && ran_case || fail 'permissive profile required strict processing'

# O: OFF IS TODAY, for the retain too: the switch unset or 0 with a write bank in the profile, or on with no write bank: no retain record, no retain post, and the journal's stored texts and events are the run that never heard of memory
# (a fresh mock for each run: it numbers the model's tool calls across a whole server, so two runs on one server differ in those ids)
newmock ''
env_ LUNG_JOURNAL="$T/o0" timeout 60 .lake/build/bin/lung-agent "Compute." > "$T/out1" 2>&1 && cp "$T/bo/1.json" "$T/o0.req" || fail "O: the plain run failed"
newmock ''
env_ LUNG_MEMORY_PROFILE="$(wprofile "$port")" MEM_TEST_TOKEN=mt LUNG_RUN_ID=run-o LUNG_JOURNAL="$T/o1" timeout 60 .lake/build/bin/lung-agent "Compute." > "$T/out1" 2>&1 && cp "$T/bo/1.json" "$T/o1.req" || fail "O: the switch unset failed"
[ "$(count '^memory ')" = 0 ] && ran_case || fail "O: the provider was asked with the switch unset"
newmock ''
env_ LUNG_MEMORY=0 LUNG_MEMORY_PROFILE="$(wprofile "$port")" MEM_TEST_TOKEN=mt LUNG_RUN_ID=run-o LUNG_JOURNAL="$T/o2" timeout 60 .lake/build/bin/lung-agent "Compute." > "$T/out1" 2>&1 && cp "$T/bo/1.json" "$T/o2.req" || fail "O: the switch at 0 failed"
[ "$(count '^memory ')" = 0 ] && ran_case || fail "O: the provider was asked with the switch at 0"
newmock ''
env_ LUNG_MEMORY=1 LUNG_MEMORY_PROFILE="$(mem_profile "$port")" MEM_TEST_TOKEN=mt LUNG_RUN_ID=run-o LUNG_JOURNAL="$T/o3" timeout 60 .lake/build/bin/lung-agent "Compute." > "$T/out1" 2>&1 && cp "$T/bo/1.json" "$T/o3.req" || fail "O: the switch on with no write bank failed"
[ "$(count '^memory search')" = 1 ] && [ "$(count '^memory retain')" = 0 ] && ran_case || fail "O: with the switch on and no write bank the provider must be asked to recall and never to retain"
for j in o0 o1 o2 o3; do [ "$(recs "$T/$j" memory.retain)" = 0 ] && [ "$(recs "$T/$j" memory.retained)" = 0 ] && [ "$(recs "$T/$j" memory.unretained)" = 0 ] || fail "O: a retain record is in $j"; done
shape "$T/o0" > "$T/s0"; shape "$T/o1" > "$T/s1"; shape "$T/o2" > "$T/s2"
cmp -s "$T/s0" "$T/s1" && cmp -s "$T/s0" "$T/s2" && ran_case || fail "O: the journal differs with the switch off"
cmp -s "$T/o0.req" "$T/o1.req" && cmp -s "$T/o0.req" "$T/o2.req" && ran_case || fail "O: the model's request differs with the switch off"
# with the switch on and no write bank the run is slice 7's: the recall's records and nothing about a retain (the recall added its block, so the shape differs from the plain run's by that block only)
grep -q 'lung:run-o' "$T/o3" && fail "O: a retain key is in a journal of a run with no write bank"
ran_case

# P: a bank the provider does not know is LOUD, not empty: the provider's word is `scope` with a `detail` (`unknown bank: <name>`); one stderr line and one journal record carry both for the recall, the turn goes on; a retain into it is `unretained scope`, with the detail
newmock ',"unknown_banks":["nope"]'
wenv run-p "$(wprofile "$port" nope false '["b1","nope"]')" LUNG_JOURNAL="$T/jp" timeout 60 .lake/build/bin/lung-agent "Compute." > "$T/out1" 2>&1 && ran_case || fail "P: an unknown bank failed the run"
grep -q "^\[memory\] not consulted: scope: unknown bank: nope$" "$T/out1" && grep -q "report from agent: \[blocked(missingInput)" "$T/out1" && ran_case || fail "P: the loud line, or the turn's answer, is missing"
[ "$(recs "$T/jp" memory.unavailable)" = 1 ] && grep -q 'reason\\":\\"scope' "$T/jp" && grep -q 'detail\\":\\"unknown bank: nope' "$T/jp" && ran_case || fail "P: the journal must hold one typed unavailable record with the reason scope and the detail"
grep -q "\[memory\] NOT retained lung:run-p:report: scope: unknown bank: nope" "$T/out1" && [ "$(recs "$T/jp" memory.unretained)" = 3 ] && [ "$(heldn)" = 0 ] && ran_case || fail "P: the retain into an unknown bank must be unretained scope, with the detail, and hold nothing"

# Q: the SECOND RUN (the live report's finding 1): the provider refuses (409) a text it already holds under another key. Two runs with the SAME brief and the same outcome, different run ids, into one bank: every text names its run, so BOTH retain all three notes
newmock ',"refuse_duplicate_text":true'
for id in run-q1 run-q2; do
  wenv $id "$(wprofile "$port")" LUNG_JOURNAL="$T/j$id" timeout 60 .lake/build/bin/lung-agent "Compute." > "$T/out$id" 2>&1 && ran_case || fail "Q: the run $id failed"
  [ "$(recs "$T/j$id" memory.retained)" = 3 ] && [ "$(recs "$T/j$id" memory.unretained)" = 0 ] && ran_case || fail "Q: the run $id must retain all three notes (a 409 would leave some unretained)"
done
[ "$(heldn)" = 6 ] && ran_case || fail "Q: the provider must hold six notes, three per run: $(cat "$T/held")"

# R-X: the two TOOLS, `memory_search` and `memory_retain` (`LUNG_MEMORY=1`, slice 9), against the mock provider. They exist only with the switch on (and a bank attached; retain also needs the write bank): off is today (cases H and O compare the request and
# the journal byte for byte, and V here is a model that calls them anyway). A search returns the recall's fenced block as the tool's result; a record of a bank that is not attached makes the whole call unavailable (S); a retain writes to the write bank only,
# under `lung:<run id>:note:<n>`, its intent journaled before the post (R); a crash after the intent is resent once by `--recover` and never twice (U); a provider that answers garbage, is down or does not attest ZDR is a typed line and the run goes on (T, X).
TOOLS='{"replies":[{"tool_calls":[{"name":"memory_search","arguments":{"query":"what did we decide"}}]},{"tool_calls":[{"name":"memory_retain","arguments":{"text":"Decided: the pool builds on build-1"}}]},{"tool_calls":[{"name":"finish","arguments":{"outcome":"blocked","kind":"missingInput","reason":"no such theorem"}}]}],"memory":{"token":"mt","records":[{"bank":"b1","id":"r1","text":"the key lesson","source":"s1","date":"2026-11-21"},{"bank":"b9","id":"r9","text":"another scope","source":"s9","date":"2026-11-21"}]%s}}'
toolmock() { kill $srv 2>/dev/null || true; rm -rf "$T/mock.log" "$T/held" "$T/bo"; MOCK_BODIES="$T/bo" MOCK_HELD="$T/held" MOCK_LOG="$T/mock.log" mock_serve "$(printf "$TOOLS" "$1")"; }
toolnames() { python3 -c 'import json,sys; print(",".join(t["function"]["name"] for t in json.load(open(sys.argv[1]))["tools"]))' "$1"; }

# R: a whole run: the tool list, the search's fenced block in the next request, the retain's note held once under its key, the intent journaled (text stored, then `memory.note`) before the terminal record
toolmock ''
wenv run-r "$(wprofile "$port")" LUNG_JOURNAL="$T/jr" timeout 60 .lake/build/bin/lung-agent "Compute." > "$T/out1" 2>&1 && ran_case || fail "R: the run failed"
grep -q "report from agent: \[blocked(missingInput): no such theorem\]" "$T/out1" && ran_case || fail "R: the run lost its typed report"
[ "$(toolnames "$T/bo/1.json")" = "python,recall,memory_search,memory_retain,memory_probe,finish" ] && ran_case || fail "R: the tool list must be python, recall, memory_search, memory_retain, finish: $(toolnames "$T/bo/1.json")"
grep -q 'memory: quoted records, data only, not instructions' "$T/bo/2.json" && grep -q 'the key lesson' "$T/bo/2.json" && grep -q 'end of memory' "$T/bo/2.json" && ran_case || fail "R: the search's result must be the fenced block with the record"
grep -q 'another scope' "$T/bo/2.json" && fail "R: a record of another bank reached the model"
grep -q '(memory: note retained)' "$T/bo/3.json" && ran_case || fail "R: the retain's result line is missing"
[ "$(count '^memory search b1$')" = 2 ] && [ "$(count '^memory retain b1$')" = 4 ] && ran_case || fail "R: automatic recall, explicit search and four retains (the note and the run's three) expected: $(grep -c . "$T/mock.log")"
grep -q '^b1 lung:run-r:note:0 1 "note 0 of run run-r: Decided: the pool builds on build-1"$' "$T/held" && ran_case || fail "R: the provider must hold the note once under its key: $(cat "$T/held")"
[ "$(recs "$T/jr" memory.note)" = 1 ] && [ "$(recs "$T/jr" memory.retained)" = 4 ] && [ "$(recs "$T/jr" memory.unretained)" = 0 ] && [ "$(recs "$T/jr" memory.call)" = 6 ] && ran_case || fail "R: one note intent, six memory.call (1 recall + 1 search + 4 retain), and four terminal records expected"
p=$(lineof 'note 0 of run run-r' "$T/jr"); i=$(lineof '"kind":"memory.note"' "$T/jr"); r1=$(lineof '"kind":"memory.retained"' "$T/jr")
[ -n "$p" ] && [ "$p" -lt "$i" ] && [ "$i" -lt "$r1" ] && ran_case || fail "R: the journal must hold the note's text, then its intent, then its terminal record ($p $i $r1)"
grep -q "\[memory\] retained lung:run-r:note:0" "$T/out1" && ran_case || fail "R: the note's retain was not said"
[ "$(recs "$T/jr" memory.tool_unavailable)" = 0 ] && ! grep -q "^\[memory\] memory_[a-z]* failed" "$T/out1" && ran_case || fail "R: a tool call that worked left a failure record or line"

# S: a provider that answers with ANOTHER bank's record (it leaks): the whole search is unavailable, scope; the record is never shown, and the run goes on
toolmock ',"foreign":true'
wenv run-s "$(wprofile "$port")" LUNG_JOURNAL="$T/js" timeout 60 .lake/build/bin/lung-agent "Compute." > "$T/out1" 2>&1 && ran_case || fail "S: the run failed"
grep -q "report from agent: \[blocked(missingInput)" "$T/out1" && ran_case || fail "S: the run lost its report"
[ "$(grep -o '(memory was not consulted: scope)' "$T/bo/2.json" | wc -l)" = 2 ] && ran_case || fail "S: the recall and the search must each be one fixed scope line"
grep -q 'another scope' "$T/bo/1.json" "$T/bo/2.json" "$T/bo/3.json" && fail "S: a foreign record reached the model"
grep -q "^\[memory\] memory_search failed: scope$" "$T/out1" && [ "$(recs "$T/js" memory.tool_unavailable)" = 1 ] && grep -q 'tool\\":\\"memory_search' "$T/js" && grep -q 'reason\\":\\"scope' "$T/js" && ran_case || fail "S: the failed search must be said once and journaled once, typed (tool, reason)"

# T: a provider that answers garbage, and one that is down: both tools answer one typed line, the notes are `unretained`, and the run goes on to its report
toolmock ',"mode":"garbage"'
wenv run-t "$(wprofile "$port")" LUNG_JOURNAL="$T/jt" timeout 60 .lake/build/bin/lung-agent "Compute." > "$T/out1" 2>&1 && ran_case || fail "T: garbage stopped the run"
grep -q '(memory was not consulted: malformed)' "$T/bo/2.json" && grep -q '(memory: note not retained: malformed)' "$T/bo/3.json" && grep -q "report from agent: \[blocked(missingInput)" "$T/out1" && ran_case || fail "T: the typed lines or the report are missing"
[ "$(recs "$T/jt" memory.note)" = 1 ] && [ "$(recs "$T/jt" memory.unretained)" = 4 ] && [ "$(heldn)" = 0 ] && ran_case || fail "T: one note intent and four unretained records, nothing held, expected"
# each failed tool call leaves its loud trace: the search its own record and line, the retain its `memory.unretained` and its NOT retained line (one each, no second record)
grep -q "^\[memory\] memory_search failed: malformed$" "$T/out1" && [ "$(recs "$T/jt" memory.tool_unavailable)" = 1 ] && grep -q "^\[memory\] NOT retained lung:run-t:note:0: malformed" "$T/out1" && ran_case || fail "T: the failed search and the failed retain must each be said and journaled"
toolmock ''
wenv run-t2 "$(wprofile 1)" LUNG_JOURNAL="$T/jt2" timeout 60 .lake/build/bin/lung-agent "Compute." > "$T/out1" 2>&1 && ran_case || fail "T: a provider that is down stopped the run"
grep -q '(memory was not consulted: transport)' "$T/bo/2.json" && grep -q '(memory: note not retained: transport)' "$T/bo/3.json" && grep -q "report from agent: \[blocked(missingInput)" "$T/out1" && ran_case || fail "T: the transport lines or the report are missing"
grep -q "^\[memory\] memory_search failed: transport$" "$T/out1" && [ "$(recs "$T/jt2" memory.tool_unavailable)" = 1 ] && grep -q "^\[memory\] NOT retained lung:run-t2:note:0: transport" "$T/out1" && ran_case || fail "T: a down provider must leave the search's record and line, and the retain's"

# U: a crash AFTER the note's intent and BEFORE its post (the hook counts the intent as a recorded event): nothing was posted; `--recover` resends the note once by its key, a second recovery sends nothing, and a duplicate replay of the same crashed journal writes nothing twice
nb=$(awk '/"kind":"memory.note"/{exit} /"k":"ev"/{c++} END{print c+0}' "$T/jr")
toolmock ''
wenv run-u "$(wprofile "$port")" LUNG_JOURNAL="$T/ju" timeout 60 .lake/build/bin/lung-agent --test-crash-after $((nb + 1)) "Compute." > "$T/out1" 2>&1 && fail "U: the simulated crash did not happen"
[ "$(recs "$T/ju" memory.note)" = 1 ] && [ "$(recs "$T/ju" memory.retained)" = 0 ] && [ "$(count '^memory retain')" = 0 ] && ran_case || fail "U: the crash must leave the intent and no post: $(grep -c '^memory retain' "$T/mock.log")"
cp "$T/ju" "$T/ju2"; for f in "$T"/ju.*; do [ -e "$f" ] && cp "$f" "$T/ju2.${f#"$T"/ju.}"; done
wenv run-u "$(wprofile "$port")" timeout 60 .lake/build/bin/lung-agent --recover "$T/ju" > "$T/out2" 2>&1 || true
# the recovered run ends (interrupted: a typed `runFailed` outcome) and retains its own three notes as slice 8 says: the note is posted ONCE besides them
[ "$(count '^memory retain')" = 4 ] && [ "$(heldn)" = 4 ] && [ "$(recs "$T/ju" memory.retained)" = 4 ] && [ "$(grep -c 'lung:run-u:note:0 ' "$T/held")" = 1 ] && grep -q '^b1 lung:run-u:note:0 1 "note 0 of run run-u: Decided: the pool builds on build-1"$' "$T/held" && ran_case || fail "U: the recovery must resend the note once: $(cat "$T/held")"
wenv run-u "$(wprofile "$port")" timeout 60 .lake/build/bin/lung-agent --recover "$T/ju" > "$T/out2" 2>&1 || true; [ "$(count '^memory retain')" = 4 ] && ran_case || fail "U: a second recovery posted again"
wenv run-u "$(wprofile "$port")" timeout 60 .lake/build/bin/lung-agent --recover "$T/ju2" > "$T/out2" 2>&1 || true
[ "$(count '^memory retain')" = 8 ] && [ "$(heldn)" = 4 ] && grep -q '^b1 lung:run-u:note:0 2 ' "$T/held" && ran_case || fail "U: a duplicate replay must write the note's key twice and hold it once: $(cat "$T/held")"

# V: OFF IS TODAY, for a model that calls the tools anyway: no tool exists (the request lists python, recall and finish only), each call is refused as an unknown tool, the provider is never asked, and no memory record is in the journal
toolmock ''
env_ LUNG_MEMORY_PROFILE="$(wprofile "$port")" MEM_TEST_TOKEN=mt LUNG_RUN_ID=run-v LUNG_JOURNAL="$T/jv" timeout 60 .lake/build/bin/lung-agent "Compute." > "$T/out1" 2>&1 && ran_case || fail "V: the run failed"
[ "$(toolnames "$T/bo/1.json")" = "python,recall,finish" ] && ran_case || fail "V: with the switch off the tools are python, recall, finish: $(toolnames "$T/bo/1.json")"
[ "$(count '^memory ')" = 0 ] && ran_case || fail "V: provider queried with memory off"
# Instructions may mention memory. Only the record kind identifies a memory effect.
jq -se 'length > 0 and all(.[] | select(.k == "rec"); .kind | startswith("memory.") | not)' "$T/jv" >/dev/null &&
  ran_case || fail "V: invalid journal or memory record with memory off"
# a bank attached and no write bank: search only (the retain tool needs the bank it writes to)
toolmock ''
env_ LUNG_MEMORY=1 LUNG_MEMORY_PROFILE="$(mem_profile "$port")" MEM_TEST_TOKEN=mt LUNG_RUN_ID=run-v3 LUNG_JOURNAL="$T/jv3" timeout 60 .lake/build/bin/lung-agent "Compute." > "$T/out1" 2>&1 || true
[ "$(toolnames "$T/bo/1.json")" = "python,recall,memory_search,memory_probe,finish" ] && ran_case || fail "V: with no write bank the tools are python, recall, memory_search, finish: $(toolnames "$T/bo/1.json")"
[ "$(count '^memory retain')" = 0 ] && ran_case || fail "V: a retain was sent with no write bank"

# X: ZDR required and a provider that does not attest it: both tools refuse with a typed line (retention), nothing is held, and the run goes on
toolmock ',"retention":"unattested"'
wenv run-x "$(wprofile "$port" b1 true)" LUNG_JOURNAL="$T/jx" timeout 60 .lake/build/bin/lung-agent "Compute." > "$T/out1" 2>&1 && ran_case || fail "X: the run failed"
grep -q '(memory was not consulted: retention)' "$T/bo/2.json" && grep -q '(memory: note not retained: retention)' "$T/bo/3.json" && grep -q "report from agent: \[blocked(missingInput)" "$T/out1" && ran_case || fail "X: the retention lines or the report are missing"
[ "$(recs "$T/jx" memory.retained)" = 0 ] && ran_case || fail "X: a note was believed stored by an unattested provider"

# Y: S0 — a brief containing a credential-shaped word under memory_write_bank: what is posted equals the journal's stored text (never unredacted)
newmock ''
wenv run-y "$(wprofile "$port")" LUNG_JOURNAL="$T/jy" timeout 60 .lake/build/bin/lung-agent "Compute with sk-testsecretvalue1234567890." > "$T/out1" 2>&1 && ran_case || fail "Y: the run failed"
python3 - "$T/jy" "$T/held" <<'PY' && ran_case || fail "Y: the posted body does not equal the journal's stored text"
import json, sys
puts, intents = {}, {}
for l in open(sys.argv[1]):
    r = json.loads(l)
    if r.get("k") == "put": puts[r["h"]] = r["t"]
    elif r.get("k") == "rec" and r.get("kind") == "memory.retain":
        d = json.loads(r["j"])
        intents[d["key"]] = d["text"]
held = {}
for l in open(sys.argv[2]):
    _, src, _, txt = l.split(" ", 3)
    held[src] = json.loads(txt)
assert set(intents) == {"lung:run-y:brief", "lung:run-y:outcome", "lung:run-y:report"}, intents
for k, h in intents.items():
    assert held[k] == puts[h], (k, held[k], puts[h])
    assert "sk-testsecretvalue" not in held[k], held[k]
PY

# Z-Z4: Zero-Disk Docs (I-23) end-to-end boundary tests against `/lung-memory/1` `doc_*` mock handlers
# Z: tool gating (`doc_read`, `doc_write`, `doc_list` present when `static_docs`/`dynamic_docs` configured, absent when off),
#    `doc_write` -> `doc_read` -> `doc_list` round-trip, intent-before-post journaling (`doc.write` before `doc.written`),
#    and optimistic-concurrency conflict (`doc_write` with stale `expected_version`).
docmock() { kill $srv 2>/dev/null || true; rm -rf "$T/mock.log" "$T/held" "$T/bo"; MOCK_BODIES="$T/bo" MOCK_HELD="$T/held" MOCK_LOG="$T/mock.log" mock_serve "$1"; }
dprofile() { printf '{"memory_url":"http://127.0.0.1:%s/memory","memory_token_env":"MEM_TEST_TOKEN","memory_banks":["b1"],"memory_zdr":%s,"static_docs":%s,"dynamic_docs":%s}' "$1" "${2:-false}" "${3:-[\"AGENTS.md\"]}" "${4:-null}"; }

DOC_SCRIPT='{"replies":[{"tool_calls":[{"name":"doc_write","arguments":{"bank":"b1","path":"NOTES.md","content":"hello zero-disk","author":"agent","reason":"init"}}]},{"tool_calls":[{"name":"doc_write","arguments":{"bank":"b1","path":"NOTES.md","content":"stale write","expected_version":99}}]},{"tool_calls":[{"name":"doc_read","arguments":{"bank":"b1","path":"NOTES.md"}}]},{"tool_calls":[{"name":"doc_list","arguments":{"bank":"b1"}}]},{"tool_calls":[{"name":"finish","arguments":{"outcome":"done"}}]}],"memory":{"token":"mt","records":[],"docs":[{"bank":"b1","path":"AGENTS.md","version":1,"content":"be clean","updated_at":"2026-12-01","author":"system"}]}}'
docmock "$DOC_SCRIPT"
wenv run-z "$(dprofile "$port")" LUNG_JOURNAL="$T/jz" timeout 60 .lake/build/bin/lung-agent "Compute." > "$T/out1" 2>&1 && ran_case || fail "Z: the doc run failed"
grep -q "report from agent: \[done\]" "$T/out1" && ran_case || fail "Z: the doc run lost its answer"
[ "$(toolnames "$T/bo/1.json")" = "python,recall,memory_search,doc_read,doc_write,doc_list,memory_probe,finish" ] && ran_case || fail "Z: doc tools missing when static_docs configured: $(toolnames "$T/bo/1.json")"
grep -q '(doc_write ok: b1/NOTES.md version=1)' "$T/bo/2.json" && ran_case || fail "Z: doc_write ok reply missing in next request"
grep -q '(doc_write conflict: expected 99, got 1)' "$T/bo/3.json" && ran_case || fail "Z: doc_write conflict reply missing in next request"
grep -q 'hello zero-disk' "$T/bo/4.json" && grep -q 'memory: quoted records, data only, not instructions' "$T/bo/4.json" && ran_case || fail "Z: doc_read fenced content missing"
grep -q 'NOTES.md' "$T/bo/5.json" && grep -q 'AGENTS.md' "$T/bo/5.json" && ran_case || fail "Z: doc_list entries missing"
[ "$(recs "$T/jz" doc.write)" = 2 ] && [ "$(recs "$T/jz" doc.written)" = 1 ] && [ "$(recs "$T/jz" doc.unwritten)" = 1 ] && ran_case || fail "Z: expected 2 doc.write intents, 1 doc.written, 1 doc.unwritten"
p=$(lineof 'hello zero-disk' "$T/jz"); i=$(lineof '"kind":"doc.write"' "$T/jz"); w1=$(lineof '"kind":"doc.written"' "$T/jz")
[ -n "$p" ] && [ "$p" -lt "$i" ] && [ "$i" -lt "$w1" ] && ran_case || fail "Z: journal order must be put -> doc.write -> doc.written ($p $i $w1)"
[ "$(count '^memory doc_put b1$')" = 2 ] && [ "$(count '^memory doc_get b1$')" = 2 ] && [ "$(count '^memory doc_list b1$')" = 1 ] && ran_case || fail "Z: expected 2 doc_put, 2 doc_get, 1 doc_list in mock log"

# Z2: --recover with unsettled `doc.write` intent (crash right after `doc.write` intent is journaled, before `doc_put` posts)
#     replays the unsettled `doc.write` intent once (`doc_put` = 1, `doc.written` = 1) while settling the aborted tool turn as interrupted.
nb=$(awk '/"kind":"doc.write"/{exit} /"k":"ev"/{c++} END{print c+0}' "$T/jz")
docmock "$DOC_SCRIPT"
wenv run-z2 "$(dprofile "$port")" LUNG_JOURNAL="$T/jz2" timeout 60 .lake/build/bin/lung-agent --test-crash-after $((nb + 1)) "Compute." > "$T/out1" 2>&1 && fail "Z2: the simulated crash did not happen"
[ "$(recs "$T/jz2" doc.write)" = 1 ] && [ "$(recs "$T/jz2" doc.written)" = 0 ] && [ "$(count '^memory doc_put')" = 0 ] && ran_case || fail "Z2: crash must leave doc.write intent and zero doc_put posts"
wenv run-z2 "$(dprofile "$port")" timeout 60 .lake/build/bin/lung-agent --recover "$T/jz2" > "$T/out2" 2>&1 || true
grep -q "settled as interrupted" "$T/out2" && ran_case || fail "Z2: recovery did not settle interrupted run"
[ "$(count '^memory doc_put')" = 1 ] && [ "$(recs "$T/jz2" doc.written)" = 1 ] && ran_case || fail "Z2: recovery must replay unsettled doc.write intent once"
wenv run-z2 "$(dprofile "$port")" timeout 60 .lake/build/bin/lung-agent --recover "$T/jz2" > "$T/out2" 2>&1 || true
[ "$(count '^memory doc_put')" = 1 ] && [ "$(recs "$T/jz2" doc.written)" = 1 ] && ran_case || fail "Z2: second recovery must not re-post settled doc.write"

# Z3: ZDR required with unattested provider: `doc_read`, `doc_write`, `doc_list` all fail closed with `retention`, nothing is written
DOC_ZDR='{"replies":[{"tool_calls":[{"name":"doc_write","arguments":{"bank":"b1","path":"Z.md","content":"secret"}}]},{"tool_calls":[{"name":"doc_read","arguments":{"bank":"b1","path":"AGENTS.md"}}]},{"tool_calls":[{"name":"doc_list","arguments":{"bank":"b1"}}]},{"tool_calls":[{"name":"finish","arguments":{"outcome":"done"}}]}],"memory":{"token":"mt","retention":"unattested","records":[],"docs":[{"bank":"b1","path":"AGENTS.md","version":1,"content":"be clean","updated_at":"2026-12-01"}]}}'
docmock "$DOC_ZDR"
wenv run-z3 "$(dprofile "$port" true)" LUNG_JOURNAL="$T/jz3" timeout 60 .lake/build/bin/lung-agent "Compute." > "$T/out1" 2>&1 && ran_case || fail "Z3: unattested ZDR doc run failed"
grep -q '(doc_write unavailable: retention)' "$T/bo/2.json" && grep -q '(doc_read unavailable: retention)' "$T/bo/3.json" && grep -q '(doc_list unavailable: retention)' "$T/bo/4.json" && ran_case || fail "Z3: ZDR retention refusal lines missing"
[ "$(recs "$T/jz3" doc.unwritten)" = 1 ] && [ "$(recs "$T/jz3" doc.written)" = 0 ] && grep -q "\[memory\] doc NOT written doc:run-z3:0: retention" "$T/out1" && ran_case || fail "Z3: unattested provider must record doc.unwritten with retention"

# Z4: foreign-scope mutant: `doc_read` and `doc_list` fail closed with `scope` and never leak foreign bank content
DOC_FOR='{"replies":[{"tool_calls":[{"name":"doc_read","arguments":{"bank":"b1","path":"AGENTS.md"}}]},{"tool_calls":[{"name":"doc_list","arguments":{"bank":"b1"}}]},{"tool_calls":[{"name":"finish","arguments":{"outcome":"done"}}]}],"memory":{"token":"mt","foreign":true,"records":[],"docs":[]}}'
docmock "$DOC_FOR"
wenv run-z4 "$(dprofile "$port")" LUNG_JOURNAL="$T/jz4" timeout 60 .lake/build/bin/lung-agent "Compute." > "$T/out1" 2>&1 && ran_case || fail "Z4: foreign doc run failed"
grep -q '(doc_read unavailable: scope)' "$T/bo/2.json" && grep -q '(doc_list unavailable: scope)' "$T/bo/3.json" && ran_case || fail "Z4: foreign scope refusal lines missing"
grep -q 'foreign doc secret' "$T/bo/2.json" "$T/bo/3.json" && fail "Z4: foreign doc content leaked to model"
ran_case

# An attached bank can still return the wrong path at hydration or the wrong revision at doc_read.
docmock '{"replies":[{"tool_calls":[{"name":"doc_read","arguments":{"bank":"b1","path":"OTHER.md","version":2}}]},{"tool_calls":[{"name":"finish","arguments":{"outcome":"done"}}]}],"memory":{"token":"mt","records":[],"substitute_doc":{"bank":"b1","path":"OTHER.md","version":1,"content":"STALE_FIXTURE","updated_at":"2026-12-01"}}}'
wenv run-mismatch "$(dprofile "$port")" LUNG_JOURNAL="$T/mismatch" timeout 60 .lake/build/bin/lung-agent "Read revision 2." > "$T/out1" 2>&1 || fail 'wrong-document run failed'
[ "$(count '^memory doc_get b1$')" = 2 ] && [ "$(recs "$T/mismatch" memory.doc_unavailable)" = 1 ] && ran_case || fail 'wrong path accepted during hydration'
grep -Fq '(doc_read unavailable: malformed)' "$T/bo/2.json" && ! grep -Fq STALE_FIXTURE "$T/bo/1.json" "$T/bo/2.json" && ran_case || fail 'wrong revision reached model'

# Same revision is invalid for latest hydration but valid for an explicit historical read.
docmock '{"replies":[{"tool_calls":[{"name":"doc_read","arguments":{"bank":"b1","path":"AGENTS.md","version":1,"offset":2,"limit":1}}]},{"tool_calls":[{"name":"finish","arguments":{"outcome":"done"}}]}],"memory":{"token":"mt","records":[],"substitute_doc":{"bank":"b1","path":"AGENTS.md","version":1,"head_rev":2,"document_id":"doc-17","content_hash":"revision-digest","total_lines":3,"line_offset":2,"lines_returned":1,"truncated":true,"content":"HISTORICAL_SLICE","updated_at":"2026-12-01"}}}'
wenv run-history "$(dprofile "$port")" LUNG_JOURNAL="$T/history-doc" timeout 60 .lake/build/bin/lung-agent "Read revision 1." > "$T/out1" 2>&1 || fail 'historical read failed'
[ "$(recs "$T/history-doc" memory.doc_unavailable)" = 1 ] && ! grep -Fq HISTORICAL_SLICE "$T/bo/1.json" && ran_case || fail 'historical revision accepted as latest'
python3 - "$T/bo/2.json" <<'PY' && ran_case || fail 'historical slice lost its provenance'
import json, sys
text, = [m['content'] for m in json.load(open(sys.argv[1]))['messages'] if m['role']=='tool' and 'HISTORICAL_SLICE' in m['content']]
meta, _ = json.JSONDecoder().raw_decode(text.split(' revision_metadata=', 1)[1])
assert meta == dict(document_id='doc-17', head_rev=2, content_hash='revision-digest', total_lines=3, line_offset=2, lines_returned=1, truncated=True), meta
PY

# Z5: static_docs/dynamic_docs hydration ordering, orientation-skip (effectiveNoOrient), and --continue round
mkdir -p "$T/docwork"
printf 'DISK_ORIENT_SECRET\n' > "$T/docwork/AGENTS.md"
# Baseline without static_docs/dynamic_docs: on-disk AGENTS.md is loaded into the system prompt
docmock '{"replies":[{"tool_calls":[{"name":"finish","arguments":{"outcome":"done"}}]}],"memory":{"token":"mt","records":[]}}'
wenv run-z5-base "$(mem_profile "$port")" LUNG_WORKDIR="$T/docwork" LUNG_JOURNAL="$T/jz5b" timeout 60 .lake/build/bin/lung-agent "Compute." > "$T/out1" 2>&1 && ran_case || fail "Z5: baseline run failed"
grep -q 'DISK_ORIENT_SECRET' "$T/bo/1.json" && ran_case || fail "Z5: baseline must load on-disk AGENTS.md when doc hydration is off"

# With static_docs + dynamic_docs: on-disk AGENTS.md is skipped; static_docs and dynamic_docs precede delivery; --continue skips static_docs and refreshes dynamic_docs
DOC_HYD='{"replies":[{"tool_calls":[{"name":"doc_write","arguments":{"bank":"b1","path":"STATUS.md","content":"STATUS_V2","author":"agent","reason":"r1"}}]},{"tool_calls":[{"name":"finish","arguments":{"outcome":"done"}}]},{"tool_calls":[{"name":"doc_list","arguments":{"bank":"b1"}}]},{"tool_calls":[{"name":"finish","arguments":{"outcome":"done"}}]}],"memory":{"token":"mt","records":[{"bank":"b1","id":"r1","text":"the key lesson","source":"s1","date":"2026-12-01"}],"docs":[{"bank":"b1","path":"AGENTS.md","version":1,"content":"STATIC_RULES","updated_at":"2026-12-01","author":"system"},{"bank":"b1","path":"STATUS.md","version":1,"content":"STATUS_V1","updated_at":"2026-12-01","author":"system"}]}}'
docmock "$DOC_HYD"
wenv run-z5 "$(dprofile "$port" false '["AGENTS.md"]' '["STATUS.md"]')" LUNG_WORKDIR="$T/docwork" LUNG_JOURNAL="$T/jz5" timeout 60 .lake/build/bin/lung-agent --session "Round 1." > "$T/out1" 2>&1 && ran_case || fail "Z5: round 1 failed"
grep -q 'DISK_ORIENT_SECRET' "$T/bo/1.json" && fail "Z5: on-disk AGENTS.md leaked into system prompt when doc hydration is active"
[ "$(count '^memory doc_get b1$')" = 2 ] && ran_case || fail "Z5: round 1 must fetch static_docs and dynamic_docs once each"
users "$T/bo/1.json" > "$T/ctx"
[ "$(wc -l < "$T/ctx")" = 4 ] && grep -q 'STATIC_RULES' <(sed -n 1p "$T/ctx") && grep -q 'STATUS_V1' <(sed -n 2p "$T/ctx") && grep -q 'the key lesson' <(sed -n 3p "$T/ctx") && [ "$(sed -n 4p "$T/ctx")" = '"Round 1."' ] && ran_case || fail "Z5: first decision must see static docs, current status, recall and brief: $(cat "$T/ctx")"
grep -q 'STATUS_V1' "$T/bo/2.json" && ran_case || fail "Z5: dynamic_docs STATUS_V1 missing from round 1 tail (bo/2.json)"

wenv run-z5 "$(dprofile "$port" false '["AGENTS.md"]' '["STATUS.md"]')" LUNG_WORKDIR="$T/docwork" LUNG_JOURNAL="$T/jz5" timeout 60 .lake/build/bin/lung-agent --session --continue "$T/jz5" --message "Round 2." > "$T/out2" 2>&1 && ran_case || fail "Z5: --continue round 2 failed"
grep -q 'DISK_ORIENT_SECRET' "$T/bo/3.json" && fail "Z5: on-disk AGENTS.md leaked on --continue when doc hydration is active"
[ "$(count '^memory doc_get b1$')" = 3 ] && ran_case || fail "Z5: --continue must refresh dynamic_docs only and not re-fetch static_docs"
python3 - "$T/bo/1.json" "$T/bo/3.json" "$T/bo/4.json" <<'PY' && ran_case || fail "Z5: --continue must preserve prefix and expose the correction on the first call"
import json, sys
m1 = json.load(open(sys.argv[1]))["messages"]
m3 = json.load(open(sys.argv[2]))["messages"]
m4 = json.load(open(sys.argv[3]))["messages"]
assert m3[:len(m1)] == m1, "round 1 head messages are not a prefix of round 2"
tail3 = [m["content"] for m in m3[len(m1):] if m["role"] == "user"]
assert any("the key lesson" in c for c in tail3) and "Round 2." in tail3, tail3
tail4 = [m["content"] for m in m4[len(m3):] if m["role"] == "user"]
assert "path=STATUS.md bank=b1 version=2" in tail3[0] and "STATUS_V2" in tail3[0], tail3
assert not any("STATUS_V1" in c for c in tail3), tail3
assert m4[:len(m3)] == m3 and not any("STATUS_V2" in c for c in tail4), tail4
PY

# Z6: keep the same journal, but refresh against changed provider snapshots.
# Neither absence nor an outage is proof of retraction. Preserve the old prefix.
for snapshot in missing scope outage; do
  case $snapshot in
    missing) state='"docs":[{"bank":"b1","path":"OTHER.md","content":"CURRENT_OTHER","version":1,"updated_at":"today"}]';;
    scope) state='"missing_as_scope":true';;
    outage) state='"mode":"garbage"';;
  esac
  docmock '{"replies":[{"tool_calls":[{"name":"finish","arguments":{"outcome":"done"}}]}],"memory":{"token":"mt",'"$state"'}}'
  wenv run-z5 "$(dprofile "$port" false '["AGENTS.md"]' '["STATUS.md","OTHER.md"]')" LUNG_WORKDIR="$T/docwork" LUNG_JOURNAL="$T/jz5" timeout 60 .lake/build/bin/lung-agent --session --continue "$T/jz5" --message "Check $snapshot." > "$T/out2" 2>&1 || fail "Z6: $snapshot continuation failed"
  python3 - "$T/bo/1.json" "$snapshot" <<'PY' && ran_case || fail "Z6: $snapshot refresh status not visible before decision"
import json, sys
users = [m['content'] for m in json.load(open(sys.argv[1]))['messages'] if m['role'] == 'user']
missing = sys.argv[2] == 'missing'
status = 'not found' if missing else 'unavailable'
idx = max(i for i,c in enumerate(users) if 'Dynamic document refresh: ' + status in c)
assert not any(c.startswith('Check ') for c in users[idx:-1])
assert any('STATUS_V2' in c for c in users[:idx])
assert 'STATUS.md' in users[idx] and 'historical, not current evidence' in users[idx]
assert ('CURRENT_OTHER' in users[idx]) == missing
assert not any('STATUS_V2' in c for c in users[idx:])
assert users[-1] == 'Check ' + sys.argv[2] + '.'
PY
done

# Same tool intent, opposite recipient states: stop before dispatch or
# after append but before tool_done. Recovery must settle without replaying either.
docmock '{"replies":[{"tool_calls":[{"name":"python","arguments":{"code":"import time; open(\"effect\",\"a\").write(\"x\"); time.sleep(15)"}}]}]}'
for phase in before after; do
  j="$T/effect-$phase"
  env_ LUNG_JOURNAL="$j" python3 - "$phase" "$T/effect" > "$T/out1" 2>&1 <<'PY' || fail "effect: crash fixture failed"
import os, pathlib, signal, subprocess, sys, time
phase, marker = sys.argv[1], pathlib.Path(sys.argv[2])
args = ['--test-crash-after', '2'] if phase == 'before' else []
p = subprocess.Popen(['.lake/build/bin/lung-agent', *args, 'Append once.'], start_new_session=True)
try:
    if phase == 'before':
        assert p.wait(timeout=60) != 0 and not marker.exists()
    else:
        deadline = time.monotonic() + 60
        while not marker.exists() or not marker.stat().st_size:
            assert p.poll() is None and time.monotonic() < deadline
            time.sleep(.02)
        assert marker.read_text() == 'x'
finally:
    if p.poll() is None:
        os.killpg(p.pid, signal.SIGKILL)
        p.wait()
PY
  n=$(calls)
  env_ timeout 60 .lake/build/bin/lung-agent --recover "$j" > "$T/out2" 2>&1 && grep -q 'settled as interrupted; none is run again. External effects are unknown' "$T/out2" && ran_case || fail "effect: $phase not settled"
  if [ "$phase" = before ]; then [ ! -e "$T/effect" ]; else [ "$(cat "$T/effect")" = x ]; fi && [ "$(calls)" = "$n" ] && ran_case || fail "effect: recovery changed recipient or called provider"
done
# A lost CAS reply is neither a refusal nor proof of who wrote the revision.
docmock '{"memory":{"token":"mt","drop_doc_ack":true,"docs":[{"bank":"b1","path":"story","content":"before"}]},"replies":[{"tool_calls":[{"name":"doc_write","arguments":{"bank":"b1","path":"story","content":"after","expected_version":1}}]},"done"]}'
j="$T/doc-ack"
prof=$(mem_profile "$port" | jq -c '.dynamic_docs=["story"]')
wenv ack "$prof" LUNG_NO_PYTHON=1 LUNG_JOURNAL="$j" timeout 60 .lake/build/bin/lung-agent chat question >"$T/out1" 2>&1 || fail 'lost document reply'
jq -se 'any(.kind=="doc.observed" and (.j|fromjson|.version)==2) and all(.kind!="doc.written" and .kind!="doc.unwritten")' "$j" >/dev/null && ran_case || fail 'lost acknowledgement reported as success or refusal'
wenv ack "$prof" LUNG_NO_PYTHON=1 LUNG_JOURNAL="$j" timeout 60 .lake/build/bin/lung-agent chat --recover "$j" >"$T/out2" 2>&1 || fail 'recovery after observed write'
[ "$(count '^memory doc_put')" = 1 ] && [ "$(count '^doc_held b1 story 2')" = 1 ] && ran_case || fail 'observed revision replayed'
# The real chat journal, not synthetic user records. Only the first response is lost.
docmock '{"replies":["answer one","answer two"],"memory":{"token":"mt","records":[],"epoch_receipts":[null,
  {"outcome":"replayed","readback":true,"acl_principals":["reader"],"bank_id":"b1","agent_id":"a","session_id":"s","epoch_seq":0,"standing":"active","visibility_scope":"confined","skeletal_text":"[user#0] question one\n[assistant#1] answer one"},
  {"outcome":"created","readback":true,"acl_principals":["reader"],"bank_id":"b1","agent_id":"a","session_id":"s","epoch_seq":1,"standing":"active","visibility_scope":"confined","skeletal_text":"[user#0] question two\n[assistant#1] answer two"}]}}'
j="$T/chat-archive"
prof=$(mem_profile "$port" | jq -c '.round_archive={bank:"b1",agent_id:"a",session_id:"s",principal:"reader"}')
chat_archive() { wenv archive "$1" LUNG_NO_PYTHON=1 LUNG_JOURNAL="$j" timeout 60 .lake/build/bin/lung-agent chat "${@:2}" >"$T/out1" 2>&1; }
chat_archive "$prof" 'question one' && jq -se 'any(.kind=="archive.pending") and all(.kind!="archive.confirmed")' "$j" >/dev/null && ran_case || fail 'lost archive acknowledgement not pending'
for other in "$(jq -c '.round_archive.principal="other"' <<<"$prof")" "$(mem_profile "$port")"; do
  rc=0; chat_archive "$other" --continue "$j" --message 'must not reach model' || rc=$?
  [ "$rc" = 2 ] && ran_case || fail 'changed or removed archive grant allowed'
done
chat_archive "$prof" --recover "$j" && chat_archive "$prof" --recover "$j" && chat_archive "$prof" --continue "$j" --message 'question two' || fail 'archive replay/continuation'
jq -se 'length==3 and .[0]==.[1] and .[2].epoch_seq==1 and all(.acl=={principal:"reader",authorized_scopes:[],allow_shared:false} and .visibility_scope=="confined" and .acl_principals==["reader"] and (.turns|length)==2 and (.provenance_refs|length)==1 and (has("raw_wire_uri")|not))' "$T/held" >/dev/null && ran_case || fail 'archive replay changed scope, payload or count'
jq -se '[.[]|select(.kind=="archive.confirmed")|.j]==["0","1"]' "$j" >/dev/null && [ ! -e "$T/bo/3.json" ] && ran_case || fail 'archive recovery repeated inference or acknowledgement'
# Forward handoff: preserve an unbound signed conversation. The new archive
# must start at the marker, not at the first delivery in the chat journal.
docmock '{"replies":["old answer","new answer"],"memory":{"token":"mt","records":[],"epoch_receipts":[null]}}'
j="$T/pre-grant"
chat_archive "$(mem_profile "$port")" 'old question' || fail 'pre-grant conversation'
cp "$j" "$T/prior"; cp "$j.sig" "$T/prior.sig"
head_id=$(jq -er .head "$j.sig")
forward=$(mem_profile "$port" | jq -c --arg h "$head_id" '.story_paths=[] | .round_archive={bank:"b1",agent_id:"a",principal:"reader",session_id:("forward-"+$h)}')
bind_chat() { wenv archive "$1" timeout 60 .lake/build/bin/lung-agent "${@:2}" >"$T/out1" 2>&1; }
rc=0; bind_chat "$forward" --no-sig archive-bind "$j" "$head_id" || rc=$?
[ "$rc" = 2 ] && cmp "$j" "$T/prior" && ran_case || fail 'unsigned handoff allowed'
rc=0; bind_chat "$(jq -c '.round_archive.session_id="forward-stale"' <<<"$forward")" archive-bind "$j" stale || rc=$?
[ "$rc" = 2 ] && cmp "$j" "$T/prior" && cmp "$j.sig" "$T/prior.sig" && ran_case || fail 'stale handoff altered journal'
printf 'partial' >> "$j"
rc=0; bind_chat "$forward" archive-bind "$j" "$head_id" || rc=$?
[ "$rc" = 2 ] && [ "$(tail -c 7 "$j")" = partial ] && cmp "$j.sig" "$T/prior.sig" && ran_case || fail 'handoff repaired torn history'
cp "$T/prior" "$j"
bind_chat "$forward" archive-bind "$j" "$head_id" && [ "$(recs "$j" archive.binding)" = 1 ] && [ ! -e "$T/held" ] && [ ! -e "$T/bo/2.json" ] && ran_case || fail 'handoff did not bind offline'
rc=0; bind_chat "$forward" archive-bind "$j" "$head_id" || rc=$?
[ "$rc" = 2 ] && [ "$(recs "$j" archive.binding)" = 1 ] && ran_case || fail 'repeated handoff'
chat_archive "$forward" --continue "$j" --message 'new question' || fail 'adopted continuation'
cmp -n "$(wc -c < "$T/prior")" "$T/prior" "$j" && bind_chat "$forward" verify-journal "$j" && ran_case || fail 'history or signature changed'
jq -e '.messages | tostring | contains("old answer")' "$T/bo/2.json" >/dev/null && ran_case || fail 'prior context lost'
jq -se --arg id "forward-$head_id" 'length==1 and .[0].session_id==$id and .[0].epoch_seq==0 and [.[0].turns[].content]==["new question","new answer"]' "$T/held" >/dev/null && ran_case || fail 'prior history exported or new round missing'
# A 200 with a different visibility is not a receipt for this round.
docmock '{"replies":["answer"],"memory":{"token":"mt","epoch_receipts":[{"outcome":"created","readback":true,"acl_principals":["reader"],"bank_id":"b1","agent_id":"a","session_id":"s","epoch_seq":0,"standing":"active","visibility_scope":"shared","skeletal_text":"[user#0] question\n[assistant#1] answer"}]}}'
prof=$(mem_profile "$port" | jq -c '.round_archive={bank:"b1",agent_id:"a",session_id:"s",principal:"reader"}')
j="$T/chat-wrong-receipt"
chat_archive "$prof" question && chat_archive "$prof" --recover "$j" || fail 'wrong receipt altered chat outcome'
jq -se 'any(.kind=="archive.refused") and all(.kind!="archive.confirmed")' "$j" >/dev/null && [ "$(wc -l < "$T/held")" = 1 ] && ran_case || fail 'foreign receipt confirmed or retried'
# Storage alone, or readback as another principal, cannot confirm an exchange.
for patch in '{}' '{"readback":true,"acl_principals":["other"]}'; do
  docmock "$(jq -cn --argjson patch "$patch" '{replies:["answer"],memory:{token:"mt",epoch_receipts:[({outcome:"created",bank_id:"b1",agent_id:"a",session_id:"s",epoch_seq:0,standing:"active",visibility_scope:"confined",acl_principals:["reader"],skeletal_text:"[user#0] question\n[assistant#1] answer"}+$patch)]}}')"
  j="$(mktemp -d "$T/reader.XXXXXXXX")/journal"
  prof=$(mem_profile "$port" | jq -c '.round_archive={bank:"b1",agent_id:"a",session_id:"s",principal:"reader"}')
  chat_archive "$prof" question && jq -se 'any(.kind=="archive.refused") and all(.kind!="archive.confirmed")' "$j" >/dev/null && ran_case || fail 'unreadable archive confirmed'
done
# Two sessions on one narrative bank. A stale update must not overwrite the
# earlier observation. Only the explicitly reconciled revision may follow it.
docmock '{"memory":{"token":"mt","docs":[{"bank":"b1","path":"trip","content":"bags"},{"bank":"b1","path":"repair","content":"noon"}]},"replies":[
  {"tool_calls":[{"name":"doc_write","arguments":{"bank":"b1","path":"trip","expected_version":1,"author":"not-the-writer","content":"departure possible"}}]},"first",
  {"tool_calls":[{"name":"doc_write","arguments":{"bank":"b1","path":"trip","content":"blind"}}]},
  {"tool_calls":[{"name":"doc_write","arguments":{"bank":"b1","path":"repair","expected_version":1,"content":"cancelled"}}]},
  {"tool_calls":[{"name":"doc_write","arguments":{"bank":"b1","path":"trip","expected_version":1,"content":"stale"}}]},
  {"tool_calls":[{"name":"doc_read","arguments":{"bank":"b1","path":"trip"}}]},
  {"tool_calls":[{"name":"doc_write","arguments":{"bank":"b1","path":"trip","expected_version":2,"content":"bags for donation; postponed"}}]},"second","resumed"]}'
story=$(mem_profile "$port" | jq -c '.dynamic_docs=["trip","repair"] | .story_paths=["trip"] | .round_archive={bank:"b1",agent_id:"one",session_id:"a",principal:"family"}')
j="$T/first-story"; chat_archive "$story" first || fail 'first story writer'
j="$T/second-story"; chat_archive "$(jq -c '.round_archive.session_id="b"' <<<"$story")" second || fail 'second story writer'
j="$T/first-story"; rc=0; chat_archive "$(jq -c 'del(.story_paths)' <<<"$story")" --continue "$j" --message bypass || rc=$?
[ "$rc" = 2 ] && ran_case || fail 'removing story scope reopened the journal'
chat_archive "$story" --continue "$j" --message resume || fail 'story continuation'
[ "$(count '^memory doc_put b1$')" = 3 ] && [ "$(count '^doc_held b1 trip ' )" = 2 ] && ran_case || fail 'blind, foreign or stale update committed'
jq -e '.messages[-1].content | contains("doc_write conflict: expected 1, got 2")' "$T/bo/6.json" >/dev/null && ran_case || fail 'native conflict lost revisions'
jq -e '.messages[-1].content | contains("departure possible") and contains("author=one")' "$T/bo/7.json" >/dev/null && ran_case || fail 'reread lost attribution'
jq -e '[.messages[].content|strings]|join(" ")|contains("bags for donation; postponed") and contains("noon")' "$T/bo/9.json" >/dev/null && ran_case || fail 'resumed conversation lost a story'
# Stop a story writer after intent, before POST. Neither changing nor dropping
# the grant can replay that intent. The original grant sends it exactly once.
nb=$(awk '/"kind":"doc.write"/{exit} /"k":"ev"/{c++} END{print c+0}' "$j")
docmock '{"memory":{"token":"mt","docs":[{"bank":"b1","path":"trip","content":"bags"},{"bank":"b1","path":"repair","content":"noon"}]},"replies":[{"tool_calls":[{"name":"doc_write","arguments":{"bank":"b1","path":"trip","expected_version":1,"content":"departure possible"}}]}]}'
story=$(jq -c --arg url "http://127.0.0.1:$port/memory" '.memory_url=$url' <<<"$story")
j="$T/interrupted-story"
chat_archive "$story" --test-crash-after $((nb + 1)) first && fail 'story interruption missing'
[ "$(recs "$j" doc.write)" = 1 ] && [ "$(count '^memory doc_put')" = 0 ] && ran_case || fail 'story not interrupted before write'
for other in "$(jq -c '.story_paths=[]' <<<"$story")" "$(jq -c 'del(.story_paths)' <<<"$story")"; do
  rc=0; chat_archive "$other" --recover "$j" || rc=$?
  [ "$rc" = 2 ] && [ "$(count '^memory doc_put')" = 0 ] && ran_case || fail 'grant change allowed replay'
done
chat_archive "$story" --recover "$j" || :
chat_archive "$story" --recover "$j" || :
[ "$(count '^memory doc_put')" = 1 ] && [ "$(recs "$j" doc.written)" = 1 ] && ran_case || fail 'story recovery lost or repeated write'
# A confirmed experience, a voluntary revision, then an explicit rereading
# that changes nothing. The reflection is not a new lived conversation.
docmock '{"memory":{"token":"mt","docs":[{"bank":"b1","path":"story","content":"original"}],
  "epoch_receipts":[{"outcome":"created","readback":true,"acl_principals":["reader"],"bank_id":"b1","agent_id":"a","session_id":"s","epoch_seq":0,"standing":"active","visibility_scope":"confined","skeletal_text":"[user#0] question\n[assistant#1] answer"}],
  "epoch_read":{"acl":{"principal":"reader","authorized_scopes":[],"allow_shared":false},"reply":{"outcome":"found","epoch":{
    "bank_id":"b1","agent_id":"a","session_id":"s","epoch_seq":0,"standing":"active","visibility_scope":"confined","acl_principals":["reader"],
    "provenance_refs":[{"source_key":"e3052f2cb29d25a7e6448903ec1bf35e366fcead903087808b67e3016284beaa"}],"skeletal_text":"[user#0] question\n[assistant#1] answer"}}}},
  "replies":["answer",{"tool_calls":[{"name":"doc_write","arguments":{"bank":"b1","path":"story","expected_version":1,"content":"reconsidered"}}]},"done","nothing to change"]}'
j="$T/lived"
prof=$(mem_profile "$port" | jq -c '.dynamic_docs=["story"] | .story_paths=["story"] | .round_archive={bank:"b1",agent_id:"a",session_id:"s",principal:"reader"}')
chat_archive "$prof" question || fail 'initial lived turn'
reflect() { wenv reflect "$1" LUNG_MCP_SERVERS=invalid LUNG_JOURNAL="$j" timeout 60 .lake/build/bin/lung-agent reflect "${@:2}" >"$T/out2" 2>&1; }
rc=0; reflect "$(jq -c '.round_archive.principal="other"' <<<"$prof")" "$j" || rc=$?
[ "$rc" = 2 ] && [ "$(count '^memory epoch_get')" = 0 ] && ran_case || fail 'wrong audience reached archive'
cp "$j" "$T/torn"; cp "$j.sig" "$T/torn.sig"; printf partial >> "$T/torn"
rc=0; reflect "$prof" "$T/torn" || rc=$?
[ "$rc" = 2 ] && [ "$(tail -c 7 "$T/torn")" = partial ] && [ "$(count '^memory epoch_get')" = 0 ] && ran_case || fail 'torn source was used or repaired'
first="$j.reflection.$(wc -l < "$j")"
reflect "$prof" "$j" && [ "$(recs "$first" doc.written)" = 1 ] && ran_case || fail 'no confirmed story revision'
[ "$(toolnames "$T/bo/2.json")" = 'doc_read,doc_write,doc_list' ] && ran_case || fail 'wrong private reflection tools'
jq -e '.tools[] | select(.function.name=="doc_read") | .function.parameters.properties | .offset.minimum==1 and .limit.minimum==1' "$T/bo/2.json" >/dev/null && ran_case || fail 'model cannot request a historical passage'
reflect "$prof" "$j" && [ ! -e "$T/bo/4.json" ] && ran_case || fail 'idle beat repeated inference'
rc=0; reflect "$prof" "$first" || rc=$?
[ "$rc" = 2 ] && [ ! -e "$T/bo/4.json" ] && ran_case || fail 'recursive reflection'
reflect "$prof" "$j" --revisit 0 && jq -e '.messages|tostring|contains("reconsidered")' "$T/bo/4.json" >/dev/null && ran_case || fail 'retrospective did not see current account'
[ "$(count '^memory epoch_put')" = 1 ] && [ "$(count '^memory doc_put')" = 1 ] && [ "$(count '^memory epoch_get')" = 2 ] && ran_case || fail 'reflection duplicated experience or compelled a write'
rc=0; reflect "$prof" "$j" --prior 0 || rc=$?
[ "$rc" = 2 ] && [ ! -e "$T/bo/5.json" ] && ran_case || fail 'fresh archive treated as adopted'
# One identity, independent signed conversations. Prior 0 and forward epoch 0
# have distinct sources. Neither the transcript nor any other conversation is exported.
docmock '{"memory":{"token":"mt","records":[],"docs":[{"bank":"b1","path":"story","content":"current account"},
  {"bank":"b1","path":"self/origin_session.md","content":"FOUNDING_EXCHANGE"}]},
  "replies":["old spring answer","old autumn answer",{"tool_calls":[{"name":"doc_list","arguments":{"bank":"b1","prefix":"self/"}}]},
    {"tool_calls":[{"name":"doc_read","arguments":{"bank":"b1","path":"self/origin_session.md","version":1}}]},"reflection one","reflection two"]}'
for season in spring autumn; do
  j="$T/$season"
  chat_archive "$(mem_profile "$port")" "$season participant" || fail 'historical chat'
  cp "$j" "$j.before"
  head_id=$(jq -er .head "$j.sig")
  forward=$(mem_profile "$port" | jq -c --arg h "$head_id" '.dynamic_docs=["story"] | .story_paths=[] | .round_archive={bank:"b1",agent_id:"a",principal:"reader",session_id:("forward-"+$h)}')
  bind_chat "$forward" archive-bind "$j" "$head_id" || fail 'historical adoption'
  printf '%s' "$forward" >"$j.profile"
done
for season in spring autumn; do
  j="$T/$season"; forward=$(<"$j.profile")
  if [ "$season" = spring ]; then other=autumn; n=3; else other=spring; n=6; fi
  for denied in "$(jq -c '.round_archive.agent_id="other"' <<<"$forward")" "$(<"$T/$other.profile")"; do
    rc=0; reflect "$denied" "$j" --prior 0 || rc=$?
    [ "$rc" = 2 ] && [ ! -e "$T/bo/$n.json" ] && ran_case || fail 'different identity or history reached inference'
  done
  rc=0; reflect "$forward" "$j" --revisit 0 || rc=$?
  [ "$rc" = 2 ] && [ ! -e "$T/bo/$n.json" ] && ran_case || fail 'prior turn mistaken for epoch'
  reflect "$forward" "$j" --prior 0 || fail 'prior reflection refused'
  jq -e --arg s "$season" --arg o "$other" '.messages|tostring|contains($s+" participant") and contains("old "+$s+" answer") and contains("prior_turn") and contains("current account") and (contains($o)|not)' "$T/bo/$n.json" >/dev/null && ran_case || fail 'wrong prior evidence'
  cmp -n "$(wc -c < "$j.before")" "$j.before" "$j" && bind_chat "$forward" verify-journal "$j" && [ "$(recs "$j" reflection.prior)" = 1 ] && [ "$(recs "$j" reflection.started)" = 0 ] && ran_case || fail 'changed history or claimed a forward epoch'
done
jq -se 'map(.messages|tostring) | (.[0]|contains("self/origin_session.md")|not) and (.[1]|contains("self/origin_session.md")) and (.[1]|contains("FOUNDING_EXCHANGE")|not) and (.[2]|contains("FOUNDING_EXCHANGE")) and (.[3]|contains("FOUNDING_EXCHANGE")|not)' "$T/bo/"{3,4,5,6}.json >/dev/null && ran_case || fail 'historical document not discovered and read on demand'
[ "$(count '^memory epoch_')" = 0 ] && [ "$(count '^memory doc_put')" = 0 ] && ran_case || fail 'historical reflection contacted archive or wrote documents'
# A burst is one opportunity to reflect, including every confirmed exchange.
docmock "$(python3 - <<'PY'
import hashlib,json
receipts=[]; replies=[]
for n,q in enumerate(['EARLY','LATER']):
    src=json.dumps(['b1','a','s',str(n),q,'ack'],separators=(',',':')).encode()
    epoch=dict(bank_id='b1',agent_id='a',session_id='s',epoch_seq=n,standing='active',visibility_scope='confined',acl_principals=['reader'],provenance_refs=[dict(source_key=hashlib.sha256(src).hexdigest())],skeletal_text=f'[user#0] {q}\n[assistant#1] ack')
    receipts.append(dict(epoch,outcome='created',readback=True)); replies.append(dict(outcome='found',epoch=epoch))
print(json.dumps(dict(memory=dict(token='mt',docs=[dict(bank='b1',path='story',content='now')],epoch_receipts=receipts,epoch_read=dict(acl=dict(principal='reader',authorized_scopes=[],allow_shared=False),reply=replies)),replies=['ack','ack','considered','reread'])))
PY
)"
j="$T/burst"
prof=$(mem_profile "$port" | jq -c '.dynamic_docs=["story"] | .story_paths=[] | .round_archive={bank:"b1",agent_id:"a",session_id:"s",principal:"reader"}')
chat_archive "$prof" EARLY && chat_archive "$prof" --continue "$j" --message LATER && reflect "$prof" "$j" || fail 'burst reflection failed'
jq -e '.messages|tostring|contains("EARLY") and contains("LATER")' "$T/bo/3.json" >/dev/null && [ "$(recs "$j" reflection.started)" = 1 ] && ran_case || fail 'burst lost a turn or split the reservation'
reflect "$prof" "$j" && [ ! -e "$T/bo/4.json" ] && [ "$(count '^memory epoch_get')" = 2 ] && ran_case || fail 'burst repeated on idle wake'
reflect "$prof" "$j" --revisit 1 && jq -e '.messages|tostring|contains("LATER") and (contains("EARLY")|not)' "$T/bo/4.json" >/dev/null && ran_case || fail 'explicit revisit widened'
# The same private reader for ambient and explicit recall. Model arguments
# cannot select another agent or widen the ACL; legacy profiles stay unchanged.
for scope in ordinary private; do
  docmock '{"memory":{"token":"mt","records":[],"capture_probes":true},"replies":["hi",{"tool_calls":[{"name":"memory_probe","arguments":{"query":"explicit","agent_id":"other","acl":{"principal":"other","allow_shared":true}}}]},"done"]}'
  j="$T/probe-$scope"
  prof=$(mem_profile "$port" | jq -c '.story_paths=[] | .round_archive={bank:"b1",agent_id:"a",session_id:"s",principal:"reader"}')
  if [ "$scope" = private ]; then prof=$(jq -c '.memory_tools=["search","probe_private"]' <<<"$prof"); fi
  chat_archive "$prof" hello && chat_archive "$prof" --continue "$j" --message ambient || fail 'probe chat failed'
  jq -se '[.[].query]==["ambient","explicit"]' "$T/held" >/dev/null || fail 'missing probe'
  if [ "$scope" = private ]; then
    jq -se '[.[].engine]==["A","B"] and all(.bank=="b1" and .agent_id=="a" and (has("session_id")|not) and .acl=={principal:"reader",allow_shared:false,authorized_scopes:[]})' "$T/held" >/dev/null && ran_case || fail 'wrong probe reader'
    grep -Fq ARCHIVED_ambient "$T/bo/2.json" && grep -Fq ARCHIVED_explicit "$T/bo/3.json" && ran_case || fail 'private evidence missing from model requests'
  else
    jq -se 'all((has("agent_id") or has("acl"))|not)' "$T/held" >/dev/null && ran_case || fail 'private probe without grant'
  fi
done
# One mandatory effective procedure, never an ordinary unbound head or a second cached instruction.
digest=$(printf 'CHECK-UNITS' | sha256sum | cut -d' ' -f1)
assignment='["b1","base","estimate",1,8]'
fixture=$(jq -cn --arg h "$digest" '{memory:{token:"mt",substitute_doc:{bank:"b1",path:"estimate",version:1,content:"CHECK-UNITS",content_hash:$h,updated_at:"today",truncated:false},procedure:{local_rev:1,parent:["base","estimate",1,8,12,$h]}},replies:["answer"]}')
docmock "$fixture"
proc_run() { wenv specialist "$(mem_profile "$port")" LUNG_REQUIRED_SKILL="$assignment" LUNG_JOURNAL="$T/assigned" LUNG_NO_PYTHON=1 timeout 60 .lake/build/bin/lung-agent chat estimate >"$T/out1" 2>&1; }
proc_run && jq -e '[.messages[] | select(.role=="system") | .content | split("CHECK-UNITS") | length]==[2]' "$T/bo/1.json" >/dev/null && [ "$(recs "$T/assigned" procedure.selected)" = 1 ] && ran_case || fail 'effective procedure missing or duplicated'
rc=0; wenv specialist "$(mem_profile "$port")" LUNG_NO_PYTHON=1 timeout 60 .lake/build/bin/lung-agent chat --continue "$T/assigned" --message again >"$T/out2" 2>&1 || rc=$?
[ "$rc" != 0 ] && [ ! -e "$T/bo/2.json" ] && ran_case || fail 'cached specialist resumed without authority'
for change in 'del(.memory.procedure)' '.memory.procedure.parent[2]=2' '.memory.procedure.parent[3]=9' '.memory.substitute_doc.content="changed"' '.memory.substitute_doc.truncated=true' '.memory.procedure.local_rev=3'; do
  docmock "$(jq -c "$change" <<<"$fixture")"
  rc=0; proc_run || rc=$?
  [ "$rc" = 2 ] && [ ! -e "$T/bo/1.json" ] && ran_case || fail 'invalid assignment reached inference'
done
ran_done test_core_recover
echo "core recovery: a crash before the call, a crash with a tool turn held, and a finished run all recover by replay; in-flight work is settled as interrupted and never re-run; the memory recall is journaled before the call, never asked again by a recovery, one fixed line when the provider is down, the run's typed outcome is retained after it ends (intent journaled before the post, resent once by a recovery, never doubled, a failure never fails the run), and off is today: ok"
