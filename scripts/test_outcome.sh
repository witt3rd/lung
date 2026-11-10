#!/usr/bin/env bash
# Offline test (mock model, the real jail) of the typed-outcome contract (LungSpec.Outcome, docs/decisions/0020-typed-outcomes.md), behind LUNG_OUTCOMES=1: a run ends in exactly one typed outcome, recorded in its
# journal and reported in words; `finish` ends it; a bad finish is refused and the model tries again; the FINAL call (the budget end) KEEPS its tools, so the last edit can be made, and a final reply with no
# valid finish is wrapped as blocked(budget) by the harness: nothing ends as an untyped paragraph. Off (no LUNG_OUTCOMES) nothing changes. `lung-agent --recover` reads the outcome and does not resume,
# and `lung-agent outcome JOURNAL` prints it as ONE JSON line (the pool's only source for an item's outcome: never the report text); a journal with no outcome record says {"outcome":"none"}.
export LC_ALL=C
set -euo pipefail
cd "$(dirname "$0")/.."
. scripts/lib-ran.sh
source scripts/mock-serve.sh
srv=
stopmock() { [ -z "$srv" ] || kill "$srv" 2>/dev/null || true; }
T=$(mktemp -d); trap 'stopmock; rm -rf "$T"' EXIT
fail() { echo "tier1: outcome: $1" >&2; cut -c1-300 "$T/out" >&2; exit 1; }
jstr() { python3 -c 'import json,sys; print(json.dumps(sys.argv[1]))' "$1"; }
py() { printf '{"name":"python","arguments":{"code":%s}}' "$(jstr "$1")"; }
fin() { printf '{"name":"finish","arguments":%s}' "$1"; }
reply() { local s=""; for c in "$@"; do s="${s:+$s,}$c"; done; printf '{"tool_calls":[%s]}' "$s"; }
BIG=$(python3 -c 'print("Fix it. " + "padding " * 4000)')        # a prompt whose cost dwarfs the rest: the first call spends a small budget to zero, so the next is the FINAL call (the grace call)
run() {  # run NAME REPLIES-JSON [ENV...]: a jailed coder on the mock; the exit code is in $T/rc
  local name=$1 R=$2; shift 2
  stopmock; rm -rf "$T/work-$name"; mkdir -p "$T/work-$name/scripts" "$T/work-$name/docs"
  rm -rf "$T/bodies-$name"; mkdir -p "$T/bodies-$name"
  MOCK_BODIES="$T/bodies-$name" MOCK_LOG="$T/mock-$name.log" mock_serve "$R"
  rc=0; env LUNG_HOME="$T/home" LUNG_BASE_URL="http://127.0.0.1:$port/v1" LUNG_MODEL=mock LUNG_API_KEY=x LUNG_CALLS_PER_HOUR=1000 \
    LUNG_JOURNAL="$T/j-$name" LUNG_WORKDIR="$T/work-$name" LUNG_PY_STATE="$T/state-$name" LUNG_JAIL_PROTECT=scripts "$@" \
    timeout 90 .lake/build/bin/lung-agent "${PROMPT:-Fix it.}" > "$T/out" 2>&1 || rc=$?
}
calls() { grep -c 'LLM call' "$T/out" || true; }
recs() { grep -c '"kind":"outcome"' "$T/j-$1" || true; }
# A: an edit, then finish(done) citing the edit's call: two model calls, one outcome record, the report is the outcome
run A "{\"replies\":[$(reply "$(py 'open("docs/ok.md","w").write("good")')"),$(reply "$(fin '{"outcome":"done","evidence":[{"call":"call_1_0"}]}')"),\"never\"]}" LUNG_OUTCOMES=1
[ "$(calls)" = 2 ] && grep -q "report from agent: \[done\]" "$T/out" && [ "$(recs A)" = 1 ] && [ -f "$T/work-A/docs/ok.md" ] && ran_case || fail "A: finish(done) did not end the run in one recorded outcome"
# B: a finish with nothing assumed is refused (bad arguments) and the run goes on; the valid one ends it
run B "{\"replies\":[$(reply "$(fin '{"outcome":"done_with_assumptions","assumptions":[]}')"),$(reply "$(fin '{"outcome":"done_with_assumptions","assumptions":["the values are out of scope"]}')"),\"never\"]}" LUNG_OUTCOMES=1
[ "$(calls)" = 2 ] && grep -q "report from agent: \[done with assumptions: the values are out of scope\]" "$T/out" && [ "$(recs B)" = 1 ] && ran_case || fail "B: a refused finish did not leave the run going, or the retry did not end it"
# C: a finish citing a call the run never made is refused by name; then blocked(missingInput) ends it
run C "{\"replies\":[$(reply "$(fin '{"outcome":"done","evidence":[{"call":"call_99"}]}')"),$(reply "$(fin '{"outcome":"blocked","kind":"missingInput","reason":"no such theorem"}')"),\"never\"]}" LUNG_OUTCOMES=1
[ "$(calls)" = 2 ] && grep -q "report from agent: \[blocked(missingInput): no such theorem\]" "$T/out" && [ "$(recs C)" = 1 ] && ran_case || fail "C: an unknown cited call was accepted, or blocked(missingInput) did not end the run"
# D: THE BUDGET END: the first call spends the allowance; the FINAL call keeps its tools: its edit runs, and its finish ends the run
PROMPT="$BIG" run D "{\"replies\":[$(reply "$(py 'open("docs/first.md","w").write("1")')"),$(reply "$(py 'open("docs/last.md","w").write("the last edit")')" "$(fin '{"outcome":"done_with_assumptions","assumptions":["I had one call left"]}')"),\"never\"]}" LUNG_OUTCOMES=1 LUNG_BUDGET=5000
[ "$(calls)" = 2 ] && [ -f "$T/work-D/docs/last.md" ] && grep -q "report from agent: \[done with assumptions: I had one call left\]" "$T/out" && [ "$(recs D)" = 1 ] \
  && ran_case || fail "D: the final call did not keep the edit tool, or its finish did not end the run"
# D2: THE FINAL CALL KEEPS THE REQUEST'S SHAPE AND PREFIX (read from what the provider was shown): the same tools, no tool_choice (neither call has one), the earlier request's messages are a byte-identical prefix of the final request's, and the
# only addition after the history is ONE closing user message (the tail notice), so the provider's cache extends instead of breaking (the observed forced final call: 71.5k prompt, 0 cached)
python3 - "$T/bodies-D/1.json" "$T/bodies-D/2.json" <<'PY' && ran_case || fail "D2: the final call's request does not keep the previous request's tools and prefix"
import json, sys
a, b = (json.load(open(p)) for p in sys.argv[1:3])
ma, mb = a["messages"], b["messages"]
assert a["tools"] == b["tools"], "the tools differ"
assert "tool_choice" not in a and "tool_choice" not in b, "a tool_choice was sent"
assert mb[:len(ma)] == ma, "the earlier messages are not a prefix of the final request's"
extra = mb[len(ma):]
assert len(extra) >= 2 and extra[-1]["role"] == "user" and "last call" in extra[-1]["content"], "the tail is not one closing user message"
assert all(m["role"] != "user" or m is extra[-1] for m in extra), "history gained a user message other than the tail"
PY
# E: the final call answers in words (no finish): the harness wraps it as blocked(budget), carrying the words
PROMPT="$BIG" run E "{\"replies\":[$(reply "$(py 'open("docs/first.md","w").write("1")')"),\"I ran out of calls before finishing\",\"never\"]}" LUNG_OUTCOMES=1 LUNG_BUDGET=5000
grep -q "report from agent: \[blocked(budget): the allowance was used and the final call made no valid finish; its last words: I ran out of calls before finishing\]" "$T/out" && [ "$(recs E)" = 1 ] \
  && ran_case || fail "E: a final call with no finish did not end as blocked(budget)"
# F: the final call makes an edit but no finish: the edit stands (the tools were kept) and the end is blocked(budget)
PROMPT="$BIG" run F "{\"replies\":[$(reply "$(py 'open("docs/first.md","w").write("1")')"),$(reply "$(py 'open("docs/late.md","w").write("late")')"),\"never\"]}" LUNG_OUTCOMES=1 LUNG_BUDGET=5000
[ -f "$T/work-F/docs/late.md" ] && [ "$(calls)" = 2 ] && grep -q "report from agent: \[blocked(budget)" "$T/out" && [ "$(recs F)" = 1 ] && ran_case || fail "F: a final call's edit without a finish was lost, or did not end as blocked(budget)"
# G: OFF (no LUNG_OUTCOMES): the final call has no tools, nothing is recorded, the report is the model's own words, finish is no tool
PROMPT="$BIG" run G "{\"replies\":[$(reply "$(py 'open("docs/first.md","w").write("1")')"),\"the final words\",\"never\"]}" LUNG_BUDGET=5000
grep -q "report from agent: the final words" "$T/out" && [ "$(recs G)" = 0 ] && ran_case || fail "G: with the contract off the run did not end as it always did"
run G2 "{\"replies\":[$(reply "$(fin '{"outcome":"done"}')"),\"after the unknown tool\",\"never\"]}"
grep -q "report from agent: after the unknown tool" "$T/out" && [ "$(recs G2)" = 0 ] && ran_case || fail "G2: with the contract off, finish is a tool that exists"
# I: the final call's tool runs under the SAME per-call timeout as any call (LUNG_PY_TIMEOUT_MS, a value), not a longer one: a 30 s sleep on the final call is killed at 2 s
PROMPT="$BIG" run I "{\"replies\":[$(reply "$(py 'open("docs/first.md","w").write("1")')"),$(reply "$(py 'import time
time.sleep(30)')"),\"never\"]}" LUNG_OUTCOMES=1 LUNG_BUDGET=5000 LUNG_PY_TIMEOUT_MS=2000
grep -q "the strike ran longer than 2s and was killed" "$T/j-I" && grep -q "report from agent: \[blocked(budget)" "$T/out" && ran_case || fail "I: the final call's tool did not run under the per-call timeout"
# J: NO CAPS: a 100000-character reason is stored whole in the journal and reported whole
BIGREASON=$(python3 -c 'print("r" * 100000, end="")')
run J "{\"replies\":[$(reply "$(fin "{\"outcome\":\"blocked\",\"kind\":\"missingInput\",\"reason\":\"$BIGREASON\"}")"),\"never\"]}" LUNG_OUTCOMES=1
longest_r() { python3 -c 'import re,sys; print(max((len(m) for m in re.findall(r"r{1000,}", open(sys.argv[1]).read())), default=0))' "$1"; }
[ "$(longest_r "$T/j-J")" -ge 100000 ] && [ "$(longest_r "$T/out")" -ge 100000 ] && [ "$(recs J)" = 1 ] && ran_case || fail "J: a long reason was cut"
# H: --recover reads the outcome: it says the run ended, exits as the outcome says, and reaches no model
for pair in "A:0" "C:1"; do
  n=${pair%%:*}; want=${pair##*:}
  stopmock; MOCK_ARRIVE="$T/arrive-$n" mock_serve '{"replies":["a resumed run would have asked me"]}'
  rc=0; env LUNG_HOME="$T/home" LUNG_BASE_URL="http://127.0.0.1:$port/v1" LUNG_MODEL=mock LUNG_API_KEY=x LUNG_WORKDIR="$T/work-$n" LUNG_PY_STATE="$T/state-$n" timeout 60 .lake/build/bin/lung-agent --recover "$T/j-$n" > "$T/rec" 2>&1 || rc=$?
  [ "$rc" = "$want" ] && grep -q "already ended: \[" "$T/rec" && grep -q "It is not resumed; no model call was made." "$T/rec" && [ ! -e "$T/arrive-$n" ] && ran_case || { cat "$T/rec" >&2; fail "H: --recover of run $n (exit $rc, wanted $want) did not read its outcome without a model call"; }
done
# K: `lung-agent outcome JOURNAL` prints the run's typed end as one JSON line, the record's own fields (a caller reads `outcome` and `kind`): one test per tag, and `none` for a journal with no outcome record
outc() { LUNG_JOURNAL="$1" .lake/build/bin/lung-agent outcome "$1" 2>/dev/null; }
for pair in "A:done" "B:done_with_assumptions" "C:blocked:missingInput" "E:blocked:budget"; do
  n=${pair%%:*}; rest=${pair#*:}; want=${rest%%:*}; kind=; [ "$want" = "$rest" ] || kind=${rest#*:}
  j=$(outc "$T/j-$n"); rc=$?
  [ "$rc" = 0 ] && [ "$(jq -r .outcome <<<"$j")" = "$want" ] && { [ -z "$kind" ] || [ "$(jq -r .kind <<<"$j")" = "$kind" ]; } && ran_case \
    || fail "K: outcome of run $n is not the one JSON line $want${kind:+($kind)}: $j"
done
[ "$(outc "$T/j-G")" = '{"outcome":"none"}' ] && ran_case || fail "K: a journal with no outcome record (the contract off) did not print {\"outcome\":\"none\"}"
[ "$(outc "$T/nope.journal")" = '{"outcome":"none"}' ] && ran_case || fail "K: a missing journal did not print {\"outcome\":\"none\"}"
ran_done test_outcome
echo "typed outcomes (LUNG_OUTCOMES=1): finish ends a run in one recorded outcome; a bad finish is refused and retried; the final call keeps its edit tool; a final call with no finish is blocked(budget); off, nothing changes; --recover and outcome JOURNAL read the record, and a run with none says so: ok"
