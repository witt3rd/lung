#!/usr/bin/env bash
# Offline test (mock model, the real jail, no network, no paid call) of the SESSION DRIVER (decision 0030, `LungSpec.SessionRound`): under `--session` a task is
# one session of the agent's context, hibernated and resumed. `finish` records a ROUND END (a record of `Session.roundKind`, the same payload an outcome has) and ends
# THIS PROCESS's round; the RUN END is the harness's (`lung-agent close JOURNAL OUTCOME-JSON`, which appends `Outcome.record` to a journal at a round end);
# `lung-agent --continue JOURNAL --message TEXT` wakes the session by replaying its journal and appends the message as ONE follow-up event on the SAME history (the
# first request's messages are a byte-identical PREFIX of the second's: what the mock provider was shown is compared). A journal at a run end is refused, and calls no
# model. Without `--session`, `finish` ends the run directly (scripts/test_outcome.sh pins that side).
export LC_ALL=C
set -euo pipefail
cd "$(dirname "$0")/.."
. .land/tool/lib/ran.sh
source scripts/mock-serve.sh
srv=
stopmock() { [ -z "$srv" ] || kill "$srv" 2>/dev/null || true; }
T=$(mktemp -d); trap 'stopmock; rm -rf "$T"' EXIT
fail() { echo "tier1: session: $1" >&2; cut -c1-400 "$T/out" >&2; exit 1; }
jstr() { python3 -c 'import json,sys; print(json.dumps(sys.argv[1]))' "$1"; }
py() { printf '{"name":"python","arguments":{"code":%s}}' "$(jstr "$1")"; }
fin() { printf '{"name":"finish","arguments":%s}' "$1"; }
reply() { local s=""; for c in "$@"; do s="${s:+$s,}$c"; done; printf '{"tool_calls":[%s]}' "$s"; }
calls() { if [ -f "$T/mock-$1.log" ]; then wc -l < "$T/mock-$1.log"; else echo 0; fi; }
rounds() { grep -c '"kind":"roundEnd"' "$T/j-$1" || true; }
runs() { grep -c '"kind":"outcome"' "$T/j-$1" || true; }
# A: ROUND 1 of a session: an edit, then finish(done). The round ends with a ROUND END (not a run end), the report is the outcome's words, and no run end is written.
rm -rf "$T/work-A"; mkdir -p "$T/work-A/scripts" "$T/work-A/docs"; rm -rf "$T/bodies-A"; mkdir -p "$T/bodies-A"
MOCK_BODIES="$T/bodies-A" MOCK_LOG="$T/mock-A.log" mock_serve "{\"replies\":[$(reply "$(py 'open("docs/one.md","w").write("one")')"),$(reply "$(fin '{"outcome":"done"}')"),\"never\"]}"
rc=0; env LUNG_HOME="$T/home" LUNG_BASE_URL="http://127.0.0.1:$port/v1" LUNG_MODEL=mock LUNG_API_KEY=x LUNG_CALLS_PER_HOUR=1000 \
  LUNG_JOURNAL="$T/j-A" LUNG_WORKDIR="$T/work-A" LUNG_PY_STATE="$T/state-A" LUNG_JAIL_PROTECT=scripts \
  timeout 90 .lake/build/bin/lung-agent --session "Fix it." > "$T/out" 2>&1 || rc=$?
[ "$rc" = 0 ] && [ "$(calls A)" = 2 ] && [ -f "$T/work-A/docs/one.md" ] && ran_case || fail "A: round 1 did not run (exit $rc, $(calls A) calls)"
[ "$(rounds A)" = 1 ] && ran_case || fail "A: round 1 did not record a round end"
[ "$(runs A)" = 0 ] && ran_case || fail "A: round 1 wrote the RUN's end (the round end is the agent's, the run end the harness's)"
grep -q "report from agent: \[done\]" "$T/out" && ran_case || fail "A: the round's report is not the outcome's words"
grep -q "\[session\] round ended: " "$T/out" && ran_case || fail "A: the round's end was not announced as a round end"
[ "$(env LUNG_HOME="$T/home" .lake/build/bin/lung-agent outcome "$T/j-A" 2>/dev/null)" = '{"outcome":"none"}' ] && ran_case || fail "A: a journal at a round end reported a run outcome"
# A2: --recover of a journal at a ROUND END is NOT refused (a run end is; a round end is resumable). It runs with the session's own settings, which is the
# limitation this item accepts and states (the profile is re-read from the environment: same host, same work tree, same switches).
rc=0; env LUNG_HOME="$T/home" LUNG_BASE_URL="http://127.0.0.1:$port/v1" LUNG_MODEL=mock LUNG_API_KEY=x LUNG_WORKDIR="$T/work-A" LUNG_PY_STATE="$T/state-A" \
  LUNG_JOURNAL="$T/j-A" timeout 60 .lake/build/bin/lung-agent --session --recover "$T/j-A" > "$T/rec" 2>&1 || rc=$?
[ "$rc" = 0 ] && grep -q "nothing in flight" "$T/rec" && ran_case || { cat "$T/rec" >&2; fail "A2: --recover of a round end was refused (exit $rc)"; }
! grep -q "already ended" "$T/rec" && ran_case || fail "A2: --recover treated a round end as the run's end"
# B: (the mock REQUIRES the credential, as a real provider does: a resumed round once sent an EMPTY key, a 401 no offline test could see) ROUND 2 continues the SAME session: `--continue` with a message replays the journal, appends the message as ONE follow-up event, and runs on. The mock sees the
# first round's request messages as a PREFIX of the second round's first request (byte for byte, decision 0002), and the second round's finish records another round end.
stopmock
MOCK_REQUIRE_KEY=x MOCK_BODIES="$T/bodies-B" MOCK_LOG="$T/mock-B.log" mock_serve "{\"replies\":[$(reply "$(py 'open("docs/two.md","w").write("two")')"),$(reply "$(fin '{"outcome":"done_with_assumptions","assumptions":["round two"]}')"),\"never\"]}"
rc=0; env LUNG_HOME="$T/home" LUNG_BASE_URL="http://127.0.0.1:$port/v1" LUNG_MODEL=mock LUNG_API_KEY=x LUNG_CALLS_PER_HOUR=1000 \
  LUNG_JOURNAL="$T/j-A" LUNG_WORKDIR="$T/work-A" LUNG_PY_STATE="$T/state-A" LUNG_JAIL_PROTECT=scripts \
  timeout 90 .lake/build/bin/lung-agent --session --continue "$T/j-A" --message "the review asked for two" > "$T/out" 2>&1 || rc=$?
[ "$rc" = 0 ] && [ "$(calls B)" = 2 ] && [ -f "$T/work-A/docs/two.md" ] && ran_case || fail "B: round 2 did not run (exit $rc, $(calls B) calls)"
[ "$(rounds A)" = 2 ] && ran_case || fail "B: round 2 did not record a second round end"
[ "$(runs A)" = 0 ] && ran_case || fail "B: round 2 wrote the run's end"
grep -q "report from agent: \[done with assumptions: round two\]" "$T/out" && ran_case || fail "B: round 2's report is not its outcome"
python3 - "$T/bodies-A/1.json" "$T/bodies-B/1.json" <<'PY' && ran_case || fail "B: the continuation did not keep the session (the earlier messages are not a prefix)"
import json, sys
a, b = (json.load(open(p)) for p in sys.argv[1:3])
ma, mb = a["messages"], b["messages"]
assert len(ma) >= 2, "the first round's request is one system message and the prompt"
assert mb[:len(ma)] == ma, "the earlier request's messages are not a byte-identical prefix of the continuation's"
assert a["tools"] == b["tools"], "the tools differ: the profile was re-read, not resumed"
extra = mb[len(ma):]
assert any(m.get("role") == "user" and "the review asked for two" in (m.get("content") or "") for m in extra), "the message is not in the continuation's history"
PY
# B2: the message was accepted EXACTLY ONCE: the journal holds one record that carries its intake id, and it is the event that admitted it
n_cont=$(grep -c '"src":"continue-' "$T/j-A" || true)
[ "$n_cont" = 1 ] && ran_case || fail "B2: the continuation's message was admitted $n_cont times (exactly once is the rule)"
# C: close: the harness appends the RUN END to a journal at a round end; `outcome JOURNAL` then reads it
rc=0; env LUNG_HOME="$T/home" .lake/build/bin/lung-agent close "$T/j-A" '{"outcome":"done_with_assumptions","assumptions":["two rounds"]}' > "$T/out" 2>&1 || rc=$?
[ "$rc" = 0 ] && grep -q "\[close\] .* ended the run: \[done with assumptions: two rounds\]" "$T/out" && ran_case || { cat "$T/out" >&2; fail "C: close did not append the run's end (exit $rc)"; }
[ "$(runs A)" = 1 ] && ran_case || fail "C: close did not write exactly one run end"
[ "$(env LUNG_HOME="$T/home" .lake/build/bin/lung-agent outcome "$T/j-A" 2>/dev/null | python3 -c 'import json,sys; print(json.load(sys.stdin)["outcome"])')" = "done_with_assumptions" ] && ran_case || fail "C: outcome JOURNAL does not read what close wrote"
# C1b: round-end JOURNAL reads the payload of the LAST ROUND END (LungSpec.SessionRound.roundOutcomeOf), not the run's end: the journal holds two round ends
# (round one `done`, round two `done_with_assumptions`) and one run end, and the reader answers round two's — which is how a harness decides an item from its
# last round under the session switch (lung-work's `sessions` key).
[ "$(env LUNG_HOME="$T/home" .lake/build/bin/lung-agent round-end "$T/j-A" 2>/dev/null)" = '{"assumptions":["round two"],"evidence":[],"outcome":"done_with_assumptions"}' ] && ran_case \
  || fail "round-end JOURNAL did not read the last round end's payload: $(env LUNG_HOME="$T/home" .lake/build/bin/lung-agent round-end "$T/j-A" 2>/dev/null)"
# ...and a journal that holds no round end says so, the defined state `outcome` names (`none`), on a journal that ended as a run (F)
[ "$(env LUNG_HOME="$T/home" .lake/build/bin/lung-agent round-end "$T/j-F" 2>/dev/null)" = '{"outcome":"none"}' ] && ran_case \
  || fail "round-end of a journal with no round end did not say none: $(env LUNG_HOME="$T/home" .lake/build/bin/lung-agent round-end "$T/j-F" 2>/dev/null)"
# C1c: chat-events JOURNAL [--after N]: the typed events of the session as JSON lines (LungSpec.ChatTrace), read from the two-message journal j-A (two rounds, closed).
# seq runs 1..n in order, every kind of the contract that a run makes appears (user, toolCall, toolResult, assistant or finish's turnEnd, usage), the first turn is 1 and the
# message of the second round opens turn 2; `--after N` is exactly the events after the Nth; two runs are byte-identical; a trailing PARTIAL line is ignored (a live journal);
# a corrupted chain prints nothing on standard output and exits 1.
CE() { env LUNG_HOME="$T/home" .lake/build/bin/lung-agent chat-events "$@"; }
chk() { [ "$1" = "$2" ]; }          # the expectation first: a planted wrong one must be reported as a failure below
CE "$T/j-A" > "$T/ce1" 2> "$T/ce1e" && CE "$T/j-A" > "$T/ce2" && cmp -s "$T/ce1" "$T/ce2" && [ ! -s "$T/ce1e" ] && ran_case || fail "C1c: chat-events failed or two runs differ"
n_ev=$(wc -l < "$T/ce1")
ce_py() { python3 - "$@" <<'PY'
import json, sys
f, mode = sys.argv[1], sys.argv[2]
ev = [json.loads(l) for l in open(f)]
keys = {"user": ["seq","turn","kind","text"], "thinking": ["seq","turn","kind","text","tokens"], "toolCall": ["seq","turn","kind","id","tool","input"],
        "toolResult": ["seq","turn","kind","id","ok","output","size","pointer"], "assistant": ["seq","turn","kind","text"],
        "usage": ["seq","turn","kind","promptTokens","cachedTokens","outputTokens","spentPico"], "turnEnd": ["seq","turn","kind","outcome","reason"], "refusal": ["seq","turn","kind","reason"]}
if mode == "seq":
    print(",".join(str(e["seq"]) for e in ev))
elif mode == "shape":
    for e in ev: assert list(e.keys()) == keys[e["kind"]], e
    ks = {e["kind"] for e in ev}
    assert {"user", "toolCall", "toolResult", "usage", "turnEnd"} <= ks, ks
    assert [e["kind"] for e in ev if e["turn"] == 1][0] == "user"
    assert [e["kind"] for e in ev if e["turn"] == 2][0] == "user"
    assert max(e["turn"] for e in ev) == 2
    assert [e["text"] for e in ev if e["kind"] == "user" and e["turn"] == 2] == ["the review asked for two"]
    assert [e["outcome"] for e in ev if e["kind"] == "turnEnd"] == ["answered", "answered"]
    print("ok")
PY
}
chk "$(seq -s, 1 "$n_ev")" "$(ce_py "$T/ce1" seq)" && [ "$n_ev" -ge 8 ] && ran_case || fail "C1c: seq is not 1..$n_ev in order"
chk ok "$(ce_py "$T/ce1" shape 2>&1)" && ran_case || fail "C1c: the events do not have the contract's kinds and key order: $(ce_py "$T/ce1" shape 2>&1 | tail -3)"
# the test can fail: a planted wrong expectation is reported
! chk "$(seq -s, 1 $((n_ev + 1)))" "$(ce_py "$T/ce1" seq)" && ran_case || fail "C1c: a planted wrong expectation was not reported"
CE "$T/j-A" --after 3 > "$T/ce3" && [ "$(tail -n +4 "$T/ce1")" = "$(cat "$T/ce3")" ] && [ "$(wc -l < "$T/ce3")" = "$((n_ev - 3))" ] && ran_case || fail "C1c: --after 3 is not the events after the third"
CE "$T/j-A" --after "$n_ev" > "$T/ce4" && [ ! -s "$T/ce4" ] && ran_case || fail "C1c: --after n (all seen) printed events"
# a live journal: the last record half written (no newline): the complete records' events, exit 0
cp "$T/j-A" "$T/j-live"; cp "$T/j-A.sig" "$T/j-live.sig"; printf '{"half":"a record being writ' >> "$T/j-live"
CE "$T/j-live" > "$T/ce5" 2> "$T/ce5e" && cmp -s "$T/ce1" "$T/ce5" && ran_case || fail "C1c: a trailing partial line changed the events or failed ($(cat "$T/ce5e"))"
# a corrupted chain: nothing on standard output, one line on standard error, exit 1
python3 - "$T/j-A" "$T/j-bad" <<'PY'
import sys
ls = open(sys.argv[1]).read().split("\n")
l = ls[3]; i = len(l) // 2
ls[3] = l[:i] + ("0" if l[i] != "0" else "1") + l[i+1:]
open(sys.argv[2], "w").write("\n".join(ls))
PY
rc=0; CE "$T/j-bad" > "$T/ce6" 2> "$T/ce6e" || rc=$?
[ "$rc" = 1 ] && [ ! -s "$T/ce6" ] && [ "$(wc -l < "$T/ce6e")" = 1 ] && ran_case || fail "C1c: a corrupted chain did not fail closed (exit $rc, out $(wc -c < "$T/ce6") bytes)"
rc=0; CE "$T/j-none" > "$T/ce7" 2> "$T/ce7e" || rc=$?
[ "$rc" = 1 ] && [ ! -s "$T/ce7" ] && [ "$(wc -l < "$T/ce7e")" = 1 ] && ran_case || fail "C1c: an absent journal did not fail closed (exit $rc)"
# C1d: THE REMINDER IS NOT THE USER, and the cost is the operator's prices. A session round whose first reply is plain text (no `finish`) gets the harness's ONE reminder, delivered on the commissioner's
# channel; chat-events reports it as a `notice` of the same turn (not a `user`), and the message of the next round is `user` turn 2. The `usage` lines carry `spentPico` as an exact decimal when
# LUNG_PRICE_IN / LUNG_PRICE_CACHED / LUNG_PRICE_OUT are set (dollars per million tokens: picodollars per token are the same numbers), `null` when they are not; a malformed price refuses (exit 1, nothing on standard output).
rm -rf "$T/work-N"; mkdir -p "$T/work-N/docs"; stopmock
MOCK_LOG="$T/mock-N.log" mock_serve "{\"replies\":[\"The work is complete.\",$(reply "$(fin '{"outcome":"done"}')"),$(reply "$(fin '{"outcome":"done"}')"),\"never\"]}"
rc=0; env LUNG_HOME="$T/home" LUNG_BASE_URL="http://127.0.0.1:$port/v1" LUNG_MODEL=mock LUNG_API_KEY=x LUNG_CALLS_PER_HOUR=1000 \
  LUNG_JOURNAL="$T/j-N" LUNG_WORKDIR="$T/work-N" LUNG_PY_STATE="$T/state-N" timeout 90 .lake/build/bin/lung-agent --session "Say hello." > "$T/out" 2>&1 || rc=$?
[ "$rc" = 0 ] && grep -q "one reminder is given" "$T/out" && [ "$(grep -c '"kind":"reminder"' "$T/j-N")" = 1 ] && ran_case || fail "C1d: the reminder run did not give its one reminder (exit $rc)"
rc=0; env LUNG_HOME="$T/home" LUNG_BASE_URL="http://127.0.0.1:$port/v1" LUNG_MODEL=mock LUNG_API_KEY=x LUNG_CALLS_PER_HOUR=1000 \
  LUNG_JOURNAL="$T/j-N" LUNG_WORKDIR="$T/work-N" LUNG_PY_STATE="$T/state-N" timeout 90 .lake/build/bin/lung-agent --session --continue "$T/j-N" --message "and again" > "$T/out" 2>&1 || rc=$?
[ "$rc" = 0 ] && ran_case || fail "C1d: the second round did not run (exit $rc)"
CE "$T/j-N" > "$T/cn0" && ran_case || fail "C1d: chat-events of the reminder journal failed"
cn_py() { python3 - "$@" <<'PY'
import json, sys
f, mode = sys.argv[1], sys.argv[2]
ev = [json.loads(l) for l in open(f)]
if mode == "turns":    # the kinds of the user-ish events, in order, with their turns
    print(";".join("%s%d" % (e["kind"], e["turn"]) for e in ev if e["kind"] in ("user", "notice")))
elif mode == "seq":
    print(",".join(str(e["seq"]) for e in ev))
elif mode == "notice":
    ns = [e for e in ev if e["kind"] == "notice"]
    assert len(ns) == 1 and list(ns[0].keys()) == ["seq", "turn", "kind", "text"], ns
    assert ns[0]["text"].startswith("[The run is not over until you call `finish`"), ns[0]
    assert [e["text"] for e in ev if e["kind"] == "user"] == ["Say hello.", "and again"]
    print("ok")
elif mode == "spent":   # every usage line carries a decimal string: the exact price of its own counts (in 2, cached 0.5, out 10 dollars per million tokens)
    us = [e for e in ev if e["kind"] == "usage"]
    assert us
    for e in us:
        want = (e["promptTokens"] - e["cachedTokens"]) * 2000000 + e["cachedTokens"] * 500000 + e["outputTokens"] * 10000000
        assert e["spentPico"] == str(want), (e, want)
    print("ok")
elif mode == "null":
    us = [e for e in ev if e["kind"] == "usage"]
    assert us and all(e["spentPico"] is None for e in us), us
    print("ok")
PY
}
chk "user1;notice1;user2" "$(cn_py "$T/cn0" turns)" && ran_case || fail "C1d: the turns are not user1;notice1;user2: $(cn_py "$T/cn0" turns)"
chk "$(seq -s, 1 "$(wc -l < "$T/cn0")")" "$(cn_py "$T/cn0" seq)" && ran_case || fail "C1d: seq is not 1..n with the notice counted"
chk ok "$(cn_py "$T/cn0" notice 2>&1)" && ran_case || fail "C1d: the notice is not the reminder, one, with the contract's keys: $(cn_py "$T/cn0" notice 2>&1 | tail -2)"
chk ok "$(cn_py "$T/cn0" null 2>&1)" && ran_case || fail "C1d: without prices a usage line is not null"
CEP() { env LUNG_PRICE_IN="${PIN-2}" LUNG_PRICE_CACHED="${PCA-0.5}" LUNG_PRICE_OUT="${POU-10}" LUNG_HOME="$T/home" .lake/build/bin/lung-agent chat-events "$@"; }
CEP "$T/j-N" > "$T/cn1" && chk ok "$(cn_py "$T/cn1" spent 2>&1)" && ran_case || fail "C1d: with prices a usage line is not the exact decimal price: $(cn_py "$T/cn1" spent 2>&1 | tail -2)"
# the test can fail: a price that is not the operator's ($3 in) is reported as a difference
PIN=3 CEP "$T/j-N" > "$T/cn2" && ! chk ok "$(cn_py "$T/cn2" spent 2>&1)" && ran_case || fail "C1d: a wrong price was not reported"
for bad in "x" "-1" "1.2.3" ""; do
  rc=0; PIN="$bad" CEP "$T/j-N" > "$T/cn3" 2> "$T/cn3e" || rc=$?
  [ "$rc" = 1 ] && [ ! -s "$T/cn3" ] && [ -s "$T/cn3e" ] && ran_case || fail "C1d: a malformed price '$bad' did not fail closed (exit $rc, out $(wc -c < "$T/cn3") bytes)"
done
# C2: close refuses a journal that already has a run end (and writes nothing)
rc=0; env LUNG_HOME="$T/home" .lake/build/bin/lung-agent close "$T/j-A" '{"outcome":"done"}' > "$T/out" 2>&1 || rc=$?
[ "$rc" = 1 ] && grep -q "already ended: \[done with assumptions: two rounds\]" "$T/out" && [ "$(runs A)" = 1 ] && ran_case || { cat "$T/out" >&2; fail "C2: close of a closed journal was not refused"; }
# C3: close refuses an outcome JSON that does not decode, and one the spec's reader refuses (a `blocked` with no reason)
rc=0; env LUNG_HOME="$T/home" .lake/build/bin/lung-agent close "$T/j-A" 'not json' > "$T/out" 2>&1 || rc=$?
[ "$rc" = 1 ] && grep -q "already ended" "$T/out" && ran_case || fail "C3: a bad outcome JSON on a closed journal was not refused"
rc=0; env LUNG_HOME="$T/home" .lake/build/bin/lung-agent close "$T/j-A" '{"outcome":"blocked"}' > "$T/out" 2>&1 || rc=$?
[ "$rc" = 1 ] && ran_case || fail "C3: an outcome JSON that does not decode was accepted"
# The third provider request must include both earlier rounds, not just journal records.
stopmock
MOCK_BODIES="$T/history" mock_serve '{"replies":["reply-one","reply-two","reply-three"]}'
chat_round() {
  env LUNG_HOME="$T/home" LUNG_BASE_URL="http://127.0.0.1:$port/v1" LUNG_MODEL=mock LUNG_API_KEY=x LUNG_WINDOW=100000 \
    LUNG_JOURNAL="$T/history.jnl" LUNG_WORKDIR="$T/work-N" LUNG_PY_STATE="$T/state-N" \
    timeout 30 .lake/build/bin/lung-agent chat "$@" > "$T/chat-out" 2>&1 || { cat "$T/chat-out" >&2; fail 'chat round'; }
}
chat_round prompt-one
chat_round --continue "$T/history.jnl" --message prompt-two
chat_round --continue "$T/history.jnl" --message prompt-three
python3 - "$T/history/3.json" <<'PY'
import json, sys
messages = json.load(open(sys.argv[1]))['messages']
assert [m['content'] for m in messages if m['role'] in ('user', 'assistant')] == [
    'prompt-one', 'reply-one', 'prompt-two', 'reply-two', 'prompt-three'], messages
PY
ran_case

# D: --continue on a CLOSED journal is refused, names the reason, and calls no model
stopmock
MOCK_ARRIVE="$T/arrive-D" MOCK_LOG="$T/mock-D.log" mock_serve '{"replies":["a continued run would have asked me"]}'
rc=0; env LUNG_HOME="$T/home" LUNG_BASE_URL="http://127.0.0.1:$port/v1" LUNG_MODEL=mock LUNG_API_KEY=x LUNG_WORKDIR="$T/work-A" LUNG_PY_STATE="$T/state-A" \
  LUNG_JOURNAL="$T/j-A" timeout 60 .lake/build/bin/lung-agent --session --continue "$T/j-A" --message "one more" > "$T/out" 2>&1 || rc=$?
[ "$rc" = 1 ] && grep -q "\[continue\] the session in .* has ended: \[done with assumptions: two rounds\]" "$T/out" && ran_case || { cat "$T/out" >&2; fail "D: --continue of a closed journal was not refused (exit $rc)"; }
grep -q "no model call was made" "$T/out" && ran_case || fail "D: the refusal does not say no model call was made"
[ ! -e "$T/arrive-D" ] && [ "$(calls D)" = 0 ] && ran_case || fail "D: --continue of a closed journal called the model"
# E: --continue on a journal with something in flight is refused (settling it is --recover's business)
rm -rf "$T/work-E"; mkdir -p "$T/work-E"; stopmock; MOCK_LOG="$T/mock-E.log" mock_serve '{"replies":["never"]}'
rc=0; env LUNG_HOME="$T/home" LUNG_BASE_URL="http://127.0.0.1:$port/v1" LUNG_MODEL=mock LUNG_API_KEY=x LUNG_CALLS_PER_HOUR=1000 LUNG_WORKDIR="$T/work-E" \
  LUNG_PY_STATE="$T/state-E" LUNG_JOURNAL="$T/j-E" timeout 60 .lake/build/bin/lung-agent --session --test-crash-after 1 "Compute." > "$T/out" 2>&1 || rc=$?
rc=0; env LUNG_HOME="$T/home" LUNG_BASE_URL="http://127.0.0.1:$port/v1" LUNG_MODEL=mock LUNG_API_KEY=x LUNG_WORKDIR="$T/work-E" LUNG_PY_STATE="$T/state-E" \
  LUNG_JOURNAL="$T/j-E" timeout 60 .lake/build/bin/lung-agent --session --continue "$T/j-E" --message "go on" > "$T/out" 2>&1 || rc=$?
[ "$rc" = 1 ] && grep -q "has a call in flight" "$T/out" && [ "$(calls E)" = 0 ] && ran_case || { cat "$T/out" >&2; fail "E: --continue of a journal with a call in flight was not refused"; }
# E1: replay a real journal prefix ending immediately after round two's input.
# Keep the original intact. The same pending call must be visible to both commands.
python3 - "$T/j-A" > "$T/j-prefix" <<'PY'
import json, sys
turn = 0
with open(sys.argv[1], 'rb') as src:
    for line in src:
        sys.stdout.buffer.write(line)
        if json.loads(line).get('e', {}).get('k') == 'deliver':
            turn += 1
            if turn == 2: break
    else: raise SystemExit('missing second delivery')
PY
prefix_session() {
  env LUNG_HOME="$T/home" LUNG_BASE_URL="http://127.0.0.1:$port/v1" LUNG_MODEL=mock LUNG_API_KEY=x \
    LUNG_WORKDIR="$T/work-E" LUNG_PY_STATE="$T/state-prefix" LUNG_JOURNAL="$T/j-prefix" \
    timeout 60 .lake/build/bin/lung-agent --no-sig --session "$@" > "$T/out" 2>&1
}
rc=0; prefix_session --continue "$T/j-prefix" --message "resume" || rc=$?
[ "$rc" = 1 ] && grep -q 'has a call in flight' "$T/out" && ran_case || fail 'E1: pending second round not refused'
prefix_session --recover "$T/j-prefix" && grep -q 'settled as interrupted' "$T/out" && ran_case || fail 'E1: pending second round not settled'
prefix_session --recover "$T/j-prefix" && grep -q 'nothing in flight' "$T/out" && [ "$(calls E)" = 0 ] && ran_case || fail 'E1: recovery repeated or called model'
# E2: --continue of a journal that never ran (no input event delivered, or no journal at all) is refused: there is no round to continue
rc=0; env LUNG_HOME="$T/home" LUNG_BASE_URL="http://127.0.0.1:$port/v1" LUNG_MODEL=mock LUNG_API_KEY=x LUNG_WORKDIR="$T/work-E" LUNG_PY_STATE="$T/state-E" \
  LUNG_JOURNAL="$T/j-nope" timeout 60 .lake/build/bin/lung-agent --session --continue "$T/j-nope" --message "go on" > "$T/out" 2>&1 || rc=$?
[ "$rc" = 1 ] && grep -q "holds no round yet" "$T/out" && [ "$(calls E)" = 0 ] && ran_case || { cat "$T/out" >&2; fail "E2: --continue of a journal that never ran was not refused"; }
# E3: recover E, then compare its signed continuation to a separate test-only
# prefix ending exactly at the durable wake, before the next delivery.
stopmock; mkdir -p "$T/wake-bodies"
MOCK_LOG="$T/mock-wake.log" MOCK_BODIES="$T/wake-bodies" mock_serve "{\"replies\":[$(reply "$(fin '{"outcome":"done"}')"),$(reply "$(fin '{"outcome":"done"}')")] }"
wake_session() {
  local j=$1; shift
  env LUNG_HOME="$T/home" LUNG_BASE_URL="http://127.0.0.1:$port/v1" LUNG_MODEL=mock LUNG_API_KEY=x \
    LUNG_WORKDIR="$T/work-E" LUNG_PY_STATE="$T/state-E" LUNG_JOURNAL="$j" \
    timeout 60 .lake/build/bin/lung-agent --session "$@" > "$T/out" 2>&1
}
wake_session "$T/j-E" --recover "$T/j-E" && [ "$(calls wake)" = 0 ] && ran_case || fail 'E3: recovery issued a call'
wake_session "$T/j-E" --continue "$T/j-E" --message 'resume once' && [ "$(calls wake)" = 1 ] && ran_case || fail 'E3: signed continuation failed'
python3 - "$T/j-E" > "$T/j-restart" <<'PY'
import json, sys
with open(sys.argv[1], 'rb') as src:
    for line in src:
        sys.stdout.buffer.write(line)
        if json.loads(line).get('kind') == 'session.resumeInterrupted': break
    else: raise SystemExit('missing durable wake')
PY
wake_session "$T/j-restart" --no-sig --continue "$T/j-restart" --message 'resume once' && [ "$(calls wake)" = 2 ] && ran_case || fail 'E3: restart failed'
python3 - "$T" <<'PY'
import json, pathlib, sys
root = pathlib.Path(sys.argv[1])
for name in ('j-E', 'j-restart'):
    rows = [json.loads(line) for line in (root/name).read_bytes().splitlines()]
    wakes = [i for i,r in enumerate(rows) if r.get('kind') == 'session.resumeInterrupted']
    assert len(wakes) == 1, wakes
    later = rows[wakes[0]+1:]
    assert sum(r.get('e', {}).get('k') == 'deliver' for r in later) == 1
    assert sum(r.get('kind') == 'roundEnd' for r in later) == 1
messages = [json.loads(p.read_bytes())['messages'] for p in sorted((root/'wake-bodies').glob('*.json'))]
assert len(messages) == 2 and messages[0] == messages[1]
assert sum(m.get('content') == 'resume once' for m in messages[0]) == 1
PY
ran_case
# F: Direct CLI (no `--session`): `finish` ends the RUN directly: one outcome record, no round end, no `[session]` line (scripts/test_outcome.sh pins the rest)
rm -rf "$T/work-F"; mkdir -p "$T/work-F"; stopmock; MOCK_LOG="$T/mock-F.log" mock_serve "{\"replies\":[$(reply "$(fin '{"outcome":"done"}')"),\"never\"]}"
rc=0; env LUNG_HOME="$T/home" LUNG_BASE_URL="http://127.0.0.1:$port/v1" LUNG_MODEL=mock LUNG_API_KEY=x LUNG_CALLS_PER_HOUR=1000 \
  LUNG_JOURNAL="$T/j-F" LUNG_WORKDIR="$T/work-F" LUNG_PY_STATE="$T/state-F" timeout 90 .lake/build/bin/lung-agent "Fix it." > "$T/out" 2>&1 || rc=$?
[ "$rc" = 0 ] && [ "$(runs F)" = 1 ] && [ "$(rounds F)" = 0 ] && ! grep -q "\[session\]" "$T/out" && ran_case || fail "F: with the switch off, finish no longer ended the run as it did"
rc=0; env LUNG_HOME="$T/home" .lake/build/bin/lung-agent close "$T/j-F" '{"outcome":"done"}' > "$T/out" 2>&1 || rc=$?
[ "$rc" = 1 ] && grep -q "already ended" "$T/out" && ran_case || fail "F: close accepted a journal that already has the run's end"
# G: `lung-agent chat` (`LungSpec.SessionRound.replyEnds`): a PLAIN reply (no tool call, no `finish`) ends the round as `finish done` does, with no reminder, so a conversation
# survives a forgotten `finish`. The journal is at a round end (`--continue` accepts it) and a second message gets a second round end. Without `chat` (plain `--session`), the same mock reply still takes the old path (one reminder, then `blocked(noFinish)`).
G_env() { env LUNG_HOME="$T/home" LUNG_BASE_URL="http://127.0.0.1:$port/v1" LUNG_MODEL=mock LUNG_API_KEY=x LUNG_CALLS_PER_HOUR=1000 \
  LUNG_JOURNAL="$T/j-$1" LUNG_WORKDIR="$T/work-$1" LUNG_PY_STATE="$T/state-$1" "${@:2}"; }
rm -rf "$T/work-G"; mkdir -p "$T/work-G/docs"; stopmock
MOCK_LOG="$T/mock-G.log" mock_serve '{"replies":["Hello, here is my answer.","A second answer.","never"]}'
rc=0; G_env G timeout 90 .lake/build/bin/lung-agent chat "Say hello." > "$T/out" 2>&1 || rc=$?
[ "$rc" = 0 ] && [ "$(calls G)" = 1 ] && [ "$(rounds G)" = 1 ] && [ "$(runs G)" = 0 ] && [ "$(grep -c '"kind":"reminder"' "$T/j-G" || true)" = 0 ] && ran_case \
  || { cat "$T/out" >&2; fail "G: a plain reply did not end the round with one call, one round end, no run end and no reminder (exit $rc, $(calls G) calls)"; }
grep -q "report from agent: \[done\]" "$T/out" && ran_case || fail "G: the plain reply's round did not report \`done\`"
chk '{"evidence":[],"outcome":"done"}' "$(env LUNG_HOME="$T/home" .lake/build/bin/lung-agent round-end "$T/j-G" 2>/dev/null)" && ran_case \
  || fail "G: the round end is not finish done's payload: $(env LUNG_HOME="$T/home" .lake/build/bin/lung-agent round-end "$T/j-G" 2>/dev/null)"
rc=0; G_env G timeout 90 .lake/build/bin/lung-agent chat --continue "$T/j-G" --message "and a second question" > "$T/out" 2>&1 || rc=$?
[ "$rc" = 0 ] && [ "$(calls G)" = 2 ] && [ "$(rounds G)" = 2 ] && [ "$(runs G)" = 0 ] && ran_case || { cat "$T/out" >&2; fail "G: --continue of the plain-reply journal did not give a second round end (exit $rc, $(calls G) calls, $(rounds G) round ends)"; }
# OFF (the same mock replies, `--session` without `chat`): the old path: the first plain reply is reminded, the second ends blocked(noFinish)
rm -rf "$T/work-H"; mkdir -p "$T/work-H/docs"; stopmock
MOCK_LOG="$T/mock-H.log" mock_serve '{"replies":["Hello, here is my answer.","A second answer.","never"]}'
rc=0; G_env H timeout 90 .lake/build/bin/lung-agent --session "Say hello." > "$T/out" 2>&1 || rc=$?
[ "$(calls H)" = 2 ] && [ "$(grep -c '"kind":"reminder"' "$T/j-H")" = 1 ] && ran_case || { cat "$T/out" >&2; fail "G-off: the old reminder path changed (exit $rc, $(calls H) calls)"; }
env LUNG_HOME="$T/home" .lake/build/bin/lung-agent round-end "$T/j-H" 2>/dev/null | grep -q '"kind":"noFinish"' && ran_case || fail "G-off: the old path no longer ends blocked(noFinish)"
# the test can fail: the switch-on expectation (a done round end, no reminder) is false of the off run
! chk '{"evidence":[],"outcome":"done"}' "$(env LUNG_HOME="$T/home" .lake/build/bin/lung-agent round-end "$T/j-H" 2>/dev/null)" && ran_case || fail "G-off: a planted wrong expectation (done) was not reported"
# Legacy exhausted journal: ordinary task continuations consume the single grace
# call, then stop. An explicit chat message starts a fresh bounded turn.
stopmock; mkdir -p "$T/work-budget" "$T/budget-bodies"
MOCK_LOG="$T/mock-budget.log" MOCK_BODIES="$T/budget-bodies" mock_serve '{"replies":["first answer","last grace","back online","still online"]}'
budget_run() { G_env budget LUNG_BUDGET=1 timeout 60 .lake/build/bin/lung-agent "$@" > "$T/out" 2>&1; }
budget_run chat "first question" || fail 'budget: initial chat'
budget_run --session --continue "$T/j-budget" --message 'use grace' || fail 'budget: grace'
budget_run --session --continue "$T/j-budget" --message 'legacy exhausted' || fail 'budget: exhausted session'
[ "$(calls budget)" = 2 ] && grep -q 'budgetExhausted' "$T/out" && ran_case || fail 'budget: task limit not enforced'
cp "$T/j-budget" "$T/original"
for n in 3 4; do
  budget_run chat --continue "$T/j-budget" --message "new question $n" || fail 'budget: chat resume'
  [ "$(calls budget)" = "$n" ] && grep -Fq 'report from agent: [done]' "$T/out" && ran_case || fail 'budget: chat did not renew'
done
python3 - "$T" <<'PY' && ran_case || fail 'budget: lost history or wrong renewal count'
import json, pathlib, sys
root = pathlib.Path(sys.argv[1]); journal = (root/'j-budget').read_bytes()
assert journal.startswith((root/'original').read_bytes())
assert sum(json.loads(l).get('kind') == 'session.chatBudget' for l in journal.splitlines()) == 2
messages = json.loads((root/'budget-bodies/4.json').read_bytes())['messages']
assert any(m.get('content') == 'first question' for m in messages)
assert any(m.get('content') == 'back online' for m in messages)
PY
# A provider outage followed by a rejected task delivery must not wedge chat.
# Use the actual binary for both recovery turns; a blocked round can also exit 0.
stopmock; mkdir -p "$T/work-outage" "$T/recovered-bodies"
MOCK_LOG="$T/refused.log" mock_serve '{"refuse":{"status":503,"message":"unavailable"}}'
outage() { G_env outage timeout 60 .lake/build/bin/lung-agent "$@" > "$T/out" 2>&1; }
outage chat 'original question' || fail 'outage: initial round'
stopmock
MOCK_LOG="$T/mock-outage.log" MOCK_BODIES="$T/recovered-bodies" mock_serve '{"replies":["first recovery answer","second recovery answer"]}'
outage --session --continue "$T/j-outage" --message 'rejected task delivery' || fail 'outage: task control'
[ "$(calls outage)" = 0 ] && ran_case || fail 'outage: ordinary task was reopened'
cp "$T/j-outage" "$T/before-outage-wake"
for n in 1 2; do
  outage chat --continue "$T/j-outage" --message "new message $n" || fail 'outage: continuation'
  [ "$(calls outage)" = "$n" ] && env LUNG_HOME="$T/home" .lake/build/bin/lung-agent round-end "$T/j-outage" | jq -e '.outcome == "done"' >/dev/null && ran_case || fail 'outage: continuation did not complete'
done
python3 - "$T" <<'PY' && ran_case || fail 'outage: replay or history mismatch'
import json, pathlib, sys
root = pathlib.Path(sys.argv[1]); before = (root/'before-outage-wake').read_bytes()
journal = (root/'j-outage').read_bytes()
assert journal.startswith(before)
rows = [json.loads(line) for line in before.splitlines()]
assert any(r.get('e', {}).get('k') == 'llm_failed' for r in rows)
assert sum(r.get('kind') == 'roundEnd' for r in rows) == 2
appended = [json.loads(line) for line in journal[len(before):].splitlines()]
assert appended[0].get('kind') == 'session.resumeProvider'
assert sum(r.get('kind') == 'session.resumeProvider' for r in appended) == 1
messages = json.loads((root/'recovered-bodies/2.json').read_bytes())['messages']
contents = [m.get('content') for m in messages]
assert 'original question' in contents and 'first recovery answer' in contents
assert 'rejected task delivery' not in contents
PY
# Non-retryable quota: one failed request, a refused delivery, then fresh chat.
stopmock; mkdir -p "$T/work-quota" "$T/quota-bodies"
MOCK_LOG="$T/mock-quota.log" mock_serve '{"refuse":{"status":402,"message":"quota"}}'
quota_chat() { G_env quota timeout 60 .lake/build/bin/lung-agent "$@" > "$T/out" 2>&1; }
quota_chat chat 'prior question' || fail 'quota: initial turn'
[ "$(calls quota)" = 1 ] && jq -se 'any(.[]; .e.f.failed.cls? == "quota")' "$T/j-quota" >/dev/null && ran_case || fail 'quota: missing failure or automatic retry'
stopmock
MOCK_LOG="$T/mock-resumed.log" MOCK_BODIES="$T/quota-bodies" mock_serve '{"replies":["restored"]}'
quota_chat --session --continue "$T/j-quota" --message 'not accepted' || fail 'quota: task control'
[ "$(calls resumed)" = 0 ] && ran_case || fail 'quota: task resumed'
cp "$T/j-quota" "$T/quota-prefix"
quota_chat chat --continue "$T/j-quota" --message 'fresh question' || fail 'quota: fresh turn'
[ "$(calls resumed)" = 1 ] && cmp -n "$(wc -c < "$T/quota-prefix")" "$T/quota-prefix" "$T/j-quota" &&
  jq -e '[.messages[].content] | contains(["prior question", "fresh question"]) and (index("not accepted") == null)' "$T/quota-bodies/1.json" >/dev/null &&
  env LUNG_HOME="$T/home" .lake/build/bin/lung-agent round-end "$T/j-quota" | jq -e '.outcome == "done"' >/dev/null && ran_case || fail 'quota: lost history or failed continuation'
# 8206: host-bound sessions. Current authority is checked again at send,
# not inferred from the earlier approval, a bearer or a valid signature.
stopmock; srv=
mkdir -p "$T/delegated" "$T/authority"
cat > "$T/authority/check" <<'PORT'
#!/bin/bash
set -eu
cd "${0%/*}"
[[ $# == 1 && -z ${LUNG_API_KEY+x} && $1 == "$(<current)" ]] || exit 1
printf '%s\n' "$1"
if [[ -f once ]]; then mv current revoked; fi
PORT
chmod +x "$T/authority/check"
binding='["reader","job","v1"]'
echo "$binding" > "$T/authority/current"
MOCK_BODIES="$T/delegated-calls" MOCK_LOG="$T/mock-delegated.log" mock_serve "{\"replies\":[$(reply "$(fin '{"outcome":"done"}')"),$(reply "$(fin '{"outcome":"done"}')")]}"
assigned() {
  env -i HOME="$T" PATH="$PATH" LUNG_HOME="$T/home" LUNG_BASE_URL="http://127.0.0.1:$port/v1" LUNG_MODEL=mock LUNG_API_KEY=x LUNG_CALLS_PER_HOUR=1000 \
    LUNG_JOURNAL="$T/j-D" LUNG_WORKDIR="$T/delegated" LUNG_PY_STATE="$T/state-D" "$@" > "$T/out" 2>&1
}
auth=(LUNG_DELEGATION="$binding" LUNG_DELEGATION_CHECK="$T/authority/check")
agent=(timeout 45 .lake/build/bin/lung-agent --session)
resume=("${agent[@]}" --continue "$T/j-D" --message 'next')
assigned "${auth[@]}" "${agent[@]}" 'authorized task' || fail 'delegated creation'
assigned "${auth[@]}" "${resume[@]}" || fail 'authorized continuation'
jq -se '.[0].messages==.[1].messages[:(.[0].messages|length)]' "$T/delegated-calls/1.json" "$T/delegated-calls/2.json" >/dev/null && ran_case || fail 'authorized prefix changed'
cp "$T/j-D" "$T/prior-D"
refuse_delegated() {
  local rc=0
  assigned "$@" || rc=$?
  [[ $rc != 0 && $rc != 124 && $(calls delegated) == 2 ]] && cmp "$T/j-D" "$T/prior-D" &&
    grep -Fq 'delegated replay authority unavailable or changed' "$T/out" && ran_case || fail 'delegated replay did not explicitly refuse before use'
}
refuse_delegated "${resume[@]}"
refuse_delegated "${auth[@]}" "${agent[@]}" 'do not reset'
refuse_delegated "${auth[@]}" LUNG_DELEGATION_CHECK="$T/missing" "${resume[@]}"
echo '["reader","job","v2"]' > "$T/authority/current"
refuse_delegated "${auth[@]}" "${resume[@]}"
refuse_delegated "${auth[@]}" LUNG_DELEGATION="$(<"$T/authority/current")" "${resume[@]}"
refuse_delegated "${auth[@]}" "${agent[@]}" --recover "$T/j-D"
# A long-lived ACP host must enforce the same fence, even if its environment
# still carries the original delegation after the application revoked it.
python3 - "$T" "$port" "$binding" <<'PY' && ran_case || fail 'ACP did not reject stale authority'
import json, os, subprocess, sys
t, port, binding = sys.argv[1:]
with subprocess.Popen(['.lake/build/bin/lung-agent','--acp','--continue',t+'/j-D'],
    env=dict(os.environ,LUNG_HOME=t+'/home',LUNG_API_KEY='x',LUNG_MODEL='mock',LUNG_DELEGATION=binding,
             LUNG_DELEGATION_CHECK=t+'/authority/check',LUNG_BASE_URL=f'http://127.0.0.1:{port}/v1'),
    stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True) as p:
    def rpc(i,method,params):
        print(json.dumps(dict(jsonrpc='2.0',id=i,method=method,params=params)),file=p.stdin,flush=True)
        for line in p.stdout:
            msg=json.loads(line)
            if msg.get('id')==i: return msg
        raise RuntimeError('missing response')
    rpc(1,'initialize',dict(protocolVersion=1))
    sid=rpc(2,'session/new',dict(cwd=t+'/delegated'))['result']['sessionId']
    error=rpc(3,'session/prompt',dict(sessionId=sid,prompt=[dict(type='text',text='next')]))['error']
    assert error['code']==-32603 and 'delegated replay authority unavailable or changed' in error['message'], error
    p.stdin.close()
    assert p.wait(timeout=15)==0
PY
cmp "$T/j-D" "$T/prior-D" && [ "$(calls delegated)" = 2 ] && ran_case || fail 'ACP replay changed history or sent'
echo "$binding" > "$T/authority/current"; touch "$T/authority/once"
rc=0; assigned "${auth[@]}" "${resume[@]}" || rc=$?
[[ $rc == 0 && -f $T/authority/revoked && $(calls delegated) == 2 ]] &&
  grep -Fq 'delegated replay authority unavailable or changed' "$T/out" &&
  env LUNG_HOME="$T/home" .lake/build/bin/lung-agent round-end "$T/j-D" | jq -e '.outcome=="blocked" and .kind=="runFailed"' >/dev/null && ran_case || fail 'revocation between replay and transport did not block the round'
ran_done test_session
echo "session driver (--session): finish records a round end and ends the process's round; --continue wakes the journal and continues the SAME history (the earlier messages a byte prefix); close appends the run end and outcome JOURNAL reads it, while round-end JOURNAL reads the LAST round end's payload; a closed journal and one with a call in flight are refused with no model call; direct CLI without --session ends the run directly: ok"
