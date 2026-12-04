#!/usr/bin/env bash
# Offline test (mock model, 1.5 s latency) of steering in `lung-agent` (decision 0007): a message dropped in the agent's inbox while a
# model call is in flight is buffered (never lost) and reaches the NEXT model call; the same id sent twice is one message; and a crash
# between recording the steer and acknowledging it does not deliver it a second time after recovery (exactly once over an
# at-least-once inbox).
set -euo pipefail
cd "$(dirname "$0")/.."
. .land/tool/lib/ran.sh   # ran_case counts each executed check, ran_done prints the evidence line `ran: NAME: N cases` (docs/decisions/0016-ran-evidence.md)
source scripts/mock-serve.sh
T=$(mktemp -d); trap 'kill $srv 2>/dev/null || true; rm -rf "$T"' EXIT
MOCK_ARRIVE="$T/arrive" MOCK_LOG="$T/mock.log" mock_serve '{"delay_ms":1500,"replies":[{"tool_calls":[{"name":"python","arguments":{"code":"print(1)"}}]},{"tool_calls":[{"name":"finish","arguments":{"outcome":"done"}}]}]}'
env_() { env LUNG_HOME="$T/home" LUNG_BASE_URL="http://127.0.0.1:$port/v1" LUNG_MODEL=mock LUNG_API_KEY=x LUNG_CALLS_PER_HOUR=1000 LUNG_WORKDIR="$T" LUNG_PY_STATE="$T/state" LUNG_INBOX="$T/inbox" "$@"; }
fail() { echo "tier1: core steer: $1" >&2; cat "$T/out" "$T/out2" 2>/dev/null >&2; exit 1; }
drop() { mkdir -p "$T/inbox"; printf '%s' "$2" > "$T/inbox/.$1.tmp"; mv "$T/inbox/.$1.tmp" "$T/inbox/$1.msg"; }
calls() { if [ -f "$T/mock.log" ]; then wc -l < "$T/mock.log"; else echo 0; fi; }

# A: a steer (sent twice under one id) arrives while the first call is in flight
(mock_wait_arrivals "$T/arrive" 1; drop steer1 "also say hello"; drop steer1 "also say hello") &
env_ LUNG_JOURNAL="$T/ja" timeout 60 .lake/build/bin/lung-agent "Compute." > "$T/out" 2>&1 && ran_case || fail "A: the run failed"
grep -q "\[steer\] steer1" "$T/out" && ran_case || fail "A: the steer was not read"
[ "$(grep -c '\[steer\]' "$T/out")" = 1 ] && ran_case || fail "A: the same id was delivered more than once"
grep -q "LLM call -> mock (4 blocks)" "$T/out" && ran_case || fail "A: the next request must carry the steer (prompt, call turn, steer, result = 4 blocks)"
[ -f "$T/inbox/done/steer1.msg" ] && [ ! -f "$T/inbox/steer1.msg" ] && ran_case || fail "A: the steer was not acknowledged after it was recorded"
grep -q "report from agent: \[done\]" "$T/out" && ran_case || fail "A: no final report"
[ "$(grep -c '"src":"steer1"' "$T/ja")" = 1 ] && ran_case || fail "A: the journal must record the inbox id with exactly one event"

# B: die right after the steer event is journaled (before it is acknowledged); recovery must not deliver it again
rm -rf "$T/inbox" "$T/mock.log" "$T/arrive"
(mock_wait_arrivals "$T/arrive" 1; drop steer2 "a second steer") &
env_ LUNG_JOURNAL="$T/jb" timeout 60 .lake/build/bin/lung-agent --test-crash-after 2 "Compute." > "$T/out" 2>&1 && fail "B: the simulated crash did not happen"
[ -f "$T/inbox/steer2.msg" ] && ran_case || fail "B: the item should still be in the inbox (the crash came before the acknowledgement)"
[ "$(grep -c '"src":"steer2"' "$T/jb")" = 1 ] && ran_case || fail "B: the steer event was not journaled with its id"
env_ timeout 60 .lake/build/bin/lung-agent --recover "$T/jb" > "$T/out2" 2>&1 && ran_case || fail "B: recovery failed"
grep -q "\[steer\]" "$T/out2" && fail "B: recovery delivered the steer a second time"
[ ! -f "$T/inbox/steer2.msg" ] && ran_case || fail "B: recovery left the recorded item in the inbox"
[ "$(grep -c '"src":"steer2"' "$T/jb")" = 1 ] && ran_case || fail "B: the steer was recorded twice"
[ "$(calls)" = 1 ] && ran_case || fail "B: expected exactly one model call in total"
ran_done test_core_steer
echo "core steering: a steer sent twice arrives once, reaches the next call, is acknowledged only after it is journaled, and survives a crash exactly once: ok"
