#!/usr/bin/env bash
# Offline test (mock model) of the finish gate in `lung-agent` (decision 0007; the policy is proved in Verifier.lean, the checks are a
# handler): a finish the verifier refuses is not a finish; its feedback reaches the next model call; the verifier can refuse only
# `LUNG_VERIFY_ROUNDS` times, then the run finishes; a pass changes nothing; and a crash while the verifier is being asked
# recovers as interrupted without asking again or calling the model again.
set -euo pipefail
cd "$(dirname "$0")/.."
. .land/tool/lib/ran.sh   # ran_case counts each executed check, ran_done prints the evidence line `ran: NAME: N cases` (docs/decisions/0016-ran-evidence.md)
source scripts/mock-serve.sh
T=$(mktemp -d); trap 'kill $srv 2>/dev/null || true; rm -rf "$T"' EXIT
fail() { echo "tier1: core gate: $1" >&2; cat "$T/out" "$T/out2" 2>/dev/null >&2; exit 1; }
start() { MOCK_LOG="$T/mock.log" mock_serve "$1"; }
stop() { kill $srv 2>/dev/null || true; wait $srv 2>/dev/null || true; rm -f "$T/mock.log"; }
env_() { env LUNG_HOME="$T/home" LUNG_BASE_URL="http://127.0.0.1:$port/v1" LUNG_MODEL=mock LUNG_API_KEY=x LUNG_CALLS_PER_HOUR=1000 LUNG_WORKDIR="$T" LUNG_PY_STATE="$T/state" "$@"; }
calls() { if [ -f "$T/mock.log" ]; then wc -l < "$T/mock.log"; else echo 0; fi; }

# A: the first finish lacks the required pattern: refused; the feedback is in the next request (prompt, reply, feedback = 3 blocks)
start '{"replies":["done","all good VERDICT: PASS"]}'
env_ LUNG_JOURNAL="$T/ja" LUNG_REQUIRE_PATTERN="VERDICT:" timeout 60 .lake/build/bin/lung-agent "Task." > "$T/out" 2>&1 && ran_case || fail "A: the run failed"
grep -q "\[gate\] refused" "$T/out" && ran_case || fail "A: the first finish was not refused"
grep -q "LLM call -> mock (4 blocks)" "$T/out" && ran_case || fail "A: the feedback must be in the second request (4 blocks)"
grep -q "report from agent: \[blocked(noFinish):.*all good VERDICT: PASS\]" "$T/out" && ran_case || fail "A: the passing finish was not the report"
[ "$(calls)" = 2 ] && ran_case || fail "A: expected two model calls"
stop

# B: the verifier refuses every time but only twice is allowed: then the run finishes (three calls, the last reply is the report)
start '{"replies":["done"]}'
env_ LUNG_JOURNAL="$T/jb" LUNG_REQUIRE_PATTERN="NEVER-THERE" LUNG_VERIFY_ROUNDS=2 timeout 60 .lake/build/bin/lung-agent "Task." > "$T/out" 2>&1 && ran_case || fail "B: the run failed"
[ "$(grep -c '\[gate\] refused' "$T/out")" = 2 ] && ran_case || fail "B: the verifier must refuse exactly twice"
[ "$(calls)" = 3 ] && ran_case || fail "B: expected three model calls (two refusals, then the finish stands)"
grep -q "report from agent: \[blocked(noFinish):.*done\]" "$T/out" && ran_case || fail "B: no report after the refusals ran out"
stop

# C: a verify command that passes changes nothing (one call); one that fails refuses
start '{"replies":["done"]}'
env_ LUNG_JOURNAL="$T/jc" LUNG_VERIFY="true" timeout 60 .lake/build/bin/lung-agent "Task." > "$T/out" 2>&1 && ran_case || fail "C: the run failed"
grep -q "\[gate\] passed" "$T/out" && [ "$(calls)" = 2 ] && ran_case || fail "C: a passing verifier must not cost an extra call beyond the reminder"
stop
start '{"replies":["done"]}'
env_ LUNG_JOURNAL="$T/jd" LUNG_VERIFY="false" LUNG_VERIFY_ROUNDS=1 timeout 60 .lake/build/bin/lung-agent "Task." > "$T/out" 2>&1 && ran_case || fail "C: the run failed"
grep -q "verifier failed" "$T/out" && [ "$(calls)" = 2 ] && ran_case || fail "C: a failing verify command must refuse once"
stop

# D: die right after the finishing reply is journaled (event 2), while the verifier would be asked; recovery must not ask again,
#    must not call the model again, and ends the agent interrupted
start '{"replies":["done"]}'
env_ LUNG_JOURNAL="$T/je" LUNG_REQUIRE_PATTERN="VERDICT:" timeout 60 .lake/build/bin/lung-agent --test-crash-after 2 "Task." > "$T/out" 2>&1 && fail "D: the simulated crash did not happen"
[ "$(calls)" = 1 ] && ran_case || fail "D: expected one model call before the crash"
env_ LUNG_REQUIRE_PATTERN="VERDICT:" timeout 60 .lake/build/bin/lung-agent --recover "$T/je" > "$T/out2" 2>&1 && ran_case || fail "D: recovery failed"
grep -q "settled as interrupted" "$T/out2" && ran_case || fail "D: the held finish was not settled"
grep -q "\[gate\]" "$T/out2" && fail "D: recovery asked the verifier again"
[ "$(calls)" = 1 ] && ran_case || fail "D: recovery called the model again"
stop
ran_done test_core_gate
echo "core gate: a refused finish is not a finish, feedback reaches the next call, refusals are bounded, a pass costs nothing, and a crash mid-verification recovers without asking or calling again: ok"
