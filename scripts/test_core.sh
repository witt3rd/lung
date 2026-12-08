#!/usr/bin/env bash
# Offline test (mock model) of `lung-agent`, the interpreter over the proved machine (decision 0007): one model reply carries
# three tool calls (two runnable, one for a tool that does not exist); the machine runs the two as one batch, answers the third
# itself (refused: unknown tool), pairs all three in call order, and the next request carries them; the run then finishes.
set -euo pipefail
cd "$(dirname "$0")/.."
. .land/tool/lib/ran.sh   # ran_case counts each executed check, ran_done prints the evidence line `ran: NAME: N cases` (docs/decisions/0016-ran-evidence.md)
source scripts/mock-serve.sh
T=$(mktemp -d); trap 'kill $srv 2>/dev/null || true; rm -rf "$T"' EXIT
mkdir -p "$T/h"   # the agent's HOME: the jail mounts a tmpfs there, and bwrap cannot create a mount point on a read-only disk root (it can under /tmp, where it has just mounted a tmpfs), so a TMPDIR on disk killed the jail silently
MOCK_LOG="$T/mock.log" mock_serve '{"replies":[{"tool_calls":[{"name":"python","arguments":{"code":"print(1+1)"}},{"name":"python","arguments":{"code":"print(\"bee\")"}},{"name":"rm","arguments":{"path":"/"}}]},{"tool_calls":[{"name":"finish","arguments":{"outcome":"done_with_assumptions","assumptions":["two and bee"]}}]}]}'
LUNG_HOME="$T/home" LUNG_BASE_URL="http://127.0.0.1:$port/v1" LUNG_MODEL=mock LUNG_API_KEY=x LUNG_CALLS_PER_HOUR=1000 \
  LUNG_JOURNAL="$T/j" LUNG_WORKDIR="$T" LUNG_PY_STATE="$T/state" timeout 60 .lake/build/bin/lung-agent "Compute two things." > "$T/out" 2>&1 || { cat "$T/out" >&2; exit 1; }
fail() { echo "tier1: core: $1" >&2; cat "$T/out" >&2; exit 1; }
grep -q "python call 0 -> 1 chars" "$T/out" && ran_case || fail "call 0 did not run"
grep -q "python call 1 -> 3 chars" "$T/out" && ran_case || fail "call 1 did not run"
grep -q "python call 2" "$T/out" && fail "the unknown tool was run"
[ "$(grep -c 'LLM call' "$T/out")" = 2 ] && ran_case || fail "expected exactly two model calls"
grep -q "LLM call -> mock (5 blocks)" "$T/out" && ran_case || fail "the second request must carry prompt, the call turn and three paired results (5 blocks)"
grep -q "report from agent: \[done with assumptions: two and bee\]" "$T/out" && ran_case || fail "no final report"
# The python namespace store is the run's own (decision: nothing under $HOME/.lung is shared by default): beside the run's journal when LUNG_PY_STATE is not named,
# clean at the start of a fresh run. A mock reply sets a variable, the next run asks whether it is there ("True" is 4 chars, "False" 5).
run_py() { # run_py JOURNAL CODE [ENV...]: one python call, then done; the output is $T/py.out
  local j=$1 code=$2; shift 2
  kill $srv 2>/dev/null || true
  mock_serve "{\"replies\":[{\"tool_calls\":[{\"name\":\"python\",\"arguments\":{\"code\":\"$code\"}}]},{\"tool_calls\":[{\"name\":\"finish\",\"arguments\":{\"outcome\":\"done\"}}]}]}"
  env HOME="$T/h" LUNG_HOME="$T/home" LUNG_BASE_URL="http://127.0.0.1:$port/v1" LUNG_MODEL=mock LUNG_API_KEY=x LUNG_CALLS_PER_HOUR=1000 LUNG_JOURNAL="$j" LUNG_WORKDIR="$T" "$@" \
    timeout 60 .lake/build/bin/lung-agent "go" > "$T/py.out" 2>&1 || { cat "$T/py.out" >&2; exit 1; }
}
run_py "$T/ja.journal" "secret = 42"
[ -f "$T/ja.journal.py/namespace.pkl" ] && [ -f "$T/ja.journal.py/guest.py" ] && ran_case || fail "the default store is not beside the journal ($T/ja.journal.py)"
[ ! -e "$T/h/.lung/py" ] && ran_case || fail "a run wrote the shared store under HOME"
run_py "$T/jb.journal" "print('secret' in globals())"
grep -q "python call 0 -> 5 chars" "$T/py.out" && ran_case || fail "another journal's store is not its own: it saw the other run's variable"
run_py "$T/ja.journal" "print('secret' in globals())"
grep -q "python call 0 -> 5 chars" "$T/py.out" && ran_case || fail "a fresh run did not start with a clean namespace"
run_py "$T/jc.journal" "secret = 42" LUNG_PY_STATE="$T/named"
[ -f "$T/named/namespace.pkl" ] && [ -f "$T/named/guest.py" ] && [ ! -e "$T/jc.journal.py" ] && ran_case || fail "a named store (LUNG_PY_STATE) is not used as named"
# --output-format ndjson streams valid NDJSON lines to stdout (one per event) and omits plain-text report on stdout.
kill $srv 2>/dev/null || true
MOCK_LOG="$T/mock.log" mock_serve '{"replies":[{"tool_calls":[{"name":"python","arguments":{"code":"print(6*7)"}}]},{"tool_calls":[{"name":"finish","arguments":{"outcome":"done"}}]}]}'
HOME="$T/h" LUNG_HOME="$T/home" LUNG_BASE_URL="http://127.0.0.1:$port/v1" LUNG_MODEL=mock LUNG_API_KEY=x LUNG_CALLS_PER_HOUR=1000   LUNG_JOURNAL="$T/ndjson.journal" LUNG_WORKDIR="$T" timeout 60 .lake/build/bin/lung-agent --output-format ndjson "Compute 6*7." > "$T/ndjson.out" 2> "$T/ndjson.err" || { cat "$T/ndjson.err" >&2; exit 1; }
grep -q '"type":"turn_start","turn":1' "$T/ndjson.out" && ran_case || fail "ndjson: missing turn_start"
grep -q '"type":"tool_call"' "$T/ndjson.out" && ran_case || fail "ndjson: missing tool_call"
grep -q '"type":"tool_result"' "$T/ndjson.out" && ran_case || fail "ndjson: missing tool_result"
grep -q '"type":"turn_end","turn":1,"outcome":"answered"' "$T/ndjson.out" && ran_case || fail "ndjson: missing turn_end"
! grep -q "report from agent:" "$T/ndjson.out" && ran_case || fail "ndjson: stdout must not contain plain-text report"
python3 -c 'import json, sys; [json.loads(line) for line in open(sys.argv[1])]' "$T/ndjson.out" && ran_case || fail "ndjson: invalid JSON line"
ran_done test_core
echo "core: the proved machine drives a real tool turn (a held reply, a refused call answered by the machine, one batch, results paired in call order, the loop continues): ok"
