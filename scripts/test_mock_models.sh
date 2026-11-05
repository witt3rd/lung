#!/usr/bin/env bash
# Offline test (mock model, test-side only): ONE mock server plays four roles. Its script has a `by_model` table; a request is answered
# from the entry named by the request's "model", each entry with its own reply order. lung-agent processes with different
# LUNG_MODEL_<KIND> therefore get different scripted replies from the same port: a chief, a steward, a crew and a judge in one chain.
set -euo pipefail
cd "$(dirname "$0")/.."
. scripts/lib-ran.sh   # ran_case counts each executed check, ran_done prints the evidence line `ran: NAME: N cases` (docs/decisions/0016-ran-evidence.md)
bin=.lake/build/bin/lung-agent
T=$(mktemp -d); trap 'kill $srv 2>/dev/null || true; rm -rf "$T"' EXIT
mkdir -p "$T/ledger/asks" "$T/c"
script='{"by_model": {
  "mock-chief":     {"replies": [{"tool_calls":[{"name":"list_asks"}]}, "CHIEF-SAYS: the ask queue was read"]},
  "mock-steward":   {"replies": ["STEWARD-SAYS: delegated"]},
  "mock-crew":      {"replies": ["CREW-SAYS: edited"]},
  "mock-validator": {"replies": ["VERDICT: PASS"]}},
  "replies": ["FALLBACK-SAYS"]}'
MOCK_LOG="$T/mock.log" python3 scripts/mock_llm.py 0 "$script" > "$T/port" & srv=$!
for _ in $(seq 50); do grep -q '^PORT ' "$T/port" && break; sleep 0.1; done
port=$(sed -n 's/^PORT //p' "$T/port"); [ -n "$port" ] && ran_case || { echo "tier1: the mock server printed no port" >&2; exit 1; }
agent() {  # $1 = out file, rest = env assignments; every process shares the one server and the one LUNG_MODEL fleet default
  local out=$1; shift
  env -u LUNG_ROLE -u LUNG_AGENT_KIND "$@" LUNG_HOME="$T/home" LUNG_BASE_URL="http://127.0.0.1:$port/v1" LUNG_MODEL=mock-fleet LUNG_API_KEY=x \
    LUNG_MODEL_CHIEF=mock-chief LUNG_MODEL_STEWARD=mock-steward LUNG_MODEL_CREW=mock-crew LUNG_MODEL_VALIDATOR=mock-validator \
    LUNG_CALLS_PER_HOUR=1000 timeout 60 "$bin" "Go." > "$out" 2>&1 || true
}
agent "$T/chief"     LUNG_ROLE=chief     LUNG_JOURNAL="$T/j1" LUNG_CHIEF_DIR="$T/c" LUNG_LEDGER="file:$T/ledger"
agent "$T/steward"   LUNG_ROLE=steward   LUNG_JOURNAL="$T/j2"
agent "$T/crew"      LUNG_AGENT_KIND=crew      LUNG_JOURNAL="$T/j3"
agent "$T/validator" LUNG_AGENT_KIND=validator LUNG_JOURNAL="$T/j4"
agent "$T/solo"      LUNG_JOURNAL="$T/j5"
want() { grep -q "$2" "$T/$1" && ran_case || { echo "tier1: $1 did not get its scripted reply ($2)" >&2; cat "$T/$1" >&2; exit 1; }; }
want chief "CHIEF-SAYS: the ask queue was read"; want steward "STEWARD-SAYS: delegated"; want crew "CREW-SAYS: edited"; want validator "VERDICT: PASS"
want solo "FALLBACK-SAYS"       # a model with no entry gets the top-level replies
for r in chief steward crew validator; do   # no role saw another's reply: each entry has its own order
  for o in CHIEF STEWARD CREW; do [ "$r" = "${o,,}" ] || ! grep -q "$o-SAYS" "$T/$r" && ran_case || { echo "tier1: $r saw the reply of $o" >&2; exit 1; }; done
done
# the server's log names the model of every request: the chief called twice, the others once
[ "$(grep -c 'model=mock-chief$' "$T/mock.log")" = 2 ] && [ "$(grep -c 'model=mock-validator$' "$T/mock.log")" = 1 ] \
  && ran_case || { echo "tier1: the mock log does not name the models" >&2; cat "$T/mock.log" >&2; exit 1; }
ran_done test_mock_models
echo "mock models: four roles, one port, one server: ok"
