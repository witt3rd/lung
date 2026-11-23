#!/usr/bin/env bash
# Offline test (mock model, real journal and files) of the reasoning log (decision 0021, always on): the model's reasoning text is kept beside the journal in a file named by its
# hash, the journal keeps the hash and the sizes and never the text, a secret in it (by shape, by the exact value in the environment) is in neither, a count with no text is recorded as that,
# a long body is kept whole, and THE REQUESTS THE MODEL IS SENT ARE BYTE FOR BYTE THE SAME whether the provider returns reasoning or not (it is never part of the context).
export LC_ALL=C
set -euo pipefail
cd "$(dirname "$0")/.."
. .land/tool/lib/ran.sh
source scripts/mock-serve.sh
srv=; T=$(mktemp -d); trap '[ -z "$srv" ] || kill $srv 2>/dev/null || true; rm -rf "$T"' EXIT
fail() { echo "tier1: reasoning log: $1" >&2; cat "$T/out" "$T/v.out" >&2 2>/dev/null || true; exit 1; }
KEY="sk-abcdefghijklmnopqrstuvwxyz0123456789"; VAL="hunter2hunter2"
R1="PLAN-ONE: add one and one. my key is $KEY and the token is $VAL ok."
R2="PLAN-TWO: report the sum."
CALL='{"tool_calls":[{"name":"python","arguments":{"code":"print(1+1)"}}]}'
run() { # run NAME SCRIPT_JSON [ENV...]: the journal is $T/NAME.journal, the requests the model got are $T/NAME.bodies/N.json
  local name=$1 sc=$2; shift 2
  [ -z "$srv" ] || kill $srv 2>/dev/null || true
  MOCK_BODIES="$T/$name.bodies" mock_serve "$sc"
  env HOME="$T/h" LUNG_HOME="$T/home" LUNG_BASE_URL="http://127.0.0.1:$port/v1" LUNG_MODEL=mock LUNG_API_KEY=x LUNG_CALLS_PER_HOUR=1000 LUNG_TEST_TOKEN="$VAL" \
    LUNG_JOURNAL="$T/$name.journal" LUNG_WORKDIR="$T" LUNG_PY_STATE="$T/state" "$@" timeout 60 .lake/build/bin/lung-agent "Compute one thing." > "$T/out" 2>&1 || fail "$name: the run failed"
}
sha() { sha256sum "$1" | cut -d' ' -f1; }
# A: the log on (the default: no variable), reasoning in both replies (the second with a count)
run on "{\"replies\":[$CALL,{\"tool_calls\":[{\"name\":\"finish\",\"arguments\":{\"outcome\":\"done\"}}]}],\"reasonings\":[\"$R1\",\"$R2\"],\"reasoning_tokens\":7}"
d="$T/on.journal.reasoning"
[ "$(ls "$d" | wc -l)" = 2 ] && ran_case || fail "A: expected two body files, one a call"
for f in "$d"/*; do [ "$(basename "$f")" = "$(head -c -1 "$f" | sha256sum | cut -d' ' -f1)" ] && ran_case || fail "A: a body file is not named by the hash of its text"; done
grep -q "PLAN-ONE" "$d"/* && grep -q "PLAN-TWO" "$d"/* && ran_case || fail "A: the reasoning text is not in the files"
[ "$(grep -c '"kind":"reasoning"' "$T/on.journal")" = 2 ] && ran_case || fail "A: expected two reasoning records"
grep -q '\\"r\\":7' "$T/on.journal" && ran_case || fail "A: the usage record does not carry the reasoning count (decision 0020)"
for h in $(ls "$d"); do grep -q "$h" "$T/on.journal" && ran_case || fail "A: a record does not name its body $h"; done
if grep -q "PLAN-ONE\|PLAN-TWO\|add one and one" "$T/on.journal"; then fail "A: the journal holds the reasoning text"; else ran_case; fi
if grep -rq "$KEY\|$VAL" "$d" "$T/on.journal" "$T/out"; then fail "A: a secret survived (by shape or by value)"; else ran_case; fi
grep -q "REDACTED" "$d"/* && ran_case || fail "A: the masked words are not in the file"
LUNG_HOME="$T/home" .lake/build/bin/lung-agent verify-journal "$T/on.journal" > "$T/v.out" 2>&1 && grep -q "signature ok" "$T/v.out" && ran_case || fail "A: the chain does not verify with the records in it"
# B: the same run with no reasoning returned: what the model was sent is the same bytes (the context never holds the reasoning)
run noreason "{\"replies\":[$CALL,{\"tool_calls\":[{\"name\":\"finish\",\"arguments\":{\"outcome\":\"done\"}}]}]}"
[ "$(ls "$T/on.bodies" | wc -l)" = 2 ] && [ "$(ls "$T/noreason.bodies" | wc -l)" = 2 ] && ran_case || fail "B: expected two requests in each run"
for n in 1 2; do cmp -s "$T/on.bodies/$n.json" "$T/noreason.bodies/$n.json" && ran_case || fail "B: request $n differs when reasoning is present (the cache would break)"; done
[ ! -e "$T/noreason.journal.reasoning" ] && ! grep -q '"kind":"reasoning"' "$T/noreason.journal" && ran_case || fail "B: reasoning recorded when none was returned"
# D: a count and no text: recorded as that, no file
run count "{\"replies\":[\"done\"],\"reasoning_tokens\":9}"
[ ! -e "$T/count.journal.reasoning" ] && grep -q 'absent' "$T/count.journal" && ran_case || fail "D: a count with no text is not recorded as absent"
# E: a long body is kept whole
python3 -c "import json;print(json.dumps({'replies':[{'tool_calls':[{'name':'finish','arguments':{'outcome':'done'}}]}],'reasonings':['w'*40000]}))" > "$T/big.json"
run big "$(cat "$T/big.json")"
[ "$(wc -c < "$T"/big.journal.reasoning/*)" = 40001 ] && grep -q '\\"n\\":40000' "$T/big.journal" && ran_case || fail "E: a long body is not kept whole"
ran_done test_reasoning_log
echo "reasoning log: the text beside the chain by hash, the journal without it, secrets masked, a count with no text said so, a long text kept whole, always on, the requests byte for byte unchanged: ok"
