#!/usr/bin/env bash
# Tier 1: scripts/seed-queue loads docs/queue-seed/ into a file ledger (docs/queue.md); it starts nothing. Mock model, no spend.
#  1. the four committed asks are loaded as DIR/asks/N.json, each well-formed (an Intent line and a `Done when:` line), each JSON equal to its .md;
#  2. the real binary reads the seeded ledger: a scripted `list_asks` (mock model, port 0) lists all four;
#  3. chief-run's pre-check, with a stub agent (no model, no `lung-agent`), sees 4 new asks; seeding again changes nothing;
#  4. an ask missing its Done-when (or its Intent) is refused, nothing is loaded; a JSON that drifted from its .md is refused;
#  5. a different ask already at DIR/asks/N.json is never overwritten.
export LC_ALL=C   # collation, glob and ls order are the locale's unless pinned: never rely on the ambient one (scripts/lint-determinism.sh)
set -euo pipefail
cd "$(dirname "$0")/.."
. scripts/lib-ran.sh   # ran_case counts each executed check, ran_done prints the evidence line `ran: NAME: N cases` (docs/decisions/0016-ran-evidence.md)
seed=$(pwd)/scripts/seed-queue
fail() { echo "tier1: seed-queue: $*" >&2; exit 1; }
T=$(mktemp -d); srv=""; trap '[ -z "$srv" ] || kill "$srv" 2>/dev/null || true; rm -rf "$T"' EXIT
[ -x "$seed" ] && ran_case || fail "scripts/seed-queue is missing"
# 1. the committed seed
"$seed" "$T/ledger" > "$T/out" 2>&1 && ran_case || fail "seeding the committed asks failed: $(cat "$T/out")"
[ "$(ls "$T/ledger/asks" | wc -l)" = 4 ] && ran_case || fail "expected 4 asks, got: $(ls "$T/ledger/asks")"
python3 - "$T/ledger/asks" <<'PY' && ran_case || fail "a seeded ask is not the JSON the file ledger reads"
import json, sys
for n in range(1, 5):
    a = json.load(open(f"{sys.argv[1]}/{n}.json"))
    assert a["issue"] == n and a["open"] is True and a["title"] and a["intent"] and a["done_when"], a
PY
# 2. the binary's own reader (Ledger.Ask.ofJson) over the seeded ledger, through a scripted list_asks
export MOCK_LOG="$T/mock.log"
python3 scripts/mock_llm.py 0 '{"delay_ms": 50, "replies": [{"tool_calls":[{"name":"list_asks","arguments":{}}]},"Listed."]}' > "$T/mock.out" & srv=$!
for _ in $(seq 100); do grep -q '^PORT ' "$T/mock.out" 2>/dev/null && break; sleep 0.1; done
port=$(sed -n 's/^PORT //p' "$T/mock.out"); [ -n "$port" ] && ran_case || fail "mock server not ready"
env LUNG_LEDGER="file:$T/ledger" LUNG_ROLE=chief LUNG_HOME="$T/home" LUNG_CHIEF_DIR="$T/lister" LUNG_JOURNAL="$T/lister.journal" LUNG_MAX_ITEMS=1 \
  LUNG_BASE_URL="http://127.0.0.1:$port/v1" LUNG_MODEL=mock LUNG_API_KEY=x timeout 120 .lake/build/bin/lung-agent "List the asks." > "$T/list.out" 2>&1 && ran_case || fail "lung-agent could not list the seeded ledger: $(cat "$T/list.out")"
# the listing's size (the log prints only its first line) is at least the four titles and intents: all four were read, not just the first
chars=$(sed -n 's/^\[core\] list_asks call 0 -> \([0-9]*\) chars$/\1/p' "$T/list.out"); want=$(python3 -c 'import json,sys; print(sum(len(json.load(open(f"{sys.argv[1]}/{n}.json"))[k]) for n in range(1,5) for k in ("title","intent")))' "$T/ledger/asks")
[ -n "$chars" ] && [ "$chars" -ge "$want" ] && ran_case || fail "the chief's list_asks did not read all four asks (${chars:-no result} chars, expected at least $want)"
[ "$(wc -l < "$MOCK_LOG")" = 2 ] && ran_case || fail "expected exactly 2 scripted model calls, got $(wc -l < "$MOCK_LOG")"
kill "$srv"; srv=""
# 3. chief-run's pre-check, no model: a stub agent that only records that it was started
printf '#!/usr/bin/env bash\n[ "${1:-}" = ls ] || echo started >> "%s/stub.runs"\n' "$T" > "$T/stub"; chmod +x "$T/stub"
env LUNG_MAX_ITEMS=8 LUNG_LEDGER="file:$T/ledger" LUNG_CHIEF_DIR="$T/chief" LUNG_AGENT="$T/stub" LUNG_HOME="$T/home" LUNG_JOURNAL="$T/chief.journal" scripts/chief-run > "$T/cr.out" 2>&1 && ran_case || fail "chief-run failed: $(cat "$T/cr.out")"
grep -q "4 new asks" "$T/cr.out" && ran_case || fail "chief-run's pre-check does not see 4 open asks: $(cat "$T/cr.out")"
cp -a "$T/ledger" "$T/before"
"$seed" "$T/ledger" > "$T/out" 2>&1 && ran_case || fail "seeding twice failed: $(cat "$T/out")"
diff -r "$T/before" "$T/ledger" > /dev/null && ran_case || fail "seeding twice changed the ledger"
# 4. refusals: a scratch source with a good ask, one without Done-when, one without Intent, one whose JSON drifted
src() { rm -rf "$T/src"; mkdir -p "$T/src/asks"; cp docs/queue-seed/1.md docs/queue-seed/asks/1.json "$T/src/"; mv "$T/src/1.json" "$T/src/asks/"; }
refuses() {   # $1 = what; the seed must exit non-zero, name the file, and load nothing
  rm -rf "$T/l2"; if SEED_SRC="$T/src" "$seed" "$T/l2" > "$T/out" 2>&1; then fail "$1: was accepted"; fi
  grep -q "$2" "$T/out" && ran_case || fail "$1: the refusal does not say why: $(cat "$T/out")"
  [ -z "$(ls "$T/l2/asks" 2>/dev/null)" ] && ran_case || fail "$1: something was loaded"
}
src; printf '# Two\n\n## Intent\n\nDo two.\n' > "$T/src/2.md"; echo '{"issue":2,"title":"Two","intent":"Do two.","done_when":"","open":true}' > "$T/src/asks/2.json"
refuses "an ask without Done when" "2.md.*Done when"
src; printf '# Two\n\n## Intent\n\nDone when: two is done\n' > "$T/src/2.md"; echo '{"issue":2,"title":"Two","intent":"","done_when":"two is done","open":true}' > "$T/src/asks/2.json"
refuses "an ask without an Intent" "2.md.*Intent"
src; sed -i 's/"done_when": "[^"]*"/"done_when": "something else"/' "$T/src/asks/1.json"
refuses "a JSON that drifted from its .md" "1.json"
# 5. an existing, different ask is never overwritten
mkdir -p "$T/l3/asks"; echo '{"issue":1,"title":"Mine","intent":"mine","done_when":"mine","open":false}' > "$T/l3/asks/1.json"
if "$seed" "$T/l3" > "$T/out" 2>&1; then fail "an existing different ask was overwritten"; fi
grep -q '"Mine"' "$T/l3/asks/1.json" && ran_case || fail "the existing ask was changed"
[ ! -e "$T/l3/asks/2.json" ] && ran_case || fail "a refused seed loaded part of the asks"
ran_done test_seed_queue
echo "tier1: seed-queue: the four asks load as file-ledger JSON, the binary and chief-run read them, malformed asks are refused: ok"
