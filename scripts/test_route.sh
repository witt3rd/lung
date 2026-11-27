#!/usr/bin/env bash
# Offline test (a mock decisions endpoint: no network, NO PAID CALL) of the ROUTER: `lung-agent route ITEM-JSON-FILE` asks the decision model the two routing
# questions about the ITEM'S OWN WORDS and prints ONE JSON line with the class, the level, the model, the provider's reasoning parameter and where each field came
# from (LungSpec.RouteRun; decisions 0030 section 4 and 0034). What it covers that no theorem does: that the binary asks exactly the two questions, that the state
# it sends is the item's intent with the harness's own clause cut off (read from what the mock RECEIVED: nothing of the pool's WORK DISCIPLINE text reaches the
# model), that a spec-like intent routes high and a mechanical one low (the mock's scripted answers), that an explicit `route_class`/`route_reasoning` overrides
# ONLY its own field, that a failed judge gives the host's CONFIGURED default tagged `default` (and never a guess), that an unconfigured (class, level) pair
# resolves UPWARD to the nearest class the profile spells, and that a name outside a ladder, an item with no intent and a profile with no registry are refusals.
export LC_ALL=C
set -euo pipefail
cd "$(dirname "$0")/.."
. .land/tool/lib/ran.sh
srv=
stopmock() { [ -z "$srv" ] || kill "$srv" 2>/dev/null || true; srv=; }
T=$(mktemp -d); trap 'stopmock; rm -rf "$T"' EXIT
LOG=$T/log.jsonl; : > "$LOG"   # what the mock was sent (scripts/mock-decisions.py writes one line per request); cleared before each case
BIN=$PWD/.lake/build/bin/lung-agent
fail() { echo "tier1: route: $1" >&2; [ -f "$T/out" ] && cut -c1-600 "$T/out" >&2; exit 1; }
mock() {   # mock REPLIES-JSON: a decisions mock on a free port, ready when this returns (port printed, no sleep)
  stopmock
  local pf; pf=$(mktemp "$T/pf.XXXXXX")
  MOCK_DECISIONS_LOG="$LOG" python3 scripts/mock-decisions.py 0 "$1" > "$pf" & srv=$!
  for _ in $(seq 200); do grep -q '^PORT ' "$pf" && break; sleep 0.05; done
  port=$(sed -n 's/^PORT //p' "$pf"); rm -f "$pf"
  [ -n "$port" ] || { echo "route: the mock printed no port" >&2; kill "$srv" 2>/dev/null || true; exit 1; }
  URL="http://127.0.0.1:$port/decisions"
}
script() {   # script BODY [STATUS]: the mock's script for one reply (the body is a string, verbatim)
  python3 -c 'import json,sys
r = {"body": sys.argv[1]}
if len(sys.argv) > 2 and sys.argv[2]: r["status"] = int(sys.argv[2])
print(json.dumps({"replies": [r]}))' "$@"
}
# a good reply: the `reasoning` score over the four levels in their order, the `class` choice over the three classes in their order
good() { printf '{"answers":{"reasoning":{"type":"score","probabilities":{"0":%s,"1":%s,"2":%s,"3":%s}},"class":{"type":"choice","choice":"%s","probabilities":{"fast":%s,"everyday":%s,"frontier":%s}}}}' "$1" "$2" "$3" "$4" "$5" "$6" "$7" "$8"; }
# the host's profile: ONE class configured (`everyday`), so a `fast` or a `frontier` pair must resolve UPWARD; `normal` maps to `low` in THIS host's data
# (its provider has no middle value: nothing is mapped in code)
PROF=$T/host.json
cat > "$PROF" <<'JSON'
{"id":"h1","model":"m-configured","labels":["lean"],
 "classes":{"everyday":{"model":"m-everyday","levels":{"none":"none","low":"low","normal":"low","high":"high"}}},
 "route_default_class":"everyday","route_default_level":"normal",
 "agent_env":{"LUNG_REASONING":"low"}}
JSON
SPECKY="Rewrite the proof of Route.resolve_smallest so that its hypothesis is not vacuous, and add the witness theorem beside it WORK DISCIPLINE: read every file this item names in ONE call"
MECH="Delete the unused import from notes.txt WORK DISCIPLINE: read every file this item names in ONE call"
printf '%s' "$(jq -nc --arg i "$SPECKY" '{intent:$i}')" > "$T/item-spec.json"
printf '%s' "$(jq -nc --arg i "$MECH" '{intent:$i}')" > "$T/item-mech.json"
printf '%s' "$(jq -nc --arg i "$MECH" '{intent:$i, route_class:"fast"}')" > "$T/item-class.json"
printf '%s' "$(jq -nc --arg i "$MECH" '{intent:$i, route_reasoning:"high"}')" > "$T/item-level.json"
printf '%s' "$(jq -nc --arg i "$MECH" '{intent:$i, route_class:"fast", route_reasoning:"none"}')" > "$T/item-both.json"
printf '%s' '{"route_class":"fast"}' > "$T/item-nointent.json"
printf '%s' "$(jq -nc --arg i "$MECH" '{intent:$i, route_class:"fastt"}')" > "$T/item-bad.json"
printf '%s' '{"id":"h1","model":"m-configured"}' > "$T/host-none.json"
printf '%s' '{"id":"h1","model":"m-config","route_default_class":"fastt","route_default_level":"normal","classes":{"everyday":{"model":"m-everyday","levels":{"normal":"low"}}}}' > "$T/host-badclass.json"
cat > "$T/host-full.json" <<'JSON'
{"id":"h1","model":"m-configured","labels":["lean"],
 "classes":{"fast":{"model":"m-fast","levels":{"none":"none","low":"low"}},
            "everyday":{"model":"m-everyday","levels":{"none":"none","low":"low","normal":"low","high":"high"}},
            "frontier":{"model":"m-frontier","levels":{"high":"high","max":"max"}}},
 "route_default_class":"everyday","route_default_level":"normal"}
JSON
# route ITEM [ENV...]: the binary against the mock, the profile and the URL; leaves $T/out (stdout and stderr) and $T/rc
route() {
  local item=$1; shift
  : > "$LOG"
  rc=0; env -u LUNG_JUDGE_MODEL -u LUNG_JUDGE_TIMEOUT_MS LUNG_HOME="$T/home" LUNG_HOST_PROFILE="${PROF_OVERRIDE:-$PROF}" \
    LUNG_JUDGE_URL="$URL" OPENROUTER_API_KEY=k "$@" timeout 60 "$BIN" route "$item" > "$T/out" 2>&1 || rc=$?
}
field() { python3 -c 'import json,sys
d = json.loads(open(sys.argv[1]).read().splitlines()[0])
print(d.get(sys.argv[2]))' "$T/out" "$1" 2>/dev/null || true; }
one() { [ "$(wc -l < "$T/out")" = 1 ] || fail "the command did not print exactly one line: $(cat "$T/out")"; }
# A: a SPEC-LIKE intent routes HIGH, and a class the host does not serve at that level resolves UPWARD: the mock scores `high` (index 3) and chooses
# `fast`; the host's profile spells `everyday` only, so (fast, high) is not an entry and `Route.resolve` walks up to `everyday` — the measured
# class/level contradiction (a brief scored `high` but `fast`) handled as DATA
mock "$(script "$(good 0.01 0.02 0.07 0.9 fast 0.9 0.05 0.05)")"
route "$T/item-spec.json"
one; [ "$rc" = 0 ] || fail "A: a good reply did not route (exit $rc): $(cat "$T/out")"
[ "$(field level)" = high ] && [ "$(field levelSource)" = router ] && ran_case || fail "A: a spec-like intent did not route high from the router: $(cat "$T/out")"
[ "$(field class)" = fast ] && [ "$(field classSource)" = router ] && ran_case || fail "A: the class the judge chose is not the line's: $(cat "$T/out")"
[ "$(field model)" = m-everyday ] && [ "$(field reasoning)" = high ] && ran_case || fail "A: (fast, high) did not resolve up to the host's (everyday, high) route: $(cat "$T/out")"
# A2: WHAT was asked, and about WHAT: the two questions of RouteQuestions, one state key, the bearer; and the state holds NO word of the harness's own clause
# (the pool appends its WORK DISCIPLINE text to every intent, and decision 0034 measured that the harness's prose inflates the score)
A2=$(python3 - "$LOG" <<'PY'
import json, sys
rows = [json.loads(l) for l in open(sys.argv[1])]
ok = len(rows) == 1 and rows[0]["questions"] == ["class", "reasoning"] and rows[0]["state_keys"] == ["task"] \
    and rows[0]["auth"] == "Bearer k" and "DISCIPLINE" not in json.dumps(rows[0])
print("ok" if ok else f"no: {rows}")
PY
)
[ "$A2" = ok ] && ran_case || fail "A2: the questions, the state's keys or the bearer are not the router's own: $A2"
# B: a MECHANICAL intent routes LOW: the mock scores `none` (index 0) and chooses `fast`; (fast, none) is not an entry either, so the class resolves up to
# `everyday` and the level stays `none` — the level is the judge's, the class is the registry's
mock "$(script "$(good 0.7 0.2 0.07 0.03 fast 0.9 0.07 0.03)")"
route "$T/item-mech.json"
one; [ "$rc" = 0 ] || fail "B: a mechanical intent did not route: $(cat "$T/out")"
[ "$(field level)" = none ] && [ "$(field levelSource)" = router ] && ran_case || fail "B: a mechanical intent did not route none from the router: $(cat "$T/out")"
[ "$(field class)" = fast ] && [ "$(field model)" = m-everyday ] && [ "$(field reasoning)" = none ] && ran_case || fail "B: (fast, none) is not the host's (everyday, none) route: $(cat "$T/out")"
# C: an explicit `route_class` overrides ONLY the class: the level is still the judge's (here `high`), and the class is the item's, whatever the judge
# chose (a class no route of this host serves would be a refusal: an explicit field is a value, not a guarantee)
mock "$(script "$(good 0.03 0.04 0.03 0.9 everyday 0.9 0.07 0.03)")"
route "$T/item-class.json"
one; [ "$rc" = 0 ] || fail "C: an explicit class did not route: $(cat "$T/out")"
[ "$(field class)" = fast ] && [ "$(field classSource)" = item ] && ran_case || fail "C: the item's explicit class is not the line's: $(cat "$T/out")"
[ "$(field level)" = high ] && [ "$(field levelSource)" = router ] && ran_case || fail "C: an explicit class overrode the level too: $(cat "$T/out")"
# C2: an explicit `route_reasoning` overrides ONLY the level (the mirror)
mock "$(script "$(good 0.01 0.02 0.07 0.9 everyday 0.9 0.05 0.05)")"
route "$T/item-level.json"
one; [ "$rc" = 0 ] || fail "C2: an explicit reasoning level did not route: $(cat "$T/out")"
[ "$(field level)" = high ] && [ "$(field levelSource)" = item ] && ran_case || fail "C2: the item's explicit level is not the line's: $(cat "$T/out")"
[ "$(field class)" = fast ] && [ "$(field classSource)" = router ] && ran_case || fail "C2: an explicit level overrode the class too: $(cat "$T/out")"
# C3: both explicit: the judge's answers decide nothing, and BOTH sources are `item`
mock "$(script "$(good 0.01 0.02 0.07 0.9 fast 0.9 0.05 0.05)")"
route "$T/item-both.json"
one; [ "$rc" = 0 ] || fail "C3: both explicit fields did not route: $(cat "$T/out")"
[ "$(field class)" = fast ] && [ "$(field classSource)" = item ] && [ "$(field level)" = none ] && [ "$(field levelSource)" = item ] && ran_case \
  || fail "C3: the item's two fields are not the line's: $(cat "$T/out")"
[ "$(field model)" = m-everyday ] && [ "$(field reasoning)" = none ] && ran_case || fail "C3: the (fast, none) pair did not resolve up to the host's (everyday, none): $(cat "$T/out")"
# D: a FAILED judge gives the host's CONFIGURED default, tagged `default` — an HTTP 500, a body that is not JSON, a missing answer and a wrong-typed answer are
# all the same failed judgement (decision 0026: an error, never an answer)
bad() {   # bad NAME BODY [STATUS]: the reply, then the assertion that both fields are the host's configured default
  mock "$(script "$2" "${3:-}")"
  route "$T/item-mech.json"
  one; [ "$rc" = 0 ] || fail "$1: a failed judgement did not still route (exit $rc): $(cat "$T/out")"
  [ "$(field class)" = everyday ] && [ "$(field classSource)" = default ] && [ "$(field level)" = normal ] && [ "$(field levelSource)" = default ] && ran_case \
    || fail "$1: a failed judgement did not give the host's configured default, tagged default: $(cat "$T/out")"
  [ "$(field model)" = m-everyday ] && [ "$(field reasoning)" = low ] && ran_case \
    || fail "$1: the configured default's route is not the host's (everyday, normal -> low in its own data): $(cat "$T/out")"
}
bad D1 '{"answers": this is not json'
bad D2 '{"answers":{"reasoning":{"type":"score","probabilities":{"0":1}}}}'          # a missing class answer
bad D3 '{"answers":{"reasoning":{"type":"choice","choice":"high","probabilities":{"high":1}},"class":{"type":"noul","noul":1}}}'   # both wrong-typed
bad D4 '{"answers":{"reasoning":{"type":"score","probabilities":{"0":1,"1":0,"2":0}},"class":{"type":"choice","choice":"fast","probabilities":{"fast":1,"everyday":0,"frontier":0}}}}'   # a score one short
bad D5 '{"error":{"message":"upstream is down"}}' 500
# D6: no key at all: the call is not made, and the judgement fails closed the same way (nothing is asked, nothing is invented)
mock "$(script "$(good 0.01 0.02 0.07 0.9 fast 0.9 0.05 0.05)")"
: > "$LOG"
rc=0; env -u OPENROUTER_API_KEY LUNG_HOME="$T/home" LUNG_HOST_PROFILE="$PROF" LUNG_JUDGE_URL="$URL" timeout 60 "$BIN" route "$T/item-mech.json" > "$T/out" 2>&1 || rc=$?
one; [ "$rc" = 0 ] && [ "$(field classSource)" = default ] && [ "$(field levelSource)" = default ] && [ "$(wc -l < "$LOG")" = 0 ] && ran_case \
  || fail "D6: without a key something was asked, or the defaults are not tagged default: $(cat "$T/out")"
# E: a CONFIGURED pair comes back unchanged, with ITS parameter: the judge chooses `everyday` + `normal`, the host spells (everyday, normal), and the
# provider value there is the host's own choice for a level its ladder calls `normal` (this host maps it to `low`: nothing is mapped in code)
mock "$(script "$(good 0.05 0.05 0.8 0.1 everyday 0.05 0.9 0.05)")"
route "$T/item-mech.json"
one; [ "$rc" = 0 ] || fail "E: a configured pair did not route: $(cat "$T/out")"
[ "$(field class)" = everyday ] && [ "$(field level)" = normal ] && [ "$(field model)" = m-everyday ] && [ "$(field reasoning)" = low ] && ran_case \
  || fail "E: a configured pair did not come back unchanged with the host's parameter for it: $(cat "$T/out")"
# F: a pair NOTHING at or above serves is a REFUSAL (exit 2, one line, nothing routed): the judge chooses `frontier` with `high`, and this host spells
# `everyday` only, which is BELOW frontier — `Route.resolve` walks up, never down, so there is no route (the claim then keeps the host's configured route)
mock "$(script "$(good 0.02 0.03 0.05 0.9 frontier 0.05 0.05 0.9)")"
route "$T/item-spec.json"
[ "$rc" = 2 ] && grep -q "serves no high at or above frontier" "$T/out" && ran_case || fail "F: a pair nothing at or above serves was not refused: rc=$rc $(cat "$T/out")"
# F2: the same profile with `frontier` ALSO spelled: (frontier, high) is an entry, and the registry serves it
PROF_OVERRIDE=$T/host-full.json route "$T/item-spec.json"
one; [ "$rc" = 0 ] && [ "$(field class)" = frontier ] && [ "$(field model)" = m-frontier ] && [ "$(field reasoning)" = high ] && ran_case \
  || fail "F2: a pair the host spells was not served by it: rc=$rc $(cat "$T/out")"
PROF_OVERRIDE=
# G: REFUSALS at admission, all exit 2 with one line and nothing routed: an item whose route_class is not a class, an item with no intent, a profile that
# spells no registry, a profile whose fallback class is not a class
mock "$(script "$(good 0.1 0.1 0.1 0.1 fast 0.9 0.05 0.05)")"
route "$T/item-bad.json"
[ "$rc" = 2 ] && grep -q "route_class 'fastt' is not a class (fast, everyday, frontier)" "$T/out" && ran_case || fail "G: a name outside the class ladder was not refused: rc=$rc $(cat "$T/out")"
route "$T/item-nointent.json"
[ "$rc" = 2 ] && grep -q "the item has no intent" "$T/out" && ran_case || fail "G2: an item with no intent was not refused: rc=$rc $(cat "$T/out")"
PROF_OVERRIDE=$T/host-none.json route "$T/item-mech.json"
[ "$rc" = 2 ] && grep -q "spells no classes registry" "$T/out" && ran_case || fail "G3: a profile with no registry was not refused: rc=$rc $(cat "$T/out")"
PROF_OVERRIDE=$T/host-badclass.json route "$T/item-mech.json"
[ "$rc" = 2 ] && grep -q "spells no classes registry" "$T/out" && ran_case || fail "G4: a profile whose route_default_class is not a class was not refused: rc=$rc $(cat "$T/out")"
PROF_OVERRIDE=
# I: ADMISSION (pool/enqueue and pool/task): a `--class`/`--reasoning` name is validated against its ladder BEFORE the send, so an unknown name is
# refused with a clear message and never stored; a known one is stored as the item's route_class/route_reasoning, beside its WORK class (`class`)
Q=$T/lung-q
printf '#!/bin/sh\ncase $1 in send) printf "%%s" "$4" > "%s/sent"; exit 0;; *) exit 2;; esac\n' "$T" > "$Q"; chmod +x "$Q"   # send QUEUE ID BODY
printf 'project: lung\nintent: do a thing\ndone-when: it is done\n' > "$T/brief"
enq() {   # enq [FLAGS...]: pool/enqueue add with the stub store; leaves $T/enq.rc and $T/enq.out (stdout and stderr)
  local rc=0
  LUNG_Q="$Q" LUNG_ROOT="$PWD" LUNG_CHECK=/nonexistent TMPDIR="$T" timeout 60 pool/enqueue add x1 --brief "$T/brief" --no-backlog "$@" > "$T/enq.out" 2>&1 || rc=$?
  echo "$rc" > "$T/enq.rc"; : > "$T/sent"
}
sent() { python3 -c 'import json,sys
line = [l for l in open(sys.argv[1]) if l.startswith("enqueued x1: ")]
print(",".join(f"{k}={json.loads(line[0][len("enqueued x1: "):])[k]}" for k in sys.argv[2:] if k in json.loads(line[0][len("enqueued x1: "):])) if line else "no item")' "$T/enq.out" "${@:-x}"; }
enq
[ "$(cat "$T/enq.rc")" = 0 ] && [ "$(sent class route_class route_reasoning)" = class=impl ] && ran_case || fail "I: a plain item did not keep its WORK class alone: $(cat "$T/enq.out")"
enq --class fast --reasoning high
[ "$(cat "$T/enq.rc")" = 0 ] && [ "$(sent class route_class route_reasoning)" = class=impl,route_class=fast,route_reasoning=high ] && ran_case \
  || fail "I: --class/--reasoning were not stored beside the item's WORK class: $(cat "$T/enq.out")"
for bad in "--class fastt" "--reasoning lots" "--class Frontier" "--reasoning normal2"; do
  # shellcheck disable=SC2086
  enq $bad
  [ "$(cat "$T/enq.rc")" = 2 ] && grep -q "enqueue: refused: the item's route_" "$T/enq.out" && ran_case || fail "I: '$bad' was not refused at admission, or without a clear message: $(cat "$T/enq.out")"
done
# I3: pool/task passes --deps through: the item is sent with its dependencies, so a plan can be queued whole and release itself as each dependency lands
rc=0; LUNG_Q="$Q" TMPDIR="$T" timeout 60 pool/task lung "a dependent one" --done-when "it is done" --deps "dep-one-aaaaaa,dep-two-bbbbbb" > "$T/task.out" 2>&1 || rc=$?
[ "$rc" = 0 ] && python3 -c 'import json,sys
d=json.loads(open(sys.argv[1]).read())
print("ok" if d.get("deps")==["dep-one-aaaaaa","dep-two-bbbbbb"] else "no: "+str(d))' "$T/sent" | grep -qx ok && ran_case \
  || fail "I3: pool/task did not pass --deps through: rc=$rc $(cat "$T/task.out")"
# I2: pool/task passes them through (its own command line, its own refusal), so the harness's one entry can name an item's route
rc=0; LUNG_Q="$Q" TMPDIR="$T" timeout 60 pool/task lung "a mechanical one" --done-when "it is done" --class fast --reasoning none > "$T/task.out" 2>&1 || rc=$?
[ "$rc" = 0 ] && python3 -c 'import json,sys
d=json.loads(open(sys.argv[1]).read())
print("ok" if d.get("route_class")=="fast" and d.get("route_reasoning")=="none" else "no: "+str(d))' "$T/sent" | grep -qx ok && ran_case \
  || fail "I2: pool/task did not pass --class/--reasoning through: rc=$rc $(cat "$T/task.out")"
rc=0; LUNG_Q="$Q" TMPDIR="$T" timeout 60 pool/task lung "a mechanical one" --done-when "it is done" --class fastt > "$T/task.out" 2>&1 || rc=$?
[ "$rc" = 2 ] && grep -q "enqueue: refused: the item's route_class 'fastt'" "$T/task.out" && ran_case || fail "I2: pool/task accepted an unknown class: rc=$rc $(cat "$T/task.out")"
# I4: pool/task passes --allowance-usd and --fuse-usd through
rc=0; LUNG_Q="$Q" TMPDIR="$T" timeout 60 pool/task lung "a budgeted one" --done-when "it is done" --allowance-usd 2 --fuse-usd 25 > "$T/task.out" 2>&1 || rc=$?
[ "$rc" = 0 ] && python3 -c 'import json,sys
d=json.loads(open(sys.argv[1]).read())
print("ok" if d.get("allowance_usd")=="2" and d.get("fuse_usd")=="25" else "no: "+str(d))' "$T/sent" | grep -qx ok && ran_case   || fail "I4: pool/task did not pass --allowance-usd/--fuse-usd through: rc=$rc $(cat "$T/task.out")"
# I5: pool/task preserves full multiline intent with newlines and stores dedicated friendly title (--title and fallback)
rc=0; LUNG_Q="$Q" TMPDIR="$T" timeout 60 pool/task lung $'## Heading\n\n- item one\n- item two' --title "Friendly short title" --done-when "it is done" > "$T/task.out" 2>&1 || rc=$?
[ "$rc" = 0 ] && python3 -c 'import json,sys
d=json.loads(open(sys.argv[1]).read())
ok = d.get("title")=="Friendly short title" and "## Heading\n\n- item one\n- item two" in d.get("intent","")
print("ok" if ok else "no: "+str(d))' "$T/sent" | grep -qx ok && ran_case || fail "I5a: pool/task --title or multiline intent failed: rc=$rc $(cat "$T/task.out")"
rc=0; LUNG_Q="$Q" LUNG_API_KEY= OPENROUTER_API_KEY= TMPDIR="$T" timeout 60 pool/task lung $'First line summary that is long enough to test word-boundary clamping without cutting mid-word\n\n## Details\n- bullet' --done-when "it is done" > "$T/task.out" 2>&1 || rc=$?
[ "$rc" = 0 ] && python3 -c 'import json,sys
d=json.loads(open(sys.argv[1]).read())
t = d.get("title","")
ok = len(t) <= 80 and not t.endswith("mid-w…") and "## Details\n- bullet" in d.get("intent","")
print("ok" if ok else "no: "+str(d))' "$T/sent" | grep -qx ok && ran_case || fail "I5b: pool/task fallback title or multiline intent failed: rc=$rc $(cat "$T/task.out")"
# I6: pool/task passes --goal and --initiative through
rc=0; LUNG_Q="$Q" TMPDIR="$T" timeout 60 pool/task lung "a goal-linked one" --done-when "it is done" --goal reliability --initiative durable-queue > "$T/task.out" 2>&1 || rc=$?
[ "$rc" = 0 ] && python3 -c 'import json,sys
d=json.loads(open(sys.argv[1]).read())
print("ok" if d.get("goal")=="reliability" and d.get("initiative")=="durable-queue" else "no: "+str(d))' "$T/sent" | grep -qx ok && ran_case || fail "I6: pool/task did not pass --goal/--initiative through: rc=$rc $(cat "$T/task.out")"
ran_done test_route
echo "enqueue/task refuse an unknown --class/--reasoning at admission and store a known one; route: the two routing questions about the item's own words (the harness's clause cut off), a spec-like intent high and a mechanical one low, an explicit field overriding only itself, a failed judge gives the configured default tagged default, a configured pair unchanged and an unconfigured one resolving upward, and every refusal at admission: ok"
