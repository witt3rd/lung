#!/usr/bin/env bash
# Tier 1: pool/claim's ROUTER (decisions 0030 section 4 and 0034). Offline: no model, no database, no paid call. The REAL `pool/claim --run` runs against a stub
# lung clone, a stub `scripts/task` (which records the launcher it was handed and commits one line), a stub lung-agent (whose `route` verb prints a scripted line or
# refuses, and whose `outcome` verb types the run `done`), a stub `doppler` and a stub `mise`. What that buys, read back from the files the run itself wrote:
#   * the host profile key `route` ABSENT (and 0, and any other value): nothing is asked, the launcher is the profile's single `model` and `agent_env` exactly
#     as today, and the item's outcome event carries NO routing member at all (not even a null one);
#   * with it 1: `lung-agent route` is run ONCE, on the item's own body, and the launcher it produces carries the line's `LUNG_MODEL` and `LUNG_REASONING`;
#   * with it 1 and the router REFUSING (a non-zero exit: a profile with no registry, an item field outside its ladder): the host's configured route is what the
#     agent runs, and the event records both sources as `default` with no class and no level (the router decided nothing, so nothing is claimed);
#   * the event records the whole decision TYPED (class, level, model, reasoning, and each field's source) whenever the key is 1.
set -euo pipefail
cd "$(dirname "$0")/.."
. .land/tool/lib/ran.sh       # ran_case counts each executed check, ran_done prints `ran: NAME: N cases`
. scripts/git-hermetic.sh  # hermetic git: no ambient config, explicit identity and branch
fail() { echo "tier1: pool claim route: $*" >&2; [ -f "${T:-/nonexistent}/last" ] && cat "$T/last" >&2; exit 1; }
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT

# ---- the tools the run must find on PATH: a mise that just runs what it wraps, a doppler that does the same (the real one is the launcher's seam, and the
# router goes through it too), and the
# item's agent binary, whose `outcome` verb is how a run's typed end is read and whose `route` verb is the router this test scripts
mkdir -p "$T/bin"
printf '#!/bin/sh\n[ "$1" = exec ] || exit 0; shift; [ "$1" = -- ] && shift\nexec "$@"\n' > "$T/bin/mise"; chmod +x "$T/bin/mise"
printf '#!/bin/sh\n[ "$1" = run ] || exit 0\nshift\nwhile [ $# -gt 0 ] && [ "$1" != -- ]; do shift; done\nshift\nexec "$@"\n' > "$T/bin/doppler"; chmod +x "$T/bin/doppler"
cat > "$T/bin/lung-agent" <<'AGENT'
#!/usr/bin/env bash
# the stub agent: `outcome` types the run done; `route` records its arguments and the item it was given, then prints the scripted line (or refuses)
case ${1:-} in
  outcome) echo '{"outcome":"done"}'; exit 0 ;;
  route)
    printf '%s' "${2:-}" > "$RTE_T/route.arg"
    printf 'call\n' >> "$RTE_T/route.calls"          # one line per call: how many times the router actually ran
    cp "${2:-}" "$RTE_T/route.item" 2>/dev/null || :
    [ ! -f "$RTE_T/route.refuse" ] || { echo "route: the host profile spells no classes registry" >&2; exit 2; }
    cat "$RTE_T/route.line"; exit 0 ;;
  *) exit 2 ;;
esac
AGENT
chmod +x "$T/bin/lung-agent"
export PATH="$T/bin:$PATH"

# ---- the item's repository (project other): one tracked file, a stub lander that ALWAYS refuses on exit 13 (Tier 1: a repairable failure, so a run has a
# REPAIR ROUND — which is what lets the test check the router ran ONCE for the whole run, not once per round), and a bare origin; the host's clone cache of
# it is $LUNG_HOME/repos/other, so pool/repo-cache finds it
git init -q --bare -b main "$T/origin.git"; git init -q -b main "$T/src"
printf 'hello\n' > "$T/src/notes.txt"; printf '# scratch\n' > "$T/src/AGENTS.md"
mkdir -p "$T/src/scripts"
printf '#!/usr/bin/env bash\necho "stub lander: Tier 1 refused this change"\nexit 13\n' > "$T/src/scripts/land-stub"; chmod +x "$T/src/scripts/land-stub"
git -C "$T/src" add -A; git -C "$T/src" commit -qm init
git -C "$T/src" remote add origin "$T/origin.git"; git -C "$T/src" push -q origin main

# ---- the stub lung clone: the one file of it that a foreign project's claim runs (scripts/task). It RECORDS the launcher pool/claim handed it — which is what
# the agent would be started with and how many rounds ran — then commits one line and exits 0.
L=$T/lung; mkdir -p "$L/scripts"
cat > "$L/scripts/task" <<'TASK'
#!/usr/bin/env bash
set -uo pipefail
printf 'round\n' >> "$RTE_T/rounds"                     # one line per worker round: a repair round shows here
printf '%s' "${LUNG_TASK_LAUNCH:-}" > "$RTE_T/launch"
wt=$LUNG_TASK_REPO.wt/agent-$1
[ ! -d "$wt" ] || { printf 'one line\n' >> "$wt/notes.txt"; git -C "$wt" commit -qam "the crew's change" 2>/dev/null || :; }
exit 0
TASK
chmod +x "$L/scripts/task"

# ---- one run: run NAME ROUTE-KEY-JSON ROUTE-LINE [REFUSE] [PROFILE-EXTRA]. ROUTE-KEY-JSON is the profile `route` value as JSON (`null`: the key is absent);
# PROFILE-EXTRA is a JSON object merged into the profile (a registry, the prices a class spells). The profile's own headroom readings are opened up (this is a
# stub host, and Tier 1 runs several of these at once: a real host's ceilings would skip the tick). Leaves $T/NAME/{out,rc,finished.json,launch,route.item}
run() {
  local h=$T/$1 rc=0 key=$2 line=$3 extra=${5:-}
  mkdir -p "$h/pool" "$h/repos"
  git clone -q --no-checkout "$T/origin.git" "$h/repos/other"
  printf '%s' "$line" > "$h/route.line"; [ "${4:-}" = refuse ] && : > "$h/route.refuse" || rm -f "$h/route.refuse"
  jq -nc --arg l "$L" --arg t "$T" --arg b "$T/bin/lung-agent" --argjson k "$key" --arg priced "${PRICED:-0}" --argjson x "${extra:-{\}}" \
    '{id:"h1", labels:["lean"], repos:{lung:$l}, repo_url:($t + "/{name}.git"), landers:{other:"scripts/land-stub"}, repair_rounds:2, lung_bin:$b, model:"m-configured", budget:120, wall_s:120, agent_env:{LUNG_REASONING:"low"},
      pressureCeil:1000, memCeil:1000, memFloorGB:0, diskFloorGB:0}
     + (if $k == null then {} else {route: $k} end) + $x
     | if $priced == "1" then del(.budget) + {usd_cap: 10, usd_per_mtok_in: 0.15, usd_per_mtok_out: 0.6, classes: {everyday: {model: "m-everyday", usd_per_mtok_in: 2, usd_per_mtok_out: 10}}} else . end' > "$h/host.json"
  printf '%s\n' '{"msg_id":1,"gen":0,"visible":true,"exhausted":false,"host":null,"enq_at":0,"vt_at":0,"db_now":0,"body":{"id":"r1","project":"other","priority":3,"intent":"delete the unused import from notes.txt WORK DISCIPLINE: read every file","route_class":"fast","route_reasoning":"high","done_when":"it is done"}}' > "$h/snap"
  : > "$h/outs"
  cat > "$h/pool/lung-q" <<Q
#!/usr/bin/env bash
case \$1 in
  snapshot) cat "$h/snap" ;;
  outcomes) cat "$h/outs" ;;
  claim) echo '{"msg_id":1,"gen":1,"body":{}}' ;;
  renew) exit 0 ;;
  finish) shift 4; printf '%s' "\$1" > "$h/finished.json"; exit 0 ;;
  ping) exit 0 ;;
  *) exit 2 ;;
esac
Q
  chmod +x "$h/pool/lung-q"
  LUNG_WORKER=real LUNG_HOME="$h" LUNG_HOST_PROFILE="$h/host.json" LUNG_Q="$h/pool/lung-q" LUNG_KEEP_RUN=off TMPDIR="$T" RTE_T="$h" \
    timeout 300 pool/claim --run > "$h/out" 2>&1 || rc=$?
  echo "$rc" > "$h/rc"; cp "$h/out" "$T/last"
}

# =============== A. the key ABSENT: the pool behaves exactly as it does today — the router is never run, the launcher is the profile's model and agent_env,
# and the outcome event carries no routing member at all
A=$T/a; run a null ''
[ "$(cat "$A/rc")" = 0 ] || fail "A: pool/claim itself failed: exit $(cat "$A/rc")"
[ ! -e "$A/route.arg" ] && ran_case || fail "A: the router ran with the host profile's route key absent"
grep -q 'LUNG_MODEL=m-configured' "$A/launch" && ran_case || fail "A: the launcher does not carry the profile's model: $(cat "$A/launch")"
grep -q 'LUNG_REASONING=low' "$A/launch" && ran_case || fail "A: the launcher lost the profile's agent_env reasoning: $(cat "$A/launch")"
[ "$(jq -r 'has("route")' "$A/finished.json")" = false ] && ran_case || fail "A: the event carries a routing member with the key absent: $(jq -c . "$A/finished.json")"
# A2: the key 0 (and any value but 1) is off too: nothing asked, nothing recorded
for k in 0 2 '"yes"'; do
  H=$T/a-$(echo "$k" | tr -d '"'); run "a-$(echo "$k" | tr -d '"')" "$k" ''
  [ ! -e "$H/route.arg" ] && [ "$(jq -r 'has("route")' "$H/finished.json")" = false ] && ran_case || fail "A2: the route key '$k' turned the router on (it is not 1)"
done

# =============== B. the key 1: the router runs ONCE on the item's own body, the launcher carries the line's model and reasoning, and the event records the
# whole decision typed
LINE='{"class":"everyday","level":"high","model":"m-everyday","reasoning":"high","classSource":"item","levelSource":"router"}'
B=$T/b; run b 1 "$LINE"
[ "$(cat "$B/rc")" = 0 ] || fail "B: pool/claim itself failed: exit $(cat "$B/rc")"
[ -f "$B/route.arg" ] && ran_case || fail "B: the router was not run with the key 1"
[ "$(jq -r .intent "$B/route.item")" != null ] && [ "$(jq -r .route_class "$B/route.item")" = fast ] && [ "$(jq -r .route_reasoning "$B/route.item")" = high ] && ran_case \
  || fail "B: the router was not given the item's own body: $(cat "$B/route.item")"
grep -q 'LUNG_MODEL=m-everyday' "$B/launch" && ran_case || fail "B: the launcher does not carry the route's model: $(cat "$B/launch")"
grep -q 'LUNG_REASONING=high' "$B/launch" && ran_case || fail "B: the launcher does not carry the route's reasoning level: $(cat "$B/launch")"
# the router's members are LAST in the launcher, so they win over the profile's `model` and `agent_env` for the agent process alone
[ "$(grep -o 'LUNG_MODEL=[^ ]*' "$B/launch" | tail -1)" = LUNG_MODEL=m-everyday ] && ran_case || fail "B: the route's model is not the last LUNG_MODEL of the launcher"
[ "$(grep -o 'LUNG_REASONING=[^ ]*' "$B/launch" | tail -1)" = LUNG_REASONING=high ] && ran_case || fail "B: the route's level is not the last LUNG_REASONING of the launcher"
[ "$(jq -r .route.routeClass "$B/finished.json")/$(jq -r .route.routeLevel "$B/finished.json")" = "everyday/high" ] && ran_case \
  || fail "B: the event does not record the class and the level, typed: $(jq -c . "$B/finished.json")"
# B2: THE BUDGET FOLLOWS THE ROUTE: with a usd_cap and the routed class's own prices (in 2, out 10 per M tokens) the agent's units are cap / max(in, out/4) = 10e6 / 2.5, and they are the
# LAST LUNG_BUDGET of the launcher; with an explicit `budget` in the profile (case B above) NOTHING is appended and the profile's units stand
PRICED=1 run b2 1 "$LINE"
[ "$(cat "$T/b2/rc")" = 0 ] && [ "$(grep -o 'LUNG_BUDGET=[^ ]*' "$T/b2/launch" | tail -1)" = LUNG_BUDGET=4000000 ] && ran_case \
  || fail "B2: the routed class's own prices did not set the budget to 4000000 units: $(grep -o 'LUNG_BUDGET=[^ ]*' "$T/b2/launch" | tr '\n' ' ')"
[ "$(grep -c 'LUNG_BUDGET=' "$B/launch")" = 1 ] && [ "$(grep -o 'LUNG_BUDGET=[^ ]*' "$B/launch")" = LUNG_BUDGET=120 ] && ran_case \
  || fail "B2: an explicit profile budget was overridden by the route: $(grep -o 'LUNG_BUDGET=[^ ]*' "$B/launch" | tr '\n' ' ')"
[ "$(jq -r .route.routeModel "$B/finished.json")/$(jq -r .route.routeReasoning "$B/finished.json")" = "m-everyday/high" ] && ran_case \
  || fail "B: the event does not record the model and the parameter, typed: $(jq -c . "$B/finished.json")"
[ "$(jq -r .route.routeClassSource "$B/finished.json")/$(jq -r .route.routeLevelSource "$B/finished.json")" = "item/router" ] && ran_case \
  || fail "B: the event does not record where each field came from: $(jq -c . "$B/finished.json")"
# B2: the router runs ONCE for the whole run, not once per repair round: the stub lander's exit 13 gives this run a REPAIR ROUND (two worker rounds, counted
# by the stub scripts/task), and the stub agent recorded exactly one route call
[ "$(wc -l < "$B/rounds")" = 2 ] && ran_case || fail "B2: the run did not make the repair round this case needs: $(wc -l < "$B/rounds") round(s)"
[ "$(wc -l < "$B/route.calls")" = 1 ] && ran_case || fail "B2: the router ran $(wc -l < "$B/route.calls") times for one run (it must run once, not once per round)"
grep -q 'route r1: class everyday (item), level high (router), model m-everyday, reasoning high' "$B/out" && ran_case \
  || fail "B2: the run does not say what it was routed to: $(grep 'route r1' "$B/out" || true)"

# =============== C. the key 1 and the router REFUSING (a non-zero exit: a profile with no registry, an item field outside its ladder): the host's CONFIGURED
# route is what the agent runs, both sources are recorded `default`, and no class and no level is claimed (the router decided nothing)
C=$T/c; run c 1 '' refuse
[ "$(cat "$C/rc")" = 0 ] || fail "C: a refusing router broke the run: exit $(cat "$C/rc")"
[ -f "$C/route.arg" ] && ran_case || fail "C: the router was not run at all"
grep -q 'LUNG_MODEL=m-configured' "$C/launch" && ran_case || fail "C: a refused routing did not fall back to the profile's model: $(cat "$C/launch")"
grep -q 'LUNG_REASONING=low' "$C/launch" && ran_case || fail "C: a refused routing lost the profile's agent_env reasoning: $(cat "$C/launch")"
[ "$(jq -r .route.routeClass "$C/finished.json")" = null ] && [ "$(jq -r .route.routeLevel "$C/finished.json")" = null ] && ran_case \
  || fail "C: a refused routing claimed a class or a level: $(jq -c . "$C/finished.json")"
[ "$(jq -r .route.routeClassSource "$C/finished.json")/$(jq -r .route.routeLevelSource "$C/finished.json")" = "default/default" ] && ran_case \
  || fail "C: a refused routing is not recorded as the host's default: $(jq -c . "$C/finished.json")"
[ "$(jq -r .route.routeModel "$C/finished.json")" = m-configured ] && ran_case || fail "C: the event does not name the model the run used: $(jq -c . "$C/finished.json")"
grep -q 'the router refused' "$C/out" && ran_case || fail "C: the run says nothing about the router's refusal: $(grep 'route r1' "$C/out" || true)"

# =============== D. THE CLASS'S CACHE KEY (`LungSpec.CacheMark`; the registry's `cache` value of a class, pool/README.md): with the key 1 the router chose
# `everyday`; a class entry that names `cache: breakpoint` makes the launcher carry LUNG_CACHE=breakpoint for the agent, a class entry WITHOUT the key appends
# nothing, and a DEFAULT route (the router refused: no class was chosen, so there is no entry to read) appends nothing either. With the key off nothing is read.
CACHE_CLASSES='{"classes":{"everyday":{"model":"m-everyday","cache":"breakpoint"}}}'
PLAIN_CLASSES='{"classes":{"everyday":{"model":"m-everyday"}}}'
D=$T/d; run d 1 "$LINE" "" "$PLAIN_CLASSES"
[ "$(cat "$D/rc")" = 0 ] || fail "D: pool/claim itself failed: exit $(cat "$D/rc")"
[ -z "$(grep -o 'LUNG_CACHE=[^ ]*' "$D/launch" || true)" ] && ran_case || fail "D: a class entry with no cache key appended LUNG_CACHE: $(cat "$D/launch")"
grep -q 'LUNG_MODEL=m-everyday' "$D/launch" && ran_case || fail "D: the routed class did not reach the launcher (the case is not testing what it says)"
D2=$T/d2; run d2 1 "$LINE" "" "$CACHE_CLASSES"
[ "$(cat "$D2/rc")" = 0 ] || fail "D2: pool/claim itself failed: exit $(cat "$D2/rc")"
[ "$(grep -o 'LUNG_CACHE=[^ ]*' "$D2/launch" | tail -1)" = LUNG_CACHE=breakpoint ] && ran_case || fail "D2: a class naming cache breakpoint did not export LUNG_CACHE: $(cat "$D2/launch")"
[ "$(grep -o 'LUNG_CACHE=[^ ]*' "$D2/launch" | wc -l)" = 1 ] && ran_case || fail "D2: the launcher carries more than one LUNG_CACHE: $(cat "$D2/launch")"
grep -q 'class everyday takes the cache marker' "$D2/out" && ran_case || fail "D2: the run does not say the class takes the marker: $(grep 'route r1' "$D2/out" || true)"
# the router's members stay LAST-ISH and the cache member is appended with them: the model member the router chose is still there
grep -q 'LUNG_MODEL=m-everyday' "$D2/launch" && ran_case || fail "D2: appending the cache member lost the route's model: $(cat "$D2/launch")"
# D3: the router refused (the host's configured route, no class chosen): nothing is read from the registry, so nothing is appended
D3=$T/d3; run d3 1 '' refuse "$CACHE_CLASSES"
[ "$(cat "$D3/rc")" = 0 ] && [ -z "$(grep -o 'LUNG_CACHE=[^ ]*' "$D3/launch" || true)" ] && ran_case || fail "D3: a default route appended a cache member: $(cat "$D3/launch" 2>/dev/null)"
# D4: the route key off: no registry is read at all, whatever it names
D4=$T/d4; run d4 null '' '' "$CACHE_CLASSES"
[ "$(cat "$D4/rc")" = 0 ] && [ -z "$(grep -o 'LUNG_CACHE=[^ ]*' "$D4/launch" || true)" ] && ran_case || fail "D4: the route key off appended a cache member: $(cat "$D4/launch" 2>/dev/null)"

ran_done test_pool_route
echo "tier1: pool claim route: ok"
