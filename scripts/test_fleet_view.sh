#!/usr/bin/env bash
# Offline test of `lung-queue fleet-view TENANT` (LungSpec.FleetViewRun): the product binary at its process boundary, with a fake `psql` (the store: it answers the snapshot and the outcomes
# from files) and a throwaway host profile and charters directory. What it pins: the document is valid JSON with the six sections; a known set of rows gives the exact expected document (a golden:
# the clock is the only thing the binary reads that the test cannot fix, so the rows are chosen to make no section depend on it: a charter without a budget, a bucket longer than the age of the pool);
# a profile without `fleet_bucket_seconds` is refused with the typed message that says the key is missing, and the store is never asked; a malformed row is one `unreadableRow` alert beside the rows that read, and a landed outcome without a sha is a landed row with a null sha (exit 0, the document printed).
set -euo pipefail
cd "$(dirname "$0")/.."
. .land/tool/lib/ran.sh
Q=$PWD/.lake/build/bin/lung-queue
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
fail() { echo "tier1: fleet-view: $1" >&2; [ ! -f "$T/err" ] || sed 's/^/     | /' "$T/err" >&2; exit 1; }
mkdir -p "$T/bin" "$T/home" "$T/charters"
cat > "$T/bin/psql" <<PSQL
#!/bin/sh
q=\$(cat); printf '%s\n' "\$q" >> "$T/log"
case "\$q" in
  *lung.snapshot*) cat "$T/snapshot";;
  *lung.outcomes*) cat "$T/outcomes";;
esac
PSQL
chmod +x "$T/bin/psql"
body() { printf '{"id":"%s","deps":%s,"keys":[],"class":"impl","needs":["lean"],"project":"%s","retries":1,"priority":5,"intent":"%s"}' "$1" "$2" "$3" "$4"; }
live() { printf '{"msg_id":%s,"gen":%s,"visible":%s,"exhausted":false,"host":%s,"enq_at":1000,"vt_at":1000,"db_now":2000,"body":%s}\n' "$1" "$2" "$3" "$4" "$5"; }
{ live 1 0 true null "$(body a '[]' p 'first line\nsecond')"; live 2 0 true null "$(body b '["a"]' p 'wait')"; live 3 1 false '"h1"' "$(body w '[]' p 'run')"; } > "$T/snapshot"
printf '{"msg_id":10,"id":"d","gen":1,"host":"h1","at":1000,"body":{"outcome":"landed","kind":"verified","landedSha":"abc1234","project":"p","spentPico":5,"wallS":7}}\n' > "$T/outcomes"
echo '{"project":"p","repoUrl":"u","version":1}' > "$T/charters/p.json"
echo 'not a charter' > "$T/charters/notes.txt"
jq -n '{id:"h1", queue:{host:"x", port:6000, db:"d"}, fleet_bucket_seconds:100000000000}' > "$T/profile.json"
view() { env -i PATH="$T/bin:$PATH" HOME="$T" LUNG_HOME="$T/home" LUNG_HOST_PROFILE="${PROFILE:-$T/profile.json}" LUNG_CHARTERS_DIR="$T/charters" LUNG_POOL_PSQL="$T/bin/psql" "$Q" fleet-view "$@" > "$T/out" 2> "$T/err"; }

# valid JSON, the tenant, the six sections
rc=0; view acme || rc=$?
[ "$rc" = 0 ] && jq -e . "$T/out" > /dev/null && ran_case || fail "the document is not valid JSON (exit $rc)"
[ "$(jq -r '.tenant' "$T/out")" = acme ] && [ "$(jq -c '.sections | keys' "$T/out")" = '["alerts","digest","portfolio","queue","trend","workers"]' ] && ran_case || fail "the document lacks the tenant or one of the six sections"
[ "$(jq -c '.sections.queue | map(.row.id)' "$T/out")" = '["a","b","d","w"]' ] && ran_case || fail "the queue is not one row per item in key order"
# the golden: the exact sections for these rows
# the one thing the binary takes from the clock that the rows cannot fix is a worker's seconds since its claim (the snapshot has no claim time: it counts from the enqueue time): it is checked to be
# a number and set to null before the comparison with the golden
[ "$(jq -r '.sections.workers[0].row.since_seconds | type' "$T/out")" = number ] && ran_case || fail "a worker's since_seconds is not a number"
jq -S -c '.sections.workers[].row.since_seconds = null' "$T/out" > "$T/got.json"
GOLDEN=scripts/golden/fleet_view.json
[ "$(cat "$T/got.json")" = "$(cat "$GOLDEN")" ] && ran_case || { diff <(jq . "$GOLDEN") <(jq . "$T/got.json") >&2 || true; fail "the document is not the golden $GOLDEN"; }
# the same pool in another order of rows is the same document (the sections are in key order)
{ tail -n 1 "$T/snapshot"; head -n 2 "$T/snapshot"; } > "$T/snapshot.2"; cp "$T/snapshot" "$T/snapshot.1"; cp "$T/snapshot.2" "$T/snapshot"
view acme && [ "$(jq -S -c '.sections.workers[].row.since_seconds = null' "$T/out")" = "$(cat "$T/got.json")" ] && ran_case || fail "the document depends on the order the store listed the rows in"
cp "$T/snapshot.1" "$T/snapshot"
# a profile without the key is refused with the typed message: no `fleet_bucket_seconds`, the key is missing; the store is never asked
jq 'del(.fleet_bucket_seconds)' "$T/profile.json" > "$T/profile.nobucket.json"; rm -f "$T/log"
rc=0; PROFILE="$T/profile.nobucket.json" view acme || rc=$?
[ "$rc" = 2 ] && grep -q 'has no `fleet_bucket_seconds`' "$T/err" && grep -q 'the key is missing' "$T/err" && [ ! -s "$T/out" ] && [ ! -e "$T/log" ] && ran_case || fail "a profile without fleet_bucket_seconds was not refused with the typed message (exit $rc)"
# a value that is not a positive whole number is refused, naming the key
for v in 0 '"x"' -5 1.5; do
  jq --argjson v "$v" '.fleet_bucket_seconds = $v' "$T/profile.json" > "$T/profile.bad.json"
  rc=0; PROFILE="$T/profile.bad.json" view acme || rc=$?
  [ "$rc" = 2 ] && grep -q 'fleet_bucket_seconds' "$T/err" && [ ! -s "$T/out" ] && ran_case || fail "a bucket of $v was not refused (exit $rc)"
done
# a malformed row is NOT the end of the view: the document prints (exit 0), the readable rows are those of the same pool without it, and the row is one `unreadableRow` alert
cp "$T/snapshot" "$T/snapshot.good"; echo 'this is not a row' >> "$T/snapshot"
rc=0; view acme || rc=$?
[ "$rc" = 0 ] && [ "$(jq -c '.sections.alerts | map(.row | [.kind, .subject])' "$T/out")" = '[["unreadableRow","snapshot row 4"]]' ] \
  && [ "$(jq -S -c '.sections.queue' "$T/out")" = "$(jq -S -c '.sections.queue' "$T/got.json")" ] && ran_case || fail "a snapshot row that is not JSON blanked the view or was not one alert (exit $rc)"
sed 's/"gen":1/"gen":"x"/' "$T/snapshot.good" > "$T/snapshot"
rc=0; view acme || rc=$?
[ "$rc" = 0 ] && [ "$(jq -c '.sections.alerts | map(.row | [.kind, .subject])' "$T/out")" = '[["unreadableRow","snapshot row 3"]]' ] && [ "$(jq -r '.sections.alerts[0].row.message_id' "$T/out")" = 3 ] \
  && [ "$(jq -r '.sections.alerts[0].row.project' "$T/out")" = p ] && [ "$(jq -c '.sections.queue | map(.row.id)' "$T/out")" = '["a","b","d"]' ] && ran_case || fail "a snapshot row with a field of the wrong type was not one alert next to the others (exit $rc)"
cp "$T/snapshot.good" "$T/snapshot"
# a landed outcome WITHOUT a sha is a landed row with a null sha, and one malformed outcome is an alert beside it: the document prints, exit 0
echo '{"msg_id":11,"id":"e","gen":1,"host":"h1","at":1000,"body":{"outcome":"landed","project":"p"}}' >> "$T/outcomes"
echo '{"msg_id":12,"id":"f","gen":1,"host":"h1","at":1000,"body":{"outcome":"finished","project":"p"}}' >> "$T/outcomes"
rc=0; view acme || rc=$?
[ "$rc" = 0 ] && [ "$(jq -c '.sections.queue[] | select(.key == "e") | .row | [.state, .landed_sha]' "$T/out")" = '["landed",null]' ] \
  && [ "$(jq -c '.sections.queue[] | select(.key == "d") | .row | [.state, .landed_sha]' "$T/out")" = '["landed","abc1234"]' ] \
  && [ "$(jq -c '.sections.alerts | map(.row | [.kind, .subject])' "$T/out")" = '[["unreadableRow","outcomes row 3"]]' ] \
  && [ "$(jq -r '.sections.portfolio[0].row.alerts' "$T/out")" = 1 ] && ran_case || fail "a landed outcome without a sha, and a malformed outcome, were not a null-sha landed row and one alert (exit $rc)"
sed -i '$d' "$T/outcomes"; sed -i '$d' "$T/outcomes"
# a charter that does not decode is refused too
printf '{"project":"p","repoUrl":""}' > "$T/charters/bad.json"; sed -i '$d' "$T/outcomes"
rc=0; view acme || rc=$?
[ "$rc" = 2 ] && grep -q 'bad.json does not decode' "$T/err" && [ ! -s "$T/out" ] && ran_case || fail "a charter that does not decode was not refused (exit $rc)"
rm "$T/charters/bad.json"
# WHAT AN ALERT MEANS (`FleetProject.needsPerson`), with the profile's `fleet_alert_window_seconds` 86400 and `fleet_auto_retry_kinds` [runFailed, noAccess]: an old block, a block superseded by a landed retry, a recent infrastructure block whose retry is in flight and
# a recent block that needs a person: exactly ONE alert (its kind, subject, title and project); a worker with a beat file 20 minutes old is idle 1200 seconds (the clock is the binary's: a few seconds of slack), a worker with no record has null; its spend is null, never 0
cp "$T/outcomes" "$T/outcomes.good"; cp "$T/snapshot" "$T/snapshot.good"
now=$(date +%s)
blk() { printf '{"msg_id":%s,"id":"%s","gen":1,"host":"h1","at":%s,"body":{"outcome":"blocked","kind":"%s","project":"p"}}\n' "$1" "$2" "$3" "$4"; }
{ cat "$T/outcomes.good"; blk 20 old $((now - 200000)) fuse; blk 21 sup $((now - 100)) fuse
  printf '{"msg_id":22,"id":"sup-retry","gen":1,"host":"h1","at":%s,"body":{"outcome":"landed","landedSha":"abc1234","project":"p"}}\n' "$((now - 50))"
  blk 23 infra $((now - 100)) runFailed; blk 24 need $((now - 100)) fuse; } > "$T/outcomes"
{ cat "$T/snapshot.good"; live 30 0 true null "$(body infra-retry '[]' p 'retry')"; live 31 1 false '"h1"' "$(body w2 '[]' p 'second')"; } > "$T/snapshot"
mkdir -p "$T/home/runs/w" "$T/scratch/journals"; echo "$T/scratch" > "$T/home/runs/w/scratch"
touch -d '20 minutes ago' "$T/scratch/journals/task-w.journal.beat"
jq '.fleet_alert_window_seconds = 86400 | .fleet_auto_retry_kinds = ["runFailed","noAccess"]' "$T/profile.json" > "$T/profile.alerts.json"
rc=0; PROFILE="$T/profile.alerts.json" view acme || rc=$?
[ "$rc" = 0 ] && [ "$(jq -c '.sections.alerts | map(.row | [.kind, .subject, .title, .project])' "$T/out")" = '[["fuse","need","","p"]]' ] && ran_case || fail "the alerts were not exactly the one block that needs a person (exit $rc)"
[ "$(jq -r '.sections.portfolio[0].row.alerts' "$T/out")" = 1 ] && ran_case || fail "the portfolio row does not count the one alert"
idle=$(jq -r '.sections.workers[] | select(.row.item == "w") | .row.idle_seconds' "$T/out")
[ "$idle" -ge 1200 ] && [ "$idle" -le 1210 ] && ran_case || fail "a worker with a beat file 20 minutes old is not idle about 1200 seconds (got $idle)"
[ "$(jq -r '.sections.workers[] | select(.row.item == "w2") | .row.idle_seconds' "$T/out")" = null ] && [ "$(jq -r '.sections.workers[] | select(.row.item == "w2") | .row.spent_pico' "$T/out")" = null ] && ran_case || fail "a worker with no record has idle_seconds and spent_pico null"
# without the two keys, every unresolved block is an alert (no window, no auto-retry kinds): old, infra (its retry is in flight: still no alert) and need
rc=0; view acme || rc=$?
[ "$rc" = 0 ] && [ "$(jq -c '.sections.alerts | map(.row.subject)' "$T/out")" = '["need","old"]' ] && ran_case || fail "with no keys the unresolved blocks were not the alerts (exit $rc)"
# a window that is not a whole number is refused, naming the key
jq '.fleet_alert_window_seconds = "x"' "$T/profile.json" > "$T/profile.bad.json"
rc=0; PROFILE="$T/profile.bad.json" view acme || rc=$?
[ "$rc" = 2 ] && grep -q 'fleet_alert_window_seconds' "$T/err" && [ ! -s "$T/out" ] && ran_case || fail "a window of x was not refused naming the key (exit $rc)"
# A block is REPLACED (`FleetProject.replaced`) when a LATER row of the same project and the same non-empty title landed or is in flight (a resubmission under a new id): it is no alert. The same pair with the landed
# row OLDER is an alert, and the alert carries the title of its row. Two cases: the later landing (no alert), the older landing (one alert: kind, subject, title, project)
fin() { printf '{"msg_id":%s,"id":"%s","gen":1,"host":"h1","at":%s,"body":{"outcome":"%s","kind":"fuse","landedSha":"abc1234","project":"p","intent":"%s"}}\n' "$1" "$2" "$3" "$4" "$5"; }
{ cat "$T/outcomes.good"; fin 50 rep-old $((now - 100)) blocked 'toast the toast'; fin 51 rep-new $((now - 50)) landed 'toast the toast'; } > "$T/outcomes"
rc=0; PROFILE="$T/profile.alerts.json" view acme || rc=$?
[ "$rc" = 0 ] && [ "$(jq -c '.sections.alerts | map(.row.subject)' "$T/out")" = '[]' ] && [ "$(jq -r '.sections.queue[] | select(.key == "rep-old") | .row.state' "$T/out")" = blocked ] && ran_case || fail "a block with a later landing of the same project and title was an alert (exit $rc)"
{ cat "$T/outcomes.good"; fin 52 rep-blk $((now - 50)) blocked 'toast the toast'; fin 53 rep-old2 $((now - 100)) landed 'toast the toast'; } > "$T/outcomes"
rc=0; PROFILE="$T/profile.alerts.json" view acme || rc=$?
[ "$rc" = 0 ] && [ "$(jq -c '.sections.alerts | map(.row | [.kind, .subject, .title, .project])' "$T/out")" = '[["fuse","rep-blk","toast the toast","p"]]' ] && ran_case || fail "a block with only an OLDER landing of the same title was not one alert carrying its title (exit $rc)"
cp "$T/outcomes.good" "$T/outcomes"; cp "$T/snapshot.good" "$T/snapshot"; rm -rf "$T/home/runs" "$T/scratch"
# an unreachable store is exit 3, nothing printed
printf '#!/bin/sh\ncat > /dev/null; exit 2\n' > "$T/bin/psql.down"; chmod +x "$T/bin/psql.down"
rc=0; env -i PATH="$T/bin:$PATH" HOME="$T" LUNG_HOME="$T/home" LUNG_HOST_PROFILE="$T/profile.json" LUNG_CHARTERS_DIR="$T/charters" LUNG_POOL_PSQL="$T/bin/psql.down" "$Q" fleet-view acme > "$T/out" 2> "$T/err" || rc=$?
[ "$rc" = 3 ] && [ ! -s "$T/out" ] && ran_case || fail "an unreachable store was not exit 3 with no output (exit $rc)"
# the usage: no tenant is a usage refusal
rc=0; view || rc=$?
[ "$rc" = 2 ] && grep -q 'fleet-view TENANT' "$T/err" && ran_case || fail "fleet-view with no tenant was not a usage refusal (exit $rc)"
# `lung-queue health [--human] [DAYS]` (LungSpec.HealthRun): ONE JSON document over a fixed set of synthetic outcome rows (the clock moves only the window's end: every figure checked here is independent of it), a line that is no row counted
# in `unreadable`, a window with no row in it the empty report (null shares, no division by zero), the human text, and an unreachable store exit 3 with nothing printed
hrow() { printf '{"msg_id":%s,"id":"%s","gen":1,"host":"%s","at":%s,"body":{"outcome":"%s","kind":"%s","project":"%s","rounds":%s,"calls":%s,"spentPico":%s,"wallS":%s,"promptTokens":%s,"cachedTokens":%s}}\n' "$@"; }
{ hrow 1 a h1 1000 landed verified p 1 10 1000000000000 100 1000 500; hrow 2 b h1 90000 landed verified p 2 20 2000000000000 300 1000 250
  hrow 3 c h2 100000 landed verified q 1 5 500000000000 200 500 0; hrow 4 d h2 100000 blocked fuse q 3 3 1000000000000 50 null null
  printf '{"msg_id":5,"id":"e","gen":1,"host":"h1","at":1,"body":{"outcome":"cancelled","project":"p"}}\nnot a row\n'; } > "$T/outcomes"
hq() { env -i PATH="$T/bin:$PATH" HOME="$T" LUNG_HOME="$T/home" LUNG_HOST_PROFILE="$T/profile.json" LUNG_POOL_PSQL="$T/bin/psql" "$Q" health "$@" > "$T/out" 2> "$T/err"; }
rc=0; hq || rc=$?
[ "$rc" = 0 ] && [ "$(wc -l < "$T/out")" = 1 ] && jq -e . "$T/out" > /dev/null && ran_case || fail "health did not print one JSON document (exit $rc)"
[ "$(jq -c '[.rows,.landed,.blocked,.cancelled,.unreadable]' "$T/out")" = '[5,3,1,1,1]' ] && ran_case || fail "health: the counts are not 3 landed, 1 blocked, 1 cancelled, 1 unreadable line"
[ "$(jq -c '[.wall_p50_s,.wall_p90_s,.first_try_micro,.failure_micro,.cache_micro,.calls,.spent_pico]' "$T/out")" = '[200,300,666666,250000,300000,38,4500000000000]' ] && ran_case || fail "health: a figure is not the expected one"
[ "$(jq -c '[.hosts[] | [.key,.rows]], [.not_landed[] | [.key,.rows,.spent_pico]], (.landed_per_day | add)' "$T/out" | tr '\n' ' ')" = '[["h1",3],["h2",2]] [["fuse",1,1000000000000]] 3 ' ] && ran_case || fail "health: the groups or the days are not the expected ones"
rc=0; hq 1 || rc=$?
[ "$rc" = 0 ] && [ "$(jq -c '[.rows,.wall_p50_s,.failure_micro,.first_try_micro,.cache_micro,.landed_per_day]' "$T/out")" = '[0,null,null,null,null,[0]]' ] && ran_case || fail "health: a window with no row is not the empty report (exit $rc)"
rc=0; hq --human || rc=$?
[ "$rc" = 0 ] && grep -q '^rows 5: landed 3, blocked 1, cancelled 1 (1 unreadable)' "$T/out" && ran_case || fail "health --human did not print the human text (exit $rc)"
# Findings are terminal, but neither verified landings nor failed deliveries.
hrow 6 f h1 100000 finding ignored p 1 2 17 3 null null >> "$T/outcomes"
hq && jq -e '[.rows,.findings,.landed,.blocked,.cancelled,.unreadable,.failure_micro,.calls,.spent_pico] == [6,1,3,1,1,1,250000,40,4500000000017] and .hosts[0].findings==1' "$T/out" >/dev/null && ran_case || fail 'finding changed publication/failure counts or lost usage'
rc=0; hq soon || rc=$?
[ "$rc" = 2 ] && [ ! -s "$T/out" ] && ran_case || fail "health with a word that is no number was not refused (exit $rc)"
rc=0; env -i PATH="$T/bin:$PATH" HOME="$T" LUNG_HOME="$T/home" LUNG_HOST_PROFILE="$T/profile.json" LUNG_POOL_PSQL="$T/bin/psql.down" "$Q" health > "$T/out" 2> "$T/err" || rc=$?
[ "$rc" = 3 ] && [ ! -s "$T/out" ] && ran_case || fail "health on an unreachable store was not exit 3 with no output (exit $rc)"
ran_done fleet_view
