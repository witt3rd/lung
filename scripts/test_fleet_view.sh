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
rc=0; view loamis || rc=$?
[ "$rc" = 0 ] && jq -e . "$T/out" > /dev/null && ran_case || fail "the document is not valid JSON (exit $rc)"
[ "$(jq -r '.tenant' "$T/out")" = loamis ] && [ "$(jq -c '.sections | keys' "$T/out")" = '["alerts","digest","portfolio","queue","trend","workers"]' ] && ran_case || fail "the document lacks the tenant or one of the six sections"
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
view loamis && [ "$(jq -S -c '.sections.workers[].row.since_seconds = null' "$T/out")" = "$(cat "$T/got.json")" ] && ran_case || fail "the document depends on the order the store listed the rows in"
cp "$T/snapshot.1" "$T/snapshot"
# a profile without the key is refused with the typed message: no `fleet_bucket_seconds`, the key is missing; the store is never asked
jq 'del(.fleet_bucket_seconds)' "$T/profile.json" > "$T/profile.nobucket.json"; rm -f "$T/log"
rc=0; PROFILE="$T/profile.nobucket.json" view loamis || rc=$?
[ "$rc" = 2 ] && grep -q 'has no `fleet_bucket_seconds`' "$T/err" && grep -q 'the key is missing' "$T/err" && [ ! -s "$T/out" ] && [ ! -e "$T/log" ] && ran_case || fail "a profile without fleet_bucket_seconds was not refused with the typed message (exit $rc)"
# a value that is not a positive whole number is refused, naming the key
for v in 0 '"x"' -5 1.5; do
  jq --argjson v "$v" '.fleet_bucket_seconds = $v' "$T/profile.json" > "$T/profile.bad.json"
  rc=0; PROFILE="$T/profile.bad.json" view loamis || rc=$?
  [ "$rc" = 2 ] && grep -q 'fleet_bucket_seconds' "$T/err" && [ ! -s "$T/out" ] && ran_case || fail "a bucket of $v was not refused (exit $rc)"
done
# a malformed row is NOT the end of the view: the document prints (exit 0), the readable rows are those of the same pool without it, and the row is one `unreadableRow` alert
cp "$T/snapshot" "$T/snapshot.good"; echo 'this is not a row' >> "$T/snapshot"
rc=0; view loamis || rc=$?
[ "$rc" = 0 ] && [ "$(jq -c '.sections.alerts | map(.row | [.kind, .subject])' "$T/out")" = '[["unreadableRow","snapshot row 4"]]' ] \
  && [ "$(jq -S -c '.sections.queue' "$T/out")" = "$(jq -S -c '.sections.queue' "$T/got.json")" ] && ran_case || fail "a snapshot row that is not JSON blanked the view or was not one alert (exit $rc)"
sed 's/"gen":1/"gen":"x"/' "$T/snapshot.good" > "$T/snapshot"
rc=0; view loamis || rc=$?
[ "$rc" = 0 ] && [ "$(jq -c '.sections.alerts | map(.row | [.kind, .subject])' "$T/out")" = '[["unreadableRow","snapshot row 3"]]' ] && [ "$(jq -r '.sections.alerts[0].row.message_id' "$T/out")" = 3 ] \
  && [ "$(jq -r '.sections.alerts[0].row.project' "$T/out")" = p ] && [ "$(jq -c '.sections.queue | map(.row.id)' "$T/out")" = '["a","b","d"]' ] && ran_case || fail "a snapshot row with a field of the wrong type was not one alert next to the others (exit $rc)"
cp "$T/snapshot.good" "$T/snapshot"
# a landed outcome WITHOUT a sha is a landed row with a null sha, and one malformed outcome is an alert beside it: the document prints, exit 0
echo '{"msg_id":11,"id":"e","gen":1,"host":"h1","at":1000,"body":{"outcome":"landed","project":"p"}}' >> "$T/outcomes"
echo '{"msg_id":12,"id":"f","gen":1,"host":"h1","at":1000,"body":{"outcome":"finished","project":"p"}}' >> "$T/outcomes"
rc=0; view loamis || rc=$?
[ "$rc" = 0 ] && [ "$(jq -c '.sections.queue[] | select(.key == "e") | .row | [.state, .landed_sha]' "$T/out")" = '["landed",null]' ] \
  && [ "$(jq -c '.sections.queue[] | select(.key == "d") | .row | [.state, .landed_sha]' "$T/out")" = '["landed","abc1234"]' ] \
  && [ "$(jq -c '.sections.alerts | map(.row | [.kind, .subject])' "$T/out")" = '[["unreadableRow","outcomes row 3"]]' ] \
  && [ "$(jq -r '.sections.portfolio[0].row.alerts' "$T/out")" = 1 ] && ran_case || fail "a landed outcome without a sha, and a malformed outcome, were not a null-sha landed row and one alert (exit $rc)"
sed -i '$d' "$T/outcomes"; sed -i '$d' "$T/outcomes"
# a charter that does not decode is refused too
printf '{"project":"p","repoUrl":""}' > "$T/charters/bad.json"; sed -i '$d' "$T/outcomes"
rc=0; view loamis || rc=$?
[ "$rc" = 2 ] && grep -q 'bad.json does not decode' "$T/err" && [ ! -s "$T/out" ] && ran_case || fail "a charter that does not decode was not refused (exit $rc)"
rm "$T/charters/bad.json"
# an unreachable store is exit 3, nothing printed
printf '#!/bin/sh\ncat > /dev/null; exit 2\n' > "$T/bin/psql.down"; chmod +x "$T/bin/psql.down"
rc=0; env -i PATH="$T/bin:$PATH" HOME="$T" LUNG_HOME="$T/home" LUNG_HOST_PROFILE="$T/profile.json" LUNG_CHARTERS_DIR="$T/charters" LUNG_POOL_PSQL="$T/bin/psql.down" "$Q" fleet-view loamis > "$T/out" 2> "$T/err" || rc=$?
[ "$rc" = 3 ] && [ ! -s "$T/out" ] && ran_case || fail "an unreachable store was not exit 3 with no output (exit $rc)"
# the usage: no tenant is a usage refusal
rc=0; view || rc=$?
[ "$rc" = 2 ] && grep -q 'fleet-view TENANT' "$T/err" && ran_case || fail "fleet-view with no tenant was not a usage refusal (exit $rc)"
ran_done fleet_view
