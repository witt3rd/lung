#!/usr/bin/env bash
# Offline test of `lung-queue fleet-publish TENANT` (LungSpec.FleetPublish): the product binary at its process boundary, with a fake `psql` (as scripts/test_fleet_view.sh) and the mock edge ingest (scripts/mock_llm.py, `PUT`).
# What it pins: a first publish sends ONE PUT (the document of fleet-view, byte for byte) with the bearer token and stores the canonical form; an unchanged second publish SKIPS (the mock sees ONE request in all) and says so;
# a changed view sends again; a 401 and a 422 exit nonzero, print the edge's refusal list verbatim for the 422 and leave the stored form as it was (so the next run sends again); an unreachable edge exits 3 and stores nothing;
# a profile without `fleet_ingest_url`, without `fleet_ingest_token_env` or without `fleet_publish_timeout_ms`, or an unset token variable, is refused naming it, before anything is sent;
# the token never appears in any output, in the profile, in the stored form or in a log.
set -euo pipefail
cd "$(dirname "$0")/.."
. .land/tool/lib/ran.sh
source scripts/mock-serve.sh
Q=$PWD/.lake/build/bin/lung-queue
T=$(mktemp -d); srv=""; trap '[ -z "$srv" ] || kill $srv 2>/dev/null; rm -rf "$T"' EXIT
fail() { echo "tier1: fleet-publish: $1" >&2; [ ! -f "$T/err" ] || sed 's/^/     | /' "$T/err" >&2; exit 1; }
SECRET=s3cr3t-token-0f1e2d
mkdir -p "$T/bin" "$T/home" "$T/charters"
cat > "$T/bin/psql" <<PSQL
#!/bin/sh
q=\$(cat)
case "\$q" in
  *lung.snapshot*) cat "$T/snapshot";;
  *lung.outcomes*) cat "$T/outcomes";;
esac
PSQL
chmod +x "$T/bin/psql"
body() { printf '{"id":"%s","deps":%s,"keys":[],"class":"impl","needs":["lean"],"project":"%s","retries":1,"priority":5,"intent":"%s"}' "$1" "$2" "$3" "$4"; }
live() { printf '{"msg_id":%s,"gen":%s,"visible":%s,"exhausted":false,"host":%s,"enq_at":1000,"vt_at":1000,"db_now":2000,"body":%s}\n' "$1" "$2" "$3" "$4" "$5"; }
{ live 1 0 true null "$(body a '[]' p 'first')"; live 2 0 true null "$(body b '["a"]' p 'wait')"; } > "$T/snapshot"
printf '{"msg_id":10,"id":"d","gen":1,"host":"h1","at":1000,"body":{"outcome":"landed","kind":"verified","landedSha":"abc1234","project":"p","spentPico":5,"wallS":7}}\n' > "$T/outcomes"
echo '{"project":"p","repoUrl":"u","version":1}' > "$T/charters/p.json"
STORED=$T/home/fleet-published.json
# the profile of a run: the edge at $1, every key present unless PROFILE_DEL names one to remove
profile() { jq -n --arg u "$1" '{id:"h1", queue:{host:"x", port:6000, db:"d"}, fleet_bucket_seconds:100000000000, fleet_ingest_url:$u, fleet_ingest_token_env:"EDGE_TOKEN", fleet_publish_timeout_ms:5000}' > "$T/profile.json"; }
publish() { env -i PATH="$T/bin:$PATH" HOME="$T" LUNG_HOME="$T/home" LUNG_HOST_PROFILE="${PROFILE:-$T/profile.json}" LUNG_CHARTERS_DIR="$T/charters" LUNG_POOL_PSQL="$T/bin/psql" ${EDGE_TOKEN_SET-EDGE_TOKEN=$SECRET} "$Q" fleet-publish "$@" > "$T/out" 2> "$T/err"; }
nosecret() { ! grep -rqF "$SECRET" "$T/out" "$T/err" "$T/profile.json" "$T/log" "$T/home" 2>/dev/null; }
reqs() { if [ -f "$T/log" ]; then wc -l < "$T/log" | tr -d ' '; else echo 0; fi; }

# 1. a first publish: one PUT, the document is the fleet-view document, the canonical form is stored, the token is in no output
MOCK_LOG=$T/log MOCK_BODIES=$T/bodies MOCK_REQUIRE_KEY=$SECRET mock_serve '{"replies":["x"],"ingest":{"status":200,"body":"{\"ok\":true}"}}'
profile "http://127.0.0.1:$port/ingest/loamis"
rc=0; publish loamis || rc=$?
[ "$rc" = 0 ] && [ "$(reqs)" = 1 ] && grep -q ' 200$' "$T/log" && grep -q 'published' "$T/out" && ran_case || fail "the first publish did not send once and succeed (exit $rc)"
env -i PATH="$T/bin:$PATH" HOME="$T" LUNG_HOME="$T/home" LUNG_HOST_PROFILE="$T/profile.json" LUNG_CHARTERS_DIR="$T/charters" LUNG_POOL_PSQL="$T/bin/psql" "$Q" fleet-view loamis > "$T/view" 2>/dev/null
[ -s "$T/view" ] && [ "$(cat "$T/bodies/1.json")" = "$(cat "$T/view")" ] && ran_case || fail "the body of the PUT is not the document of fleet-view"
[ "$(cat "$STORED")" = "$(cat "$T/view")" ] && ran_case || fail "the canonical form was not stored after a 2xx"
nosecret && ran_case || fail "the token appears in an output, the profile, the stored form or a log"
# 2. an unchanged second publish SKIPS: the mock has seen ONE request in all, and the command says so
rc=0; publish loamis || rc=$?
[ "$rc" = 0 ] && [ "$(reqs)" = 1 ] && grep -q 'nothing sent' "$T/out" && ran_case || fail "an unchanged second publish was not skipped (exit $rc, $(reqs) requests)"
# 3. a changed view sends again (the stored form is replaced)
echo '{"project":"p","repoUrl":"u2","version":1}' > "$T/charters/p.json"; live 3 0 true null "$(body c '[]' p 'third')" >> "$T/snapshot"
rc=0; publish loamis || rc=$?
[ "$rc" = 0 ] && [ "$(reqs)" = 2 ] && ran_case || fail "a changed view was not sent (exit $rc, $(reqs) requests)"
[ "$(cat "$T/bodies/2.json")" = "$(cat "$STORED")" ] && ran_case || fail "the stored form is not the form last sent"
kill $srv; srv=""
# 4. a 401 (a wrong token): nonzero, the stored form untouched, the token in no output
cp "$STORED" "$T/stored.before"; live 4 0 true null "$(body e '[]' p 'fourth')" >> "$T/snapshot"
MOCK_LOG=$T/log401 MOCK_REQUIRE_KEY=other-token mock_serve '{"replies":["x"]}'
profile "http://127.0.0.1:$port/ingest/loamis"
rc=0; publish loamis || rc=$?
[ "$rc" = 10 ] && grep -q 'status 401' "$T/err" && [ ! -s "$T/out" ] && cmp -s "$STORED" "$T/stored.before" && [ "$(wc -l < "$T/log401" | tr -d ' ')" = 1 ] && ran_case || fail "a 401 was not a nonzero exit that keeps the stored form (exit $rc)"
nosecret && ran_case || fail "the token appears after a 401"
# the next run sends again (nothing was stored)
rc=0; publish loamis || rc=$?
[ "$rc" = 10 ] && [ "$(wc -l < "$T/log401" | tr -d ' ')" = 2 ] && ran_case || fail "after a refusal the next run did not send again (exit $rc)"
kill $srv; srv=""
# 5. a 422: nonzero, the edge's refusal list verbatim on stderr, the stored form untouched
MOCK_LOG=$T/log422 MOCK_REQUIRE_KEY=$SECRET mock_serve '{"replies":["x"],"ingest":{"status":422,"body":"[{\"path\":\"sections.queue\",\"why\":\"bad row\"},{\"path\":\"tenant\",\"why\":\"unknown\"}]"}}'
profile "http://127.0.0.1:$port/ingest/loamis"
rc=0; publish loamis || rc=$?
[ "$rc" = 10 ] && grep -qxF '[{"path":"sections.queue","why":"bad row"},{"path":"tenant","why":"unknown"}]' "$T/err" && grep -q 'status 422' "$T/err" && cmp -s "$STORED" "$T/stored.before" && ran_case || fail "a 422 was not a nonzero exit with the edge's list verbatim and the stored form kept (exit $rc)"
nosecret && ran_case || fail "the token appears after a 422"
kill $srv; srv=""
# 6. an unreachable edge: exit 3, nothing stored (port of a server that was stopped)
rc=0; publish loamis || rc=$?
[ "$rc" = 3 ] && grep -q 'cannot be reached' "$T/err" && cmp -s "$STORED" "$T/stored.before" && ran_case || fail "an unreachable edge was not exit 3 keeping the stored form (exit $rc)"
nosecret && ran_case || fail "the token appears after a transport failure"
# 7. the profile and the token: each missing piece is refused naming it, before anything is sent, the stored form untouched
for k in fleet_ingest_url fleet_ingest_token_env fleet_publish_timeout_ms; do
  jq --arg k "$k" 'del(.[$k])' "$T/profile.json" > "$T/profile.del.json"
  rc=0; PROFILE="$T/profile.del.json" publish loamis || rc=$?
  [ "$rc" = 2 ] && grep -q "has no \`$k\`" "$T/err" && grep -q 'the key is missing' "$T/err" && [ ! -s "$T/out" ] && cmp -s "$STORED" "$T/stored.before" && ran_case || fail "a profile without $k was not refused naming it (exit $rc)"
done
for v in 0 '"x"' -5 4294967296; do
  jq --argjson v "$v" '.fleet_publish_timeout_ms = $v' "$T/profile.json" > "$T/profile.bad.json"
  rc=0; PROFILE="$T/profile.bad.json" publish loamis || rc=$?
  [ "$rc" = 2 ] && grep -q 'fleet_publish_timeout_ms' "$T/err" && ran_case || fail "a timeout of $v was not refused (exit $rc)"
done
rc=0; EDGE_TOKEN_SET=FOO=1 publish loamis || rc=$?
[ "$rc" = 2 ] && grep -q 'EDGE_TOKEN' "$T/err" && grep -q 'is not set' "$T/err" && ran_case || fail "an unset token variable was not refused naming the variable (exit $rc)"
rc=0; publish || rc=$?
[ "$rc" = 2 ] && grep -q 'fleet-publish TENANT' "$T/err" && ran_case || fail "fleet-publish with no tenant was not a usage refusal (exit $rc)"
ran_done fleet_publish
