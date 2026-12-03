#!/usr/bin/env bash
# Process-boundary test of `lung-steward` ask persistence (LungSpec.StewardAskPersist) against a scratch Postgres + pgmq container:
# - Live wake with regressed floor + unmeasured goal metric persists deduplicated 7-part `lung.asks` cards
#   (`regressed`, `goal_change`), with `silence_default = 'wait'`, `status = 'open'`, `stage = 'proposed'`,
#   non-empty `worst_consequence`, `options` containing one `recommended: true` and `decline_and_park`, and `thread_key`.
# - Re-waking while those asks remain `open` persists 0 duplicate `lung.asks` rows (`asks_written == 0`).
# - Two consecutive `gate` blocks trip the circuit breaker (`circuitOpen`) and persist a `circuit_open` 7-part ask.
# - Answering/resolving an ask (`status = 'answered'`) allows `persistPlanAsks` to emit a fresh ask on a later wake.
# - Shadow mode (`--shadow`) writes 0 `lung.asks` rows (`asks_written == 0`).
export LC_ALL=C
set -euo pipefail
cd "$(dirname "$0")/.."
. .land/tool/lib/ran.sh

S=$PWD/.lake/build/bin/lung-steward
Q=$PWD/.lake/build/bin/lung-queue
T=$(mktemp -d "${TMPDIR:-/tmp}/lung-steward-asks.XXXXXX")
IMG=$(cat pool/PGIMAGE)
IMG_PLAIN=$(cat pool/PGIMAGE.plain)
ID="lung-steward-asks-$$"
CID=
cleanup() {
  trap - EXIT INT TERM HUP
  if [ -n "$CID" ]; then
    docker rm -f -v "$ID" >/dev/null 2>&1 || true
    docker volume rm "$ID-data" >/dev/null 2>&1 || true
  fi
  rm -rf -- "$T"
}
trap cleanup EXIT
trap 'exit 143' INT TERM HUP

fail() { echo "tier1: steward-asks: $1" >&2; [ ! -f "$T/err" ] || sed 's/^/     | /' "$T/err" >&2; exit 1; }
mkdir -p "$T/bin" "$T/home"

USE_IMG=
PLAIN=
if command -v docker >/dev/null 2>&1; then
  if docker image inspect "$IMG" >/dev/null 2>&1; then
    USE_IMG="$IMG"
  elif docker image inspect "$IMG_PLAIN" >/dev/null 2>&1; then
    USE_IMG="$IMG_PLAIN"; PLAIN=1
  else
    USE_IMG=$(docker images --digests --format '{{.Repository}}@{{.Digest}}' | grep -E '^(ghcr.io/pgmq/pg17-pgmq|pgvector/pgvector|spire-postgres)@sha256:' | head -n1 || true)
    case "$USE_IMG" in pgvector/*) PLAIN=1 ;; esac
  fi
fi

[ -n "$USE_IMG" ] || fail "docker or image $IMG not available"

pw=$(openssl rand -hex 16)
umask 077; echo "POSTGRES_PASSWORD=$pw" > "$T/env"
docker volume create "$ID-data" >/dev/null || fail "docker volume create failed"
docker run -d --name "$ID" --env-file "$T/env" --memory 512m --cpus 2 --shm-size 128m -v "$ID-data:/var/lib/postgresql/data" "$USE_IMG" >/dev/null || fail "docker run failed"
CID=1
for _ in $(seq 120); do
  if docker exec "$ID" psql -U postgres -qtAc 'select 1' >/dev/null 2>&1; then
    sleep 0.5
    docker exec "$ID" psql -U postgres -qtAc 'select 1' >/dev/null 2>&1 && break
  fi
  sleep 0.5
done
docker exec "$ID" psql -U postgres -qtAc 'select 1' >/dev/null 2>&1 || fail "scratch postgres failed to become ready"
if [ -n "$PLAIN" ]; then
  docker exec -i "$ID" psql -X -qtA -U postgres -d postgres -v ON_ERROR_STOP=1 < pool/sql/pgmq.sql >/dev/null || fail "pgmq.sql failed"
else
  docker exec -i "$ID" psql -X -qtA -U postgres -d postgres -v ON_ERROR_STOP=1 -c 'create extension if not exists pgmq;' >/dev/null || fail "pgmq extension failed"
fi
docker exec -i "$ID" psql -X -qtA -U postgres -d postgres -v ON_ERROR_STOP=1 < pool/sql/lung.sql >/dev/null || fail "lung.sql failed"
docker exec -i "$ID" psql -X -qtA -U postgres -d postgres -v ON_ERROR_STOP=1 < pool/sql/plan.sql >/dev/null || fail "plan.sql failed"
docker exec -i "$ID" psql -X -qtA -U postgres -d postgres -v ON_ERROR_STOP=1 < pool/sql/steward_shadow.sql >/dev/null || fail "steward_shadow.sql failed"
docker exec -i "$ID" psql -X -qtA -U postgres -d postgres -v ON_ERROR_STOP=1 < pool/sql/provider_config.sql >/dev/null || fail "provider_config.sql failed"
python3 -c 'import json, sys; print(json.load(open(sys.argv[1]))["operations"][0]["sql"]["up"])' pool/migrations/0002_host_profiles.json | docker exec -i "$ID" psql -X -qtA -U postgres -d postgres -v ON_ERROR_STOP=1 >/dev/null || fail "0002_host_profiles failed"

cat > "$T/bin/psql" <<PSQL
#!/bin/sh
exec docker exec -i "$ID" psql -U postgres -d postgres "\$@"
PSQL
chmod +x "$T/bin/psql"
jq -n '{id:"h1", queue:{host:"localhost", port:5432, db:"postgres"}}' > "$T/profile.json"

runq() { env -i PATH="$T/bin:$PATH" HOME="$T" LUNG_HOME="$T/home" LUNG_HOST_PROFILE="$T/profile.json" LUNG_POOL_PSQL="$T/bin/psql" "$Q" "$@"; }
runs() { env -i PATH="$T/bin:$PATH" HOME="$T" LUNG_HOME="$T/home" LUNG_HOST_PROFILE="$T/profile.json" LUNG_POOL_PSQL="$T/bin/psql" "$S" "$@" > "$T/out" 2> "$T/err"; }

runq open pool >/dev/null
runq open inbox_steward_lung >/dev/null
runq open inbox_owner >/dev/null

PROJ="00000000-0000-7000-8000-000000000001"
TENANT="00000000-0000-7000-8000-000000000010"
GOAL="00000000-0000-7000-8000-000000000101"

docker exec -i "$ID" psql -X -qtA -U postgres -d postgres -v ON_ERROR_STOP=1 <<SQL >/dev/null
insert into lung.goals (goal_id, project_id, slug, title, metric, target, priority)
values ('$GOAL', '$PROJ', 'g-cov', 'Coverage', 'cover', 90, 1);
SQL

# 1. Shadow mode writes 0 lung.asks rows
cat > "$T/wake_shadow.json" <<EOF
{"kind":"timer_wake","steward":"steward_lung","project_id":"$PROJ","tenant_id":"$TENANT","period":60,"slot":1,"free_slots":2,"floors":[{"metric":"cover","direction":"higher","value":80}],"readings":[]}
EOF
rc=0; runs --shadow --wake-file "$T/wake_shadow.json" || rc=$?
acnt_shadow=$(docker exec "$ID" psql -U postgres -d postgres -qtAc "select count(*) from lung.asks where project_id = '$PROJ';")
[ "$rc" = 0 ] && jq -e '.mode == "shadow" and .asks_written == 0' "$T/out" >/dev/null && [ "$acnt_shadow" = "0" ] && ran_case || fail "shadow mode wrote asks: rc=$rc acnt=$acnt_shadow out=$(cat "$T/out")"

# 2. Live wake with regressed floor ('cover') + unmeasured goal ('unmeasured_m') persists 2 well-formed 7-part lung.asks rows
GOAL2="00000000-0000-7000-8000-000000000102"
docker exec -i "$ID" psql -X -qtA -U postgres -d postgres -v ON_ERROR_STOP=1 <<SQL >/dev/null
insert into lung.goals (goal_id, project_id, slug, title, metric, target, priority)
values ('$GOAL2', '$PROJ', 'g-unm', 'Unmeasured', 'unmeasured_m', 50, 2);
SQL
cat > "$T/wake1.json" <<EOF
{"kind":"timer_wake","steward":"steward_lung","project_id":"$PROJ","tenant_id":"$TENANT","period":60,"slot":2,"free_slots":2,"floors":[{"metric":"cover","direction":"higher","value":80}],"readings":[{"metric":"cover","value":70}]}
EOF
rc=0; runs --wake-file "$T/wake1.json" || rc=$?
[ "$rc" = 0 ] && jq -e '.mode == "live" and .asks_written == 2' "$T/out" >/dev/null && ran_case || fail "live wake ask persistence failed: rc=$rc out=$(cat "$T/out")"

asks_json=$(docker exec "$ID" psql -U postgres -d postgres -qtAc "select json_agg(json_build_object('tenant_id', tenant_id::text, 'reason_code', reason_code, 'why_yours', why_yours, 'worst_consequence', worst_consequence, 'options', options, 'silence_default', silence_default, 'controls', controls, 'evidence_refs', evidence_refs, 'status', status, 'stage', stage, 'thread_key', thread_key) order by reason_code)::text from lung.asks where project_id = '$PROJ';")
jq -e --arg t "$TENANT" --arg p "$PROJ" '
  length == 2 and
  all(.[]; .tenant_id == $t and .status == "open" and .stage == "proposed" and .silence_default == "wait" and
    (.why_yours | length > 0) and (.worst_consequence.summary | length > 0) and
    ([.options[] | select(.recommended == true)] | length == 1) and
    ([.options[] | select(.id == "decline_and_park")] | length == 1) and
    (.controls.actions | length >= 2) and (.evidence_refs.project_id == $p)) and
  (map(.reason_code) | sort) == ["goal_change", "regressed"]
' <<<"$asks_json" >/dev/null && ran_case || fail "7-part card structure check failed: $asks_json"

# 3. Re-waking while asks remain open deduplicates by thread_key (0 new rows written)
cat > "$T/wake2.json" <<EOF
{"kind":"timer_wake","steward":"steward_lung","project_id":"$PROJ","tenant_id":"$TENANT","period":60,"slot":3,"free_slots":2,"floors":[{"metric":"cover","direction":"higher","value":80}],"readings":[{"metric":"cover","value":70}]}
EOF
rc=0; runs --wake-file "$T/wake2.json" || rc=$?
acnt_dedup=$(docker exec "$ID" psql -U postgres -d postgres -qtAc "select count(*) from lung.asks where project_id = '$PROJ';")
[ "$rc" = 0 ] && jq -e '.asks_written == 0' "$T/out" >/dev/null && [ "$acnt_dedup" = "2" ] && ran_case || fail "open ask deduplication failed: rc=$rc acnt=$acnt_dedup out=$(cat "$T/out")"

# 4. Two consecutive non-mechanical blocks ('gate') trip circuitOpen -> persists circuit_open ask
runq send pool "blk-1" '{"intent":"b1","done_when":"x","project":"lung"}' >/dev/null
cl1=$(runq claim pool "blk-1" 30)
runq finish pool "$(jq -r '.msg_id' <<<"$cl1")" "$(jq -r '.gen' <<<"$cl1")" '{"outcome":"blocked","kind":"gate","what":"gate fail 1"}' >/dev/null
runq send pool "blk-2" '{"intent":"b2","done_when":"x","project":"lung"}' >/dev/null
cl2=$(runq claim pool "blk-2" 30)
runq finish pool "$(jq -r '.msg_id' <<<"$cl2")" "$(jq -r '.gen' <<<"$cl2")" '{"outcome":"blocked","kind":"gate","what":"gate fail 2"}' >/dev/null

cat > "$T/wake3.json" <<EOF
{"kind":"outcome_wake","steward":"steward_lung","project_id":"$PROJ","tenant_id":"$TENANT","item_id":"blk-2","gen":1,"outcome_kind":"blocked","at_us":5000,"period":60,"free_slots":2,"budget_amount_pico":1000000,"budget_window_s":3600,"readings":[{"metric":"cover","value":90},{"metric":"unmeasured_m","value":10}]}
EOF
rc=0; runs --wake-file "$T/wake3.json" || rc=$?
circ_cnt=$(docker exec "$ID" psql -U postgres -d postgres -qtAc "select count(*) from lung.asks where project_id = '$PROJ' and reason_code = 'circuit_open' and thread_key = 'steward:$PROJ:circuit_open:gate';")
[ "$rc" = 0 ] && jq -e '.asks_written == 1' "$T/out" >/dev/null && [ "$circ_cnt" = "1" ] && ran_case || fail "circuitOpen ask persistence failed: rc=$rc circ=$circ_cnt out=$(cat "$T/out")"

# 5. Marking regressed ask as 'answered' allows persistPlanAsks to emit a fresh ask on a subsequent wake
docker exec "$ID" psql -U postgres -d postgres -qtAc "update lung.asks set status = 'answered' where project_id = '$PROJ' and reason_code = 'regressed';" >/dev/null
cat > "$T/wake4.json" <<EOF
{"kind":"timer_wake","steward":"steward_lung","project_id":"$PROJ","tenant_id":"$TENANT","period":60,"slot":4,"free_slots":2,"floors":[{"metric":"cover","direction":"higher","value":80}],"readings":[{"metric":"cover","value":70}]}
EOF
rc=0; runs --wake-file "$T/wake4.json" || rc=$?
[ "$rc" = 0 ] && jq -e '.asks_written == 1' "$T/out" >/dev/null && ran_case || fail "resolved ask did not allow re-ask: rc=$rc out=$(cat "$T/out")"

ran_done test_steward_asks
