#!/usr/bin/env bash
# Process-boundary test of `lung-steward` on Duty 5 `binary_landed_wake` and `host_roll_approved_wake`
# against a scratch Postgres + pgmq container and a fake `roll-host.sh` boundary:
# - Shadow mode on `binary_landed_wake` (reading hosts from `lung.host_profiles`, running `--dry-run`)
#   writes `lung.steward_shadow_proposals` (`ask_owner` / `persist_roll_card` for canary host first)
#   and performs 0 `lung.asks` inserts, 0 `lung.steward_reports` inserts, and 0 live roll executions.
# - Live mode on `binary_landed_wake` selects the canary host first, persists an open 7-part
#   `lung.asks` card (`cut = 1`), and writes `lung.steward_reports` without executing the roll.
# - Re-delivering the same `wake_id` is idempotent (`duplicate == true`, 0 side effects).
# - `binary_landed_wake` with only a pending fleet host and no verified canary refuses (`canaryNotVerified`).
# - `host_roll_approved_wake` with `outside_project = true` and `answered_by_delegate = true`
#   refuses (`outsideProjectFloored`) without invoking `roll-host.sh`.
# - `host_roll_approved_wake` for an awaiting-approval canary with `active_workers = 0` executes
#   `roll-host.sh`, writes `lung.steward_reports`, and is idempotent on duplicate `wake_id`.
# - `host_roll_approved_wake` with `active_workers > 0` refuses without invoking `roll-host.sh`.
export LC_ALL=C
set -euo pipefail
cd "$(dirname "$0")/.."
. .land/tool/lib/ran.sh

S=$PWD/.lake/build/bin/lung-steward
Q=$PWD/.lake/build/bin/lung-queue
T=$(mktemp -d "${TMPDIR:-/tmp}/lung-steward-host-roll.XXXXXX")
IMG=$(cat pool/PGIMAGE)
IMG_PLAIN=$(cat pool/PGIMAGE.plain)
ID="lung-steward-host-roll-$$"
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

fail() { echo "tier1: steward-host-roll: $1" >&2; [ ! -f "$T/err" ] || sed 's/^/     | /' "$T/err" >&2; exit 1; }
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

cat > "$T/bin/roll-host.sh" <<ROLL
#!/bin/sh
if [ "\$#" -eq 0 ]; then
  echo "exec" >> "$T/roll.log"
else
  printf '%s\n' "\$*" >> "$T/roll.log"
fi
echo "rolled"
ROLL
chmod +x "$T/bin/roll-host.sh"
: > "$T/roll.log"

jq -n --arg rs "$T/bin/roll-host.sh" '{id:"h1", queue:{host:"localhost", port:5432, db:"postgres"}, roll_script:$rs}' > "$T/profile.json"

runq() { env -i PATH="$T/bin:$PATH" HOME="$T" LUNG_HOME="$T/home" LUNG_HOST_PROFILE="$T/profile.json" LUNG_POOL_PSQL="$T/bin/psql" "$Q" "$@"; }
runs() { env -i PATH="$T/bin:$PATH" HOME="$T" LUNG_HOME="$T/home" LUNG_HOST_PROFILE="$T/profile.json" LUNG_POOL_PSQL="$T/bin/psql" "$S" "$@" > "$T/out" 2> "$T/err"; }

runq open pool >/dev/null
runq open inbox_steward_lung >/dev/null
runq open inbox_owner >/dev/null

PROJ="00000000-0000-7000-8000-000000000001"
TENANT="00000000-0000-7000-8000-000000000010"
SHA1="1111111111111111111111111111111111111111"
SHA2="2222222222222222222222222222222222222222"

docker exec -i "$ID" psql -X -qtA -U postgres -d postgres -v ON_ERROR_STOP=1 <<SQL >/dev/null
insert into lung.host_profiles (host_id, labels) values
  ('host-canary', array['canary']),
  ('host-fleet', array['fleet']);
SQL

# 1. Shadow mode on binary_landed_wake (hosts read from lung.host_profiles, dry_run_verified=false -> invokes --dry-run)
cat > "$T/wake_landed_shadow.json" <<EOF
{"kind":"binary_landed_wake","wake_id":"w-hr-shadow-1","steward":"steward:lung","project_id":"$PROJ","tenant_id":"$TENANT","target_sha":"$SHA1","build_verified":true,"dry_run_verified":false,"cut":1,"cap":1}
EOF
rc=0; runs --shadow --wake-file "$T/wake_landed_shadow.json" || rc=$?
pcnt_shadow=$(docker exec "$ID" psql -U postgres -d postgres -qtAc "select count(*) from lung.steward_shadow_proposals where project_id = '$PROJ' and wake_id = 'w-hr-shadow-1' and action_kind = 'ask_owner' and proposed_action->>'action' = 'persist_roll_card' and proposed_action->>'host_id' = 'host-canary' and (proposed_action->>'is_canary')::boolean = true;")
acnt_shadow=$(docker exec "$ID" psql -U postgres -d postgres -qtAc "select count(*) from lung.asks where project_id = '$PROJ';")
rcnt_shadow=$(docker exec "$ID" psql -U postgres -d postgres -qtAc "select count(*) from lung.steward_reports where project_id = '$PROJ';")
dry_runs=$(grep -c '^--dry-run$' "$T/roll.log" || true)
live_runs=$(grep -c '^exec$' "$T/roll.log" || true)
[ "$rc" = 0 ] && jq -e '.mode == "shadow" and .kind == "binary_landed_wake" and .duplicate == false and .proposals_written == 1 and .asks_written == 0 and .rolls_executed == 0 and .refusals == 0' "$T/out" >/dev/null && [ "$pcnt_shadow" = "1" ] && [ "$acnt_shadow" = "0" ] && [ "$rcnt_shadow" = "0" ] && [ "$dry_runs" = "1" ] && [ "$live_runs" = "0" ] && ran_case || fail "shadow binary_landed_wake failed: rc=$rc pcnt=$pcnt_shadow acnt=$acnt_shadow rcnt=$rcnt_shadow dry=$dry_runs live=$live_runs out=$(cat "$T/out")"

# 2. Live mode on binary_landed_wake: canary-first selection + cut=1 lung.asks persistence + steward_report
cat > "$T/wake_landed_live.json" <<EOF
{"kind":"binary_landed_wake","wake_id":"w-hr-live-1","steward":"steward:lung","project_id":"$PROJ","tenant_id":"$TENANT","target_sha":"$SHA1","build_verified":true,"dry_run_verified":true,"cut":1,"cap":1}
EOF
rc=0; runs --wake-file "$T/wake_landed_live.json" || rc=$?
acnt_live=$(docker exec "$ID" psql -U postgres -d postgres -qtAc "select count(*) from lung.asks where project_id = '$PROJ' and thread_key = 'host_roll:$PROJ:host-canary:$SHA1' and reason_code = 'host_roll_cut_1_canary' and status = 'open' and floored = true;")
rcnt_live=$(docker exec "$ID" psql -U postgres -d postgres -qtAc "select count(*) from lung.steward_reports where project_id = '$PROJ' and report_body->>'wake_id' = 'w-hr-live-1';")
live_runs=$(grep -c '^exec$' "$T/roll.log" || true)
[ "$rc" = 0 ] && jq -e '.mode == "live" and .kind == "binary_landed_wake" and .duplicate == false and .asks_written == 1 and .rolls_executed == 0 and .refusals == 0 and .actions[0].action == "persist_roll_card" and .actions[0].host_id == "host-canary" and .actions[0].is_canary == true' "$T/out" >/dev/null && [ "$acnt_live" = "1" ] && [ "$rcnt_live" = "1" ] && [ "$live_runs" = "0" ] && ran_case || fail "live binary_landed_wake failed: rc=$rc acnt=$acnt_live rcnt=$rcnt_live live=$live_runs out=$(cat "$T/out")"

# 3. Duplicate binary_landed_wake idempotency
rc=0; runs --wake-file "$T/wake_landed_live.json" || rc=$?
acnt_dup=$(docker exec "$ID" psql -U postgres -d postgres -qtAc "select count(*) from lung.asks where project_id = '$PROJ';")
[ "$rc" = 0 ] && jq -e '.duplicate == true and .proposals_written == 0 and .asks_written == 0 and .rolls_executed == 0 and .refusals == 0' "$T/out" >/dev/null && [ "$acnt_dup" = "1" ] && ran_case || fail "duplicate binary_landed_wake not idempotent: rc=$rc acnt=$acnt_dup out=$(cat "$T/out")"

# 4. Canary-first non-bypass (canaryNotVerified): pending fleet host with no verified canary refuses
cat > "$T/wake_fleet_noverify.json" <<EOF
{"kind":"binary_landed_wake","wake_id":"w-hr-noverify-1","steward":"steward:lung","project_id":"$PROJ","tenant_id":"$TENANT","target_sha":"$SHA2","build_verified":true,"dry_run_verified":true,"cut":1,"cap":1,"hosts":[{"host_id":"host-fleet","deployed_sha":"$SHA1","is_canary":false,"status":"pending","active_workers":0}]}
EOF
rc=0; runs --wake-file "$T/wake_fleet_noverify.json" || rc=$?
acnt_nv=$(docker exec "$ID" psql -U postgres -d postgres -qtAc "select count(*) from lung.asks where project_id = '$PROJ';")
live_runs=$(grep -c '^exec$' "$T/roll.log" || true)
[ "$rc" = 0 ] && jq -e '.duplicate == false and .asks_written == 0 and .rolls_executed == 0 and .refusals == 1 and .actions[0].action == "refusal" and .actions[0].host_id == "host-fleet"' "$T/out" >/dev/null && [ "$acnt_nv" = "1" ] && [ "$live_runs" = "0" ] && ran_case || fail "canaryNotVerified refusal failed: rc=$rc acnt=$acnt_nv live=$live_runs out=$(cat "$T/out")"

# 5. outsideProjectFloored non-bypass: host_roll_approved_wake with outside_project=true and answered_by_delegate=true refuses
cat > "$T/wake_approved_floored.json" <<EOF
{"kind":"host_roll_approved_wake","wake_id":"w-hr-floored-1","steward":"steward:lung","project_id":"$PROJ","tenant_id":"$TENANT","target_sha":"$SHA1","host_id":"host-canary","answered_by_delegate":true,"outside_project":true,"build_verified":true,"dry_run_verified":true,"hosts":[{"host_id":"host-canary","deployed_sha":"old","is_canary":true,"status":"awaiting_approval","active_workers":0}]}
EOF
rc=0; runs --wake-file "$T/wake_approved_floored.json" || rc=$?
live_runs=$(grep -c '^exec$' "$T/roll.log" || true)
[ "$rc" = 0 ] && jq -e '.kind == "host_roll_approved_wake" and .duplicate == false and .rolls_executed == 0 and .refusals == 1 and .actions[0].action == "refusal" and .actions[0].host_id == "host-canary"' "$T/out" >/dev/null && [ "$live_runs" = "0" ] && ran_case || fail "outsideProjectFloored refusal failed: rc=$rc live=$live_runs out=$(cat "$T/out")"

# 6. Approved canary roll executes roll-host.sh when active_workers == 0
cat > "$T/wake_approved_ok.json" <<EOF
{"kind":"host_roll_approved_wake","wake_id":"w-hr-exec-1","steward":"steward:lung","project_id":"$PROJ","tenant_id":"$TENANT","target_sha":"$SHA1","host_id":"host-canary","answered_by_delegate":false,"outside_project":false,"build_verified":true,"dry_run_verified":true,"hosts":[{"host_id":"host-canary","deployed_sha":"old","is_canary":true,"status":"awaiting_approval","active_workers":0}]}
EOF
rc=0; runs --wake-file "$T/wake_approved_ok.json" || rc=$?
rcnt_exec=$(docker exec "$ID" psql -U postgres -d postgres -qtAc "select count(*) from lung.steward_reports where project_id = '$PROJ' and report_body->>'wake_id' = 'w-hr-exec-1';")
live_runs=$(grep -c '^exec$' "$T/roll.log" || true)
[ "$rc" = 0 ] && jq -e '.kind == "host_roll_approved_wake" and .duplicate == false and .rolls_executed == 1 and .refusals == 0 and .actions[0].action == "execute_host_roll" and .actions[0].host_id == "host-canary" and .actions[0].target_sha == "'"$SHA1"'"' "$T/out" >/dev/null && [ "$rcnt_exec" = "1" ] && [ "$live_runs" = "1" ] && ran_case || fail "approved canary roll failed: rc=$rc rcnt=$rcnt_exec live=$live_runs out=$(cat "$T/out")"

# 7. Duplicate host_roll_approved_wake idempotency
rc=0; runs --wake-file "$T/wake_approved_ok.json" || rc=$?
live_runs=$(grep -c '^exec$' "$T/roll.log" || true)
[ "$rc" = 0 ] && jq -e '.kind == "host_roll_approved_wake" and .duplicate == true and .rolls_executed == 0 and .refusals == 0' "$T/out" >/dev/null && [ "$live_runs" = "1" ] && ran_case || fail "duplicate host_roll_approved_wake not idempotent: rc=$rc live=$live_runs out=$(cat "$T/out")"

# 8. Active workers > 0 refuses without invoking roll-host.sh
cat > "$T/wake_approved_busy.json" <<EOF
{"kind":"host_roll_approved_wake","wake_id":"w-hr-busy-1","steward":"steward:lung","project_id":"$PROJ","tenant_id":"$TENANT","target_sha":"$SHA1","host_id":"host-canary","answered_by_delegate":false,"outside_project":false,"build_verified":true,"dry_run_verified":true,"hosts":[{"host_id":"host-canary","deployed_sha":"old","is_canary":true,"status":"awaiting_approval","active_workers":2}]}
EOF
rc=0; runs --wake-file "$T/wake_approved_busy.json" || rc=$?
live_runs=$(grep -c '^exec$' "$T/roll.log" || true)
[ "$rc" = 0 ] && jq -e '.kind == "host_roll_approved_wake" and .duplicate == false and .rolls_executed == 0 and .refusals == 1 and .actions[0].action == "refusal" and .actions[0].host_id == "host-canary"' "$T/out" >/dev/null && [ "$live_runs" = "1" ] && ran_case || fail "active_workers refusal failed: rc=$rc live=$live_runs out=$(cat "$T/out")"

ran_done test_steward_host_roll
