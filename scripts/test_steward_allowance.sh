#!/usr/bin/env bash
# Process-boundary test of `lung-steward` on Duty 11 `allowance_low_wake` and `provider_failure_wake`
# against a scratch Postgres + pgmq container:
# - Shadow mode on `allowance_low_wake` (primary below floor, healthy fallback) writes
#   `lung.steward_shadow_proposals` (`would_switch = true`, `chosen_ref = 'prov-fallback'`)
#   and performs 0 ledger writes, 0 asks, 0 reports.
# - Live mode on `provider_failure_wake` (`quota`, `reported_draw > computed_draw`) records
#   a `drift` row on primary's `lung.allowance_ledger`, commits a CAS-fenced `reserve` on fallback,
#   reports `switches == 1`, and writes `lung.steward_reports`.
# - Re-delivering the same `wake_id` is idempotent (`duplicate == true`, 0 side effects).
# - Transient `provider_failure_wake` on a healthy primary never switches (`switches == 0`).
# - `over_cap_or_unpriced: true` escalates via `floor_cap` (`lung.asks`) with 0 ledger writes.
# - Empty route (`route: []`) fails closed via `route_exhausted` (`lung.asks`) with 0 ledger writes.
# - Stale `expected_versions` triggers CAS conflict (`cas_conflicts == 1`) and `reserve_refused` ask.
export LC_ALL=C
set -euo pipefail
cd "$(dirname "$0")/.."
. .land/tool/lib/ran.sh

S=$PWD/.lake/build/bin/lung-steward
Q=$PWD/.lake/build/bin/lung-queue
T=$(mktemp -d "${TMPDIR:-/tmp}/lung-steward-allowance.XXXXXX")
IMG=$(cat pool/PGIMAGE)
IMG_PLAIN=$(cat pool/PGIMAGE.plain)
ID="lung-steward-allowance-$$"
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

fail() { echo "tier1: steward-allowance: $1" >&2; [ ! -f "$T/err" ] || sed 's/^/     | /' "$T/err" >&2; exit 1; }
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
python3 -c 'import json, sys; print(json.load(open(sys.argv[1]))["operations"][0]["sql"]["up"])' pool/migrations/0011_limits_allowances.json | docker exec -i "$ID" psql -X -qtA -U postgres -d postgres -v ON_ERROR_STOP=1 >/dev/null || fail "0011_limits_allowances failed"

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

docker exec -i "$ID" psql -X -qtA -U postgres -d postgres -v ON_ERROR_STOP=1 <<SQL >/dev/null
insert into lung.allowances (
  allowance_id, tenant_id, project_id, unit, grant_kind, grant_amount,
  period_kind, period_param, source_kind, overage_kind, floor_amount, check_points, cost_fn_spec
) values
  ('allow-primary', '$TENANT', '$PROJ', 'requests', 'entitlement', 100, 'reset_at', '2000', 'counted', 'refused', 20, array['claim'], '{}'::jsonb),
  ('allow-fallback', '$TENANT', '$PROJ', 'requests', 'unlimited', null, 'none', '', 'counted', 'refused', 0, array['claim'], '{}'::jsonb),
  ('allow-healthy', '$TENANT', '$PROJ', 'requests', 'entitlement', 100, 'reset_at', '2000', 'counted', 'refused', 10, array['claim'], '{}'::jsonb);

insert into lung.allowance_ledger (
  tenant_id, allowance_id, version, entry_kind, unit, amount, cost_source, item_id, host, period_id
) values
  ('$TENANT', 'allow-primary', 1, 'reserve', 'requests', 85, 'none', 'item-0', 'h1', '2026-11');
SQL

# 1. Shadow mode on allowance_low_wake: writes would_switch=true shadow log, 0 ledger mutations, 0 asks, 0 reports
cat > "$T/wake_low_shadow.json" <<EOF
{"kind":"allowance_low_wake","wake_id":"w-allow-shadow-1","steward":"steward:lung","project_id":"$PROJ","tenant_id":"$TENANT","item_id":"item-1","host":"h1","period_id":"2026-11","allowance_id":"allow-primary","at_sec":100,"active_route":{"provider_ref":"prov-primary","model":"m-a"},"route":[{"provider_ref":"prov-primary","model":"m-a"},{"provider_ref":"prov-fallback","model":"m-b"}],"allowance_ids":{"prov-primary":"allow-primary","prov-fallback":"allow-fallback"},"reserve_amount":10}
EOF
rc=0; runs --shadow --wake-file "$T/wake_low_shadow.json" || rc=$?
sh_cnt=$(docker exec "$ID" psql -U postgres -d postgres -qtAc "select count(*) from lung.steward_shadow_proposals where project_id = '$PROJ' and wake_id = 'w-allow-shadow-1' and (proposed_action->>'would_switch')::boolean = true and proposed_action->>'chosen_ref' = 'prov-fallback';")
led_cnt=$(docker exec "$ID" psql -U postgres -d postgres -qtAc "select count(*) from lung.allowance_ledger;")
ask_cnt=$(docker exec "$ID" psql -U postgres -d postgres -qtAc "select count(*) from lung.asks where project_id = '$PROJ';")
rep_cnt=$(docker exec "$ID" psql -U postgres -d postgres -qtAc "select count(*) from lung.steward_reports where project_id = '$PROJ';")
[ "$rc" = 0 ] && jq -e '.mode == "shadow" and .kind == "allowance_low_wake" and .shadow_logs_written == 1 and .reserves_committed == 0 and .switches == 0 and .asks_written == 0' "$T/out" >/dev/null && [ "$sh_cnt" = "1" ] && [ "$led_cnt" = "1" ] && [ "$ask_cnt" = "0" ] && [ "$rep_cnt" = "0" ] && ran_case || fail "shadow allowance_low_wake failed: rc=$rc sh=$sh_cnt led=$led_cnt ask=$ask_cnt rep=$rep_cnt out=$(cat "$T/out")"

# 2. Live mode on provider_failure_wake (quota + drift): records drift on primary, CAS reserve on fallback, switches route
cat > "$T/wake_fail_live.json" <<EOF
{"kind":"provider_failure_wake","wake_id":"w-allow-live-1","steward":"steward:lung","project_id":"$PROJ","tenant_id":"$TENANT","item_id":"item-1","host":"h1","period_id":"2026-11","provider_ref":"prov-primary","failure_kind":"quota","at_sec":100,"active_route":{"provider_ref":"prov-primary","model":"m-a"},"route":[{"provider_ref":"prov-primary","model":"m-a"},{"provider_ref":"prov-fallback","model":"m-b"}],"allowance_ids":{"prov-primary":"allow-primary","prov-fallback":"allow-fallback"},"reserve_amount":10,"computed_draw":10,"reported_draw":15}
EOF
rc=0; runs --wake-file "$T/wake_fail_live.json" || rc=$?
drift_cnt=$(docker exec "$ID" psql -U postgres -d postgres -qtAc "select count(*) from lung.allowance_ledger where allowance_id = 'allow-primary' and entry_kind = 'drift' and amount = 5;")
res_cnt=$(docker exec "$ID" psql -U postgres -d postgres -qtAc "select count(*) from lung.allowance_ledger where allowance_id = 'allow-fallback' and entry_kind = 'reserve' and version = 1 and amount = 10;")
rep_live=$(docker exec "$ID" psql -U postgres -d postgres -qtAc "select count(*) from lung.steward_reports where project_id = '$PROJ' and report_body->>'wake_id' = 'w-allow-live-1';")
[ "$rc" = 0 ] && jq -e '.mode == "live" and .kind == "provider_failure_wake" and .duplicate == false and .drifts_recorded == 1 and .reserves_committed == 1 and .switches == 1 and .asks_written == 0' "$T/out" >/dev/null && [ "$drift_cnt" = "1" ] && [ "$res_cnt" = "1" ] && [ "$rep_live" = "1" ] && ran_case || fail "live provider_failure_wake failed: rc=$rc drift=$drift_cnt res=$res_cnt rep=$rep_live out=$(cat "$T/out")"

# 3. Duplicate wake_id idempotency: re-delivering w-allow-live-1 is a no-op
rc=0; runs --wake-file "$T/wake_fail_live.json" || rc=$?
led_dup=$(docker exec "$ID" psql -U postgres -d postgres -qtAc "select count(*) from lung.allowance_ledger;")
[ "$rc" = 0 ] && jq -e '.duplicate == true and .drifts_recorded == 0 and .reserves_committed == 0 and .switches == 0 and .asks_written == 0' "$T/out" >/dev/null && [ "$led_dup" = "3" ] && ran_case || fail "duplicate provider_failure_wake not idempotent: rc=$rc led=$led_dup out=$(cat "$T/out")"

# 4. Transient provider_failure_wake on healthy primary never switches route
cat > "$T/wake_transient.json" <<EOF
{"kind":"provider_failure_wake","wake_id":"w-allow-trans-1","steward":"steward:lung","project_id":"$PROJ","tenant_id":"$TENANT","item_id":"item-2","host":"h1","period_id":"2026-11","provider_ref":"prov-healthy","failure_kind":"transient","at_sec":110,"active_route":{"provider_ref":"prov-healthy","model":"m-a"},"route":[{"provider_ref":"prov-healthy","model":"m-a"},{"provider_ref":"prov-fallback","model":"m-b"}],"allowance_ids":{"prov-healthy":"allow-healthy","prov-fallback":"allow-fallback"},"reserve_amount":5}
EOF
rc=0; runs --wake-file "$T/wake_transient.json" || rc=$?
res_h=$(docker exec "$ID" psql -U postgres -d postgres -qtAc "select count(*) from lung.allowance_ledger where allowance_id = 'allow-healthy' and entry_kind = 'reserve' and amount = 5;")
[ "$rc" = 0 ] && jq -e '.duplicate == false and .reserves_committed == 1 and .switches == 0 and .asks_written == 0' "$T/out" >/dev/null && [ "$res_h" = "1" ] && ran_case || fail "transient provider_failure_wake switched unexpectedly: rc=$rc res_h=$res_h out=$(cat "$T/out")"

# 5. Constitutive floor_cap escalation: over_cap_or_unpriced writes open floored ask, 0 ledger writes
cat > "$T/wake_cap.json" <<EOF
{"kind":"allowance_low_wake","wake_id":"w-allow-cap-1","steward":"steward:lung","project_id":"$PROJ","tenant_id":"$TENANT","item_id":"item-3","host":"h1","period_id":"2026-11","allowance_id":"allow-primary","at_sec":120,"over_cap_or_unpriced":true}
EOF
rc=0; runs --wake-file "$T/wake_cap.json" || rc=$?
ask_cap=$(docker exec "$ID" psql -U postgres -d postgres -qtAc "select count(*) from lung.asks where project_id = '$PROJ' and reason_code = 'floor_cap' and floored = true and status = 'open';")
[ "$rc" = 0 ] && jq -e '.duplicate == false and .reserves_committed == 0 and .switches == 0 and .asks_written == 1' "$T/out" >/dev/null && [ "$ask_cap" = "1" ] && ran_case || fail "floor_cap ask failed: rc=$rc ask=$ask_cap out=$(cat "$T/out")"

# 6. Zero-route fail-closed: empty route writes route_exhausted ask, 0 ledger writes
cat > "$T/wake_zero.json" <<EOF
{"kind":"provider_failure_wake","wake_id":"w-allow-zero-1","steward":"steward:lung","project_id":"$PROJ","tenant_id":"$TENANT","item_id":"item-4","host":"h1","period_id":"2026-11","provider_ref":"prov-primary","failure_kind":"quota","at_sec":130,"route":[]}
EOF
rc=0; runs --wake-file "$T/wake_zero.json" || rc=$?
ask_zero=$(docker exec "$ID" psql -U postgres -d postgres -qtAc "select count(*) from lung.asks where project_id = '$PROJ' and reason_code = 'route_exhausted' and floored = true and status = 'open';")
[ "$rc" = 0 ] && jq -e '.duplicate == false and .reserves_committed == 0 and .switches == 0 and .asks_written == 1' "$T/out" >/dev/null && [ "$ask_zero" = "1" ] && ran_case || fail "route_exhausted ask failed: rc=$rc ask=$ask_zero out=$(cat "$T/out")"

# 7. Stale expected_versions triggers CAS conflict and reserve_refused ask
cat > "$T/wake_cas.json" <<EOF
{"kind":"allowance_low_wake","wake_id":"w-allow-cas-1","steward":"steward:lung","project_id":"$PROJ","tenant_id":"$TENANT","item_id":"item-5","host":"h1","period_id":"2026-11","allowance_id":"allow-primary","at_sec":140,"active_route":{"provider_ref":"prov-primary","model":"m-a"},"route":[{"provider_ref":"prov-primary","model":"m-a"},{"provider_ref":"prov-fallback","model":"m-b"}],"allowance_ids":{"prov-primary":"allow-primary","prov-fallback":"allow-fallback"},"expected_versions":{"prov-fallback":0},"reserve_amount":5}
EOF
rc=0; runs --wake-file "$T/wake_cas.json" || rc=$?
ask_cas=$(docker exec "$ID" psql -U postgres -d postgres -qtAc "select count(*) from lung.asks where project_id = '$PROJ' and reason_code = 'reserve_refused' and status = 'open';")
[ "$rc" = 0 ] && jq -e '.duplicate == false and .cas_conflicts == 1 and .reserves_committed == 0 and .asks_written == 1' "$T/out" >/dev/null && [ "$ask_cas" = "1" ] && ran_case || fail "CAS conflict ask failed: rc=$rc ask=$ask_cas out=$(cat "$T/out")"

ran_done test_steward_allowance
