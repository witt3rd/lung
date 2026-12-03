#!/usr/bin/env bash
# Process-boundary test of steward attachment (`reply_to`) and `outcomeWake` on `lung.finish` / `lung.reap`:
# - With a registered project steward (`lung.register_steward`):
#   * `lung-queue send pool` attaches `reply_to = <steward>` and `project_id`,
#   * `lung-queue finish` records the outcome AND posts exactly one `outcome_wake` to `inbox_<steward>` (idempotent on retry),
#   * `lung.reap` on an exhausted item posts exactly one `outcome_wake` (kind `blocked`) to `inbox_<steward>`,
#   * `lung-steward` consumes the emitted `outcome_wake` cleanly.
# - With NO steward registered for the project (implicit steward `steward:<project>`):
#   * `lung-queue send pool` attaches `reply_to = steward:<project>`,
#   * `lung-queue finish` unconditionally posts an `outcome_wake` to `pool` addressed to `steward:<project>`,
#   * A second `finish` for the same project while the wake is pending coalesces (no duplicate wake).
export LC_ALL=C
set -euo pipefail
cd "$(dirname "$0")/.."
. .land/tool/lib/ran.sh

Q=$PWD/.lake/build/bin/lung-queue
S=$PWD/.lake/build/bin/lung-steward
T=$(mktemp -d "${TMPDIR:-/tmp}/lung-steward-wake-test.XXXXXX")
IMG=$(cat pool/PGIMAGE)
IMG_PLAIN=$(cat pool/PGIMAGE.plain)
ID="lung-steward-wake-test-$$"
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

fail() { echo "tier1: steward-wakes-wire: $1" >&2; [ ! -f "$T/err" ] || sed 's/^/     | /' "$T/err" >&2; exit 1; }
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
runq open inbox_steward_proj >/dev/null
runq open inbox_owner >/dev/null

PROJ_ID="00000000-0000-7000-8000-000000000001"

# 1. With NO steward registered: implicit steward `steward:<project>` is attached and woken unconditionally (coalesced)
runq send pool "item-implicit-1" '{"project":"unreg","retries":1}' >/dev/null
runq send pool "item-implicit-2" '{"project":"unreg","retries":1}' >/dev/null
cl0=$(runq claim pool "item-implicit-1" 30)
[ "$(jq -r '.body.reply_to // "none"' <<<"$cl0")" = "steward:unreg" ] && ran_case || fail "unregistered project did not get implicit steward:unreg reply_to: $cl0"
m0=$(jq -r '.msg_id' <<<"$cl0"); g0=$(jq -r '.gen' <<<"$cl0")
runq finish pool "$m0" "$g0" '{"outcome":"landed","kind":"verified"}' >/dev/null
cl0b=$(runq claim pool "item-implicit-2" 30)
m0b=$(jq -r '.msg_id' <<<"$cl0b"); g0b=$(jq -r '.gen' <<<"$cl0b")
runq finish pool "$m0b" "$g0b" '{"outcome":"landed","kind":"verified"}' >/dev/null
w0=$(runq snapshot pool | jq -s '[.[] | select(.body.kind == "outcome_wake" and .body.steward == "steward:unreg")] | length')
[ "$w0" = "1" ] && ran_case || fail "expected 1 coalesced outcome_wake for steward:unreg, got $w0"
wk0=$(runq claim pool - 30)
jq -e '.body.kind == "outcome_wake" and .body.to == "steward:unreg" and .body.steward == "steward:unreg" and .body.project == "unreg"' <<<"$wk0" >/dev/null && ran_case || fail "unexpected implicit outcome_wake payload: $wk0"
wm0=$(jq -r '.msg_id' <<<"$wk0"); wg0=$(jq -r '.gen' <<<"$wk0")
runq finish pool "$wm0" "$wg0" '{"outcome":"done","kind":"steward"}' >/dev/null
w0_after=$(runq snapshot pool | jq -s '[.[] | select(.body.kind == "outcome_wake" and .body.steward == "steward:unreg")] | length')
[ "$w0_after" = "0" ] && ran_case || fail "finishing outcome_wake triggered recursive wake: $w0_after" 

# 2. Register steward for project 'proj1'
docker exec -i "$ID" psql -X -qtA -U postgres -d postgres -v ON_ERROR_STOP=1 -c "select lung.register_steward('proj1', '$PROJ_ID'::uuid, 'steward_proj');" >/dev/null

# 3. Send attaches reply_to = steward_proj and project_id; finish posts exactly 1 outcome_wake (idempotent on retry)
runq send pool "item-1" '{"project":"proj1","retries":1}' >/dev/null
cl1=$(runq claim pool "item-1" 30)
[ "$(jq -r '.body.reply_to' <<<"$cl1")" = "steward_proj" ] && [ "$(jq -r '.body.project_id' <<<"$cl1")" = "$PROJ_ID" ] && ran_case || fail "registered project missing reply_to/project_id: $cl1"
m1=$(jq -r '.msg_id' <<<"$cl1"); g1=$(jq -r '.gen' <<<"$cl1")
runq finish pool "$m1" "$g1" '{"outcome":"landed","kind":"verified"}' >/dev/null
runq finish pool "$m1" "$g1" '{"outcome":"landed","kind":"verified"}' >/dev/null
w1=$(runq snapshot inbox_steward_proj | jq -s 'length')
[ "$w1" = "1" ] && ran_case || fail "expected 1 wake after finish+retry, got $w1"

# 4. Claim the emitted outcome_wake and verify lung-steward consumes it cleanly
wk=$(runq claim inbox_steward_proj - 30)
jq -e '.body.kind == "outcome_wake" and .body.steward == "steward_proj" and .body.item_id == "item-1" and .body.gen == 1 and .body.outcome_kind == "landed"' <<<"$wk" >/dev/null && ran_case || fail "unexpected outcome_wake payload: $wk"
jq -c '.body' <<<"$wk" > "$T/wake.json"
rc=0; runs --wake-file "$T/wake.json" || rc=$?
[ "$rc" = 0 ] && jq -e '.mode == "live"' "$T/out" >/dev/null && ran_case || fail "lung-steward failed on emitted outcome_wake (rc=$rc)"
wm=$(jq -r '.msg_id' <<<"$wk"); wg=$(jq -r '.gen' <<<"$wk")
runq finish inbox_steward_proj "$wm" "$wg" '{"outcome":"done"}' >/dev/null

# 5. Reap an exhausted item: posts exactly 1 outcome_wake (outcome_kind=blocked)
runq send pool "item-reap" '{"project":"proj1","retries":0}' >/dev/null
cl2=$(runq claim pool "item-reap" 1)
[ "$(jq -r '.body.reply_to' <<<"$cl2")" = "steward_proj" ] && ran_case || fail "reap test item missing reply_to"
sleep 2
reaped=$(docker exec -i "$ID" psql -X -qtA -U postgres -d postgres -v ON_ERROR_STOP=1 -c "select lung.reap('pool');")
[ "$reaped" = "1" ] && ran_case || fail "expected reap=1, got $reaped"
wk2=$(runq claim inbox_steward_proj - 30)
jq -e '.body.kind == "outcome_wake" and .body.steward == "steward_proj" and .body.item_id == "item-reap" and .body.gen == 1 and .body.outcome_kind == "blocked"' <<<"$wk2" >/dev/null && ran_case || fail "unexpected reap outcome_wake: $wk2"
wm2=$(jq -r '.msg_id' <<<"$wk2"); wg2=$(jq -r '.gen' <<<"$wk2")
runq finish inbox_steward_proj "$wm2" "$wg2" '{"outcome":"done"}' >/dev/null

# 6. Conformance check: lung.enqueue_outcome_wake against StewardWakes.wakeFor_wakeAsMsg_none
#    None of the four WakeMessage kinds (outcome_wake, timer_wake, ask_answered, wake_hint) may ever trigger another wake,
#    even when project and reply_to are present.
for wkind in outcome_wake timer_wake ask_answered wake_hint; do
  docker exec -i "$ID" psql -X -qtA -U postgres -d postgres -v ON_ERROR_STOP=1 -c     "select lung.enqueue_outcome_wake('pool', 9999, 1, jsonb_build_object('id', '${wkind}:steward_proj:1', 'kind', '${wkind}', 'to', 'steward_proj', 'steward', 'steward_proj', 'project', 'proj1', 'reply_to', 'steward_proj'), 'landed');" >/dev/null
done
w_rec_pool=$(runq snapshot pool | jq -s '[.[] | select(.body.kind == "outcome_wake")] | length')
w_rec_inbox=$(runq snapshot inbox_steward_proj | jq -s 'length')
[ "$w_rec_pool" = "0" ] && [ "$w_rec_inbox" = "0" ] && ran_case || fail "wake triggered recursive wake (pool=$w_rec_pool inbox=$w_rec_inbox)"

# Positive control: a non-wake item with project='proj1' does trigger an outcome_wake in inbox_steward_proj
docker exec -i "$ID" psql -X -qtA -U postgres -d postgres -v ON_ERROR_STOP=1 -c \
  "select lung.enqueue_outcome_wake('pool', 9998, 1, jsonb_build_object('id', 'work-pos-1', 'project', 'proj1', 'reply_to', 'steward_proj'), 'landed');" >/dev/null
w_pos=$(runq snapshot inbox_steward_proj | jq -s '[.[] | select(.body.kind == "outcome_wake" and .body.item_id == "work-pos-1")] | length')
[ "$w_pos" = "1" ] && ran_case || fail "positive control enqueue_outcome_wake failed (w_pos=$w_pos)"

ran_done test_steward_wakes_wire
