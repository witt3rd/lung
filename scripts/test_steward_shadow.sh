#!/usr/bin/env bash
# Process-boundary test of `lung-steward` in shadow mode against a scratch Postgres + pgmq container:
# - One wake in -> proposals written to `lung.steward_shadow_proposals`,
# - Duty-10 report written to `lung.steward_reports` and sent to owner's inbox (`inbox_owner`),
# - Delayed successor `timerWake` posted to steward's inbox (`inbox_steward_lung`) with delay = period,
# - Zero messages sent to `pool` (`lung.sent` / `pgmq.q_pool`),
# - Re-delivering the same wake is idempotent (0 new proposals, 0 duplicate reports),
# - `deliberate_quiet = true` posts no successor wake,
# - Unreachable Postgres fails closed with exit 3 and empty stdout.
export LC_ALL=C
set -euo pipefail
cd "$(dirname "$0")/.."
. .land/tool/lib/ran.sh

S=$PWD/.lake/build/bin/lung-steward
Q=$PWD/.lake/build/bin/lung-queue
T=$(mktemp -d "${TMPDIR:-/tmp}/lung-steward-test.XXXXXX")
IMG=$(cat pool/PGIMAGE)
IMG_PLAIN=$(cat pool/PGIMAGE.plain)
ID="lung-steward-test-$$"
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

fail() { echo "tier1: steward: $1" >&2; [ ! -f "$T/err" ] || sed 's/^/     | /' "$T/err" >&2; exit 1; }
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

if [ -n "$USE_IMG" ]; then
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
else
  fail "docker or image $IMG not available for scratch Postgres test"
fi

runq() { env -i PATH="$T/bin:$PATH" HOME="$T" LUNG_HOME="$T/home" LUNG_HOST_PROFILE="$T/profile.json" LUNG_POOL_PSQL="$T/bin/psql" "$Q" "$@"; }
runs() { env -i PATH="$T/bin:$PATH" HOME="$T" LUNG_HOME="$T/home" LUNG_HOST_PROFILE="$T/profile.json" LUNG_POOL_PSQL="$T/bin/psql" "$S" "$@" > "$T/out" 2> "$T/err"; }

# Open pool, steward inbox, and owner inbox
runq open pool >/dev/null
runq open inbox_steward_lung >/dev/null
runq open inbox_owner >/dev/null

PROJ="00000000-0000-7000-8000-000000000001"
GOAL="00000000-0000-7000-8000-000000000101"
INIT="00000000-0000-7000-8000-000000000201"
IT1="00000000-0000-7000-8000-000000000301"
IT2="00000000-0000-7000-8000-000000000302"

# Seed goal, active initiative, and 2 disjoint ready items
docker exec -i "$ID" psql -X -qtA -U postgres -d postgres -v ON_ERROR_STOP=1 <<SQL >/dev/null
insert into lung.goals (goal_id, project_id, slug, title, metric, target, priority)
values ('$GOAL', '$PROJ', 'g-cov', 'Coverage', 'cover', 90, 1);
insert into lung.initiatives (initiative_id, project_id, goal_id, slug, title, status, next_step, priority)
values ('$INIT', '$PROJ', '$GOAL', 'init-1', 'Initiative 1', 'active', 'dispatch_ready', 1);
insert into lung.items (item_id, project_id, initiative_id, slug, title, status, files, priority)
values
  ('$IT1', '$PROJ', '$INIT', 'item-1', 'Item 1', 'ready', array['a.lean'], 1),
  ('$IT2', '$PROJ', '$INIT', 'item-2', 'Item 2', 'ready', array['b.lean'], 2);
SQL

# Enqueue a wake message to inbox_steward_lung and claim it (as a worker would)
cat > "$T/wake.json" <<EOF
{"kind":"outcome_wake","steward":"steward_lung","project_id":"$PROJ","item_id":"item-0","gen":1,"outcome_kind":"landed","at_us":1000,"period":60,"free_slots":2,"budget_amount_pico":1000000,"budget_window_s":3600}
EOF
runq send inbox_steward_lung "wake-1" "$(cat "$T/wake.json")" >/dev/null
claimed=$(runq claim inbox_steward_lung - 30)
printf '%s\n' "$claimed" | jq -c '.body' > "$T/claimed_wake.json"

# 1. Run lung-steward in shadow mode on the claimed wake
rc=0; runs --shadow --wake-file "$T/claimed_wake.json" || rc=$?
[ "$rc" = 0 ] && jq -e '.mode == "shadow" and .proposals_written == 3 and .report_sent == true and .successor_posted == true' "$T/out" >/dev/null && ran_case || fail "steward shadow run failed (exit $rc, out=$(cat "$T/out"))"

# 2. Verify proposals in lung.steward_shadow_proposals (2 submit + 1 propose_goal_change for unmeasured cover)
pcount=$(docker exec "$ID" psql -U postgres -d postgres -qtAc "select count(*) from lung.steward_shadow_proposals where project_id = '$PROJ' and action_kind = 'submit';")
gcount=$(docker exec "$ID" psql -U postgres -d postgres -qtAc "select count(*) from lung.steward_shadow_proposals where project_id = '$PROJ' and action_kind = 'propose_goal_change';")
[ "$pcount" = "2" ] && [ "$gcount" = "1" ] && ran_case || fail "expected 2 submit + 1 propose_goal_change proposals, got submit=$pcount goal=$gcount"

# 3. Verify report in lung.steward_reports and owner inbox (scoreboard first)
rcount=$(docker exec "$ID" psql -U postgres -d postgres -qtAc "select count(*) from lung.steward_reports where project_id = '$PROJ';")
rsummary=$(docker exec "$ID" psql -U postgres -d postgres -qtAc "select summary_text from lung.steward_reports where project_id = '$PROJ' limit 1;")
owner_msg=$(runq claim inbox_owner - 30)
[ "$rcount" = "1" ] && grep -q '^scoreboard:' <<<"$rsummary" && jq -e '.body.scoreboard != null and .body.changed != null and .body.open != null' <<<"$owner_msg" >/dev/null && ran_case || fail "report or owner inbox check failed"

# 4. Verify NO message was sent to pool
pool_sent=$(docker exec "$ID" psql -U postgres -d postgres -qtAc "select count(*) from lung.sent where q = 'pool';")
pool_q=$(docker exec "$ID" psql -U postgres -d postgres -qtAc "select count(*) from pgmq.q_pool;")
[ "$pool_sent" = "0" ] && [ "$pool_q" = "0" ] && ran_case || fail "shadow steward sent to pool! sent=$pool_sent q_pool=$pool_q"

# 5. Verify delayed successor timerWake was posted to inbox_steward_lung (visible=false until 60s delay)
succ_cnt=$(runq snapshot inbox_steward_lung | jq -s '[.[] | select(.body.kind == "timer_wake" and .visible == false)] | length')
[ "$succ_cnt" = "1" ] && ran_case || fail "expected 1 delayed invisible timer_wake in inbox_steward_lung, got $succ_cnt"

# 6. Idempotency: re-delivering the same wake writes 0 new proposals and 0 new reports
rc=0; runs --shadow --wake-file "$T/claimed_wake.json" || rc=$?
pcount2=$(docker exec "$ID" psql -U postgres -d postgres -qtAc "select count(*) from lung.steward_shadow_proposals where project_id = '$PROJ';")
rcount2=$(docker exec "$ID" psql -U postgres -d postgres -qtAc "select count(*) from lung.steward_reports where project_id = '$PROJ';")
[ "$rc" = 0 ] && [ "$pcount2" = "3" ] && [ "$rcount2" = "1" ] && ran_case || fail "re-delivering same wake was not idempotent (p=$pcount2, r=$rcount2)"

# 7. Deliberate quiet posts no successor wake
cat > "$T/quiet_wake.json" <<EOF
{"kind":"timer_wake","steward":"steward_lung","project_id":"$PROJ","period":60,"slot":999,"free_slots":2,"deliberate_quiet":true}
EOF
rc=0; runs --shadow --wake-file "$T/quiet_wake.json" || rc=$?
[ "$rc" = 0 ] && jq -e '.successor_posted == false' "$T/out" >/dev/null && ran_case || fail "deliberate_quiet still posted successor"

# 8. Unreachable Postgres fails closed with exit 3 and empty stdout
printf '#!/bin/sh\ncat > /dev/null; exit 2\n' > "$T/bin/psql.down"; chmod +x "$T/bin/psql.down"
rc=0; env -i PATH="$T/bin:$PATH" HOME="$T" LUNG_HOME="$T/home" LUNG_HOST_PROFILE="$T/profile.json" LUNG_POOL_PSQL="$T/bin/psql.down" "$S" --wake-file "$T/wake.json" > "$T/out" 2> "$T/err" || rc=$?
[ "$rc" = 3 ] && [ ! -s "$T/out" ] && ran_case || fail "unreachable DB did not exit 3 with empty stdout (got $rc)"

ran_done test_steward_shadow
