#!/usr/bin/env bash
# Process-boundary test of `lung-steward` on Duty 4 `red_main_wake` and Duty 9 `kept_patch_wake`
# against a scratch Postgres + pgmq container and a hermetic local git repository:
# - Shadow mode on `red_main_wake` writes `lung.steward_shadow_proposals` (`alert` + `submit`)
#   and performs 0 git reverts, 0 `lung.impact_outcome` inserts, 0 `pool` sends, 0 asks/reports.
# - Live mode on unprotected `red_main_wake` runs `git revert`, queues `fix-<sha>` to `pool`,
#   records `red_main` in `lung.impact_outcome`, and writes `lung.steward_reports`.
# - Re-delivering the same `wake_id` is idempotent (`duplicate == true`, 0 side effects).
# - Protected-path `red_main_wake` never reverts or queues a fix item; records outcome and
#   persists an open 7-part `lung.asks` card (`reason_code = 'protected_path'`).
# - Live mode on `kept_patch_wake` queues `rescue-<item_id>` to `pool` and writes a report;
#   protected `kept_patch_wake` and `discard_requested` escalate to `lung.asks`;
#   re-delivering the same `kept_patch_wake` `wake_id` is idempotent.
export LC_ALL=C
set -euo pipefail
cd "$(dirname "$0")/.."
. .land/tool/lib/ran.sh
. scripts/git-hermetic.sh

S=$PWD/.lake/build/bin/lung-steward
Q=$PWD/.lake/build/bin/lung-queue
T=$(mktemp -d "${TMPDIR:-/tmp}/lung-steward-red-main.XXXXXX")
IMG=$(cat pool/PGIMAGE)
IMG_PLAIN=$(cat pool/PGIMAGE.plain)
ID="lung-steward-red-main-$$"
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

fail() { echo "tier1: steward-red-main: $1" >&2; [ ! -f "$T/err" ] || sed 's/^/     | /' "$T/err" >&2; exit 1; }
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
python3 -c 'import json, sys; print(json.load(open(sys.argv[1]))["operations"][0]["sql"]["up"])' pool/migrations/0014_impact_tables.json | docker exec -i "$ID" psql -X -qtA -U postgres -d postgres -v ON_ERROR_STOP=1 >/dev/null || fail "0014_impact_tables failed"

cat > "$T/bin/psql" <<PSQL
#!/bin/sh
exec docker exec -i "$ID" psql -U postgres -d postgres "\$@"
PSQL
chmod +x "$T/bin/psql"

# Create a hermetic local git repo with an offending commit to revert
git init -q -b main "$T/repo"
git -C "$T/repo" config user.name lung-test
git -C "$T/repo" config user.email lung-test@lung.invalid
mkdir -p "$T/repo/src"
printf 'ok
' > "$T/repo/src/target.lean"
git -C "$T/repo" add src/target.lean
git -C "$T/repo" commit -q -m "initial clean commit"
printf 'broken
' > "$T/repo/src/target.lean"
git -C "$T/repo" add src/target.lean
git -C "$T/repo" commit -q -m "offending commit"
BAD_SHA=$(git -C "$T/repo" rev-parse HEAD)

jq -n --arg repo "$T/repo" '{id:"h1", queue:{host:"localhost", port:5432, db:"postgres"}, repos:{lung:$repo}}' > "$T/profile.json"

runq() { env -i PATH="$T/bin:$PATH" HOME="$T" LUNG_HOME="$T/home" LUNG_HOST_PROFILE="$T/profile.json" LUNG_POOL_PSQL="$T/bin/psql" "$Q" "$@"; }
runs() { env -i PATH="$T/bin:$PATH" HOME="$T" LUNG_HOME="$T/home" LUNG_HOST_PROFILE="$T/profile.json" LUNG_POOL_PSQL="$T/bin/psql" "$S" "$@" > "$T/out" 2> "$T/err"; }

runq open pool >/dev/null
runq open inbox_steward_lung >/dev/null
runq open inbox_owner >/dev/null

PROJ="00000000-0000-7000-8000-000000000001"
TENANT="00000000-0000-7000-8000-000000000010"
ASSESS1="00000000-0000-7000-8000-000000000401"
DEC1="00000000-0000-7000-8000-000000000501"
DEC2="00000000-0000-7000-8000-000000000502"

docker exec -i "$ID" psql -X -qtA -U postgres -d postgres -v ON_ERROR_STOP=1 <<SQL >/dev/null
insert into lung.impact_assessment (assessment_id, tenant_id, project_id, action_id, acting_agent, assessor_id)
values ('$ASSESS1', '$TENANT', '$PROJ', 'act-red-main', 'worker-1', 'judge-1');
insert into lung.impact_decision (
  decision_id, tenant_id, project_id, action_id, assessment_id, accountable_human,
  class_id, profile_level, effective_cut, risk_rank, verdict, route, reason_code
) values
  ('$DEC1', '$TENANT', '$PROJ', 'act-red-main', '$ASSESS1', 'owner', 'impl', 'standard', 2, 1, 'autonomous', 'agent', 'under-cut'),
  ('$DEC2', '$TENANT', '$PROJ', 'act-red-main-prot', '$ASSESS1', 'owner', 'impl', 'standard', 2, 1, 'autonomous', 'agent', 'under-cut');
SQL

# 1. Shadow mode on red_main_wake: writes 3 proposals, 0 reverts, 0 outcomes, 0 pool messages, 0 asks/reports
cat > "$T/wake_red_shadow.json" <<EOF
{"kind":"red_main_wake","wake_id":"w-red-shadow-1","event_id":"ev-shadow-1","steward":"steward:lung","project_id":"$PROJ","tenant_id":"$TENANT","source":"tier1_main","offending_sha":"$BAD_SHA","acting_agent":"worker-1","decision_id":"$DEC1","touched_paths":["src/target.lean"],"protected_paths":["scripts/gate.sh"]}
EOF
rc=0; runs --shadow --wake-file "$T/wake_red_shadow.json" || rc=$?
head_after_shadow=$(git -C "$T/repo" rev-parse HEAD)
ocnt_shadow=$(docker exec "$ID" psql -U postgres -d postgres -qtAc "select count(*) from lung.impact_outcome;")
pcnt_shadow=$(docker exec "$ID" psql -U postgres -d postgres -qtAc "select count(*) from lung.steward_shadow_proposals where project_id = '$PROJ' and wake_id = 'w-red-shadow-1';")
pool_shadow=$(docker exec "$ID" psql -U postgres -d postgres -qtAc "select count(*) from lung.sent where q = 'pool';")
[ "$rc" = 0 ] && jq -e '.mode == "shadow" and .kind == "red_main_wake" and .proposals_written == 3 and .reverts == 0 and .outcomes_recorded == 0 and .fix_items_queued == 0 and .asks_written == 0' "$T/out" >/dev/null && [ "$head_after_shadow" = "$BAD_SHA" ] && [ "$ocnt_shadow" = "0" ] && [ "$pcnt_shadow" = "3" ] && [ "$pool_shadow" = "0" ] && ran_case || fail "shadow red_main_wake failed: rc=$rc head=$head_after_shadow ocnt=$ocnt_shadow pcnt=$pcnt_shadow pool=$pool_shadow out=$(cat "$T/out")"

# 2. Live mode on unprotected red_main_wake: git revert + fix-item queued in pool + impact_outcome + steward_report
cat > "$T/wake_red_live.json" <<EOF
{"kind":"red_main_wake","wake_id":"w-red-live-1","event_id":"ev-live-1","steward":"steward:lung","project_id":"$PROJ","tenant_id":"$TENANT","source":"tier1_main","offending_sha":"$BAD_SHA","acting_agent":"worker-1","decision_id":"$DEC1","touched_paths":["src/target.lean"],"protected_paths":["scripts/gate.sh"]}
EOF
rc=0; runs --wake-file "$T/wake_red_live.json" || rc=$?
head_after_live=$(git -C "$T/repo" rev-parse HEAD)
content_after_live=$(cat "$T/repo/src/target.lean")
ocnt_live=$(docker exec "$ID" psql -U postgres -d postgres -qtAc "select count(*) from lung.impact_outcome where decision_id = '$DEC1' and outcome_kind = 'red_main' and commit_sha = '$BAD_SHA' and acting_agent = 'worker-1' and recorder_id = 'steward:lung';")
rcnt_live=$(docker exec "$ID" psql -U postgres -d postgres -qtAc "select count(*) from lung.steward_reports where project_id = '$PROJ' and report_body->>'wake_id' = 'w-red-live-1';")
snap_fix=$(runq snapshot pool)
[ "$rc" = 0 ] && jq -e '.mode == "live" and .kind == "red_main_wake" and .duplicate == false and .reverts == 1 and .outcomes_recorded == 1 and .fix_items_queued == 1 and .asks_written == 0' "$T/out" >/dev/null && [ "$head_after_live" != "$BAD_SHA" ] && [ "$content_after_live" = "ok" ] && [ "$ocnt_live" = "1" ] && [ "$rcnt_live" = "1" ] && jq -se '[.[] | select(.body.id == ("fix-" + "'"$BAD_SHA"'") and .body.task_kind == "red_main_fix" and .body.offending_sha == "'"$BAD_SHA"'")] | length == 1' <<<"$snap_fix" >/dev/null && ran_case || fail "live red_main_wake failed: rc=$rc ocnt=$ocnt_live rcnt=$rcnt_live out=$(cat "$T/out")"

# 3. Duplicate red_main_wake idempotency: re-delivering w-red-live-1 is a no-op
rc=0; runs --wake-file "$T/wake_red_live.json" || rc=$?
head_after_dup=$(git -C "$T/repo" rev-parse HEAD)
ocnt_dup=$(docker exec "$ID" psql -U postgres -d postgres -qtAc "select count(*) from lung.impact_outcome where decision_id = '$DEC1';")
[ "$rc" = 0 ] && jq -e '.duplicate == true and .reverts == 0 and .outcomes_recorded == 0 and .fix_items_queued == 0 and .asks_written == 0' "$T/out" >/dev/null && [ "$head_after_dup" = "$head_after_live" ] && [ "$ocnt_dup" = "1" ] && ran_case || fail "duplicate red_main_wake not idempotent: rc=$rc out=$(cat "$T/out")"

# 4. Protected-path red_main_wake: never reverts or queues fix item; records outcome and persists protected_path ask
cat > "$T/wake_red_prot.json" <<EOF
{"kind":"red_main_wake","wake_id":"w-red-prot-1","event_id":"ev-prot-1","steward":"steward:lung","project_id":"$PROJ","tenant_id":"$TENANT","source":"release_candidate","offending_sha":"$BAD_SHA","acting_agent":"worker-1","decision_id":"$DEC2","touched_paths":["scripts/gate.sh"],"protected_paths":["scripts/gate.sh"]}
EOF
rc=0; runs --wake-file "$T/wake_red_prot.json" || rc=$?
head_after_prot=$(git -C "$T/repo" rev-parse HEAD)
ask_prot=$(docker exec "$ID" psql -U postgres -d postgres -qtAc "select count(*) from lung.asks where project_id = '$PROJ' and reason_code = 'protected_path' and status = 'open';")
[ "$rc" = 0 ] && jq -e '.duplicate == false and .reverts == 0 and .fix_items_queued == 0 and .outcomes_recorded == 1 and .asks_written == 1' "$T/out" >/dev/null && [ "$head_after_prot" = "$head_after_live" ] && [ "$ask_prot" = "1" ] && ran_case || fail "protected red_main_wake failed: rc=$rc ask=$ask_prot out=$(cat "$T/out")"

# 5. Live kept_patch_wake: queues rescue-<item_id> to pool and writes steward_report
cat > "$T/wake_kept_live.json" <<EOF
{"kind":"kept_patch_wake","wake_id":"w-kept-live-1","item_id":"item-kept-1","steward":"steward:lung","project_id":"$PROJ","tenant_id":"$TENANT","patch_dir":"kept/item-kept-1/","touched_paths":["src/target.lean"],"non_empty":true,"refusal_kind":"unable_to_review","protected_paths":["scripts/gate.sh"]}
EOF
rc=0; runs --wake-file "$T/wake_kept_live.json" || rc=$?
snap_kept=$(runq snapshot pool)
rcnt_kept=$(docker exec "$ID" psql -U postgres -d postgres -qtAc "select count(*) from lung.steward_reports where project_id = '$PROJ' and report_body->>'wake_id' = 'w-kept-live-1';")
[ "$rc" = 0 ] && jq -e '.mode == "live" and .kind == "kept_patch_wake" and .duplicate == false and .rescue_items_queued == 1 and .asks_written == 0' "$T/out" >/dev/null && [ "$rcnt_kept" = "1" ] && jq -se '[.[] | select(.body.id == "rescue-item-kept-1" and .body.task_kind == "kept_patch_rescue" and .body.patch_dir == "kept/item-kept-1/")] | length == 1' <<<"$snap_kept" >/dev/null && ran_case || fail "live kept_patch_wake failed: rc=$rc rcnt=$rcnt_kept out=$(cat "$T/out")"

# 6. Duplicate kept_patch_wake idempotency
rc=0; runs --wake-file "$T/wake_kept_live.json" || rc=$?
[ "$rc" = 0 ] && jq -e '.kind == "kept_patch_wake" and .duplicate == true and .rescue_items_queued == 0 and .asks_written == 0' "$T/out" >/dev/null && ran_case || fail "duplicate kept_patch_wake not idempotent: rc=$rc out=$(cat "$T/out")"

# 7. Protected kept_patch_wake + unmerged discard escalation
cat > "$T/wake_kept_prot.json" <<EOF
{"kind":"kept_patch_wake","wake_id":"w-kept-prot-1","item_id":"item-kept-prot","steward":"steward:lung","project_id":"$PROJ","tenant_id":"$TENANT","patch_dir":"kept/item-kept-prot/","touched_paths":["scripts/gate.sh"],"non_empty":true,"refusal_kind":"land_refused_protected","protected_paths":["scripts/gate.sh"]}
EOF
rc=0; runs --wake-file "$T/wake_kept_prot.json" || rc=$?
ask_kept_prot=$(docker exec "$ID" psql -U postgres -d postgres -qtAc "select count(*) from lung.asks where project_id = '$PROJ' and reason_code = 'protected_path' and thread_key like '%item-kept-prot';")
[ "$rc" = 0 ] && jq -e '.rescue_items_queued == 0 and .asks_written == 1' "$T/out" >/dev/null && [ "$ask_kept_prot" = "1" ] && ran_case || fail "protected kept_patch_wake failed: rc=$rc ask=$ask_kept_prot out=$(cat "$T/out")"

cat > "$T/wake_kept_disc.json" <<EOF
{"kind":"kept_patch_wake","wake_id":"w-kept-disc-1","item_id":"item-kept-disc","steward":"steward:lung","project_id":"$PROJ","tenant_id":"$TENANT","patch_dir":"kept/item-kept-disc/","touched_paths":["src/target.lean"],"non_empty":true,"refusal_kind":"other","discard_requested":true}
EOF
rc=0; runs --wake-file "$T/wake_kept_disc.json" || rc=$?
ask_disc=$(docker exec "$ID" psql -U postgres -d postgres -qtAc "select count(*) from lung.asks where project_id = '$PROJ' and reason_code = 'unmerged_discard' and thread_key like '%item-kept-disc';")
[ "$rc" = 0 ] && jq -e '.rescue_items_queued == 0 and .asks_written == 1' "$T/out" >/dev/null && [ "$ask_disc" = "1" ] && ran_case || fail "discard kept_patch_wake failed: rc=$rc ask=$ask_disc out=$(cat "$T/out")"

ran_done test_steward_red_main
