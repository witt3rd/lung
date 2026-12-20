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

# Result-by-ID clients do not own inboxes. The ordinary project wake must
# remain independent of fetching the durable result.
client() { env -i PATH="$T/bin:$PATH" HOME="$T" LUNG_HOME="$T/home" LUNG_HOST_PROFILE="$T/profile.json" LUNG_POOL_PSQL="$T/bin/psql" LUNG_PROJECT_ID="$PROJ_ID" LUNG_Q="$Q" pool/task "$@"; }
client --report demo lookup - 'Read the source' >/dev/null
claim=$(runq claim pool lookup 30)
runq finish pool "$(jq -er .msg_id <<<"$claim")" "$(jq -er .gen <<<"$claim")" '{"outcome":"finding","reply":"answer","revision":"abc123"}'
client --result lookup | jq -e '.body.reply=="answer" and .body.revision=="abc123"' >/dev/null && ran_case || fail 'no report by ID'
wake=$(runq claim pool - 30)
jq -e '.body.kind=="outcome_wake" and .body.item_id=="lookup" and .body.steward=="steward:demo" and .body.project=="demo"' <<<"$wake" >/dev/null && ran_case || fail 'misdirected report wake'
runq finish pool "$(jq -er .msg_id <<<"$wake")" "$(jq -er .gen <<<"$wake")" '{"outcome":"done","kind":"steward"}'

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

# 7. End-to-end Duty 8 (`onboard_request`) wake dispatch through `lung-steward`
TENANT="00000000-0000-7000-8000-000000000010"
SVC_JSON=$(jq -cn '{
  version: 1,
  tenant: "acme",
  organisation: "acme-org",
  portfolio: "core",
  project: { slug: "demo-app", name: "Demo App", kind: "operational_no_repo" },
  charter: {
    owner_principal: "owner@example.invalid",
    budget: { amount_pico: 1000000000000, window_s: 86400 },
    stall_window_s: 3600,
    limits: { fuse_pico: 500000000000, wall_seconds: 1800 },
    autonomy_cap: 2,
    silence_default: "wait"
  },
  provider: {
    providers: [{
      ref: "primary",
      kind: "openrouter",
      credential: { source: "broker", ref: "primary-cred" },
      allowance: {
        id: "allow-primary",
        unit: "money(USD)",
        grant: { balance: null },
        period: "none",
        source: "counted",
        overage: "refused",
        floor: 1000,
        check: ["claim"]
      }
    }],
    models: {
      fast: [{ providerRef: "primary", model: "m-default" }],
      everyday: [{ providerRef: "primary", model: "m-default" }],
      frontier: [{ providerRef: "primary", model: "m-default" }],
      routeDefault: "everyday"
    }
  },
  secrets: { runtime_store: "doppler", scope_ref: "dev_work", provisioning_holder: "owner" },
  steward: {
    identity: "steward-demo-app",
    profile: "steward",
    orientation_ref: "AGENTS.md",
    memory_banks: { class_prefix: "class", domain_prefix: "domain", identity_bank: "demo-bank" },
    cadence_delay_s: 300
  },
  execution: { pool_kind: "cloud_container", pool_ref: "pool-default", telemetry_tenant: "acme", evidence_prefix: "ev/demo" }
}')

# 7a. Shadow mode on onboard_request: writes steward_shadow_proposals, 0 asks, 0 reports
jq -cn --arg pid "$PROJ_ID" --arg tid "$TENANT" --argjson sj "$SVC_JSON" '{
  kind: "onboard_request",
  wake_id: "w-ob-shadow-1",
  steward: "steward_proj",
  project_id: $pid,
  tenant_id: $tid,
  project_slug: "demo-app",
  action: "onboard",
  at_sec: 1000,
  service_json: $sj
}' > "$T/wake_ob_shadow.json"
rc=0; runs --shadow --wake-file "$T/wake_ob_shadow.json" || rc=$?
ob_sh_cnt=$(docker exec "$ID" psql -U postgres -d postgres -qtAc "select count(*) from lung.steward_shadow_proposals where project_id = '$PROJ_ID' and wake_id = 'w-ob-shadow-1' and queue_facts->>'onboard_request' = 'true' and proposed_action->>'effect' = 'log_dry_run';")
ob_sh_asks=$(docker exec "$ID" psql -U postgres -d postgres -qtAc "select count(*) from lung.asks where project_id = '$PROJ_ID' and reason_code = 'floor_credential';")
ob_sh_reps=$(docker exec "$ID" psql -U postgres -d postgres -qtAc "select count(*) from lung.steward_reports where project_id = '$PROJ_ID' and report_body->>'wake_id' = 'w-ob-shadow-1';")
[ "$rc" = 0 ] && jq -e '.mode == "shadow" and .kind == "onboard_request" and .duplicate == false and .proposals_written == 1 and .dry_runs == 1 and .asks_written == 0 and .refusals == 0' "$T/out" >/dev/null && [ "$ob_sh_cnt" = "1" ] && [ "$ob_sh_asks" = "0" ] && [ "$ob_sh_reps" = "0" ] && ran_case || fail "shadow onboard_request failed: rc=$rc sh=$ob_sh_cnt asks=$ob_sh_asks reps=$ob_sh_reps out=$(cat "$T/out")"

# 7b. Live mode on onboard_request with requires_provisioning=true: persists floor_credential ask + steward_report, idempotent on duplicate
jq -cn --arg pid "$PROJ_ID" --arg tid "$TENANT" --argjson sj "$SVC_JSON" '{
  kind: "onboard_request",
  wake_id: "w-ob-cred-1",
  steward: "steward_proj",
  project_id: $pid,
  tenant_id: $tid,
  project_slug: "demo-app",
  action: "onboard",
  at_sec: 1000,
  requires_provisioning: true,
  service_json: $sj
}' > "$T/wake_ob_cred.json"
rc=0; runs --wake-file "$T/wake_ob_cred.json" || rc=$?
ob_ask_cnt=$(docker exec "$ID" psql -U postgres -d postgres -qtAc "select count(*) from lung.asks where project_id = '$PROJ_ID' and reason_code = 'floor_credential' and floored = true and status = 'open';")
ob_rep_cnt=$(docker exec "$ID" psql -U postgres -d postgres -qtAc "select count(*) from lung.steward_reports where project_id = '$PROJ_ID' and report_body->>'wake_id' = 'w-ob-cred-1' and report_body->>'kind' = 'onboard_request';")
[ "$rc" = 0 ] && jq -e '.mode == "live" and .kind == "onboard_request" and .duplicate == false and .asks_written == 1 and .refusals == 0' "$T/out" >/dev/null && [ "$ob_ask_cnt" = "1" ] && [ "$ob_rep_cnt" = "1" ] && ran_case || fail "live onboard_request floor_credential failed: rc=$rc ask=$ob_ask_cnt rep=$ob_rep_cnt out=$(cat "$T/out")"

rc=0; runs --wake-file "$T/wake_ob_cred.json" || rc=$?
[ "$rc" = 0 ] && jq -e '.duplicate == true and .asks_written == 0 and .refusals == 0' "$T/out" >/dev/null && ran_case || fail "duplicate onboard_request not idempotent: rc=$rc out=$(cat "$T/out")"

# 7c. Live mode on onboard_request with inline secret refuses fail-closed (exit 2, refusals == 1, 0 new asks)
SVC_SECRET_JSON=$(jq -c --arg sec "sk-live-secret-12345" '.secrets.scope_ref = $sec' <<<"$SVC_JSON")
jq -cn --arg pid "$PROJ_ID" --arg tid "$TENANT" --argjson sj "$SVC_SECRET_JSON" '{
  kind: "onboard_request",
  wake_id: "w-ob-secret-1",
  steward: "steward_proj",
  project_id: $pid,
  tenant_id: $tid,
  project_slug: "demo-app",
  action: "onboard",
  at_sec: 1000,
  service_json: $sj
}' > "$T/wake_ob_secret.json"
rc=0; runs --wake-file "$T/wake_ob_secret.json" || rc=$?
ob_ask_after=$(docker exec "$ID" psql -U postgres -d postgres -qtAc "select count(*) from lung.asks where project_id = '$PROJ_ID' and reason_code = 'floor_credential';")
[ "$rc" = 2 ] && jq -e '.mode == "live" and .kind == "onboard_request" and .duplicate == false and .refusals == 1 and .asks_written == 0' "$T/out" >/dev/null && [ "$ob_ask_after" = "1" ] && ran_case || fail "onboard_request inline secret refusal failed: rc=$rc asks=$ob_ask_after out=$(cat "$T/out")"

# 8. End-to-end Duty 10 (`hygiene_wake`) wake dispatch through `lung-steward`
docker exec -i "$ID" psql -X -qtA -U postgres -d postgres -v ON_ERROR_STOP=1 <<SQL >/dev/null
insert into lung.host_profiles (host_id, labels, updated_at) values
  ('host-hyg-1', array['fleet'], '2020-01-01T00:00:00Z'::timestamptz)
on conflict (host_id) do update set updated_at = excluded.updated_at;
SQL

HYG_SCRATCH="$T/hyg_scratch"
HYG_STALE="$HYG_SCRATCH/lung-run.stale"
HYG_CLAIMED="$HYG_SCRATCH/lung-run.claimed"
mkdir -p "$HYG_STALE" "$HYG_CLAIMED"

HYG_REPO="$T/hyg_repo"
HYG_WT="$T/hyg_wt_clean"
git init -q "$HYG_REPO"
git -C "$HYG_REPO" config user.email "test@example.com"
git -C "$HYG_REPO" config user.name "Test"
printf 'init\n' > "$HYG_REPO/README"
git -C "$HYG_REPO" add README
git -C "$HYG_REPO" commit -q -m "init"
git -C "$HYG_REPO" worktree add -q -b agent/hyg-done "$HYG_WT"

HYG_AT=$(( $(date +%s) + 120 ))

# 8a. Shadow mode on hygiene_wake: writes steward_shadow_proposals, leaves scratch & worktree untouched on disk
jq -cn   --arg pid "$PROJ_ID"   --arg tid "$TENANT"   --arg sroot "$HYG_SCRATCH"   --arg sclaimed "$HYG_CLAIMED"   --arg wt "$HYG_WT"   --argjson at "$HYG_AT" '{
  kind: "hygiene_wake",
  wake_id: "w-hyg-shadow-1",
  steward: "steward_proj",
  project_id: $pid,
  tenant_id: $tid,
  host_id: "host-hyg-1",
  trigger_kind: "scheduled_slot",
  period: 3600,
  slot: 1,
  at_sec: $at,
  scratch_root: $sroot,
  scratch_grace_s: 60,
  claimed_scratch: [$sclaimed],
  worktrees: [{
    path: $wt,
    branch: "agent/hyg-done",
    merged_into_main: true,
    has_uncommitted_changes: false,
    has_active_worker: false,
    safe_path: true
  }]
}' > "$T/wake_hyg_shadow.json"
rc=0; runs --shadow --wake-file "$T/wake_hyg_shadow.json" || rc=$?
hyg_sh_cnt=$(docker exec "$ID" psql -U postgres -d postgres -qtAc "select count(*) from lung.steward_shadow_proposals where project_id = '$PROJ_ID' and wake_id = 'w-hyg-shadow-1' and queue_facts->>'hygiene_wake' = 'true' and proposed_action->>'effect' = 'log_dry_run';")
[ "$rc" = 0 ] && jq -e '.mode == "shadow" and .kind == "hygiene_wake" and .duplicate == false and .dry_runs == 1 and .scratch_removed == 0 and .worktrees_pruned == 0' "$T/out" >/dev/null && [ "$hyg_sh_cnt" = "1" ] && [ -d "$HYG_STALE" ] && [ -d "$HYG_WT" ] && ran_case || fail "shadow hygiene_wake failed: rc=$rc sh=$hyg_sh_cnt out=$(cat "$T/out")"

# 8b. Live mode on hygiene_wake: removes stale scratch, spares claimed scratch, prunes clean merged worktree, updates host_profiles.updated_at, writes steward_report
jq -cn   --arg pid "$PROJ_ID"   --arg tid "$TENANT"   --arg sroot "$HYG_SCRATCH"   --arg sclaimed "$HYG_CLAIMED"   --arg wt "$HYG_WT"   --argjson at "$HYG_AT" '{
  kind: "hygiene_wake",
  wake_id: "w-hyg-live-1",
  steward: "steward_proj",
  project_id: $pid,
  tenant_id: $tid,
  host_id: "host-hyg-1",
  trigger_kind: "scheduled_slot",
  period: 3600,
  slot: 2,
  at_sec: $at,
  scratch_root: $sroot,
  scratch_grace_s: 60,
  claimed_scratch: [$sclaimed],
  worktrees: [{
    path: $wt,
    branch: "agent/hyg-done",
    merged_into_main: true,
    has_uncommitted_changes: false,
    has_active_worker: false,
    safe_path: true
  }]
}' > "$T/wake_hyg_live.json"
rc=0; runs --wake-file "$T/wake_hyg_live.json" || rc=$?
hyg_ts_ok=$(docker exec "$ID" psql -U postgres -d postgres -qtAc "select (updated_at > '2021-01-01T00:00:00Z'::timestamptz)::text from lung.host_profiles where host_id = 'host-hyg-1';")
hyg_rep_cnt=$(docker exec "$ID" psql -U postgres -d postgres -qtAc "select count(*) from lung.steward_reports where project_id = '$PROJ_ID' and report_body->>'wake_id' = 'w-hyg-live-1' and report_body->>'kind' = 'hygiene_wake';")
[ "$rc" = 0 ] && jq -e '.mode == "live" and .kind == "hygiene_wake" and .duplicate == false and .scratch_removed == 1 and .worktrees_pruned == 1 and .timestamps_updated == 1 and .asks_written == 0' "$T/out" >/dev/null && [ ! -d "$HYG_STALE" ] && [ -d "$HYG_CLAIMED" ] && [ ! -d "$HYG_WT" ] && [ "$hyg_ts_ok" = "true" ] && [ "$hyg_rep_cnt" = "1" ] && ran_case || fail "live hygiene_wake failed: rc=$rc ts=$hyg_ts_ok rep=$hyg_rep_cnt out=$(cat "$T/out")"

# 8c. Duplicate hygiene_wake idempotency
rc=0; runs --wake-file "$T/wake_hyg_live.json" || rc=$?
[ "$rc" = 0 ] && jq -e '.duplicate == true and .scratch_removed == 0 and .worktrees_pruned == 0 and .timestamps_updated == 0' "$T/out" >/dev/null && ran_case || fail "duplicate hygiene_wake not idempotent: rc=$rc out=$(cat "$T/out")"

# 8d. Live hygiene_wake with includes_credential_action=true persists floor_credential ask with 0 mutations
jq -cn --arg pid "$PROJ_ID" --arg tid "$TENANT" --argjson at "$HYG_AT" '{
  kind: "hygiene_wake",
  wake_id: "w-hyg-cred-1",
  steward: "steward_proj",
  project_id: $pid,
  tenant_id: $tid,
  host_id: "host-hyg-1",
  trigger_kind: "retired_repo",
  repo_id: "repo-old",
  at_sec: $at,
  includes_credential_action: true
}' > "$T/wake_hyg_cred.json"
rc=0; runs --wake-file "$T/wake_hyg_cred.json" || rc=$?
hyg_ask_cnt=$(docker exec "$ID" psql -U postgres -d postgres -qtAc "select count(*) from lung.asks where project_id = '$PROJ_ID' and reason_code = 'floor_credential' and floored = true and status = 'open';")
[ "$rc" = 0 ] && jq -e '.mode == "live" and .kind == "hygiene_wake" and .duplicate == false and .asks_written == 1 and .scratch_removed == 0 and .worktrees_pruned == 0 and .timestamps_updated == 0' "$T/out" >/dev/null && [ "$hyg_ask_cnt" = "2" ] && ran_case || fail "hygiene_wake floor_credential failed: rc=$rc asks=$hyg_ask_cnt out=$(cat "$T/out")"

ran_done test_steward_wakes_wire
