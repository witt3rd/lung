#!/usr/bin/env bash
# Process-boundary test of `lung-steward` in autonomous (live) mode against a scratch Postgres + pgmq container:
# - Ready item in `lung.items` whose `lung.item_deps` are all landed -> steward wake -> enqueued to `pool`
#   (tagging `goal`, `initiative`, `item_id`, `title`) + `lung.items.status = 'queued'` + `lung.steward_reports` row written,
# - Item with unlanded dep stays `ready` until dep lands,
# - Landing outcome updates `lung.items.status = 'landed'`, touches `lung.initiatives.updated_at`, and dispatches the dependent item,
# - Mechanical block (`runFailed`, `readOnlyPath`) auto-requeues a fresh attempt and records `lung.item_lineage`,
# - Repeated block pattern across multiple items groups into `lung.incidents` and `lung.incident_occurrences`.
export LC_ALL=C
set -euo pipefail
cd "$(dirname "$0")/.."
. .land/tool/lib/ran.sh

S=$PWD/.lake/build/bin/lung-steward
Q=$PWD/.lake/build/bin/lung-queue
T=$(mktemp -d "${TMPDIR:-/tmp}/lung-steward-autonomy.XXXXXX")
IMG=$(cat pool/PGIMAGE)
IMG_PLAIN=$(cat pool/PGIMAGE.plain)
ID="lung-steward-autonomy-$$"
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

fail() { echo "tier1: steward-autonomy: $1" >&2; [ ! -f "$T/err" ] || sed 's/^/     | /' "$T/err" >&2; exit 1; }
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
python3 -c 'import json, sys; print(json.load(open(sys.argv[1]))["operations"][0]["sql"]["up"])' pool/migrations/0004_incidents_lineage.json | docker exec -i "$ID" psql -X -qtA -U postgres -d postgres -v ON_ERROR_STOP=1 >/dev/null || fail "0004_incidents_lineage failed"
python3 -c 'import json, sys; print(json.load(open(sys.argv[1]))["operations"][0]["sql"]["up"])' pool/migrations/0006_fractal_scopes.json | docker exec -i "$ID" psql -X -qtA -U postgres -d postgres -v ON_ERROR_STOP=1 >/dev/null || fail "0006_fractal_scopes failed"
python3 -c 'import json, sys; print(json.load(open(sys.argv[1]))["operations"][0]["sql"]["up"])' pool/migrations/0009_scope_rollup_contains.json | docker exec -i "$ID" psql -X -qtA -U postgres -d postgres -v ON_ERROR_STOP=1 >/dev/null || fail "0009_scope_rollup_contains failed"
python3 -c 'import json, sys; print(json.load(open(sys.argv[1]))["operations"][0]["sql"]["up"])' pool/migrations/0010_work_deliverables_unique_sha.json | docker exec -i "$ID" psql -X -qtA -U postgres -d postgres -v ON_ERROR_STOP=1 >/dev/null || fail "0010_work_deliverables_unique_sha failed"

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
GOAL="00000000-0000-7000-8000-000000000101"
INIT="00000000-0000-7000-8000-000000000201"
IT1="00000000-0000-7000-8000-000000000301"
IT2="00000000-0000-7000-8000-000000000302"
IT3="00000000-0000-7000-8000-000000000303"

# Seed host_profiles, provider history budget, goal, active initiative, and 3 items: item-1 ready, item-2 depends on item-1, item-3 ready (separate file)
docker exec -i "$ID" psql -X -qtA -U postgres -d postgres -v ON_ERROR_STOP=1 <<SQL >/dev/null
insert into lung.host_profiles (host_id, limits)
values
  ('h1', '{"calls_per_hour":300,"http_ms":90000,"py_ms":600000,"slots":2,"claim_reserve_gb":0}'::jsonb),
  ('h2', '{"calls_per_hour":300,"http_ms":90000,"py_ms":600000,"slots":2,"claim_reserve_gb":0}'::jsonb);
insert into lung.goals (goal_id, project_id, slug, title, metric, target, priority)
values ('$GOAL', '$PROJ', 'g-cov', 'Coverage', 'cover', 90, 1);
insert into lung.initiatives (initiative_id, project_id, goal_id, slug, title, status, next_step, priority, updated_at)
values ('$INIT', '$PROJ', '$GOAL', 'init-1', 'Initiative 1', 'active', 'dispatch_ready', 1, '2026-01-01T00:00:00Z');
insert into lung.items (item_id, project_id, initiative_id, slug, title, status, files, priority)
values
  ('$IT1', '$PROJ', '$INIT', 'item-1', 'Item One', 'ready', array['a.lean'], 1),
  ('$IT2', '$PROJ', '$INIT', 'item-2', 'Item Two', 'ready', array['a.lean'], 2),
  ('$IT3', '$PROJ', '$INIT', 'item-3', 'Item Three', 'ready', array['b.lean'], 3);
insert into lung.item_deps (project_id, item_id, depends_on_item_id)
values ('$PROJ', '$IT2', '$IT1');
insert into lung.scopes (scope_id, kind, slug, title, project_id)
values ('00000000-0000-7000-8000-000000000801', 'project', 'lung', 'Lung', '$PROJ');
SQL

# 1. Timer wake dispatches ready items (item-1 and item-3, NOT item-2 which depends on item-1) + writes steward_reports
cat > "$T/wake1.json" <<EOF
{"kind":"timer_wake","steward":"steward_lung","project_id":"$PROJ","period":60,"slot":1,"free_slots":4,"budget_amount_pico":1000000,"budget_window_s":3600}
EOF
# Wake budget is not task spending authority. No send before operator enrollment.
rc=0; runs --wake-file "$T/wake1.json" || rc=$?
[ "$rc" = 2 ] && [ -z "$(runq snapshot pool)" ] && ran_case || fail "missing project terms did not refuse dispatch ($rc)"
docker exec -i "$ID" psql -XAtq -U postgres -d postgres -v ON_ERROR_STOP=1 <<SQL
insert into lung.project_provider_history (event_id, project_id, actor, action, payload, version)
values ('00000000-0000-7000-8000-000000000701', '$PROJ', 'operator', 'upsert_provider', '{"budget_amount_pico":1000000,"budget_window_s":3600,"task_budget":{"allowance_usd":"0.40","fuse_usd":"0.75"}}'::jsonb, 1);
SQL
rc=0; runs --wake-file "$T/wake1.json" || rc=$?
[ "$rc" = 0 ] && jq -e '.mode == "live" and .dispatched == 2 and .report_sent == true' "$T/out" >/dev/null && ran_case || fail "initial wake failed (rc=$rc, out=$(cat "$T/out"))"

# Verify item-1 & item-3 enqueued to pool with goal, initiative, item_id, title; status = queued; item-2 still ready
snap=$(runq snapshot pool)
jq -se '[.[] | select(.body.id == "item-1" and .body.goal == "g-cov" and .body.initiative == "init-1" and .body.item_id == "'"$IT1"'" and .body.title == "Item One")] | length == 1' <<<"$snap" >/dev/null && ran_case || fail "item-1 not enqueued with expected tags: $snap"
st1=$(docker exec "$ID" psql -U postgres -d postgres -qtAc "select status from lung.items where item_id = '$IT1';")
st2=$(docker exec "$ID" psql -U postgres -d postgres -qtAc "select status from lung.items where item_id = '$IT2';")
rcnt=$(docker exec "$ID" psql -U postgres -d postgres -qtAc "select count(*) from lung.steward_reports where project_id = '$PROJ';")
[ "$st1" = "queued" ] && [ "$st2" = "ready" ] && [ "$rcnt" = "1" ] && ran_case || fail "status/report mismatch: st1=$st1 st2=$st2 rcnt=$rcnt"

# 2. Claim & land item-1 -> plain outcome_wake (NO budget_amount_pico or free_slots in wake JSON) -> reads Postgres budget & live fleet free_slots -> item-1 becomes landed, item-2 is dispatched, initiatives.updated_at advances
cl1=$(runq claim pool "item-1" 30)
m1=$(jq -r '.msg_id' <<<"$cl1"); g1=$(jq -r '.gen' <<<"$cl1")
runq finish pool "$m1" "$g1" '{"outcome":"landed","kind":"verified"}' >/dev/null
cat > "$T/wake2.json" <<EOF
{"kind":"outcome_wake","to":"steward_lung","steward":"steward_lung","project":"lung","project_id":"$PROJ","item_id":"item-1","gen":1,"outcome_kind":"landed","at_us":2000,"deps":[],"keys":[],"class":"impl","needs":[],"retries":1,"priority":1}
EOF
rc=0; runs --wake-file "$T/wake2.json" || rc=$?
st1_after=$(docker exec "$ID" psql -U postgres -d postgres -qtAc "select status from lung.items where item_id = '$IT1';")
st2_after=$(docker exec "$ID" psql -U postgres -d postgres -qtAc "select status from lung.items where item_id = '$IT2';")
ini_upd=$(docker exec "$ID" psql -U postgres -d postgres -qtAc "select (updated_at > '2026-01-01T00:00:00Z'::timestamptz)::text from lung.initiatives where initiative_id = '$INIT';")
it2_deps=$(runq snapshot pool | jq -s '[.[] | select(.body.id == "item-2")][0].body.deps | length')
[ "$rc" = 0 ] && jq -e '.dispatched == 1' "$T/out" >/dev/null && [ "$st1_after" = "landed" ] && [ "$st2_after" = "queued" ] && [ "$ini_upd" = "true" ] && [ "$it2_deps" = "0" ] && ran_case || fail "landed+dispatch failed: rc=$rc st1=$st1_after st2=$st2_after ini_upd=$ini_upd it2_deps=$it2_deps out=$(cat "$T/out")"

# 3. Mechanical block (runFailed) on item-2 -> auto-requeue item-2-retry + item_lineage row
cl2=$(runq claim pool "item-2" 30)
m2=$(jq -r '.msg_id' <<<"$cl2"); g2=$(jq -r '.gen' <<<"$cl2")
runq finish pool "$m2" "$g2" '{"outcome":"blocked","kind":"runFailed","what":"build failed"}' >/dev/null
cat > "$T/wake3.json" <<EOF
{"kind":"outcome_wake","steward":"steward_lung","project_id":"$PROJ","item_id":"item-2","gen":1,"outcome_kind":"blocked","at_us":3000,"period":60,"free_slots":4,"budget_amount_pico":1000000,"budget_window_s":3600}
EOF
rc=0; runs --wake-file "$T/wake3.json" || rc=$?
st2_blk=$(docker exec "$ID" psql -U postgres -d postgres -qtAc "select status from lung.items where item_id = '$IT2';")
lin_cnt=$(docker exec "$ID" psql -U postgres -d postgres -qtAc "select count(*) from lung.item_lineage where supersedes_item_id = '$IT2' and remediation_note like '%runFailed%';")
retry_q=$(runq snapshot pool | jq -s '[.[] | select(.body.id == "item-2-retry" and .body.retry_of == "item-2" and .body.fuse_usd == "0.75")] | length')
[ "$rc" = 0 ] && jq -e '.healed == 1' "$T/out" >/dev/null && [ "$st2_blk" = "blocked" ] && [ "$lin_cnt" = "1" ] && [ "$retry_q" = "1" ] && ran_case || fail "self-heal failed: rc=$rc st2=$st2_blk lin=$lin_cnt retry_q=$retry_q out=$(cat "$T/out")"

# 4. Second runFailed block on item-3 -> groups repeated pattern into lung.incidents + lung.incident_occurrences (only for outcomes newer than last_seen_outcome_msg_id)
cl3=$(runq claim pool "item-3" 30)
m3=$(jq -r '.msg_id' <<<"$cl3"); g3=$(jq -r '.gen' <<<"$cl3")
runq finish pool "$m3" "$g3" '{"outcome":"blocked","kind":"runFailed","what":"build failed again"}' >/dev/null
cat > "$T/wake4.json" <<EOF
{"kind":"outcome_wake","steward":"steward_lung","project_id":"$PROJ","item_id":"item-3","gen":1,"outcome_kind":"blocked","at_us":4000,"period":60,"free_slots":4,"budget_amount_pico":1000000,"budget_window_s":3600}
EOF
rc=0; runs --wake-file "$T/wake4.json" || rc=$?
inc_cnt=$(docker exec "$ID" psql -U postgres -d postgres -qtAc "select count(*) from lung.incidents where pattern_key = '$PROJ:runFailed' and status = 'open';")
occ_cnt=$(docker exec "$ID" psql -U postgres -d postgres -qtAc "select count(*) from lung.incident_occurrences io join lung.incidents i on i.incident_id = io.incident_id where i.pattern_key = '$PROJ:runFailed';")
occ_msgs=$(docker exec "$ID" psql -U postgres -d postgres -qtAc "select coalesce(string_agg(io.msg_id::text, ',' order by io.msg_id), '') from lung.incident_occurrences io join lung.incidents i on i.incident_id = io.incident_id where i.pattern_key = '$PROJ:runFailed';")
[ "$rc" = 0 ] && [ "$inc_cnt" = "1" ] && [ "$occ_cnt" = "1" ] && [ "$occ_msgs" = "$m3" ] && ran_case || fail "incident grouping failed: rc=$rc inc=$inc_cnt occ=$occ_cnt occ_msgs=$occ_msgs m3=$m3"

# 5. Dry queue (free slots with no ready lung.items) -> Pace.decide emits .plan -> dispatches planning task for highest-priority active initiative
#    and deduplicates while the planning task is still in-flight in pool.
cl2r=$(runq claim pool "item-2-retry" 30)
m2r=$(jq -r '.msg_id' <<<"$cl2r"); g2r=$(jq -r '.gen' <<<"$cl2r")
runq finish pool "$m2r" "$g2r" '{"outcome":"landed","kind":"verified"}' >/dev/null

INIT2="00000000-0000-7000-8000-000000000202"
docker exec -i "$ID" psql -X -qtA -U postgres -d postgres -v ON_ERROR_STOP=1 <<SQL >/dev/null
insert into lung.initiatives (initiative_id, project_id, goal_id, slug, title, summary, status, next_step, priority)
values ('$INIT2', '$PROJ', '$GOAL', 'init-0', 'High Prio Initiative', 'Plan next wave', 'active', 'plan_items', 0);
SQL

cat > "$T/wake5.json" <<EOF
{"kind":"timer_wake","steward":"steward_lung","project_id":"$PROJ","period":60,"slot":5,"free_slots":4,"budget_amount_pico":1000000,"budget_window_s":3600}
EOF
rc=0; runs --wake-file "$T/wake5.json" || rc=$?
plan_snap=$(runq snapshot pool | jq -s '[.[] | select(.body.id == "plan-init-0-0" and .body.initiative == "init-0" and .body.task_kind == "plan_wave" and .body.files == "docs/plans/plan-init-0-0.json" and .body.allowance_usd == "0.40" and .body.fuse_usd == "0.75")]')
[ "$rc" = 0 ] && jq -e '.plan_dispatched == 1' "$T/out" >/dev/null && [ "$(jq 'length' <<<"$plan_snap")" = "1" ] && ran_case || fail "plan dispatch failed: rc=$rc out=$(cat "$T/out") snap=$plan_snap"

# Re-waking while plan-init-0-0 is still pending in pool does not dispatch a duplicate planning task
cat > "$T/wake6.json" <<EOF
{"kind":"timer_wake","steward":"steward_lung","project_id":"$PROJ","period":60,"slot":6,"free_slots":4,"budget_amount_pico":1000000,"budget_window_s":3600}
EOF
rc=0; runs --wake-file "$T/wake6.json" || rc=$?
[ "$rc" = 0 ] && jq -e '.plan_dispatched == 0' "$T/out" >/dev/null && ran_case || fail "duplicate plan task dispatched while in-flight: rc=$rc out=$(cat "$T/out")"

# 6. A DB-only planner already persisted the DAG. Even a matching Git path
# with a conflicting plan must not be read. Keep the commit metadata control.
mkdir -p "$T/repo/docs/plans"
git -C "$T/repo" init -q -b main
git -C "$T/repo" config user.name "Test"
git -C "$T/repo" config user.email "test@example.com"
docker exec -i "$ID" psql -XAtq -U postgres -d postgres -v ON_ERROR_STOP=1 <<SQL
insert into lung.items(item_id,project_id,initiative_id,slug,title,files,priority,status) values
(gen_random_uuid(),'$PROJ','$INIT2','wave-1','Wave One',array['w1.lean'],1,'ready'),
(gen_random_uuid(),'$PROJ','$INIT2','wave-2','Wave Two',array['w2.lean'],2,'ready');
insert into lung.item_deps(project_id,item_id,depends_on_item_id)
select '$PROJ',b.item_id,a.item_id from lung.items a,lung.items b where a.slug='wave-1' and b.slug='wave-2';
SQL
printf '%s\n' '{"items":[{"slug":"wrong","title":"Stale work"}]}' > "$T/repo/docs/plans/plan-init-0-0.json"
git -C "$T/repo" add docs/plans/plan-init-0-0.json
git -C "$T/repo" commit -q -m "plan: init-0 wave"
plan_sha=$(git -C "$T/repo" rev-parse --short=7 HEAD)
jq -n --arg repo "$T/repo" '{id:"h1", queue:{host:"localhost", port:5432, db:"postgres"}, repos:{lung:$repo}}' > "$T/profile.json"

clp=$(runq claim pool "plan-init-0-0" 30)
mp=$(jq -r '.msg_id' <<<"$clp"); gp=$(jq -r '.gen' <<<"$clp")
runq finish pool "$mp" "$gp" '{"outcome":"landed","kind":"verified","landedSha":"'"$plan_sha"'"}' >/dev/null

cat > "$T/wake7.json" <<EOF
{"kind":"outcome_wake","steward":"steward_lung","project_id":"$PROJ","item_id":"plan-init-0-0","gen":1,"outcome_kind":"landed","at_us":7000,"period":60,"free_slots":4,"budget_amount_pico":1000000,"budget_window_s":3600}
EOF
rc=0; runs --wake-file "$T/wake7.json" || rc=$?
w1_st=$(docker exec "$ID" psql -U postgres -d postgres -qtAc "select status from lung.items where project_id = '$PROJ' and slug = 'wave-1';")
w2_st=$(docker exec "$ID" psql -U postgres -d postgres -qtAc "select status from lung.items where project_id = '$PROJ' and slug = 'wave-2';")
w_dep=$(docker exec "$ID" psql -U postgres -d postgres -qtAc "select count(*) from lung.item_deps d join lung.items i on i.item_id = d.item_id join lung.items dep on dep.item_id = d.depends_on_item_id where d.project_id = '$PROJ' and i.slug = 'wave-2' and dep.slug = 'wave-1';")
[ "$rc" = 0 ] && jq -e '.plans_imported == 0 and .dispatched == 1 and .deliverables_recorded == 1' "$T/out" >/dev/null && [ "$w1_st" = "queued" ] && [ "$w2_st" = "ready" ] && [ "$w_dep" = "1" ] && ran_case || fail "plan import failed: rc=$rc w1=$w1_st w2=$w2_st dep=$w_dep out=$(cat "$T/out")"

# 7. Landing wave-1 (with landedSha) inspects git commit metadata (summary, files_changed, docs_updated) and unlocked downstream items (wave-2),
#    records a row in lung.work_deliverables (idempotent on commit_sha), and updates lung.scope_projection() live.
mkdir -p "$T/repo/docs"
printf 'def wave1 := 1\n' > "$T/repo/w1.lean"
printf '# Wave 1\n' > "$T/repo/docs/wave1.md"
git -C "$T/repo" add w1.lean docs/wave1.md
git -C "$T/repo" commit -q -m "feat: implement wave-1"
w1_sha=$(git -C "$T/repo" rev-parse --short=7 HEAD)

clw1=$(runq claim pool "wave-1" 30)
mw1=$(jq -r '.msg_id' <<<"$clw1"); gw1=$(jq -r '.gen' <<<"$clw1")
runq finish pool "$mw1" "$gw1" '{"outcome":"landed","kind":"verified","landedSha":"'"$w1_sha"'"}' >/dev/null

cat > "$T/wake8.json" <<EOF
{"kind":"outcome_wake","steward":"steward_lung","project_id":"$PROJ","item_id":"wave-1","gen":1,"outcome_kind":"landed","at_us":8000,"period":60,"free_slots":4,"budget_amount_pico":1000000,"budget_window_s":3600}
EOF
rc=0; runs --wake-file "$T/wake8.json" || rc=$?
deliv_row=$(docker exec "$ID" psql -U postgres -d postgres -qtAc "select json_build_object('item_id', item_id::text, 'scope_id', scope_id::text, 'commit_sha', commit_sha, 'commit_summary', commit_summary, 'files_changed', files_changed, 'docs_updated', docs_updated, 'unlocked_items', unlocked_items)::text from lung.work_deliverables where commit_sha = '$w1_sha';")
scope_delivs=$(docker exec "$ID" psql -U postgres -d postgres -qtAc "select jsonb_array_length(lung.scope_projection()->'deliverables')::text;")
[ "$rc" = 0 ] && jq -e '.deliverables_recorded == 1 and .dispatched == 1' "$T/out" >/dev/null &&   jq -e --arg sha "$w1_sha" '
    .scope_id == "00000000-0000-7000-8000-000000000801" and
    .commit_sha == $sha and
    .commit_summary == "feat: implement wave-1" and
    (.files_changed | sort) == ["docs/wave1.md", "w1.lean"] and
    .docs_updated == ["docs/wave1.md"] and
    .unlocked_items == ["wave-2"]
  ' <<<"$deliv_row" >/dev/null && [ "$scope_delivs" = "2" ] && ran_case || fail "deliverable recording failed: rc=$rc out=$(cat "$T/out") row=$deliv_row scope_delivs=$scope_delivs"

# Idempotency on commit_sha: a duplicate landed outcome carrying the same landedSha does not create a second deliverable row
clw2=$(runq claim pool "wave-2" 30)
mw2=$(jq -r '.msg_id' <<<"$clw2"); gw2=$(jq -r '.gen' <<<"$clw2")
runq finish pool "$mw2" "$gw2" '{"outcome":"landed","kind":"verified","landedSha":"'"$w1_sha"'"}' >/dev/null
cat > "$T/wake9.json" <<EOF
{"kind":"outcome_wake","steward":"steward_lung","project_id":"$PROJ","item_id":"wave-2","gen":1,"outcome_kind":"landed","at_us":9000,"period":60,"free_slots":4,"budget_amount_pico":1000000,"budget_window_s":3600}
EOF
rc=0; runs --wake-file "$T/wake9.json" || rc=$?
sha_cnt=$(docker exec "$ID" psql -U postgres -d postgres -qtAc "select count(*) from lung.work_deliverables where commit_sha = '$w1_sha';")
[ "$rc" = 0 ] && [ "$sha_cnt" = "1" ] && jq -e '.plan_dispatched == 1' "$T/out" >/dev/null && ran_case || fail "deliverable idempotency / same-wake replan failed: rc=$rc sha_cnt=$sha_cnt out=$(cat "$T/out")"
# Claim & finish the auto-dispatched plan-init-0-1 so test 8 starts with a clean queue for init-0
clp01=$(runq claim pool "plan-init-0-1" 30)
mp01=$(jq -r '.msg_id' <<<"$clp01"); gp01=$(jq -r '.gen' <<<"$clp01")
runq finish pool "$mp01" "$gp01" '{"outcome":"blocked","kind":"redBase"}' >/dev/null

# 8. Anti-tunnel-vision planning:
#    init-0 (goal priority 1, init priority 0) has a blocked item + unresolved stranded dep item (and no ready items).
#    init-1 (goal priority 1, init priority 1) still has queued item-3-retry.
#    init-2 (goal priority 2, init priority 0) has no ready/queued items and no stranded dep chain.
#    Dry queue wake skips init-0 (stranded) and init-1 (queued item), advancing to init-2 by (goal.priority, initiative.priority).
GOAL2="00000000-0000-7000-8000-000000000102"
INIT3="00000000-0000-7000-8000-000000000203"
IT4="00000000-0000-7000-8000-000000000304"
IT5="00000000-0000-7000-8000-000000000305"
docker exec -i "$ID" psql -X -qtA -U postgres -d postgres -v ON_ERROR_STOP=1 <<SQL >/dev/null
insert into lung.goals (goal_id, project_id, slug, title, metric, target, priority)
values ('$GOAL2', '$PROJ', 'g-later', 'Later Goal', 'later', 100, 2);
insert into lung.initiatives (initiative_id, project_id, goal_id, slug, title, summary, status, next_step, priority)
values ('$INIT3', '$PROJ', '$GOAL2', 'init-2', 'Lower Goal Initiative', 'Lower goal', 'active', 'plan_items', 0);
insert into lung.items (item_id, project_id, initiative_id, slug, title, status, files, priority)
values
  ('$IT4', '$PROJ', '$INIT2', 'init0-blk', 'Init0 Blocked', 'blocked', array['z1.lean'], 1),
  ('$IT5', '$PROJ', '$INIT2', 'init0-stranded', 'Init0 Stranded', 'blocked', array['z2.lean'], 2);
insert into lung.item_deps (project_id, item_id, depends_on_item_id)
values ('$PROJ', '$IT5', '$IT4');
SQL

cat > "$T/wake10.json" <<EOF
{"kind":"timer_wake","steward":"steward_lung","project_id":"$PROJ","period":60,"slot":10,"free_slots":4,"budget_amount_pico":1000000,"budget_window_s":3600}
EOF
rc=0; runs --wake-file "$T/wake10.json" || rc=$?
plan_init2=$(runq snapshot pool | jq -s '[.[] | select(.body.id == "plan-init-2-0" and .body.initiative == "init-2" and .body.task_kind == "plan_wave")] | length')
plan_init0=$(runq snapshot pool | jq -s '[.[] | select(.body.initiative == "init-0" and .body.task_kind == "plan_wave")] | length')
plan_init1=$(runq snapshot pool | jq -s '[.[] | select(.body.initiative == "init-1" and .body.task_kind == "plan_wave")] | length')
[ "$rc" = 0 ] && jq -e '.plan_dispatched == 1' "$T/out" >/dev/null && [ "$plan_init2" = "1" ] && [ "$plan_init0" = "0" ] && [ "$plan_init1" = "0" ] && ran_case || fail "anti-tunnel-vision failed: rc=$rc init2=$plan_init2 init1=$plan_init1 init0=$plan_init0 out=$(cat "$T/out")"

# 9. Empty plan completion: landing plan-init-2-0 with items=[] and 0 remaining ready/queued/claimed items
#    automatically transitions init-2 to status='completed', next_step='none'.
empty=$(jq -cn --arg i "$INIT3" '{outcome:"landed",kind:"verified",plan:{initiative_id:$i,initiative_slug:"init-2",items:[]}}')

clp2=$(runq claim pool "plan-init-2-0" 30)
mp2=$(jq -r '.msg_id' <<<"$clp2"); gp2=$(jq -r '.gen' <<<"$clp2")
runq finish pool "$mp2" "$gp2" "$empty" >/dev/null

cat > "$T/wake11.json" <<EOF
{"kind":"outcome_wake","steward":"steward_lung","project_id":"$PROJ","item_id":"plan-init-2-0","gen":1,"outcome_kind":"landed","at_us":11000,"period":60,"free_slots":4,"budget_amount_pico":1000000,"budget_window_s":3600}
EOF
rc=0; runs --wake-file "$T/wake11.json" || rc=$?
init2_st=$(docker exec "$ID" psql -U postgres -d postgres -qtAc "select status || '|' || next_step from lung.initiatives where initiative_id = '$INIT3';")
[ "$rc" = 0 ] && jq -e '.plans_imported == 1 and .plan_dispatched == 0' "$T/out" >/dev/null && [ "$init2_st" = "completed|none" ] && ran_case || fail "empty plan auto-complete failed: rc=$rc init2_st=$init2_st out=$(cat "$T/out")"

# 10. Multi-plan parallelism: with 4 free slots (1 item-3-retry queued, 3 free) and 4 eligible active initiatives,
#     steward dispatches up to 3 concurrent plan-* tasks across distinct active initiatives in one wake.
INIT4="00000000-0000-7000-8000-000000000204"
INIT5="00000000-0000-7000-8000-000000000205"
INIT6="00000000-0000-7000-8000-000000000206"
INIT7="00000000-0000-7000-8000-000000000207"
docker exec -i "$ID" psql -X -qtA -U postgres -d postgres -v ON_ERROR_STOP=1 <<SQL >/dev/null
insert into lung.initiatives (initiative_id, project_id, goal_id, slug, title, summary, status, next_step, priority)
values
  ('$INIT4', '$PROJ', '$GOAL2', 'init-3', 'Parallel 3', 'Plan 3', 'active', 'plan_items', 1),
  ('$INIT5', '$PROJ', '$GOAL2', 'init-4', 'Parallel 4', 'Plan 4', 'active', 'plan_items', 2),
  ('$INIT6', '$PROJ', '$GOAL2', 'init-5', 'Parallel 5', 'Plan 5', 'active', 'plan_items', 3),
  ('$INIT7', '$PROJ', '$GOAL2', 'init-6', 'Parallel 6', 'Plan 6', 'active', 'plan_items', 4);
SQL

cat > "$T/wake12.json" <<EOF
{"kind":"timer_wake","steward":"steward_lung","project_id":"$PROJ","period":60,"slot":12,"free_slots":4,"budget_amount_pico":1000000,"budget_window_s":3600}
EOF
rc=0; runs --wake-file "$T/wake12.json" || rc=$?
multi_plans=$(runq snapshot pool | jq -cs '[.[] | select(.body.task_kind == "plan_wave") | .body.id] | sort')
[ "$rc" = 0 ] && jq -e '.plan_dispatched == 3' "$T/out" >/dev/null && [ "$multi_plans" = '["plan-init-3-0","plan-init-4-0","plan-init-5-0"]' ] && ran_case || fail "multi-plan parallelism failed: rc=$rc multi_plans=$multi_plans out=$(cat "$T/out")"

# A real leaseLapsed row is not permission to repeat a possibly published effect.
docker exec -i "$ID" psql -XAtq -U postgres -d postgres -v ON_ERROR_STOP=1 <<SQL >/dev/null
insert into lung.items(item_id,project_id,initiative_id,slug,title,status,files,priority)
values(gen_random_uuid(),'$PROJ','$INIT4','lost-report','Lost report','queued',array['a','b'],1);
SQL
runq send pool lost-report '{"project":"lung","retries":0}' >/dev/null
lost=$(runq claim pool lost-report 30 | jq -er .msg_id)
docker exec -i "$ID" psql -XAtq -U postgres -d postgres -v ON_ERROR_STOP=1 <<SQL >/dev/null
update pgmq.q_pool set vt=clock_timestamp() where msg_id=$lost;
select lung.reap('pool');
SQL
jq '.slot=13' "$T/wake12.json" > "$T/wake13.json"
runs --wake-file "$T/wake13.json" || fail 'lost report wake failed'
[ "$(docker exec "$ID" psql -XAtq -U postgres -d postgres -c "select status from lung.items where slug='lost-report'")" = blocked ] &&
  runq snapshot pool | jq -se 'all(.body.id != "lost-report-retry")' >/dev/null && ran_case || fail 'lease loss silently authorized a new assignment'

# A project with a goal but no initiative can buy one read-only selection.
# Two distinct wakes exercise DB send-key dedup, not just wake coalescing.
pid=00000000-0000-7000-8000-000000000002
key=direction-$pid-next
docker exec -i "$ID" psql -XAtq -U postgres -d postgres -v ON_ERROR_STOP=1 <<SQL
-- The actual outcome wake has no inline capacity override. Supply the same
-- spare capacity as the hint below despite other projects' queued fixtures.
update lung.host_profiles set limits=jsonb_set(limits,'{slots}','18') where host_id='h1';
insert into lung.goals(goal_id,project_id,slug,title,metric,target,priority)
values(gen_random_uuid(),'$pid','restore','Recover the receipt','receipt',1,1);
insert into lung.scopes(scope_id,kind,slug,title,project_id,metadata)
select gen_random_uuid(),'project','demo','Demo','$pid',jsonb_build_object(
  'problem_statement','Recover the original','unrelated','private-control',
  'mandate',jsonb_build_object('revision','fixture-pin','goals',jsonb_build_object(
    goal_id::text,jsonb_build_object('objective','Verify recovery'),
    '$GOAL',jsonb_build_object('objective','unrelated-control'))))
from lung.goals where project_id='$pid';
insert into lung.goals(goal_id,project_id,slug,title,metric,target,priority,horizon)
values(gen_random_uuid(),'$pid','archived-control','Archived control goal','receipt',1,0,'archived');
insert into lung.project_provider_history(event_id,project_id,actor,action,payload,version)
values(gen_random_uuid(),'$pid','operator','upsert_provider',
'{"task_budget":{"assignments":{"$key":{"kind":"direction","project":"demo","project_id":"$pid","criterion_revision":"next","context":"Assess the current objective","allowance_usd":"0.15","fuse_usd":"0.75"}}}}',1);
SQL
for lane in wrong first again; do
  who=demo; if [ "$lane" = wrong ]; then who=other; fi
  jq -n --arg s "steward:$who" --arg p "$pid" --arg lane "$lane" '{kind:"wake_hint",steward:$s,project_id:$p,lane:$lane,free_slots:20}' > "$T/direction"
  runs --wake-file "$T/direction" || fail "direction wake $lane failed"
  expected=0; if [ "$lane" = first ]; then expected=1; fi
  jq -e --argjson n "$expected" '.dispatched==$n and .plan_dispatched==0' "$T/out" >/dev/null && ran_case || fail "wrong direction count $lane"
done
runq snapshot pool | jq -se --arg key "$key" --arg pid "$pid" '
  [.[] | .body | select(.id==$key)] | length==1 and (.[0] | .project_id==$pid and .project=="demo" and
    .task_kind=="report" and .deliverable=="finding" and .reply_to=="steward:demo" and .retries==0 and .priority==0 and
    .allowance_usd=="0.15" and .fuse_usd=="0.75" and (.intent|contains("Recover the receipt") and
      contains("Recover the original") and contains("Verify recovery") and contains("fixture-pin") and
      (contains("Archived control goal")|not) and
      (contains("private-control")|not) and (contains("unrelated-control")|not)))' >/dev/null && ran_case || fail 'direction was not a single scoped report'
docker exec -i "$ID" psql -XAtq -U postgres -d postgres -v ON_ERROR_STOP=1 -c "delete from lung.goals where project_id='$pid' and slug='archived-control';" >/dev/null

# Two prepaid reports: a real finish wakes review once, never planning.
proposal=$(jq -cn '{disposition:"propose",scope:"isolated_verification",goal:"restore",story:"case",title:"Recover",rationale:"Unverified",done_when:"Observe the recipient"}')
for variant in stale malformed accepted; do
  source_id=direction-$pid-$variant
  review_id=$source_id-review
  docker exec -i "$ID" psql -XAtq -U postgres -v ON_ERROR_STOP=1 <<SQL
insert into lung.project_provider_history(event_id,project_id,actor,action,payload,version)
select gen_random_uuid(),'$pid','operator','upsert_provider',jsonb_build_object('task_budget',jsonb_build_object('assignments',jsonb_build_object(
 '$source_id',jsonb_build_object('kind','direction','project','demo','project_id','$pid','criterion_revision','$variant','context','Assess','allowance_usd','0.15','fuse_usd','0.75'),
 '$review_id',jsonb_build_object('kind','direction','project','demo','project_id','$pid','criterion_revision','$variant-review','review_of','$source_id','revision','tip','goal','restore','story','case','allowance_usd','0.40','fuse_usd','0.75')))),max(version)+1 from lung.project_provider_history where project_id='$pid';
SQL
  jq --arg lane "$variant" '.lane=$lane' "$T/direction" > "$T/start-pair"
  runs --wake-file "$T/start-pair" || fail 'proposal wake'
  claim=$(runq claim pool "$source_id" 30); msg=$(jq -er .msg_id <<<"$claim")
  rev=tip; doc=$proposal
  if [[ $variant == stale ]];then rev=other;fi
  if [[ $variant == malformed ]];then doc='{}';fi
  runq finish pool "$msg" 1 "$(jq -nc --arg id "$source_id" --arg revision "$rev" --arg reply "$doc" '{id:$id,project:"demo",outcome:"finding",kind:"report",revision:$revision,reply:$reply}')" >/dev/null
  runq snapshot pool | jq -se --arg id "$source_id" '[.[]|.body|select(.kind=="outcome_wake" and .item_id==$id)]|first' > "$T/pair-wake" || fail 'missing outcome wake'
  wake_claim=$(runq claim pool "$(jq -er .id "$T/pair-wake")" 30)
  runs --wake-file "$T/pair-wake" || fail 'review wake'
  expected=0; if [[ $variant == accepted ]];then expected=1;fi
  jq -e --argjson n "$expected" '.dispatched==$n and .plan_dispatched==0' "$T/out" >/dev/null && ran_case || fail "outcome wake $variant"
  runq finish pool "$(jq -er .msg_id <<<"$wake_claim")" 1 '{"outcome":"done","kind":"steward"}' >/dev/null
  jq --arg lane "$variant-replay" '.lane=$lane' "$T/direction" > "$T/again-pair"
  runs --wake-file "$T/again-pair" && jq -e '.dispatched==0 and .plan_dispatched==0' "$T/out" >/dev/null && ran_case || fail 'review replay'
  runq snapshot pool | jq -se --arg key "$review_id" --arg variant "$variant" --arg reply "$proposal" --arg msg "$msg" '
    [.[]|.body|select(.id==$key)] | if $variant=="accepted" then length==1 and (.[0]|
      .task_kind=="report" and .deliverable=="finding" and .retries==0 and .allowance_usd=="0.40" and
      (.intent|split("\n")[1]|fromjson|.reply==$reply and .proposal_id==($msg|tonumber))) else length==0 end' >/dev/null && ran_case || fail "paired $variant"
done

# Three fresh grants: autonomous source verification is a third finding, not
# a plan import. The reviewer uses a separate login; no extra operator wake.
tip=$(printf '%040d' 1)
docker exec -i "$ID" psql -XAtq -U postgres -v ON_ERROR_STOP=1 <<SQL
create role h_checker login;
grant usage on schema lung to h_checker;
grant execute on function lung.claim(text,text,integer), lung.finish(text,bigint,integer,jsonb) to h_checker;
SQL
chain_run() {
local tag=$1 version=$2 stages='proposal review observation'
local source_id=direction-$pid-propose-$tag review_id=direction-$pid-assess-$tag observe_id=direction-$pid-observe-$tag
local evaluate_id=direction-$pid-evaluate-$tag extra=''
if [[ $tag != three ]];then
  stages+=' evaluation'
  extra=",'$evaluate_id',j||jsonb_build_object('criterion_revision','evaluate-$tag','evaluate_observation','$observe_id','revision','$tip','goal_id',goal_id,'story','case')"
fi
docker exec -i "$ID" psql -XAtq -U postgres -v ON_ERROR_STOP=1 <<SQL
with common as (select jsonb_build_object('project','demo','project_id','$pid','kind','direction','allowance_usd','0.40','fuse_usd','0.75') j)
insert into lung.project_provider_history(event_id,project_id,actor,action,payload,version)
select gen_random_uuid(),'$pid','operator','upsert_provider',jsonb_build_object('task_budget',jsonb_build_object('assignments',jsonb_build_object(
 '$source_id',j||jsonb_build_object('criterion_revision','propose-$tag','context','Assess'),
 '$review_id',j||jsonb_build_object('criterion_revision','assess-$tag','review_of','$source_id','revision','$tip','goal','restore','story','case'),
 '$observe_id',j||jsonb_build_object('criterion_revision','observe-$tag','verify_review','$review_id','revision','$tip','goal_id',goal_id,'story','case','question','Inspect the original receipt')$extra))),$version
from common,lung.goals where project_id='$pid' and slug='restore';
SQL
jq --arg tag "$tag" '.lane=$tag' "$T/direction" > "$T/first-three"
runs --wake-file "$T/first-three" || fail 'chain start'
for stage in $stages;do
  case $stage in
    proposal) name=$source_id; doc=$proposal; login=postgres; expected=1 ;;
    review) name=$review_id; doc=$(jq -cn --argjson id "$source_msg" '{proposal_id:$id,decision:"approve",reason:"Necessary"}'); login=h_checker; expected=1 ;;
    observation) name=$observe_id; doc=observed; login=postgres; expected=0; if [[ $tag != three ]];then expected=1;fi ;;
    evaluation) name=$evaluate_id; login=h_checker; expected=0
      doc=$(jq -cn --argjson id "$observation_msg" '{observation_id:$id,assessment:"evidence_gap",reason:"needs an exercise"}')
      if [[ $tag == self ]];then login=postgres;fi ;;
  esac
  runq snapshot pool | jq -se --arg name "$name" --arg tip "$tip" --arg stage "$stage" '
    [.[]|.body|select(.id==$name)] | length==1 and (.[0]| .verification_checkout==$tip and (.verification_terms|length)>0 and .retries==0 and .task_kind=="report" and .deliverable=="finding" and
    ($stage!="observation" or (.intent|contains("Inspect the original receipt") and contains("Observe the recipient"))))' >/dev/null && ran_case || fail "wrong $stage delivery"
  msg=$(docker exec "$ID" psql -XAtq -U "$login" -d postgres -c "select msg_id from lung.claim('pool','$name',30)")
  if [[ $stage == proposal ]];then source_msg=$msg;fi
  if [[ $stage == observation ]];then observation_msg=$msg;fi
  result=$(jq -nc --arg id "$name" --arg rev "$tip" --arg reply "$doc" '{id:$id,project:"demo",outcome:"finding",kind:"report",revision:$rev,reply:$reply}')
  docker exec -i "$ID" psql -XAtq -U "$login" -d postgres -v ON_ERROR_STOP=1 -v result="$result" <<<"select 1/lung.finish('pool',$msg,1,:'result'::jsonb)::int" >/dev/null
  runq snapshot pool | jq -se --arg id "$name" '[.[]|.body|select(.kind=="outcome_wake" and .item_id==$id)]|first' > "$T/next-three" || fail 'missing chain wake'
  claim=$(runq claim pool "$(jq -er .id "$T/next-three")" 30)
  runs --wake-file "$T/next-three" && jq -e --argjson n "$expected" '.dispatched==$n and .plan_dispatched==0' "$T/out" >/dev/null && ran_case || fail "chain wake $stage"
  runq finish pool "$(jq -er .msg_id <<<"$claim")" 1 '{"outcome":"done","kind":"steward"}' >/dev/null
done

if [[ $tag != three ]];then
  jq --arg lane "$tag-replay" '.lane=$lane' "$T/direction" > "$T/replay-evaluation"
  runs --wake-file "$T/replay-evaluation" && jq -e '.dispatched==0 and .plan_dispatched==0' "$T/out" >/dev/null && ran_case || fail "evaluation replay $tag"
  local wanted=1; if [[ $tag == self ]];then wanted=0;fi
  docker exec "$ID" psql -XAtq -U postgres -c "select report_body->'source_evaluation' from lung.steward_reports where project_id='$pid' and report_body ? 'source_evaluation'" |
    jq -se --argjson n "$wanted" --argjson id "$observation_msg" --argjson last "$msg" 'length==$n and all(.[];.observation_id==$id and .evaluation_id==$last and .assessment=="evidence_gap" and .recommended_action=="request_exercise")' >/dev/null && ran_case || fail "evaluation disposition $tag"
fi
}
chain_run three 5
chain_run self 6
chain_run independent 7

# A named assessment is not authority for a newly ready implementation.
docker exec -i "$ID" psql -XAtq -U postgres -d postgres -v ON_ERROR_STOP=1 <<SQL
insert into lung.initiatives(initiative_id,project_id,goal_id,slug,title,status,next_step,priority)
select gen_random_uuid(),project_id,goal_id,'restore-one','Restore one','active','dispatch_ready',1 from lung.goals where project_id='$pid';
insert into lung.items(item_id,project_id,initiative_id,slug,title,status,priority)
select gen_random_uuid(),project_id,initiative_id,'restore-item','Restore item','ready',1 from lung.initiatives where project_id='$pid';
SQL
jq '.lane="unlisted"' "$T/direction" > "$T/unlisted"
runs --wake-file "$T/unlisted" && jq -e '.unlisted_ready==1 and .dispatched==0 and .plan_dispatched==0' "$T/out" >/dev/null &&
  runq snapshot pool | jq -se 'all(.body.id != "restore-item")' >/dev/null && ran_case || fail 'unfunded work did not wait'

# Existing proposals are evidence for a verification plan, not an edit queue.
docker exec -i "$ID" psql -XAtq -U postgres -d postgres -v ON_ERROR_STOP=1 <<SQL
alter table lung.initiatives add column if not exists criterion_revision uuid;
update lung.initiatives set next_step='verify_outcome',criterion_revision=gen_random_uuid(),summary='Rehearse recovery first' where project_id='$pid';
insert into lung.project_provider_history(event_id,project_id,actor,action,payload,version)
select gen_random_uuid(),project_id,'operator','upsert_provider',jsonb_build_object('task_budget',jsonb_build_object('assignments',jsonb_build_object(
 'verify-'||initiative_id||'-'||criterion_revision,jsonb_build_object('kind','verify_outcome','project','demo','project_id',project_id,'initiative_id',initiative_id,'criterion_revision',criterion_revision,'allowance_usd','0.15','fuse_usd','0.75')))),8
from lung.initiatives where project_id='$pid';
SQL
for step in first again stale; do
  if [ "$step" = stale ];then docker exec "$ID" psql -XAtq -U postgres -c "update lung.initiatives set criterion_revision=gen_random_uuid() where project_id='$pid'";fi
  jq --arg lane "verify-$step" '.lane=$lane' "$T/direction" > "$T/verify"
  expected=0; if [ "$step" = first ];then expected=1;fi
  runs --wake-file "$T/verify" && jq -e --argjson n "$expected" '.dispatched==$n and .plan_dispatched==0' "$T/out" >/dev/null && ran_case || fail "verification plan $step"
done
runq snapshot pool | jq -se --arg p "$pid" '[.[] | .body | select(.project_id==$p and .initiative_id!=null)] | length==1 and (.[0] | .task_kind=="report" and .deliverable=="finding" and .retries==0 and (has("files")|not) and (.intent|contains("Rehearse recovery first") and contains("restore-item")))' >/dev/null && ran_case || fail 'verification did not use scoped finding'

# Signed-off verification proposals are data, not arbitrary instructions or a grant.
jq -cn '{project:"p",revision:"base",goal:"g",story:"case"} as $b | $b + {goal_id:"goal-id",
 proposal:($b+{id:1,reply:({disposition:"propose",goal:"g",story:"case",title:"T",rationale:"R",done_when:"D",scope:"isolated_verification"}|tojson)}|tojson),
 review:($b+{id:2,reply:({proposal_id:1,decision:"approve",reason:"Independent check"}|tojson)}|tojson)}' > "$T/pair"
"$S" --prepare-plan <"$T/pair" | jq -e '.slug=="reviewed-1" and .next_step=="verify_outcome" and .done_when=="D" and .review_id==2 and (has("task_budget")|not)' >/dev/null && ran_case || fail 'paired decision refused'
for mutate in '.project="foreign"' '.revision="moved"' '.review |= (fromjson | .reply |= (fromjson | .decision="reject" | tojson) | tojson)' '.review |= (fromjson | .reply |= (fromjson | .proposal_id=3 | tojson) | tojson)'; do
  rc=0; jq "$mutate" "$T/pair" | "$S" --prepare-plan >"$T/refusal" 2>/dev/null || rc=$?
  [ "$rc" = 2 ] && [ ! -s "$T/refusal" ] && ran_case || fail 'invalid pair admitted'
done
ran_done test_steward_autonomy
