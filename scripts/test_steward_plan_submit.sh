#!/usr/bin/env bash
# Process-boundary test of `lung-steward` direct-to-DB plan submit (migration 0054)
# and delivery versus gate acceptance (migration 0046) against a scratch Postgres + pgmq container:
# 1. `public.lung_steward_submit_plan` RPC directly:
#    - Submits multi-item DAG (wave-a -> wave-b), inserts `lung.items` + `lung.item_deps`,
#      advances `next_step` from 'none' -> 'dispatch_ready'.
#    - Idempotent re-submission inserts 0 duplicate items/deps.
#    - Cycle rejection via `0048_reject_item_deps_cycles` trigger.
# 2. `lung-steward` `importLandedPlans` with migration 0054 present:
#    - Landing `plan-*` with inline `body.plan` (zero git plan file needed) submits directly via
#      `public.lung_steward_submit_plan` and dispatches ready items to `pool`.
#    - Landing `plan-*` with `items = []` and `recommended_status = "waiting_external"` parks
#      the initiative (`next_step = 'none'`, `next_step_note` set) and emits one owner ask.
#    - Landing `plan-*` with `items = []` (legacy empty) and 0 open items completes the initiative.
# 3. `lung-steward` `recordLandedDeliverables` + `public.lung_record_deliverable_mark` (migration 0046):
#    - Landing a deliverable item with `landedSha` records `lung.work_deliverables`,
#      without creating an acceptance mark or closing the checklist.
#    - A separate verified gate mark closes the matching entry and is linked by ID.
#    - When all deliverables in `lung.initiatives.deliverables` are landed, `trg_stop_planning_when_deliverables_done`
#      automatically flips `next_step` from 'plan_items' to 'none'.
#    - Direct `public.lung_record_deliverable_mark(..., p_recorded_by => 'model')` fails closed.
# 4. Unreachable Postgres fails closed with exit 3 and empty stdout.
export LC_ALL=C
set -euo pipefail
cd "$(dirname "$0")/.."
. .land/tool/lib/ran.sh

S=$PWD/.lake/build/bin/lung-steward
Q=$PWD/.lake/build/bin/lung-queue
T=$(mktemp -d "${TMPDIR:-/tmp}/lung-steward-plan-submit.XXXXXX")
IMG=$(cat pool/PGIMAGE)
IMG_PLAIN=$(cat pool/PGIMAGE.plain)
ID="lung-steward-plan-submit-$$"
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

fail() { echo "tier1: steward-plan-submit: $1" >&2; [ ! -f "$T/err" ] || sed 's/^/     | /' "$T/err" >&2; exit 1; }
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
for f in lung.sql plan.sql steward_shadow.sql provider_config.sql projects.sql; do
  docker exec -i "$ID" psql -X -qtA -U postgres -d postgres -v ON_ERROR_STOP=1 < "pool/sql/$f" >/dev/null || fail "$f failed"
done
for m in \
  pool/migrations/0002_host_profiles.json \
  pool/migrations/0004_incidents_lineage.json \
  pool/migrations/0005_projects.json \
  pool/migrations/0006_fractal_scopes.json \
  pool/migrations/0010_work_deliverables_unique_sha.json \
  pool/migrations/0043_initiative_deliverables.json \
  pool/migrations/0046_deliverable_marks_and_triggers.json \
  pool/migrations/0048_reject_item_deps_cycles.json \
  pool/migrations/0054_direct_db_plan_submit.json \
  pool/migrations/0078_item_deliverable.json \
  pool/migrations/0079_legacy_completion.json \
  pool/migrations/0080_criterion_revision.json \
  pool/migrations/0082_bound_completion.json
do
  python3 -c 'import json, sys; print(json.load(open(sys.argv[1]))["operations"][0]["sql"]["up"])' "$m" | \
    docker exec -i "$ID" psql -X -qtA -U postgres -d postgres -v ON_ERROR_STOP=1 >/dev/null || fail "$m failed"
done

cat > "$T/bin/psql" <<PSQL
#!/bin/sh
exec docker exec -i "$ID" psql -U postgres -d postgres "\$@"
PSQL
chmod +x "$T/bin/psql"

# Local git repo for recordLandedDeliverables commit metadata inspection (no plan file committed here!)
git init -q -b main "$T/repo"
git -C "$T/repo" config user.name "Test"
git -C "$T/repo" config user.email "test@example.com"
printf 'init\n' > "$T/repo/README.md"
git -C "$T/repo" add README.md
git -C "$T/repo" commit -q -m "chore: init"

jq -n --arg repo "$T/repo" '{id:"h1", queue:{host:"localhost", port:5432, db:"postgres"}, repos:{lung:$repo}}' > "$T/profile.json"

runq() { env -i PATH="$T/bin:$PATH" HOME="$T" LUNG_HOME="$T/home" LUNG_HOST_PROFILE="$T/profile.json" LUNG_POOL_PSQL="$T/bin/psql" "$Q" "$@"; }
runs() { env -i PATH="$T/bin:$PATH" HOME="$T" LUNG_HOME="$T/home" LUNG_HOST_PROFILE="$T/profile.json" LUNG_POOL_PSQL="$T/bin/psql" "$S" "$@" > "$T/out" 2> "$T/err"; }

runq open pool >/dev/null
runq open inbox_steward_lung >/dev/null
runq open inbox_owner >/dev/null

PROJ="00000000-0000-7000-8000-000000000001"
GOAL="00000000-0000-7000-8000-000000000101"
INIT1="00000000-0000-7000-8000-000000000201"
INIT2="00000000-0000-7000-8000-000000000202"
INIT3="00000000-0000-7000-8000-000000000203"
INIT4="00000000-0000-7000-8000-000000000204"

docker exec -i "$ID" psql -X -qtA -U postgres -d postgres -v ON_ERROR_STOP=1 <<SQL >/dev/null
insert into lung.projects (project_id, slug, name, problem_statement)
values ('$PROJ', 'lung', 'Lung', 'Verified agent harness');
insert into lung.host_profiles (host_id, limits)
values ('h1', '{"calls_per_hour":300,"http_ms":90000,"py_ms":600000,"slots":4,"claim_reserve_gb":0}'::jsonb);
insert into lung.project_provider_history (event_id, project_id, actor, action, payload, version)
values ('00000000-0000-7000-8000-000000000701', '$PROJ', 'operator', 'upsert_provider', '{"budget_amount_pico":1000000,"budget_window_s":3600,"task_budget":{"allowance_usd":"0.40","fuse_usd":"0.75"}}'::jsonb, 1);
insert into lung.goals (goal_id, project_id, slug, title, metric, target, priority)
values ('$GOAL', '$PROJ', 'g-cov', 'Coverage', 'cover', 90, 1);
insert into lung.initiatives (initiative_id, project_id, goal_id, slug, title, status, next_step, priority, deliverables)
values
  ('$INIT1', '$PROJ', '$GOAL', 'init-rpc', 'Direct RPC Init', 'active', 'none', 1, '[]'::jsonb),
  ('$INIT2', '$PROJ', '$GOAL', 'init-inline', 'Inline Plan Init', 'active', 'plan_items', 2, '[{"id":"deliv-a","title":"Deliverable A","status":"open","done_when":"Return \\"ready\\".\\n  Keep punctuation!"},{"id":"another","status":"waived","done_when":"Other"}]'::jsonb),
  ('$INIT3', '$PROJ', '$GOAL', 'init-park', 'Park Plan Init', 'active', 'plan_items', 3, '[]'::jsonb),
  ('$INIT4', '$PROJ', '$GOAL', 'init-done', 'Legacy Empty Init', 'active', 'plan_items', 4, '[]'::jsonb);
insert into lung.scopes (scope_id, kind, slug, title, project_id)
values ('$PROJ', 'project', 'lung', 'Lung', '$PROJ');
SQL

# 1. Direct RPC call: public.lung_steward_submit_plan inserts items + deps and advances next_step ('none' -> 'dispatch_ready')
rpc1=$(docker exec "$ID" psql -U postgres -d postgres -qtAc "select public.lung_steward_submit_plan('{\"initiative_id\":\"$INIT1\",\"project_id\":\"$PROJ\",\"items\":[{\"slug\":\"rpc-a\",\"title\":\"RPC A\",\"files\":[\"a.lean\"],\"deps\":[],\"priority\":1},{\"slug\":\"rpc-b\",\"title\":\"RPC B\",\"files\":[\"b.lean\"],\"deps\":[\"rpc-a\"],\"priority\":2}]}'::jsonb, 'plan_wave')::text;")
init1_step=$(docker exec "$ID" psql -U postgres -d postgres -qtAc "select next_step from lung.initiatives where initiative_id = '$INIT1';")
jq -e '.ok == true and .actor == "plan_wave" and .items_submitted == 2 and .items_inserted == 2 and .deps_inserted == 1' <<<"$rpc1" >/dev/null && [ "$init1_step" = "dispatch_ready" ] && ran_case || fail "direct RPC submit failed: rpc1=$rpc1 step=$init1_step"

# Idempotent re-submit inserts 0 duplicate items/deps
rpc2=$(docker exec "$ID" psql -U postgres -d postgres -qtAc "select public.lung_steward_submit_plan('{\"initiative_id\":\"$INIT1\",\"project_id\":\"$PROJ\",\"items\":[{\"slug\":\"rpc-a\",\"title\":\"RPC A\",\"files\":[\"a.lean\"],\"deps\":[],\"priority\":1},{\"slug\":\"rpc-b\",\"title\":\"RPC B\",\"files\":[\"b.lean\"],\"deps\":[\"rpc-a\"],\"priority\":2}]}'::jsonb, 'plan_wave')::text;")
jq -e '.ok == true and .items_submitted == 2 and .items_inserted == 0 and .deps_inserted == 0' <<<"$rpc2" >/dev/null && ran_case || fail "idempotent RPC re-submit failed: rpc2=$rpc2"

# Cycle rejection via 0048 trigger
rc=0; docker exec "$ID" psql -U postgres -d postgres -qtAc "select public.lung_steward_submit_plan('{\"initiative_id\":\"$INIT1\",\"project_id\":\"$PROJ\",\"items\":[{\"slug\":\"rpc-a\",\"title\":\"RPC A\",\"deps\":[\"rpc-b\"]}]}'::jsonb, 'plan_wave');" > "$T/cyc.out" 2> "$T/cyc.err" || rc=$?
[ "$rc" != 0 ] && grep -q 'dependency cycle detected' "$T/cyc.err" && ran_case || fail "cycle was not rejected: rc=$rc err=$(cat "$T/cyc.err")"

# Clean up rpc-a / rpc-b so init-rpc doesn't interfere with subsequent dispatch counts
docker exec "$ID" psql -U postgres -d postgres -qtAc "update lung.items set status = 'landed' where initiative_id = '$INIT1';" >/dev/null

# 2. lung-steward importLandedPlans with inline body.plan (no git plan file) via public.lung_steward_submit_plan
enq_plan=$(runq send pool plan-init-inline-0 '{"project":"lung","project_id":"'"$PROJ"'","initiative":"init-inline","task_kind":"plan_wave","class":"impl","priority":0,"retries":1,"deps":[],"keys":[],"needs":[]}')
cl_p=$(runq claim pool "plan-init-inline-0" 30)
mp=$(jq -r '.msg_id' <<<"$cl_p"); gp=$(jq -r '.gen' <<<"$cl_p")
runq finish pool "$mp" "$gp" '{"outcome":"landed","kind":"verified","plan":{"initiative_id":"'"$INIT2"'","initiative_slug":"init-inline","items":[{"slug":"deliv-a","title":"Deliver Deliverable A","deliverable_id":"deliv-a","files":["deliv_a.lean"],"deps":[],"priority":1},{"slug":"deliv-b","title":"Deliver Deliverable B","files":["deliv_b.lean"],"deps":["deliv-a"],"priority":2}]}}' >/dev/null

cat > "$T/wake_plan.json" <<EOF
{"kind":"outcome_wake","steward":"steward_lung","project_id":"$PROJ","item_id":"plan-init-inline-0","gen":1,"outcome_kind":"landed","at_us":1000,"period":60,"free_slots":4,"budget_amount_pico":1000000,"budget_window_s":3600}
EOF
rc=0; runs --wake-file "$T/wake_plan.json" || rc=$?
da_st=$(docker exec "$ID" psql -U postgres -d postgres -qtAc "select status from lung.items where project_id = '$PROJ' and slug = 'deliv-a';")
db_st=$(docker exec "$ID" psql -U postgres -d postgres -qtAc "select status from lung.items where project_id = '$PROJ' and slug = 'deliv-b';")
dep_cnt=$(docker exec "$ID" psql -U postgres -d postgres -qtAc "select count(*) from lung.item_deps d join lung.items i on i.item_id = d.item_id join lung.items dep on dep.item_id = d.depends_on_item_id where d.project_id = '$PROJ' and i.slug = 'deliv-b' and dep.slug = 'deliv-a';")
[ "$rc" = 0 ] && jq -e '.plans_imported == 1 and .dispatched == 1' "$T/out" >/dev/null && [ "$da_st" = "queued" ] && [ "$db_st" = "ready" ] && [ "$dep_cnt" = "1" ] && ran_case || fail "inline plan submit failed: rc=$rc da=$da_st db=$db_st dep=$dep_cnt out=$(cat "$T/out")"

# 3. lung-steward importLandedPlans with recommended_status = waiting_external parks initiative and emits owner ask
# Note: wake_plan above may have already auto-dispatched plan-init-park-0 (higher priority than init-done); send only if not already in pool.
if [ "$(runq snapshot pool | jq -s '[.[] | select(.body.id == "plan-init-park-0")] | length')" = "0" ]; then
  runq send pool plan-init-park-0 '{"project":"lung","project_id":"'"$PROJ"'","initiative":"init-park","task_kind":"plan_wave","class":"impl","priority":0,"retries":1,"deps":[],"keys":[],"needs":[]}' >/dev/null
fi
cl_pk=$(runq claim pool "plan-init-park-0" 30)
mpk=$(jq -r '.msg_id' <<<"$cl_pk"); gpk=$(jq -r '.gen' <<<"$cl_pk")
runq finish pool "$mpk" "$gpk" '{"outcome":"landed","kind":"verified","plan":{"initiative_id":"'"$INIT3"'","initiative_slug":"init-park","recommended_status":"waiting_external","reason":"Awaiting external vendor API key","items":[]}}' >/dev/null

cat > "$T/wake_park.json" <<EOF
{"kind":"outcome_wake","steward":"steward_lung","project_id":"$PROJ","item_id":"plan-init-park-0","gen":1,"outcome_kind":"landed","at_us":2000,"period":60,"free_slots":4,"budget_amount_pico":1000000,"budget_window_s":3600}
EOF
rc=0; runs --wake-file "$T/wake_park.json" || rc=$?
init3_row=$(docker exec "$ID" psql -U postgres -d postgres -qtAc "select next_step || '|' || next_step_note from lung.initiatives where initiative_id = '$INIT3';")
ask_pk=$(docker exec "$ID" psql -U postgres -d postgres -qtAc "select count(*) from lung.asks where project_id = '$PROJ' and reason_code = 'planner_waiting_external' and status = 'open';")
[ "$rc" = 0 ] && jq -e '.plans_imported == 1' "$T/out" >/dev/null && [ "$init3_row" = "none|Awaiting external vendor API key" ] && [ "$ask_pk" = "1" ] && ran_case || fail "park recommended_status failed: rc=$rc init3=$init3_row ask_pk=$ask_pk out=$(cat "$T/out")"

# 4. lung-steward importLandedPlans with legacy empty items=[] and 0 open items completes initiative via RPC
if [ "$(runq snapshot pool | jq -s '[.[] | select(.body.id == "plan-init-done-0")] | length')" = "0" ]; then
  runq send pool plan-init-done-0 '{"project":"lung","project_id":"'"$PROJ"'","initiative":"init-done","task_kind":"plan_wave","class":"impl","priority":0,"retries":1,"deps":[],"keys":[],"needs":[]}' >/dev/null
fi
cl_dn=$(runq claim pool "plan-init-done-0" 30)
mdn=$(jq -r '.msg_id' <<<"$cl_dn"); gdn=$(jq -r '.gen' <<<"$cl_dn")
runq finish pool "$mdn" "$gdn" '{"outcome":"landed","kind":"verified","plan":{"initiative_id":"'"$INIT4"'","initiative_slug":"init-done","items":[]}}' >/dev/null

cat > "$T/wake_done.json" <<EOF
{"kind":"outcome_wake","steward":"steward_lung","project_id":"$PROJ","item_id":"plan-init-done-0","gen":1,"outcome_kind":"landed","at_us":3000,"period":60,"free_slots":4,"budget_amount_pico":1000000,"budget_window_s":3600}
EOF
rc=0; runs --wake-file "$T/wake_done.json" || rc=$?
init4_row=$(docker exec "$ID" psql -U postgres -d postgres -qtAc "select status || '|' || next_step from lung.initiatives where initiative_id = '$INIT4';")
[ "$rc" = 0 ] && jq -e '.plans_imported == 1' "$T/out" >/dev/null && [ "$init4_row" = "completed|none" ] && ran_case || fail "legacy empty complete failed: rc=$rc init4=$init4_row out=$(cat "$T/out")"

# 5. A verified landing records delivery only. A separate gate mark closes the checklist.
docker exec "$ID" psql -U postgres -d postgres -qtAc "update lung.initiatives set next_step = 'plan_items' where initiative_id = '$INIT2';" >/dev/null
printf 'def delivA := 1\n' > "$T/repo/deliv_a.lean"
git -C "$T/repo" add deliv_a.lean
git -C "$T/repo" commit -q -m "feat: ship deliv-a"
da_sha=$(git -C "$T/repo" rev-parse --short=7 HEAD)

cl_da=$(runq claim pool "deliv-a" 30)
rev_at_claim=$(docker exec "$ID" psql -XAtq -U postgres -d postgres -c "select criterion_revision from lung.initiatives where initiative_id='$INIT2'")
jq -e --arg rev "$rev_at_claim" '.body.criterion_revision==$rev and .body.allowance_usd=="0.40" and .body.fuse_usd=="0.75"' <<<"$cl_da" >/dev/null && ran_case || fail 'missing revision or project task budget'
jq -e '.body.done_when == "Return \"ready\".\n  Keep punctuation!"' <<<"$cl_da" >/dev/null || fail 'same-wake dispatch lost criterion'
for target in deliv-a missing another; do
  rc=0; docker exec "$ID" psql -XAtq -U postgres -d postgres -v ON_ERROR_STOP=1 -c "select public.lung_steward_submit_plan(jsonb_build_object('initiative_id','$INIT2','project_id','$PROJ','items',jsonb_build_array(jsonb_build_object('slug','deliv-a','title','Deliver Deliverable A','deliverable_id','$target'))));" >"$T/conflict" 2>&1 || rc=$?
  if [ "$target" = deliv-a ]; then
    [ "$rc" = 0 ] && jq -e '.items_inserted == 0' "$T/conflict" >/dev/null || fail 'same target replay failed'
  else
    [ "$rc" != 0 ] || fail 'invalid target accepted'
  fi
done
mda=$(jq -r '.msg_id' <<<"$cl_da"); gda=$(jq -r '.gen' <<<"$cl_da")
full=$(git -C "$T/repo" rev-parse HEAD)
runq finish pool "$mda" "$gda" "$(jq -cn --arg sha "$da_sha" --arg full "$full" '{id:"deliv-a",project:"lung",outcome:"landed",kind:"verified",landedSha:$sha,landedCommit:$full}')" >/dev/null

cat > "$T/wake_mark.json" <<EOF
{"kind":"outcome_wake","steward":"steward_lung","project_id":"$PROJ","item_id":"deliv-a","gen":1,"outcome_kind":"landed","at_us":4000,"period":60,"free_slots":4,"budget_amount_pico":1000000,"budget_window_s":3600}
EOF
rc=0; runs --wake-file "$T/wake_mark.json" || rc=$?
delivery=$(docker exec "$ID" psql -U postgres -d postgres -qtAc "select (select count(*) from lung.work_deliverables where commit_sha = '$da_sha'), (select count(*) from lung.deliverable_marks where initiative_id = '$INIT2'), deliverables->0->>'status', (deliverables->0->>'verified_mark_id') is null from lung.initiatives where initiative_id = '$INIT2';")
[ "$rc" = 0 ] && jq -e '.deliverables_recorded == 1' "$T/out" >/dev/null && [ "$delivery" = '1|0|open|t' ] || fail "delivery without gate: rc=$rc state=$delivery"
probe_sql() { docker exec -i "$ID" psql -XAtq -v ON_ERROR_STOP=1 -U postgres -d postgres "$@"; }
# Test database authority, not just the caller-supplied actor label. The
# test gate can read only this target and invoke the revision-bound overload.
probe_sql <<SQL
create role fixture_gate nologin;
create role fixture_worker nologin;
create view public.fixture_target as select criterion_revision, deliverables from lung.initiatives where initiative_id='$INIT2';
grant select on public.fixture_target to fixture_gate;
grant execute on function public.lung_record_deliverable_mark(uuid,text,text,text,text,text,text,text,uuid) to fixture_gate;
SQL
rev() { probe_sql -c 'set session authorization fixture_gate; select criterion_revision from public.fixture_target'; }
mark() { probe_sql -c "set session authorization fixture_gate; select public.lung_record_deliverable_mark('$INIT2'::uuid,'deliv-a','tier1_script','deliv-a','$da_sha','$1','gate','fixture'$2)"; }
old_rev=$(rev)
[ "$(probe_sql -c "select lung.bound_landing('$INIT2','$old_rev','deliv-a')")" = "$full" ] && ran_case || fail 'lost full recipient commit'
[ -z "$(probe_sql -c "select lung.bound_landing('$INIT2','$old_rev','another')")" ] || fail 'unrelated deliverable got landing'
probe_sql -c "update lung.initiatives set deliverables=jsonb_set(deliverables,'{0,done_when}',to_jsonb('Revised'::text)) where initiative_id='$INIT2'"
new_rev=$(rev)
[ "$new_rev" != "$old_rev" ] || fail 'edit did not rotate revision'
[ -z "$(probe_sql -c "select lung.bound_landing('$INIT2','$new_rev','deliv-a')")" ] && ran_case || fail 'revised criterion inherited old landing'
if mark verified ",'$old_rev'" 2>/dev/null || mark verified '' 2>/dev/null || mark verified ',null' 2>/dev/null; then fail 'accepted stale or unbound mark'; fi
[ "$(probe_sql -c "select count(*) from lung.deliverable_marks where initiative_id='$INIT2'")" = 0 ] && ran_case || fail 'stale verification stored'
mark failed ",'$new_rev'" >/dev/null
[ "$(probe_sql -c "select deliverables->0->>'status' from lung.initiatives where initiative_id='$INIT2'")" = open ] && ran_case || fail 'negative gate closed checklist'
probe_sql <<SQL
set session authorization fixture_worker;
do \$\$ begin
  perform public.lung_record_deliverable_mark('$INIT2'::uuid,'deliv-a','tier1_script','deliv-a','$da_sha','verified','gate','fixture','$new_rev');
  raise exception 'worker could certify delivery';
exception when insufficient_privilege then null;
end \$\$;
SQL
[ "$(probe_sql -c "select deliverables->0->>'status', (select count(*) from lung.deliverable_marks where initiative_id='$INIT2' and status='verified') from lung.initiatives where initiative_id='$INIT2'")" = 'open|0' ] && ran_case || fail 'denied worker changed acceptance'
mark verified ",'$new_rev'" >/dev/null
[ "$(rev)" = "$new_rev" ] && ran_case || fail 'mark changed criterion revision'
mark_row=$(docker exec "$ID" psql -U postgres -d postgres -qtAc "select json_build_object('mark_id', mark_id::text, 'deliverable_id', deliverable_id, 'verifier_kind', verifier_kind, 'commit_sha', commit_sha, 'status', status, 'recorded_by', recorded_by)::text from lung.deliverable_marks where initiative_id = '$INIT2' and deliverable_id = 'deliv-a' and criterion_revision = '$new_rev' and status = 'verified';")
init2_after=$(docker exec "$ID" psql -U postgres -d postgres -qtAc "select json_build_object('next_step', next_step, 'deliv_status', deliverables->0->>'status', 'verified_mark_id', deliverables->0->>'verified_mark_id')::text from lung.initiatives where initiative_id = '$INIT2';")
mark_id=$(jq -r '.mark_id' <<<"$mark_row")
jq -e --arg sha "$da_sha" '.deliverable_id == "deliv-a" and .verifier_kind == "tier1_script" and .commit_sha == $sha and .status == "verified" and .recorded_by == "gate"' <<<"$mark_row" >/dev/null && \
  jq -e --arg mid "$mark_id" '.next_step == "none" and .deliv_status == "landed" and .verified_mark_id == $mid' <<<"$init2_after" >/dev/null && \
  ran_case || fail "deliverable mark stamping failed: rc=$rc mark=$mark_row init2=$init2_after out=$(cat "$T/out")"

# 6. Model actor is forbidden from stamping deliverable marks (fails closed at DB boundary)
rc=0; docker exec "$ID" psql -U postgres -d postgres -qtAc "select public.lung_record_deliverable_mark('$INIT2'::uuid, 'deliv-a', 'tier1_script', 'deliv-a', null, 'verified', 'model', 'bad', '$new_rev');" > "$T/mod.out" 2> "$T/mod.err" || rc=$?
[ "$rc" != 0 ] && grep -q 'never models' "$T/mod.err" && ran_case || fail "model actor was not refused: rc=$rc err=$(cat "$T/mod.err")"

# Legacy empty plan: same compiled wake with and without the submit RPC.
# No checklist is covered above. A draft independently prevents completion.
probe_sql -c "update lung.initiatives set deliverables=jsonb_set(deliverables,'{0,done_when}',to_jsonb('Changed again'::text)) where initiative_id='$INIT2'"
[ "$(probe_sql -c "select deliverables->0->>'status',deliverables->0 ? 'verified_mark_id' from lung.initiatives where initiative_id='$INIT2'")" = 'open|f' ] && ran_case || fail 'edited entry inherited verification'
for path in rpc fallback; do
  if [ "$path" = fallback ]; then
    probe_sql -c 'alter function public.lung_steward_submit_plan(jsonb,text) rename to held_submit_plan'
  fi
  for fixture in unmet draft closed; do
    slug="probe-$path-$fixture"
    iid=$(probe_sql <<SQL
insert into lung.initiatives(initiative_id,project_id,goal_id,slug,title,status,next_step,priority,deliverables)
values(gen_random_uuid(),'$PROJ','$GOAL','$slug','Completion','active','none',1,
 jsonb_build_array(jsonb_build_object('id','first','status','landed'),
                    jsonb_build_object('id','last','status',case when '$fixture'='unmet' then 'open' else 'waived' end)))
returning initiative_id;
SQL
)
    if [ "$fixture" = draft ]; then
      probe_sql -c "insert into lung.items(item_id,project_id,initiative_id,slug,title,status) values(gen_random_uuid(),'$PROJ','$iid','$slug','Draft','draft')"
    fi
    task="plan-$slug-0"
    runq send pool "$task" "$(jq -nc --arg pid "$PROJ" --arg init "$slug" '{project:"lung",project_id:$pid,initiative:$init,task_kind:"plan_wave",deps:[],keys:[],needs:[],retries:1}')" >/dev/null
    claim=$(runq claim pool "$task" 30)
    runq finish pool "$(jq -er .msg_id <<<"$claim")" "$(jq -er .gen <<<"$claim")" "$(jq -nc --arg id "$iid" '{outcome:"landed",kind:"verified",plan:{initiative_id:$id,items:[]}}')" >/dev/null
    jq --arg task "$task" '.item_id=$task | .free_slots=0' "$T/wake_done.json" >"$T/probe.json"
    runs --wake-file "$T/probe.json" || fail "$slug failed"
    expected=active; if [ "$fixture" = closed ]; then expected=completed; fi
    actual=$(probe_sql -c "select status from lung.initiatives where initiative_id='$iid'")
    jq -e '.plans_imported==1' "$T/out" >/dev/null && [ "$actual" = "$expected" ] && ran_case || fail "$slug: expected $expected got $actual"
  done
done

# Last verified mark closes without a synthetic plan. Pending work or a
# second open obligation must prevent that same transition.
for fixture in clear pending unfinished; do
  slug="accept-$fixture"
  iid=$(probe_sql -c "insert into lung.initiatives(initiative_id,project_id,goal_id,slug,title,status,next_step,priority,deliverables) values(gen_random_uuid(),'$PROJ','$GOAL','$slug','Acceptance','active','plan_items',1,jsonb_build_array(jsonb_build_object('id','first','status','open'),jsonb_build_object('id','second','status',case when '$fixture'='unfinished' then 'open' else 'waived' end))) returning initiative_id")
  if [ "$fixture" = pending ]; then
    probe_sql -c "insert into lung.items(item_id,project_id,initiative_id,slug,title,status) values(gen_random_uuid(),'$PROJ','$iid','$slug','Pending','draft')"
  fi
  rev=$(probe_sql -c "select criterion_revision from lung.initiatives where initiative_id='$iid'")
  probe_sql -c "set session authorization fixture_gate; select public.lung_record_deliverable_mark('$iid','first','tier1_script','test','$full','verified','gate','control','$rev')" >/dev/null
  expected=active; if [ "$fixture" = clear ]; then expected=completed; fi
  [ "$(probe_sql -c "select status from lung.initiatives where initiative_id='$iid'")" = "$expected" ] && ran_case || fail "wrong final mark disposition: $fixture"
done

# A supervised commission buys the named job only. A failed job stays
# blocked for review; neither a retry nor a new wave inherits its grant.
probe_sql <<SQL
update lung.initiatives set status='paused' where status='active';
insert into lung.initiatives(initiative_id,project_id,goal_id,slug,title,status,next_step,priority,deliverables)
values(gen_random_uuid(),'$PROJ','$GOAL','bounded','Bounded job','active','plan_items',1,'[{"id":"result","status":"open","done_when":"original criterion"}]');
insert into lung.items(item_id,project_id,initiative_id,slug,title,status,files,priority,deliverable_id)
select gen_random_uuid(),project_id,initiative_id,'one-job','Deliver','ready',array['a'],1,'result' from lung.initiatives where slug='bounded';
insert into lung.project_provider_history(event_id,project_id,actor,action,payload,version)
select gen_random_uuid(),project_id,'operator','upsert_provider',jsonb_build_object('task_budget',jsonb_build_object('assignments',jsonb_build_object('one-job',jsonb_build_object('project','lung','criterion_revision',criterion_revision,'kind','impl','deliverable_id','result','allowance_usd','0.40','fuse_usd','0.75')))),2 from lung.initiatives where slug='bounded';
SQL
jq '.item_id="bounded-start" | .free_slots=22' "$T/wake_done.json" >"$T/bounded"
runs --wake-file "$T/bounded" || fail 'authorized dispatch refused'
job=$(runq claim pool one-job 30)
jq -e '.body.retries==0 and .body.fuse_usd=="0.75" and .body.done_when=="original criterion"' <<<"$job" >/dev/null && ran_case || fail 'bad one-use terms'
runq finish pool "$(jq -er .msg_id <<<"$job")" 1 '{"id":"one-job","project":"lung","outcome":"blocked","kind":"runFailed"}' >/dev/null
jq '.item_id="one-job" | .outcome_kind="blocked"' "$T/bounded" >"$T/blocked"
runs --wake-file "$T/blocked" || fail 'failed outcome not processed'
[ "$(probe_sql -c "select status,deliverable_id from lung.items where slug in ('one-job','one-job-retry')")" = 'blocked|result' ] &&
  jq -e '.plan_dispatched==0 and .dispatched==0 and .healed==0' "$T/out" >/dev/null && ran_case || fail 'unauthorized successor'

# 7. Unreachable Postgres fails closed with exit 3 and empty stdout
printf '#!/bin/sh\ncat > /dev/null; exit 2\n' > "$T/bin/psql.down"; chmod +x "$T/bin/psql.down"
rc=0; env -i PATH="$T/bin:$PATH" HOME="$T" LUNG_HOME="$T/home" LUNG_HOST_PROFILE="$T/profile.json" LUNG_POOL_PSQL="$T/bin/psql.down" "$S" --wake-file "$T/wake_plan.json" > "$T/out" 2> "$T/err" || rc=$?
[ "$rc" = 3 ] && [ ! -s "$T/out" ] && ran_case || fail "unreachable Postgres did not fail closed (rc=$rc)"

ran_done test_steward_plan_submit
