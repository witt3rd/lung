#!/usr/bin/env bash
# Clean-room end-to-end test:
# 1. Spin up blank Postgres container (destroyed in trap),
# 2. Run one-command db bootstrap (`pool/db-bootstrap`: migrations + grants + queues),
# 3. Verify idempotency of `pool/db-bootstrap` and least-privilege role grants (`h_worker` in `lung_host`),
# 4. Seed 1 ready item (+ project, goal, active initiative, host_profiles, provider budget),
# 5. Fire `lung-steward` on a wake -> dispatches the ready item to `pool` and marks it `queued`,
# 6. Fire `lung-dispatch tick` as `h_worker` -> claims the dispatched item cleanly with valid `WorkItem` body.
export LC_ALL=C
set -euo pipefail
cd "$(dirname "$0")/.."
. .land/tool/lib/ran.sh

D=$PWD/.lake/build/bin/lung-dispatch
Q=$PWD/.lake/build/bin/lung-queue
S=$PWD/.lake/build/bin/lung-steward
# The @db supervisor measures LUNG_HOME against the real worker disk floor.
# Its disposable checkout belongs on build storage, not the test runner's tmpfs.
T=$(mktemp -d "${BUILD_SCRATCH_ROOT:-/var/tmp}/lung-cleanroom-db-bootstrap.XXXXXX")
IMG=$(cat pool/PGIMAGE)
IMG_PLAIN=$(cat pool/PGIMAGE.plain)
ID="lung-cleanroom-db-$$"
CID=
model_pid=
cleanup() {
  trap - EXIT INT TERM HUP
  if [ -n "${model_pid:-}" ]; then kill "$model_pid" 2>/dev/null || true; fi
  if [ -n "$CID" ]; then
    docker rm -f -v "$ID" >/dev/null 2>&1 || true
    docker volume rm "$ID-data" >/dev/null 2>&1 || true
  fi
  rm -rf -- "$T"
}
trap cleanup EXIT
trap 'exit 143' INT TERM HUP

fail() { echo "tier1: cleanroom-db-bootstrap: $1" >&2; [ ! -f "$T/err" ] || sed 's/^/     | /' "$T/err" >&2; exit 1; }
mkdir -p "$T/bin" "$T/home"

USE_IMG=
if command -v docker >/dev/null 2>&1; then
  if docker image inspect "$IMG" >/dev/null 2>&1; then
    USE_IMG="$IMG"
  elif docker image inspect "$IMG_PLAIN" >/dev/null 2>&1; then
    USE_IMG="$IMG_PLAIN"
  else
    USE_IMG=$(docker images --digests --format '{{.Repository}}@{{.Digest}}' | grep -E '^(ghcr.io/pgmq/pg17-pgmq|pgvector/pgvector|spire-postgres)@sha256:' | head -n1 || true)
  fi
fi
[ -n "$USE_IMG" ] || fail "docker or pinned Postgres image not available"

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

cat > "$T/bin/psql-admin" <<PSQL
#!/bin/sh
exec docker exec -i "$ID" psql -U postgres -d postgres "\$@"
PSQL
chmod +x "$T/bin/psql-admin"

# 1. One-command db bootstrap (migrations + grants + queues) and idempotent re-run
LUNG_POOL_HOST=localhost LUNG_POOL_DB=postgres LUNG_POOL_USER=postgres LUNG_POOL_PSQL="$T/bin/psql-admin"   pool/db-bootstrap >/dev/null && ran_case || fail "pool/db-bootstrap failed on blank Postgres"
LUNG_POOL_HOST=localhost LUNG_POOL_DB=postgres LUNG_POOL_USER=postgres LUNG_POOL_PSQL="$T/bin/psql-admin"   pool/db-bootstrap >/dev/null && ran_case || fail "pool/db-bootstrap second run (idempotency) failed"

# Verify tables, grants, and queues exist
tbl_cnt=$(docker exec "$ID" psql -U postgres -d postgres -qtAc "select count(*) from information_schema.tables where table_schema='lung' and table_name in ('goals','initiatives','items','item_deps','asks','ask_answers','steward_cursors','project_providers','project_model_routes','project_provider_history','steward_shadow_proposals','steward_reports','decisions','decision_links','host_profiles','incidents','incident_occurrences','item_lineage','projects');")
[ "$tbl_cnt" = "19" ] && ran_case || fail "expected 19 tables in lung schema, got $tbl_cnt"
[ "$(docker exec "$ID" psql -U postgres -d postgres -qtAc "select to_regnamespace('lung_engagement') is null and not exists(select from pg_trigger where tgrelid='lung.hold'::regclass and tgname='check_engagement')")" = t ] && ran_case || fail 'retired prototype still installed'

# Create non-superuser worker role `h_worker` in `lung_host`
worker_pw=$(openssl rand -hex 12)
docker exec -i "$ID" psql -X -qtA -U postgres -d postgres -v ON_ERROR_STOP=1 >/dev/null <<SQL
create role h_worker login password '$worker_pw' in role lung_host;
SQL

cat > "$T/bin/psql-worker" <<PSQL
#!/bin/sh
exec docker exec -i "$ID" env PGPASSWORD="$worker_pw" psql -U h_worker -d postgres "\$@"
PSQL
chmod +x "$T/bin/psql-worker"

# Verify least-privilege: worker cannot read lung.items directly, but can ping/snapshot
if docker exec "$ID" env PGPASSWORD="$worker_pw" psql -X -qtA -U h_worker -d postgres -c "select count(*) from lung.items;" >/dev/null 2>&1; then
  fail "h_worker should not have direct SELECT on lung.items"
fi
ran_case

# 2. Seed 1 ready item (+ project, goal, active initiative, host_profiles, budget)
PROJ="00000000-0000-7000-8000-000000000001"
GOAL="00000000-0000-7000-8000-000000000101"
INIT="00000000-0000-7000-8000-000000000201"
IT1="00000000-0000-7000-8000-000000000301"

docker exec -i "$ID" psql -X -qtA -U postgres -d postgres -v ON_ERROR_STOP=1 <<SQL >/dev/null
insert into lung.projects (project_id, slug, name, problem_statement)
values ('$PROJ', 'lung', 'Lung', 'Verify cleanroom db bootstrap end-to-end');
insert into lung.host_profiles (host_id, limits)
values ('worker', '{"calls_per_hour":300,"http_ms":90000,"py_ms":600000,"slots":2,"claim_reserve_gb":0}'::jsonb);
insert into lung.project_provider_history (event_id, project_id, actor, action, payload, version)
values ('00000000-0000-7000-8000-000000000701', '$PROJ', 'operator', 'upsert_provider', '{"budget_amount_pico":1000000,"budget_window_s":3600,"task_budget":{"allowance_usd":"0.40","fuse_usd":"0.75"}}'::jsonb, 1);
insert into lung.goals (goal_id, project_id, slug, title, metric, target, priority)
values ('$GOAL', '$PROJ', 'g-boot', 'Cleanroom Bootstrap', 'boot', 1, 1);
insert into lung.initiatives (initiative_id, project_id, goal_id, slug, title, status, next_step, priority)
values ('$INIT', '$PROJ', '$GOAL', 'init-boot', 'Bootstrap Initiative', 'active', 'dispatch_ready', 1);
insert into lung.items (item_id, project_id, initiative_id, slug, title, status, files, priority)
values ('$IT1', '$PROJ', '$INIT', 'item-ready-1', 'Ready Item One', 'ready', array['spec/LungSpec/StewardRun.lean'], 1);
SQL
ran_case

# Exercise the 0069 projection, not a fixture policy. Isolate the profile
# boundary before the steward creates work. The worker cannot select a profile
# by changing its logical name. The second row must exist for the denial to count.
serve_db() {
  env -i PATH="$PATH" HOME="$T" LUNG_HOME="$T/home" LUNG_HOST="$1" \
    PGHOST=localhost PGPORT=5432 PGDATABASE=postgres PGUSER=h_worker LUNG_POOL_PSQL="$T/bin/psql-worker" \
    timeout 35 .lake/build/bin/lung-serve @db pool 120 30 > "$T/profile.out" 2> "$T/err"
}
[ "$("$T/bin/psql-worker" -XAtc "select session_user=current_user and not (rolsuper or rolcreaterole or rolbypassrls) from pg_roles where rolname=session_user and rolname='h_worker'")" = t ] && ran_case || fail 'wrong worker identity'
rc=0; serve_db worker || rc=$?
[ "$rc" = 2 ] && ran_case || fail 'unenrolled login read a profile'
docker exec -i "$ID" psql -X -q -U postgres -d postgres -v ON_ERROR_STOP=1 <<'SQL'
create role h_other login;
insert into lung.projects(project_id,slug,name,problem_statement) values ('00000000-0000-7000-8000-000000000002','other','Other','Isolation control');
insert into lung.host_profiles(host_id,repos) values ('other',array['other']);
update lung.host_profiles set repos=array['lung'] where host_id='worker';
grant usage on schema lung_worker to h_worker,h_other;
grant select on lung_worker.profile, lung_worker.routing, lung_worker.funding to h_worker,h_other;
insert into lung.project_providers(project_id,provider_ref,provider_kind,priority,credential_source,credential_ref,allowance_id)
select project_id,'fixture','mock',0,'login',slug||'-login',slug||'-allowance' from lung.projects where slug in ('lung','other');
insert into lung.project_model_routes(project_id,model_class,hop_order,provider_ref,model_id,is_default)
select project_id,'everyday',0,'fixture',slug||'-model',true from lung.projects where slug in ('lung','other');
SQL
[ "$("$T/bin/psql-worker" -XAtc 'select count(*) from lung_worker.profile')" = 0 ] && ran_case || fail 'unbound login saw a profile'
docker exec -i "$ID" psql -X -q -U postgres -d postgres -v ON_ERROR_STOP=1 <<'SQL'
insert into lung_worker.bindings(login_oid,login_name,host_id,tenant_id,project_id)
select r.oid,r.rolname,h.host_id,gen_random_uuid(),p.project_id from pg_roles r
join lung.host_profiles h on r.rolname::text='h_'||h.host_id join lung.projects p on h.repos=array[p.slug];
SQL
serve_db worker && ran_case || fail 'restricted profile read failed'
rc=0; serve_db other || rc=$?
[ "$rc" = 2 ] && ran_case || fail 'forged host selector succeeded'
[ "$("$T/bin/psql-worker" -XAtc 'select host_id from lung_worker.profile')" = worker ] && ran_case || fail 'unexpected profile visibility'
[ "$(docker exec "$ID" psql -U h_other -d postgres -XAtc 'select host_id from lung_worker.profile')" = other ] && ran_case || fail 'second login did not get its own profile'
route_query="select project,providers->0->>'allowance_id',routes->0->>'model_id',jsonb_array_length(providers),jsonb_array_length(routes) from lung_worker.routing"
[ "$("$T/bin/psql-worker" -XAtc "$route_query")" = 'lung|lung-allowance|lung-model|1|1' ] && ran_case || fail 'wrong worker route or allowance'
[ "$(docker exec "$ID" psql -U h_other -d postgres -XAtc "$route_query")" = 'other|other-allowance|other-model|1|1' ] && ran_case || fail 'second login saw another route'
[ "$("$T/bin/psql-worker" -XAtc 'select count(*) from lung_worker.funding')" = 0 ] && ran_case || fail 'unfunded route acquired balance'
docker exec -i "$ID" psql -X -q -U postgres -d postgres -v ON_ERROR_STOP=1 <<'SQL'
insert into lung.allowances(allowance_id,tenant_id,project_id,unit,grant_kind,grant_amount,period_kind,source_kind,overage_kind,floor_amount,cost_fn_spec)
select p.allowance_id,b.tenant_id,b.project_id,'money(USD)','balance',100,'none','counted','refused',5,'{}'
from lung_worker.bindings b join lung.project_providers p using(project_id);
insert into lung.allowance_ledger(tenant_id,allowance_id,version,entry_kind,unit,amount,item_id)
select tenant_id,allowance_id,n,k,unit,v,i from lung.allowances cross join
(values (1,'reserve',30,'one'),(2,'settle',10,'one'),(3,'release',20,'two')) ops(n,k,v,i) where allowance_id='lung-allowance';
SQL
balance_sql='select allowance_id,remaining_pico,held_pico,floor_pico from lung_worker.funding'
[ "$("$T/bin/psql-worker" -XAtc "$balance_sql")" = 'lung-allowance|90|20|5' ] && ran_case || fail 'settlement or unrelated release miscounted'
[ "$(docker exec "$ID" psql -U h_other -d postgres -XAtc "$balance_sql")" = 'other-allowance|100|0|5' ] && ran_case || fail 'funding crossed project boundary'
for relation in lung.host_profiles lung_worker.bindings lung.project_providers lung.project_model_routes lung.allowances lung.allowance_ledger; do
  [ "$("$T/bin/psql-worker" -XAtc "select has_table_privilege('$relation','SELECT') or has_table_privilege('$relation','UPDATE')")" = f ] && ran_case || fail "worker has direct access: $relation"
done
# Project drift must withhold the whole profile, not leak unrelated settings.
docker exec "$ID" psql -U postgres -Xqc "update lung.host_profiles set repos=array['lung','other'] where host_id='worker'"
rc=0; serve_db worker || rc=$?
[ "$rc" = 2 ] && ran_case || fail 'mixed profile accepted'
[ "$("$T/bin/psql-worker" -XAtc 'select count(*) from lung_worker.routing')" = 0 ] && ran_case || fail 'invalid profile retained routing access'
docker exec "$ID" psql -U postgres -Xqc "update lung.host_profiles set repos=array['lung'] where host_id='worker'"

# 3. Run the compiled steward under a separate login, not the bootstrap user.
# Fixture only: queue routines still operate on a single shared queue. These
# grants are not a deployment recipe for a multi-project installation.
docker exec -i "$ID" psql -X -q -U postgres -d postgres -v ON_ERROR_STOP=1 <<'SQL'
create role fixture_steward login;
grant usage on schema lung to fixture_steward;
grant execute on function lung.deliverables_valid(jsonb), lung.schema_version(), lung.send(text,text,jsonb,int),
  lung.snapshot(text), lung.outcomes(text), lung.capacity_projection(uuid,text,text[]) to fixture_steward;
insert into lung.goals (goal_id,project_id,slug,title,metric,target,priority)
values ('00000000-0000-7000-8000-000000000102','00000000-0000-7000-8000-000000000002','other-goal','Outside','other',1,1);
insert into lung.items(item_id,project_id,slug,title,status)
values ('00000000-0000-7000-8000-000000000302','00000000-0000-7000-8000-000000000002','outside','Outside','ready');
do $$ declare rel text; begin
  foreach rel in array array['goals','initiatives','items','item_deps','asks','steward_cursors',
      'steward_shadow_proposals','steward_reports','project_providers','project_provider_history'] loop
    execute format('alter table lung.%I enable row level security',rel);
    execute format('create policy fixture_scope on lung.%I to fixture_steward using (project_id = %L::uuid)',rel,'00000000-0000-7000-8000-000000000001');
  end loop;
end $$;
grant select on lung.goals, lung.initiatives, lung.items, lung.item_deps, lung.asks,
  lung.steward_cursors, lung.steward_shadow_proposals, lung.steward_reports to fixture_steward;
grant select (project_id,adapter,priority) on lung.project_providers to fixture_steward;
grant select (project_id,payload,recorded_at,version) on lung.project_provider_history to fixture_steward;
-- Current budget and capacity SQL references the legacy host fallback even
-- when project budget and capacity_projection exist. No host rows are visible.
alter table lung.host_profiles enable row level security;
grant select (limits) on lung.host_profiles to fixture_steward;
grant update (status,updated_at,version) on lung.items to fixture_steward;
grant update (updated_at) on lung.initiatives to fixture_steward;
grant insert on lung.asks, lung.steward_reports to fixture_steward;
grant insert, update (last_seen_outcome_at,last_seen_outcome_msg_id,last_reported_at,last_reported_status,updated_at) on lung.steward_cursors to fixture_steward;
SQL
cat > "$T/bin/psql-steward" <<PSQL
#!/bin/sh
exec docker exec -i "$ID" psql -U fixture_steward -d postgres "\$@"
PSQL
chmod +x "$T/bin/psql-steward"
[ "$("$T/bin/psql-steward" -XAtc "select session_user=current_user and not (rolsuper or rolcreaterole or rolbypassrls) from pg_roles where rolname=session_user and rolname='fixture_steward'")" = t ] && ran_case || fail 'wrong steward login'
[ "$("$T/bin/psql-steward" -XAtc 'select slug from lung.goals')" = g-boot ] && ran_case || fail 'steward scope wrong'
[ "$("$T/bin/psql-steward" -XAtc 'select count(limits) from lung.host_profiles')" = 0 ] && ran_case || fail 'steward saw host limits'
jq -n '{id:"worker", queue:{host:"localhost", port:5432, db:"postgres"}, labels:["lean"], quantum:600, patience:120, pressureCeil:1000000, memCeil:1000000, diskFloorGB:0, memFloorGB:0, sysCpuCeil:1000000, sysMemCeil:1000000, claim_reserve_gb:0}' > "$T/profile.json"
# No unrelated outcome may restore an exhausted delivery's retry budget.
# With no selectable work, the next operator tick must still terminalize it.
worker_sql() { "$T/bin/psql-worker" -XAtq -v ON_ERROR_STOP=1 -c "$1"; }
spent=$(worker_sql "select lung.send('pool','lost-ack','{\"retries\":0}',0)")
other=$(worker_sql "select lung.send('pool','other-ack','{\"retries\":0}',0)")
for id in lost-ack other-ack; do
  [ "$(worker_sql "select gen from lung.claim('pool','$id',120)")" = 1 ] || fail 'missing fixture claim'
done
"$T/bin/psql-admin" -Xq -v ON_ERROR_STOP=1 -c "update pgmq.q_pool set vt=now()-interval '3 minutes' where msg_id=$spent"
[ "$(worker_sql "select lung.finish('pool',$other,1,'{\"outcome\":\"done\"}')")" = t ] &&
  [ "$(worker_sql "select gen,exhausted from lung.snapshot('pool') where msg_id=$spent")" = '1|t' ] && ran_case || fail 'unrelated finish reset exhausted work'
for pass in first repeat; do
  rc=0; env -i PATH="$T/bin:$PATH" HOME="$T" LUNG_HOME="$T/home" LUNG_HOST_PROFILE="$T/profile.json" LUNG_POOL_PSQL="$T/bin/psql-worker" "$D" tick "$T/profile.json" pool 120 >"$T/idle" 2>"$T/err" || rc=$?
  [ "$rc" = 10 ] && [ ! -s "$T/idle" ] &&
    [ "$(worker_sql "select count(*) from lung.outcomes('pool') where msg_id=$spent and body->>'outcome'='blocked' and body->'cause'->>'cause'='leaseLapsed'")" = 1 ] &&
    [ "$(worker_sql "select count(*) from lung.snapshot('pool') where msg_id=$spent")" = 0 ] &&
    [ "$(worker_sql "select lung.renew('pool',$spent,1,120)")" = f ] && ran_case || fail "missing idle retirement ($pass, rc=$rc)"
done
cat > "$T/wake.json" <<EOF
{"kind":"timer_wake","steward":"steward:lung","project_id":"$PROJ","period":60,"slot":1,"deliberate_quiet":true}
EOF

rc=0; env -i PATH="$T/bin:$PATH" HOME="$T" LUNG_HOME="$T/home" LUNG_HOST_PROFILE="$T/profile.json" LUNG_POOL_PSQL="$T/bin/psql-steward" "$S" --wake-file "$T/wake.json" > "$T/out" 2> "$T/err" || rc=$?
[ "$rc" = 0 ] && jq -e '.mode == "live" and .dispatched == 1' "$T/out" >/dev/null && ran_case || fail "lung-steward failed to dispatch ready item (rc=$rc, out=$(cat "$T/out"))"

st1=$(docker exec "$ID" psql -U postgres -d postgres -qtAc "select status from lung.items where item_id = '$IT1';")
[ "$st1" = "queued" ] && ran_case || fail "expected item status 'queued', got '$st1'"

[ "$(docker exec "$ID" psql -U postgres -d postgres -XAtc "select count(*) from lung.steward_reports where project_id='$PROJ'")" = 1 ] && ran_case || fail 'missing durable steward report'
[ "$(docker exec "$ID" psql -U postgres -d postgres -XAtc "select count(*) from lung.steward_cursors where project_id='$PROJ'")" = 1 ] && ran_case || fail 'missing steward cursor'
"$T/bin/psql-steward" -Xq -v ON_ERROR_STOP=1 -c "update lung.items set status='queued' where slug='outside'"
[ "$(docker exec "$ID" psql -U postgres -d postgres -XAtc "select status from lung.items where slug='outside'")" = ready ] && ran_case || fail 'steward changed another project'
# 4. Fire lung-dispatch tick as h_worker -> claims the item cleanly
rc=0; env -i PATH="$T/bin:$PATH" HOME="$T" LUNG_HOME="$T/home" LUNG_HOST_PROFILE="$T/profile.json" LUNG_POOL_PSQL="$T/bin/psql-worker" "$D" tick "$T/profile.json" pool 120 > "$T/claim.out" 2> "$T/err" || rc=$?
[ "$rc" = 0 ] && jq -e '.claimed == "item-ready-1" and .host == "worker" and .gen == 1 and .body.item_id == "'"$IT1"'" and .body.project == "lung"' "$T/claim.out" >/dev/null && ran_case || fail "lung-dispatch failed to claim item cleanly (rc=$rc, out=$(cat "$T/claim.out"))"

# Verify snapshot shows item held by worker (invisible)
vis=$(env -i PATH="$T/bin:$PATH" HOME="$T" LUNG_HOME="$T/home" LUNG_HOST_PROFILE="$T/profile.json" LUNG_POOL_PSQL="$T/bin/psql-worker" "$Q" snapshot pool | jq -r 'select(.body.id == "item-ready-1") | (.host + "/" + (.visible|tostring))')
[ "$vis" = "worker/false" ] && ran_case || fail "expected worker/false in snapshot, got '$vis'"

# Exercise queue mechanics, not business success. No execution took place.
worker_queue() {
  env -i PATH="$T/bin:$PATH" HOME="$T" LUNG_HOME="$T/home" LUNG_HOST_PROFILE="$T/profile.json" LUNG_POOL_PSQL="$T/bin/psql-worker" "$Q" "$@"
}
msg=$(jq -er '.msg' "$T/claim.out")
docker exec -i "$ID" psql -Xq -U postgres -d postgres -v ON_ERROR_STOP=1 <<'SQL'
grant execute on function lung_worker.delivery_policy(jsonb) to h_worker,h_other;
insert into lung_acceptance.project_policies(project_id,tenant_id,revision,requirement,owner_id)
select project_id,tenant_id,1,'exempt',gen_random_uuid() from lung_worker.bindings where host_id='worker';
SQL
policy_row() {
  docker exec "$ID" psql -XAt -U "$1" -d postgres -v ON_ERROR_STOP=1 -P null=withheld -c "select lung_worker.delivery_policy(jsonb_build_object('message',$msg,'generation',$2,'task','item-ready-1','project','lung'))"
}
[ "$(policy_row h_worker 1)" = withheld ] && ran_case || fail 'missing task policy was treated as exempt'
docker exec -i "$ID" psql -Xq -U postgres -d postgres -v ON_ERROR_STOP=1 <<'SQL'
insert into lung_acceptance.bindings(tenant_id,project_id,item_id,generation,owner_id,repository,target_ref,requirement,policy_id,revision,policy_digest)
select p.tenant_id,p.project_id,i.item_id,1,p.owner_id,'fixture','main','exempt',gen_random_uuid(),1,'fixture'
from lung_acceptance.project_policies p join lung.items i using(project_id) where i.slug='item-ready-1';
SQL
policy_row h_worker 1 | jq -e --slurpfile c "$T/claim.out" '.body==$c[0].body and .project_requirement=="exempt" and .task_requirement=="exempt"' >/dev/null && ran_case || fail 'worker did not receive exact live policy'
[ "$(policy_row h_worker 2)" = withheld ] && [ "$(policy_row h_other 1)" = withheld ] && ran_case || fail 'stale or foreign policy disclosed'
worker_queue renew pool "$msg" 1 120 >/dev/null && ran_case || fail 'lease renewal refused'
rc=0; worker_queue finish pool "$msg" 2 '{"outcome":"done"}' >/dev/null || rc=$?
[ "$rc" = 10 ] && ran_case || fail 'wrong generation not refused'
for attempt in first retry; do
  worker_queue finish pool "$msg" 1 '{"outcome":"blocked","kind":"runFailed"}' >/dev/null && ran_case || fail "finish $attempt failed"
done
[ "$(policy_row h_worker 1)" = withheld ] && ran_case || fail 'policy survived completed delivery'
worker_queue outcomes pool | jq -se '[.[] | select(.id=="item-ready-1")] | length==1 and .[0].host=="worker" and .[0].body.outcome=="blocked"' >/dev/null && ran_case || fail 'expected one matching blocked outcome'
# Remaining 90, held 20, floor 5: only one of two concurrent 60-pico jobs fits.
docker exec -i "$ID" psql -Xq -U postgres -d postgres -v ON_ERROR_STOP=1 <<'SQL'
update lung.host_profiles set limits=limits||'{"fuse_pico":60}' where host_id='worker';
grant execute on function lung_worker.reserve_job(bigint,int,text,text,text,text,text,text,text,numeric) to h_worker;
create role fixture_meter login;
grant usage on schema lung_worker to fixture_meter;
grant execute on function lung_worker.settle_job(bigint,text,numeric) to fixture_meter;
insert into lung_worker.meters select 'lung-allowance',oid,rolname from pg_roles where rolname='fixture_meter';
SQL
for id in fund1 fund2; do
  worker_queue send pool "$id" '{"project":"lung"}' >/dev/null
  worker_queue claim pool "$id" 120 > "$T/$id.claim"
done
reserve_job() {
  local m; m=$(jq -er '.msg_id' "$T/$1.claim")
  "$T/bin/psql-worker" -XAt -v ON_ERROR_STOP=1 -c "select lung_worker.reserve_job($m,$2,'$1','worker','lung','fixture','lung-model','everyday','lung-allowance',60)"
}
[ "$("$T/bin/psql-worker" -XAtc "select has_function_privilege('lung_worker.settle_job(bigint,text,numeric)','execute') or has_table_privilege('lung_worker.charges','insert')")" = f ] && ran_case || fail 'worker can certify its own charge'
[ -z "$(reserve_job fund1 2)" ] && ran_case || fail 'wrong generation funded'
reserve_job fund1 1 > "$T/f1" & p1=$!
reserve_job fund2 1 > "$T/f2" & p2=$!
wait "$p1"; wait "$p2"
win=$(jq -ser 'select(length==1 and .[0].pico==60 and .[0].gen==1) | .[0].item' "$T/f1" "$T/f2") || fail 'expected exactly one funded lease'
case "$win" in fund1|fund2) ran_case;; *) fail 'unknown funded job';; esac
m=$(jq -er '.msg_id' "$T/$win.claim")
# Supply enough extra headroom to isolate replay protection from the balance check.
docker exec "$ID" psql -Xq -U postgres -d postgres -v ON_ERROR_STOP=1 -c "update lung.allowances set grant_amount=200 where allowance_id='lung-allowance'"
[ -z "$(reserve_job "$win" 1)" ] && ran_case || fail 'lost acknowledgment allowed another launch'
[ "$("$T/bin/psql-worker" -XAtc "$balance_sql")" = 'lung-allowance|190|80|5' ] && ran_case || fail 'hold not reflected in balance'
settle_job() { docker exec "$ID" psql -XAt -v ON_ERROR_STOP=1 -U fixture_meter -d postgres -c "select lung_worker.settle_job($m,'fixture-receipt',$1)"; }
[ "$(settle_job 12)" = f ] && ran_case || fail 'settled a live job'
worker_queue finish pool "$m" 1 '{"outcome":"blocked","kind":"runFailed"}' >/dev/null
[ "$(settle_job 12)" = t ] && [ "$(settle_job 12)" = t ] && [ "$(settle_job 13)" = f ] && ran_case || fail 'settlement replay conflict'
[ "$("$T/bin/psql-worker" -XAtc "$balance_sql")" = 'lung-allowance|178|20|5' ] && ran_case || fail 'settlement did not reconcile'
[ -z "$(reserve_job "$win" 1)" ] && ran_case || fail 'finished job funded again'
# Enrolled queue boundary. h_other has no legacy host-group membership.
docker exec -i "$ID" psql -Xq -U postgres -d postgres -v ON_ERROR_STOP=1 <<'SQL'
insert into lung_acceptance.project_policies(project_id,tenant_id,revision,requirement,owner_id)
select project_id,tenant_id,1,'exempt',gen_random_uuid() from lung_worker.bindings where host_id='other';
insert into lung.capacity_pools(pool_id,kind,max_slots,last_heartbeat_at) values ('other','fixed',1,now());
grant execute on function lung_worker.draining(),lung_worker.snapshot(text),lung_worker.outcomes(text),
 lung_worker.claim(text,text,int),lung_worker.renew(text,bigint,int,int),lung_worker.finish(text,bigint,int,jsonb) to h_other;
SQL
scoped() { docker exec "$ID" psql -XAt -U h_other -d postgres -v ON_ERROR_STOP=1 -c "$1"; }
[ "$(scoped "select has_schema_privilege('lung','usage')")" = f ] && ran_case || fail 'global queue visible to scoped worker'
worker_queue send pool hidden '{"project":"lung","project_id":"00000000-0000-7000-8000-000000000001"}' >/dev/null
worker_queue send pool own '{"project":"other","project_id":"00000000-0000-7000-8000-000000000002"}' >/dev/null
worker_queue send pool conflict '{"project":"other","project_id":"00000000-0000-7000-8000-000000000001"}' >/dev/null
[ "$(scoped "select body->>'id' from lung_worker.snapshot('pool')")" = own ] && ran_case || fail 'queue crossed project boundary'
[ "$(scoped "select count(*) from lung_worker.outcomes('pool')")" = 0 ] && ran_case || fail 'foreign outcomes visible'
[ "$(scoped "select count(*) from lung_worker.claim('pool','hidden',120)")" = 0 ] && ran_case || fail 'foreign claim allowed'
[ "$(docker exec "$ID" psql -XAt -U postgres -d postgres -c "select read_ct from pgmq.q_pool where message->>'id'='hidden'")" = 0 ] && ran_case || fail 'foreign delivery consumed'
own=$(scoped "select msg_id from lung_worker.claim('pool','own',120) where gen=1")
[ -n "$own" ] && ran_case || fail 'scoped claim failed'
docker exec "$ID" psql -Xq -U postgres -d postgres -c "update lung.capacity_pools set draining=true where pool_id='other'"
[ "$(scoped 'select lung_worker.draining()')" = t ] && ran_case || fail 'scoped drain not visible'
[ "$(scoped "select lung_worker.renew('pool',$own,1,120)")" = t ] && ran_case || fail 'drain stopped existing work'
for attempt in first retry; do
  [ "$(scoped "select lung_worker.finish('pool',$own,1,'{\"outcome\":\"done\"}')")" = t ] && ran_case || fail 'scoped finish failed'
done
[ "$(scoped "select id from lung_worker.outcomes('pool')")" = own ] && ran_case || fail 'wrong archived scope'
worker_queue send pool deferred '{"project":"other","project_id":"00000000-0000-7000-8000-000000000002","deps":[],"keys":[],"class":"impl","needs":[],"retries":1,"priority":5,"intent":"probe","done_when":"reported"}' >/dev/null
[ "$(scoped "select count(*) from lung_worker.claim('pool','deferred',120)")" = 0 ] && ran_case || fail 'draining host claimed new work'
# The real database-profile supervisor must use those ports, not the legacy
# queue role. The compiled worker must refuse this unplanned delivery before checkout.
cat > "$T/bin/psql-scoped" <<PSQL
#!/bin/sh
exec docker exec -i "$ID" psql -U h_other -d postgres "\$@"
PSQL
chmod +x "$T/bin/psql-scoped"
ln -s "$PWD/.lake/build/bin/lung-work" "$T/bin/lung-work"
docker exec "$ID" psql -Xq -U postgres -d postgres -v ON_ERROR_STOP=1 -c "update lung.capacity_pools set draining=false where pool_id='other'"
env -i PATH="$T/bin:$PATH" HOME="$T" LUNG_HOME="$T/home" LUNG_HOST=other LUNG_POOL_PSQL="$T/bin/psql-scoped" \
  PGHOST=localhost PGPORT=5432 PGDATABASE=postgres PGUSER=h_other LUNG_KEEP_RUN="$T/kept" \
  timeout 45 .lake/build/bin/lung-serve @db pool 120 30 > "$T/serve.out" 2> "$T/err" || fail 'scoped supervisor failed'
[ "$(scoped "select count(*) from lung_worker.outcomes('pool') where id='deferred' and body->>'outcome'='blocked'")" = 1 ] && ran_case || fail 'scoped supervisor failed to report the child outcome'
scoped "select body from lung_worker.outcomes('pool') where id='deferred'" | jq -e '
  .id=="deferred" and .host=="other" and .project=="other" and .kind=="runFailed" and
  .cause.cause=="badItem" and .landedSha==null and .spentPico==null' >/dev/null && ran_case || fail 'wrong worker refusal or invented settlement'
# Positive control: real supervisor, worker, orchestrator and jailed agent.
# Only the model, toolchain launcher and recipient are local fixtures.
source scripts/mock-serve.sh
mkdir -p "$T/tool/scripts" "$T/tool/pool" "$T/clone/scripts" "$T/.lung"
git init -q -b main "$T/clone"
cat > "$T/clone/scripts/land-direct" <<'LAND'
#!/bin/bash
set -eu
sha=$(git rev-parse "$2")
test "$(git show "$sha:result")" = confirmed
case $1 in
  --validate) result=validated;;
  --push) printf '%s\n' "$sha" >> "$(git remote get-url origin)/pushes"; git push -q origin "$sha:refs/heads/verified/$(git branch --show-current)"; result=landed;;
  *) exit 2;;
esac
printf '{"result":"%s","exit":0,"sha":"%s"}\n' "$result" "$sha"
LAND
chmod +x "$T/clone/scripts/land-direct"
git -C "$T/clone" add scripts
git -C "$T/clone" -c user.name=test -c user.email=t@t commit -qm fixture
cp pool/repo-cache "$T/tool/pool/"
round='{"tool_calls":[{"name":"python","arguments":{"code":"open(\"result\",\"w\").write(\"confirmed\")"}}]},{"tool_calls":[{"name":"finish","arguments":{"outcome":"done"}}]}'
read_round=$(jq -cn --arg code 'import errno
assert "verified" in open("scripts/land-direct").read()
try:
    open("should-not-exist", "w")
except OSError as e:
    print(int(e.errno == errno.EROFS))' '{tool_calls:[{name:"python",arguments:{code:$code}}]}')
MOCK_BODIES="$T/requests" mock_serve "{\"replies\":[$round,$round,$read_round,\"The fixture checks result before publication.\",$round,$round,$round]}"
model_pid=$srv
cat > "$T/tool/scripts/task" <<TASK
#!/bin/bash
set -eu
export LUNG_TASK_LAUNCH="\$LUNG_TASK_LAUNCH LUNG_BASE_URL=http://127.0.0.1:$port/v1 LUNG_API_KEY=x LUNG_PRICE_IN=1 LUNG_PRICE_OUT=1 LUNG_PRICE_CACHED=1"
exec "$PWD/scripts/task" "\$@"
TASK
printf '#!/bin/sh\nset -eu\ntest "$1" = exec; test "$2" = --; shift 2; exec "$@"\n' > "$T/bin/mise"
chmod +x "$T/bin/mise" "$T/tool/scripts/task"
echo '{"principal":"owner","profiles":[{"id":"principal","instancing":"named"},{"id":"coder","instancing":"spawnable","settings":{"tools":["code"]}}],"instances":[{"id":"owner","profile":"principal","lifetime":"durable"}],"pools":[{"id":"pool","profile":"coder"}]}' > "$T/.lung/mesh.json"
docker exec -i "$ID" psql -Xq -U postgres -d postgres -v ON_ERROR_STOP=1 -v repo="$T/clone" -v oauth="$T/oauth" <<'SQL'
update lung.host_profiles set repo_urls=jsonb_build_object('other',:'repo'::text),
 credentials=jsonb_build_object('other-login',jsonb_build_object('project','other','login',jsonb_build_object('store',:'oauth'::text))),
 limits='{"calls_per_hour":60,"http_ms":90000,"py_ms":600000,"fuse_pico":1500000000000,"claim_reserve_gb":0}' where host_id='other';
update lung.project_model_routes set model_id='mock' where project_id='00000000-0000-7000-8000-000000000002';
update lung.allowances set grant_amount=2000000000000 where allowance_id='other-allowance';
grant execute on function lung_worker.reserve_job(bigint,int,text,text,text,text,text,text,text,numeric),
 lung_worker.reserve_job_prepare, lung_worker.start_job, lung_worker.pin_job, lung_worker.prior_job to h_other;
insert into lung_worker.meters select 'other-allowance',oid,rolname from pg_roles where rolname='fixture_meter';
insert into lung.items(item_id,project_id,slug,title,status)
values (gen_random_uuid(),'00000000-0000-7000-8000-000000000002','interrupted','Interrupted','ready'),
       (gen_random_uuid(),'00000000-0000-7000-8000-000000000002','question','Question','ready');
select lung.open_queue('inbox_requester');
insert into lung_acceptance.bindings(tenant_id,project_id,item_id,generation,owner_id,repository,target_ref,requirement,policy_id,revision,policy_digest)
select p.tenant_id,p.project_id,i.item_id,1,p.owner_id,'fixture','verified/agent/'||i.slug,'exempt',gen_random_uuid(),1,'fixture'
from lung_acceptance.project_policies p join lung.items i using(project_id) where i.slug in ('outside','interrupted','question');
SQL
worker_queue send pool outside '{"project":"other","project_id":"00000000-0000-7000-8000-000000000002","deps":[],"keys":[],"class":"impl","needs":[],"retries":1,"priority":5,"intent":"write confirmed to result","done_when":"reported"}' >/dev/null
# Resolve the pinned toolchain before replacing HOME. A shim in the fixture
# cannot rely on the operator's configuration or trust database.
lean_prefix=$(lean --print-prefix)
job_env() {
  env -i PATH="$T/bin:$PWD/.lake/build/bin:$lean_prefix/bin:$PATH" HOME="$T" GIT_AUTHOR_NAME=test GIT_COMMITTER_NAME=test GIT_AUTHOR_EMAIL=t@t GIT_COMMITTER_EMAIL=t@t \
  LUNG_TOOL_ROOT="$T/tool" LUNG_HOME="$T/home" LUNG_HOST=other LUNG_POOL_PSQL="$T/bin/psql-scoped" \
  PGHOST=localhost PGPORT=5432 PGDATABASE=postgres PGUSER=h_other LUNG_KEEP_RUN="$T/kept" \
  timeout 45 "$@"
}
job_env .lake/build/bin/lung-serve @db pool 120 30 > "$T/serve.out" 2> "$T/err" || fail 'job failed'
sha=$(git -C "$T/clone" rev-parse refs/heads/verified/agent/outside) || { head -c 900 "$T/kept/outside/agent.out" >&2; fail 'no recipient commit'; }
[ "$(git -C "$T/clone" show "$sha:result")" = confirmed ] && jq -e --arg sha "$sha" '.landed==$sha and .commit==$sha' "$T/kept/outside/orch-report.json" >/dev/null && ran_case || fail 'recipient mismatch'
jq -se '[.[] | select(.kind=="roundEnd" or .kind=="outcome") | [.kind,(.j|fromjson|.outcome)]] == [["roundEnd","done"],["outcome","done"]]' \
  "$T/kept/outside/journals/task-outside.journal" >/dev/null && ran_case || fail 'worker did not close the archived round exactly once'
# Provider fixture charges floor(request characters / 3) input tokens per
# streamed tool call, no text output, at one dollar per million tokens.
jq -se 'length==2 and all(.model=="mock")' "$T/requests"/*.json >/dev/null && ran_case || fail 'wrong provider requests'
meter() { python3 -c 'import sys; print(sum(len(open(f).read())//3 for f in sys.argv[1:])*1000000)' "$@"; }
charge=$(meter "$T/requests"/*.json)
msg_id=$(scoped "select msg_id from lung_worker.outcomes('pool') where id='outside' and body->>'outcome'='landed' and body->>'landedSha'='${sha:0:7}' and body->>'landedCommit'='$sha' and body->>'spentPico'='$charge'")
[ -n "$msg_id" ] && [ "$(scoped "$balance_sql")" = 'other-allowance|2000000000000|1500000000000|5' ] && ran_case || fail 'missing terminal outcome or hold'
# Exercise the actual closed delivery through the supervised learning command.
scoped "select jsonb_build_object('pool',body,'msg_id',msg_id,'gen',gen) from lung_worker.outcomes('pool') where msg_id=$msg_id" > "$T/receipt"
jq -nc --slurpfile receipt "$T/receipt" --slurpfile report "$T/kept/outside/orch-report.json" \
  --slurpfile log "$T/kept/outside/journals/task-outside.journal" --arg sha "$sha" \
  --arg diff "$(git -C "$T/clone" show --format= "$sha" -- result)" '
  $receipt[0] + {step:"facts",queue:"pool",project:"other",task:"outside",brief:"write confirmed to result",diff:$diff,
    terminal:($log[] | select(.kind=="outcome")),report:$report[0]} |
  .pool.review={source:"pool:\(.msg_id):\(.gen)",commit:$sha,review:"recipient result contained confirmed"}' > "$T/experience"
.lake/build/bin/lung-work learn < "$T/experience" | jq -e '.status=="facts" and .result.outcome.tag=="done" and .result.project=="other"' >/dev/null && ran_case || fail 'closed delivery did not yield facts'
rc=0; jq '.terminal.kind="roundEnd"' "$T/experience" | .lake/build/bin/lung-work learn > "$T/refusal" || rc=$?
[ "$rc" = 2 ] && jq -e '.status=="refused"' "$T/refusal" >/dev/null && ran_case || fail 'round alone yielded facts'
MOCK_HELD="$T/held" MOCK_LOG="$T/memory.log" mock_serve '{"memory":{"token":"test"},"replies":[]}'
learn() {
  local profile
  profile=$(jq -nc --arg url "http://127.0.0.1:$port" --arg dst "$1" --argjson approval "${2:-null}" --slurpfile ex "$T/experience" '
    {memory_url:$url,memory_token_env:"MEM_TOKEN",memory_banks:[$dst],memory_write_bank:$dst,memory_zdr:false,
     learning:{project:"other",run_id:$ex[0].pool.review.source,today:"2026-12-28",bank:"trial",stage_prefix:"stage-",
       admission_route:"one",review_route:"two",not_rejected:true,approval:$approval}}')
  MEM_TOKEN=test LUNG_MEMORY_PROFILE="$profile" .lake/build/bin/lung-work learn
}
jq '. + {step:"stage",
  writer:{candidates:[{statement:"Recipient confirmed result",applies_when:"publishing result",target_role:"worker",
    do_differently:"read back the recipient",kind:"observation",bank:"domain",confidence:900,decays:"durable",
    evidence:[{run_id:.pool.review.source,what:"report"}]}]},
  admission:{durable:900,supported:900,isNew:900,notIndexed:900,secret:10,priv:10,domain:900}}' "$T/experience" > "$T/stage"
learn stage-trial < "$T/stage" > "$T/staged" && jq -e '.status=="staged"' "$T/staged" >/dev/null || fail 'stage failed'
jq --slurpfile staged "$T/staged" '. + {step:"review",staged:$staged[0],
  review:{supported:900,durable:900,secret:10,priv:10,isNew:900,routeAgrees:900,contradicts:10}}' "$T/stage" > "$T/review"
learn trial < "$T/review" | jq -e '.status=="held"' >/dev/null && ran_case || fail 'missing approval not held'
jq '.review.contradicts=900' "$T/review" | learn trial "$(<"$T/staged")" | jq -e '.status=="held"' >/dev/null && ran_case || fail 'contradiction not held'
[ "$(wc -l < "$T/held")" = 1 ] || fail 'unapproved note escaped staging'
learn trial "$(<"$T/staged")" < "$T/review" | jq -e '.status=="promoted"' >/dev/null && [ "$(wc -l < "$T/held")" = 2 ] && ran_case || fail 'approved publication missing'
kill "$srv"; wait "$srv" || :
for attempt in first retry; do
  [ "$(docker exec "$ID" psql -XAt -U fixture_meter -d postgres -v ON_ERROR_STOP=1 -c "select lung_worker.settle_job($msg_id,'local-provider',$charge)")" = t ] || fail 'meter settlement failed'
done
[ "$(scoped "$balance_sql")" = "other-allowance|$((2000000000000-charge))|0|5" ] && ran_case || fail 'charge or release mismatch'
# Model supervisor loss AFTER publication: run the worker on a live lease
# but never forward its report. Advance only this fixture's visibility clock.
# Enough headroom for two full fuses: refusal must not depend on low funds.
docker exec "$ID" psql -Xq -U postgres -d postgres -v ON_ERROR_STOP=1 -c "update lung.allowances set grant_amount=4000000000000 where allowance_id='other-allowance'"
worker_queue send pool interrupted '{"project":"other","project_id":"00000000-0000-7000-8000-000000000002","retries":1,"intent":"write confirmed to result","done_when":"reported"}' >/dev/null
scoped "select json_build_object('claimed','interrupted','msg',msg_id,'gen',gen,'body',body) from lung_worker.claim('pool','interrupted',120) where gen=1" > "$T/lost.claim"
lost=$(jq -er .msg "$T/lost.claim")
[ -n "$lost" ] || fail 'interrupted fixture was not claimed'
reserve_lost() {
  scoped "select lung_worker.reserve_job($lost,$1,'interrupted','other','other','fixture','mock','everyday','other-allowance',1500000000000)"
}
expire_lost() {
  docker exec "$ID" psql -Xq -U postgres -d postgres -v ON_ERROR_STOP=1 -c "update pgmq.q_pool set vt=clock_timestamp() where msg_id=$lost and read_ct=$1"
}
held="other-allowance|$((4000000000000-charge))|1500000000000|5"
mkdir -p "$T/home/runs/interrupted"
job_env env LUNG_CLAIM_FROM="$T/lost.claim" LUNG_REPORT_FILE="$T/unforwarded" .lake/build/bin/lung-work run > "$T/out" 2> "$T/err" || fail 'interrupted worker failed'
effect=$(git -C "$T/clone" rev-parse refs/heads/verified/agent/interrupted) || fail 'missing external effect'
[ "$sha" != "$effect" ] && [ "$(git -C "$T/clone" show "$effect:result")" = confirmed ] &&
  [ -z "$(scoped "select id from lung_worker.outcomes('pool') where msg_id=$lost")" ] && ran_case || fail 'effect/report gap not demonstrated'
[ "$(scoped "$balance_sql")" = "$held" ] && ran_case || fail 'interrupted hold missing'
expire_lost 1
[ "$(scoped "select gen from lung_worker.claim('pool','interrupted',120) where msg_id=$lost")" = 2 ] && ran_case || fail 'expired delivery was not recovered'
[ "$(scoped "select lung_worker.renew('pool',$lost,1,120),lung_worker.finish('pool',$lost,1,'{}')")" = 'f|f' ] && ran_case || fail 'superseded worker retained authority'
[ -z "$(reserve_lost 2)" ] && [ "$(scoped "$balance_sql")" = "$held" ] && ran_case || fail 'recovered delivery duplicated or released the hold'
expire_lost 2
[ "$(scoped "select exhausted from lung_worker.snapshot('pool') where msg_id=$lost")" = t ] && ran_case || fail 'lost final lease not exhausted'
# Explicit maintenance under the operator, not a grant to the worker.
for pass in first retry; do
  "$T/bin/psql-worker" -XAt -v ON_ERROR_STOP=1 -c "select lung.reap('pool')" >/dev/null
done
scoped "select body from lung_worker.outcomes('pool') where msg_id=$lost" | jq -se '
  length==1 and .[0].outcome=="blocked" and .[0].cause.cause=="leaseLapsed" and
  .[0].cause.deliveries==2 and .[0].spentPico==null' >/dev/null && ran_case || fail 'wrong exhaustion record'
[ "$(scoped "$balance_sql")" = "$held" ] && ran_case || fail 'unknown expenditure treated as a refund'
# Reconcile from provider observations alone, not the unforwarded report.
jq -se 'length==4 and all(.model=="mock")' "$T/requests"/*.json >/dev/null || fail 'unexpected model traffic'
observed=$(meter "$T/requests/3.json" "$T/requests/4.json")
settle_lost() { docker exec "$ID" psql -XAt -U fixture_meter -d postgres -v ON_ERROR_STOP=1 -c "select lung_worker.settle_job($lost,'provider-interrupted',$1)"; }
[ "$(settle_lost "$observed")" = t ] && [ "$(settle_lost "$observed")" = t ] && [ "$(settle_lost 0)" = f ] && ran_case || fail 'interrupted settlement not idempotent'
[ "$(scoped "$balance_sql")" = "other-allowance|$((4000000000000-charge-observed))|0|5" ] &&
  [ "$(git -C "$T/clone" rev-parse refs/heads/verified/agent/interrupted)" = "$effect" ] && ran_case || fail 'wrong reconciliation after effect'
# Same authorized worker, provider, project and queue; text instead of a candidate.
client() { env -i PATH="$PATH" HOME="$T" LUNG_HOME="$T/home" LUNG_HOST_PROFILE="$T/profile.json" LUNG_POOL_PSQL="$T/bin/psql-worker" LUNG_PROJECT_ID=00000000-0000-7000-8000-000000000002 LUNG_Q="$Q" "$@"; }
client pool/task --report other question requester 'What does the fixture check before publication?' >/dev/null || fail 'submit report'
job_env .lake/build/bin/lung-serve @db pool 120 30 >"$T/serve.out" 2>"$T/err" || fail 'report tick'
client pool/task --result question | jq -e --arg rev "$(git -C "$T/clone" rev-parse HEAD)" '
  .body.outcome=="finding" and .body.reply=="The fixture checks result before publication." and
  .body.revision==$rev and .body.landedSha==null and .body.calls==2 and .body.spentPico>0' >/dev/null && ran_case || fail 'missing text reply'
jq -e 'any(.messages[]; .role=="tool" and (.content|fromjson? == 1))' "$T/requests/6.json" >/dev/null && ran_case || fail 'read-only worktree check failed'
client pool/inbox take requester | jq -e '.body.item_id=="question" and .body.outcome_kind=="finding"' >/dev/null && ran_case || fail 'missing reply wake'
[ -z "$(git -C "$T/clone" for-each-ref refs/heads/verified/agent/question)" ] && ran_case || fail 'report published'
question_msg=$(scoped "select msg_id from lung_worker.outcomes('pool') where id='question'")
question_cost=$(meter "$T/requests/5.json" "$T/requests/6.json")
[ "$(docker exec "$ID" psql -XAtq -U fixture_meter -d postgres -c "select lung_worker.settle_job($question_msg,'provider-question',$question_cost)")" = t ] || fail 'report settlement failed'
# 0083. Exercise real generation-two selection after the losing host's deferral.
# Give the supervisor a fresh home. It cannot see a previous scratch report.
admin(){ docker exec "$ID" psql -XAtq -U postgres -d postgres -v ON_ERROR_STOP=1 -c "$1"; }
# Enough for one launch, not two. The transfer must not require another fuse.
admin "update lung.allowances set grant_amount=2000000000000 where allowance_id='other-allowance'"
for trial in fresh prepared started moved published; do
  admin "insert into lung.items(item_id,project_id,slug,title,status) values(gen_random_uuid(),'00000000-0000-7000-8000-000000000002','$trial','Retry','ready');
    insert into lung_acceptance.bindings(tenant_id,project_id,item_id,generation,owner_id,repository,target_ref,requirement,policy_id,revision,policy_digest)
    select p.tenant_id,p.project_id,i.item_id,1,p.owner_id,'fixture','verified/agent/$trial','exempt',gen_random_uuid(),1,'fixture'
    from lung_acceptance.project_policies p join lung.items i using(project_id) where i.slug='$trial';"
  worker_queue send pool "$trial" '{"project":"other","project_id":"00000000-0000-7000-8000-000000000002","deps":[],"keys":[],"class":"impl","needs":[],"priority":5,"retries":1,"intent":"write confirmed to result","done_when":"reported"}' >/dev/null
  scoped "select json_build_object('claimed','$trial','msg',msg_id,'gen',gen,'body',body) from lung_worker.claim('pool','$trial',120) where gen=1" >"$T/initial"
  m=$(jq -er .msg "$T/initial"); d=$(jq -cn --arg t "$trial" --argjson m "$m" '{project:"other",task:$t,message:$m,generation:1}')
  if [[ $trial = prepared || $trial = started || $trial = moved ]];then
    scoped "select lung_worker.reserve_job_prepare($m,1,'$trial','other','other','fixture','mock','everyday','other-allowance',1500000000000)" |jq -e '.gen==1' >/dev/null || fail 'preparation failed'
    if [[ $trial != prepared ]];then
      [ "$(scoped "select lung_worker.start_job('$d')")" = t ] && [ "$(scoped "select lung_worker.start_job('$d')")" = f ] && ran_case || fail 'start was not one-shot'
    fi
    if [[ $trial = moved ]];then
      git -C "$T/clone" update-ref refs/heads/verified/agent/moved HEAD
      [ "$(scoped "select lung_worker.pin_job('$d','$effect')")" = t ] && [ "$(scoped "select lung_worker.pin_job('$d','$sha')")" = f ] && ran_case || fail 'intent was replaceable'
    fi
  elif [[ $trial = published ]];then
    mkdir -p "$T/home/runs/$trial"
    job_env env LUNG_CLAIM_FROM="$T/initial" LUNG_REPORT_FILE="$T/lost-reply" .lake/build/bin/lung-work run >"$T/out" 2>"$T/err" || fail 'first publication failed'
    original=$(git -C "$T/clone" rev-parse "refs/heads/verified/agent/$trial")
    [ "$(admin "select candidate from lung_worker.reservations where msg_id=$m")" = "$original" ] && ran_case || fail 'missing candidate binding'
  fi
  admin "update pgmq.q_pool set vt=clock_timestamp()+interval '1 hour' where message->>'kind'='outcome_wake';update pgmq.q_pool set vt=clock_timestamp()-interval '1 day' where msg_id=$m"
  [ "$(scoped "select lung_worker.start_job('$d')")" = f ] || fail 'expired delivery could start'
  mkdir -p "$T/next-$trial/home"
  job_env env LUNG_HOME="$T/next-$trial/home" LUNG_KEEP_RUN="$T/next-$trial/kept" .lake/build/bin/lung-serve @db pool 120 30 >"$T/out" 2>"$T/err" || fail 'redelivery failed'
  result=$(scoped "select body from lung_worker.outcomes('pool') where msg_id=$m and gen=2")
  if [[ $trial = started || $trial = moved ]];then
    jq -e '.recovery=="unconfirmedEffect" and .outcome=="needsClarification" and .spentPico==null and .landedCommit==null' <<<"$result" >/dev/null && ran_case || fail "ambiguous launch: $result"
    [ -z "$(git -C "$T/clone" for-each-ref refs/heads/verified/agent/started)" ] || fail 'unconfirmed launch published'
    if [[ $trial = moved ]];then git -C "$T/clone" diff --exit-code HEAD refs/heads/verified/agent/moved || fail 'moved ref overwritten';fi
  else
    seen=$(git -C "$T/clone" rev-parse "refs/heads/verified/agent/$trial")
    jq -e --arg sha "$seen" '.landedCommit==$sha and .outcome=="landed"' <<<"$result" >/dev/null && [ "$(git -C "$T/clone" show "$seen:result")" = confirmed ] && ran_case || fail "missing recipient effect: $trial $result"
    if [[ $trial = published ]];then
      [ "$seen" = "$original" ] && jq -e '.recovery=="recipientObserved" and .spentPico==null and .spentExact==false' <<<"$result" >/dev/null && ran_case || fail 'lost effect or invented charge'
    fi
  fi
  [ "$(admin "select count(*) from lung.allowance_ledger where item_id='worker:pool:$m' and entry_kind='reserve'")" = 1 ] || fail 'duplicate reservation'
  [ "$(scoped "$balance_sql" |cut -d'|' -f3)" = 1500000000000 ] || fail 'unknown exposure released'
  # Only the fixture meter observes the three paid pairs and the zero-call start.
  case $trial in fresh) first=7;;prepared) first=9;;published) first=11;;started|moved) first=0;;esac
  actual=0
  if ((first));then actual=$(meter "$T/requests/$first.json" "$T/requests/$((first+1)).json");fi
  if [[ $trial = started || $trial = moved ]];then [ ! -e "$T/requests/11.json" ] || fail 'cannot attest zero spend';fi
  [ "$(docker exec "$ID" psql -XAtq -U fixture_meter -d postgres -c "select lung_worker.settle_job($m,'provider-$trial',$actual)")" = t ] && ran_case || fail 'independent settlement refused'
done
[ "$(wc -l <"$T/clone/pushes")" = 5 ] && jq -se 'length==12' "$T/requests"/*.json >/dev/null && ran_case || fail 'repeated model call or push'
# Authz.scope_bounded: inherited reads are scoped, not global. Exercise the
# actual gateway RPC under a login with no direct access to the tables.
docker exec -i "$ID" psql -XAtq -U postgres -d postgres -v ON_ERROR_STOP=1 <<'SQL' >/dev/null && ran_case || fail 'project read authority'
begin;
create role fixture_reader login;
select 1/(not has_function_privilege('fixture_reader','public.lung_gateway_project_read(uuid,text)','execute'))::int;
grant execute on function public.lung_gateway_project_read(uuid,text) to fixture_reader;
insert into lung.projects(project_id,slug,name,problem_statement)
  select gen_random_uuid(),x,x,'read control' from unnest(array['direct','inherited','unrelated']) x;
insert into lung.scopes(scope_id,kind,project_id,slug,title)
  select project_id,'project',project_id,slug,name from lung.projects where slug in ('direct','inherited','unrelated');
insert into lung.scopes(kind,slug,title) values ('portfolio','parent','Parent') returning scope_id as root \gset
insert into lung.scope_edges(parent_scope_id,child_scope_id) select :'root',scope_id from lung.scopes where slug='inherited';
insert into lung.principals(tenant_id,kind,status,display_name) values(gen_random_uuid(),'human','active','Reader') returning principal_id as actor,tenant_id as tenant \gset
insert into lung.scope_memberships(tenant_id,principal_id,scope_id,role)
 select :'tenant',:'actor',scope_id,case slug when 'direct' then 'owner' else 'admin' end from lung.scopes where slug in ('direct','parent');
set local role fixture_reader;
select 1/(public.lung_gateway_project_read(:'actor','direct') and public.lung_gateway_project_read(:'actor','inherited')
 and not public.lung_gateway_project_read(:'actor','unrelated') and not public.lung_gateway_project_read(:'actor','unknown'))::int;
reset role;
update lung.principals set status='suspended' where principal_id=:'actor';
set local role fixture_reader;
select 1/(not public.lung_gateway_project_read(:'actor','direct'))::int;
rollback;
SQL
# Native operator publication: two reviews of the same predecessor cannot
# overwrite each other. No plan, queue or provider side effects.
mp=00000000-0000-4000-8000-000000000081
mg=00000000-0000-4000-8000-000000000082
mdb() { "$T/bin/psql-admin" -XAtq -v ON_ERROR_STOP=1 -v p="$mp" -v g="$mg" "$@"; }
mdb <<'SQL'
insert into lung.projects(project_id,slug,name,problem_statement) values(:'p','sample','Sample','Reliable orders');
insert into lung.scopes(scope_id,kind,project_id,slug,title,metadata) values(:'p','project',:'p','sample','Sample','{"problem_statement":"Reliable orders","keep":42}');
insert into lung.goals(goal_id,project_id,slug,title,metric,priority) values(:'g',:'p','O1','Checkout','KR1',1);
SQL
git init -q "$T/author"
echo 'Reliable orders' > "$T/author/MISSION.md"; echo 'Retry one order' > "$T/author/USER_STORIES.md"
git -C "$T/author" add MISSION.md USER_STORIES.md
git -C "$T/author" -c user.email=test@example.invalid -c user.name=Author commit -qm source
pins() { git -C "$T/author" rev-parse HEAD HEAD:MISSION.md HEAD:USER_STORIES.md; }
pins | jq -Rn --arg g "$mg" '{revision:input,mission_blob:input,stories_blob:input,goals:{($g):{slug:"O1",title:"Checkout",objective:"Reliable orders",line:1,
  results:[{id:"KR1",label:"Retry",target:"One order",kpi:"Duplicates",baseline:"Unknown",line:1}],
  epics:[{id:"E1",title:"Checkout",line:1,scope:"Sandbox",results:["KR1"],history:[],stories:[{id:"S01",story:"Retry one order",line:1,verdict_line:1,done_when:"One order after retry",verdict:"Unverified",qualification:"Sandbox",evidence:"Not observed"}]}]}}}' > "$T/card"
mandate() { (cd "$T/author" && env -i PATH="$PATH" HOME="$T" LUNG_HOST_PROFILE="$T/profile.json" LUNG_POOL_PSQL="$T/bin/${mandate_client:-psql-admin}" "$Q" mandate "$1" "$mp" "$T/$2") 2>"$T/err"; }
refused_mandate() { rc=0; mandate "$@" >"$T/no" || rc=$?; [ "$rc" = 2 ] && [ ! -s "$T/no" ] && ran_case || fail "mandate refusal: $*"; }
mandate preview card >"$T/plan" && jq -e '.expected.mandate==null' "$T/plan" >/dev/null && ran_case || fail 'preview'
refused_mandate verify plan
jq --arg g "$mg" '.goals[$g].epics[0].results=["other"]' "$T/card" >"$T/bad"; refused_mandate preview bad
jq --arg g "$mg" '.goals[$g].epics[0].stories |= .+.' "$T/card" >"$T/bad"
refused_mandate preview bad
jq '.revision="wrong"' "$T/card" >"$T/bad"; refused_mandate preview bad
{ printf '{"revision":"substituted",'; tail -c +2 "$T/card"; } >"$T/bad"; refused_mandate preview bad
jq --arg g "$mg" '.goals[$g].epics[0].scope="Revised"' "$T/card" >"$T/revised"
mandate preview revised >"$T/other" || fail 'second preview'
# Table UPDATE alone does not confer this command's publication authority.
mdb <<'SQL'
create role fixture_editor login;
grant usage on schema lung to fixture_editor;
grant select on lung.scopes,lung.goals,lung.projects,lung.initiatives to fixture_editor;
grant update on lung.scopes to fixture_editor;
create policy editor_read on lung.goals for select to fixture_editor using (project_id=:'p'::uuid);
create policy editor_read on lung.initiatives for select to fixture_editor using (project_id=:'p'::uuid);
SQL
printf '#!/bin/sh\nexec docker exec -i "%s" psql -U fixture_editor -d postgres "$@"\n' "$ID" > "$T/bin/psql-editor"
chmod +x "$T/bin/psql-editor"
mandate_client=psql-editor mandate preview card >"$T/editor" && cmp "$T/editor" "$T/plan" || fail 'editor read control'
mandate_client=psql-editor refused_mandate publish plan
refused_mandate verify plan
mandate publish plan | jq -e '.verified' >/dev/null && ran_case || fail 'publish'
refused_mandate publish other
mandate verify plan >/dev/null && mandate publish plan >/dev/null && ran_case || fail 'readback or replay'
mandate preview revised >"$T/current" || fail 'fresh successor preview'
# Lose the second process response after commit. Reconcile without a second effect.
cat >"$T/bin/psql-lost" <<'SH'
#!/bin/sh
set -e
if mkdir "${0}.first" 2>/dev/null; then exec "${0%/*}/psql-admin" "$@"; fi
"${0%/*}/psql-admin" "$@" >/dev/null
exit 2
SH
chmod +x "$T/bin/psql-lost"
mandate_client=psql-lost refused_mandate publish current
mandate verify current >/dev/null && mandate publish current >/dev/null && ran_case || fail 'lost reply reconciliation'
refused_mandate verify plan
mdb <<'SQL' >/dev/null && ran_case || fail 'history or unrelated state'
select 1/(count(*)=1)::int from lung.scopes where scope_id=:'p' and metadata->>'keep'='42'
 and jsonb_array_length(metadata->'mandate_history')=1 and metadata#>>array['mandate_history','0','goals',:'g','epics','0','scope']='Sandbox'
 and not exists(select from lung.initiatives where project_id=:'p');
SQL
# Current story trace: checklist ID differs from story ID. Two historical
# attempts, a stale criterion and a generation mismatch share one item.
trace_work() { env -i PATH="$PATH" HOME="$T" LUNG_HOST_PROFILE="$T/profile.json" LUNG_POOL_PSQL="$T/bin/psql-admin" "$Q" mandate trace "$mp" "$@" 2>"$T/err"; }
trace_work story S01 | jq -e '.paths[0].work==[]' >/dev/null && ran_case || fail 'invented work'
mi=00000000-0000-4000-8000-000000000083
mt=00000000-0000-4000-8000-000000000084
sha=0123456789012345678901234567890123456789
mdb -v mi="$mi" -v mt="$mt" -v sha="$sha" <<'SQL'
insert into lung.initiatives(initiative_id,project_id,goal_id,slug,title,status,next_step,priority,deliverables)
values(:'mi',:'p',:'g','example','Example','paused','none',1,'[{"id":"task","story_id":"S01","done_when":"Retry","status":"open"}]');
insert into lung.items(item_id,project_id,initiative_id,slug,title,status,priority,deliverable_id)
values(:'mt',:'p',:'mi','retry','Retry','landed',1,'task');
insert into pgmq.a_pool(msg_id,read_ct,vt,message) select n,1,now(),jsonb_build_object('project_id',:'p','project','sample','goal','O1','initiative','example','item_id',:'mt','id','retry','criterion_revision',case when n=-3 then gen_random_uuid() else criterion_revision end,'done_when','Retry') from lung.initiatives cross join generate_series(-4,-1) n where initiative_id=:'mi';
insert into lung.outcome(q,msg_id,gen,host,body) select 'pool',n,case when n=-4 then 2 else 1 end,'fixture',jsonb_build_object('project','sample','id','retry','outcome',case when n=-2 then 'blocked' else 'landed' end,'landedCommit',:'sha') from generate_series(-4,-1) n;
SQL
trace_work story S01 | jq -e '.paths[0].work==[]' >/dev/null && ran_case || fail 'unlinked initiative leaked'
jq --arg g "$mg" --arg i "$mi" '.goals[$g].epics[0].history=[{initiative_id:$i,slug:"example"}]' "$T/card" >"$T/linked"
mandate preview linked >"$T/link-plan" && mandate publish link-plan >/dev/null || fail 'publish link'
trace_work story S01 >"$T/forward" && jq -e '.paths[0] | .story.verdict=="Unverified" and .work[0].link=="explicit" and [.work[0].attempts[].outcome]==["blocked","landed"]' "$T/forward" >/dev/null && ran_case || fail 'trace mixed generations or promoted story'
trace_work item "$mt" | cmp - "$T/forward" && trace_work commit "$sha" | cmp - "$T/forward" && ran_case || fail 'reverse lookup'
rc=0; trace_work commit "${sha:0:7}" >"$T/short" || rc=$?
[ "$rc" = 2 ] && [ ! -s "$T/short" ] && ran_case || fail 'short SHA selected'
# Assessment history is publication history, not an inference from job results.
history_of() { env -i PATH="$PATH" HOME="$T" LUNG_HOST_PROFILE="$T/profile.json" LUNG_POOL_PSQL="$T/bin/psql-admin" "$Q" mandate history "$mp" "$1" 2>"$T/err"; }
history_of S01 | jq -e '.current_generation==2 and all(.publications[]; .record.attribution=="unattributed")' >/dev/null && ran_case || fail 'invented assessor'
rc=0; history_of unknown >"$T/no" || rc=$?
[ "$rc" = 2 ] && [ ! -s "$T/no" ] && ran_case || fail 'unknown story history'
jq --arg p "$mp" --arg g "$mg" --arg sha "$sha" '.goals[$g].epics[0].stories[0] |=
  (.verdict="Satisfied" | .evidence="One receipt" | .assessment=({story,done_when,verdict,evidence,qualification} +
    {project_id:$p,goal_id:$g,epic_id:"E1",scope:"Sandbox",story_id:.id,producer:"maker",assessor:"observer",
     independence_basis:"Separate recipient audit",product_revision:$sha,assessed_at:"2027-01-01T00:00:00Z",
     evidence_ref:"receipt:1",observation:"One charge",control:"Lost response",result:"passed"}))' "$T/linked" >"$T/pass"
for edit in '.assessment.assessor="maker"' '.assessment=null' '.assessment.result="failed"' '.done_when="Different promise"' '.assessment.product_revision="short"' '.assessment.project_id="other"' '.assessment.scope="production"'; do
  jq --arg g "$mg" ".goals[\$g].epics[0].stories[0] |= ($edit)" "$T/pass" >"$T/bad"
  refused_mandate preview bad
done
mandate preview pass >"$T/approved" && mandate publish approved >/dev/null && ran_case || fail 'publish assessment'
jq --arg g "$mg" '.goals[$g].epics[0].stories[0] |= (.verdict="Partial" | .evidence="Duplicate" |
  .assessment += {verdict,evidence,result:"failed",observation:"Double charge",evidence_ref:"receipt:2",product_revision:"abcdef0123456789012345678901234567890123",assessed_at:"2027-01-02T00:00:00Z"})' "$T/pass" >"$T/regression"
mandate preview regression >"$T/reopen" && mandate publish reopen >/dev/null && mandate publish reopen >/dev/null || fail 'publish regression'
history_of S01 | jq -e '.current_generation==4 and [.publications[].generation]==[0,1,2,3,4] and
  (.publications[3].record.story | .verdict=="Satisfied" and .assessment.evidence_ref=="receipt:1") and
  (.publications[4].record | .attribution=="declared" and .story.verdict=="Partial" and .story.assessment.result=="failed")' >/dev/null && ran_case || fail 'history lost failure or prior acceptance'
trace_work story S01 | jq -e '.paths[0].story.verdict=="Partial"' >/dev/null && ran_case || fail 'trace stale after regression'
# An obligation absent from a later publication is not silently current.
jq --arg g "$mg" '.goals[$g].epics[0].stories[0].id="S02"' "$T/linked" >"$T/replacement"
mandate preview replacement >"$T/replace-plan" && mandate publish replace-plan >/dev/null || fail 'publish replacement'
history_of S01 | jq -e '.current_generation==5 and .publications[5].record==null and .publications[4].record.story.verdict=="Partial"' >/dev/null && ran_case || fail 'retired story shown as current'
history_of S02 | jq -e 'all(.publications[:5][]; .record==null) and .publications[5].record.attribution=="unattributed"' >/dev/null && ran_case || fail 'backfilled new story'
ran_done test_cleanroom_db_bootstrap
