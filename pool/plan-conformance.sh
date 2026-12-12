#!/usr/bin/env bash
# pool/plan-conformance.sh: verify the plan layer schema (`pool/migrations/0001_plan_init.json` via `pgroll` when available,
# or `pool/sql/*.sql` fallback) against a disposable Postgres (non-superuser owner, no local file, versioned schema
# `search_path` access, read-back verification, and negative tests for every constraint).
export LC_ALL=C
set -uo pipefail
HERE=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)

# Guard: refuse duplicate NNNN_ prefixes and unknown top-level "name" key in pool/migrations/*.json (pgroll v0.16+)
dup_prefixes=$(ls "$HERE/migrations"/*.json 2>/dev/null | xargs -n1 basename | sed -E 's/^([0-9]+)_.*/\1/' | sort | uniq -d)
if [ -n "$dup_prefixes" ]; then
  echo "FAIL duplicate pgroll migration prefix(es) in pool/migrations/: $dup_prefixes" >&2
  exit 1
fi
for mf in "$HERE/migrations"/*.json; do
  if jq -e 'has("name")' "$mf" >/dev/null 2>&1; then
    echo "FAIL pgroll v0.16+ rejects top-level 'name' field in $mf (remove it; pgroll uses filename)" >&2
    exit 1
  fi
done
LABEL=com.lung.plan-conformance=1
IMG=${LUNGQ_IMAGE:-$(cat "$HERE/PGIMAGE.plain")}
TAG=pl$(openssl rand -hex 3); ID=lung-plan-conf-$$; DB=lungplan_$TAG
T=$(mktemp -d "${TMPDIR:-/tmp}/lung-plan-conf.XXXXXX"); chmod 700 "$T"
own=; roles=(); dbmade=
say() { echo "## $*"; }
cleanup() {
  trap - EXIT INT TERM HUP
  if [ -n "$own" ]; then
    docker rm -f -v "$ID" >/dev/null 2>&1; docker volume rm "$ID-data" >/dev/null 2>&1
    say "cleanup: container $ID and volume $ID-data destroyed"
  elif [ -n "$dbmade" ]; then
    ADB=postgres adm -c "drop database if exists $DB with (force)" >/dev/null 2>&1
    for r in "${roles[@]}"; do ADB=postgres adm -c "drop role if exists $r" >/dev/null 2>&1; done
    say "cleanup: database $DB dropped from $LUNGQ_SERVER_HOST"
  fi
  rm -rf -- "$T"
}
trap cleanup EXIT; trap 'exit 143' INT TERM HUP

if [ -z "${LUNGQ_SERVER_HOST:-}" ]; then
  command -v docker >/dev/null || { echo "plan-conformance: no LUNGQ_SERVER_HOST and no docker" >&2; exit 2; }
  own=1; pw=$(openssl rand -hex 16); umask 077; echo "POSTGRES_PASSWORD=$pw" > "$T/env"
  docker volume create --label "$LABEL" "$ID-data" >/dev/null || exit 2
  docker run -d --name "$ID" --label "$LABEL" --env-file "$T/env" --memory 1g --cpus 2 --shm-size 128m -v "$ID-data:/var/lib/postgresql/data" "$IMG" >/dev/null || exit 2
  for _ in $(seq 120); do
    if docker exec "$ID" psql -U postgres -qtAc 'select 1' >/dev/null 2>&1; then
      sleep 0.5
      docker exec "$ID" psql -U postgres -qtAc 'select 1' >/dev/null 2>&1 && break
    fi
    sleep 0.5
  done
  docker exec "$ID" psql -U postgres -qtAc 'select 1' >/dev/null 2>&1 || { echo "plan-conformance: container failed to answer" >&2; exit 2; }
  adm() { docker exec -i "$ID" psql -X -qtA -U "${AU:-postgres}" -d "${ADB:-postgres}" -v ON_ERROR_STOP=1 "$@"; }
else
  SH=$LUNGQ_SERVER_HOST; SP=${LUNGQ_SERVER_PORT:-5432}; AU=${LUNGQ_ADMIN_USER:?LUNGQ_ADMIN_USER}; AP=${LUNGQ_ADMIN_PASSWORD:?LUNGQ_ADMIN_PASSWORD}
  : > "$T/pgpass"; chmod 600 "$T/pgpass"; echo "$SH:$SP:*:$AU:$AP" >> "$T/pgpass"
  adm() { PGPASSFILE=$T/pgpass psql -X -qtA -h "$SH" -p "$SP" -U "$AU" -d "${ADB:-postgres}" -v ON_ERROR_STOP=1 "$@"; }
  for _ in $(seq 60); do adm -c 'select 1' >/dev/null 2>&1 && break; sleep 0.5; done
fi

# Create non-superuser owner + database (proves no superuser required)
dbmade=1; OWN=lg_plan_own_$TAG; roles+=("$OWN"); op=$(openssl rand -hex 12)
adm -c "create role $OWN login password '$op'" >/dev/null || exit 2
adm -c "create database $DB owner $OWN" >/dev/null || exit 2
ADB=$DB; export ADB
AU_SAVED=${AU:-postgres}; AU=$OWN
if [ -z "$own" ]; then echo "*:*:*:$OWN:$op" >> "$T/pgpass"; fi

say "applying plan schema as non-superuser $OWN (rolsuper=$(adm -c "select rolsuper from pg_roles where rolname='$OWN'"))"
SCHEMA_VER="lung_0013_runs_holds_scoreboard"
USE_PGROLL=0
if command -v pgroll >/dev/null 2>&1; then
  USE_PGROLL=1
  if [ -n "$own" ]; then
    PG_PORT=$(docker port "$ID" 5432/tcp | head -n1 | awk -F: '{print $NF}')
    PG_URL="postgres://$OWN:$op@127.0.0.1:${PG_PORT:-5432}/$DB?sslmode=disable"
  else
    PG_URL="postgres://$OWN:$op@$SH:$SP/$DB?sslmode=${PGSSLMODE:-require}"
  fi
  adm -c "create schema if not exists lung" >/dev/null || { echo "FAIL create schema lung"; exit 1; }
  pgroll init --postgres-url "$PG_URL" --pgroll-schema pgroll >/dev/null || { echo "FAIL pgroll init"; exit 1; }
  pgroll migrate "$HERE/migrations" --postgres-url "$PG_URL" --pgroll-schema pgroll --schema lung --complete >/dev/null || { echo "FAIL pgroll migrate"; exit 1; }
  pgroll status --postgres-url "$PG_URL" --pgroll-schema pgroll --schema lung >/dev/null || { echo "FAIL pgroll status"; exit 1; }
else
  say "pgroll not installed: applying pool/sql/*.sql directly"
  adm < "$HERE/sql/plan.sql" >/dev/null || { echo "FAIL apply 1"; exit 1; }
  adm < "$HERE/sql/plan.sql" >/dev/null || { echo "FAIL apply 2 (idempotence)"; exit 1; }
  adm < "$HERE/sql/provider_config.sql" >/dev/null || { echo "FAIL provider_config apply 1"; exit 1; }
  adm < "$HERE/sql/provider_config.sql" >/dev/null || { echo "FAIL provider_config apply 2 (idempotence)"; exit 1; }
  adm < "$HERE/sql/steward_shadow.sql" >/dev/null || { echo "FAIL steward_shadow apply 1"; exit 1; }
  adm < "$HERE/sql/steward_shadow.sql" >/dev/null || { echo "FAIL steward_shadow apply 2 (idempotence)"; exit 1; }
  adm < "$HERE/sql/decisions.sql" >/dev/null || { echo "FAIL decisions apply 1"; exit 1; }
  adm < "$HERE/sql/decisions.sql" >/dev/null || { echo "FAIL decisions apply 2 (idempotence)"; exit 1; }
  for mf in "$HERE"/migrations/000[2-9]_*.json "$HERE"/migrations/001[0-3]_*.json "$HERE"/migrations/0015_auth_principals.json "$HERE"/migrations/0020_kr_metrics_and_authoring.json "$HERE"/migrations/0023_channel_links.json "$HERE"/migrations/0024_incidents_0078.json "$HERE"/migrations/0027_chat_sessions.json "$HERE"/migrations/0043_initiative_deliverables.json "$HERE"/migrations/0045_steward_set_deliverables_rpc.json "$HERE"/migrations/0052_unify_scope_project_id.json "$HERE"/migrations/0053_planning_ontology_closed_enums.json; do
    [ -e "$mf" ] || continue
    mname=$(basename "$mf" .json)
    python3 -c 'import json, sys; print(json.load(open(sys.argv[1]))["operations"][0]["sql"]["up"])' "$mf" | adm >/dev/null || { echo "FAIL $mname apply 1"; exit 1; }
    python3 -c 'import json, sys; print(json.load(open(sys.argv[1]))["operations"][0]["sql"]["up"])' "$mf" | adm >/dev/null || { echo "FAIL $mname apply 2 (idempotence)"; exit 1; }
  done
fi

ok=0; bad=0
chk() { if [ "$2" = "$3" ]; then echo "PASS $1"; ok=$((ok+1)); else echo "FAIL $1: got '$2' want '$3'"; bad=$((bad+1)); fi; }
must_fail() {
  local name=$1 sql=$2 out
  if out=$(adm -c "$sql" 2>&1); then
    echo "FAIL $name: expected constraint refusal, succeeded"
    bad=$((bad+1))
  else
    echo "PASS $name"
    ok=$((ok+1))
  fi
}

# Read-back verification: 43 state tables in lung schema (36 + principals, scope_memberships, auth_audit from 0015 + channel_links, notification_outbox from 0023 + chat_sessions, chat_events from 0027)
chk "read-back: 43 tables in lung schema" "$(adm -c "select count(*) from information_schema.tables where table_schema='lung' and table_name in ('goals','initiatives','items','item_deps','asks','ask_answers','steward_cursors','project_providers','project_model_routes','project_provider_history','steward_shadow_proposals','steward_reports','decisions','decision_links','host_profiles','incidents','incident_occurrences','incident_events','item_lineage','projects','scopes','scope_edges','objective_links','work_deliverables','key_results','limits','allowances','allowance_ledger','agent_profiles','identities','scope_assignments','runs','holds','publish_cursors','scoreboard_floors','scoreboard_resets','principals','scope_memberships','auth_audit','channel_links','notification_outbox','chat_sessions','chat_events')")" "43"
chk "read-back: lung.plan_migrations deleted" "$(adm -c "select count(*) from information_schema.tables where table_schema='lung' and table_name='plan_migrations'")" "0"
if [ "$USE_PGROLL" = 1 ]; then
  chk "read-back: pgroll.migrations recorded 0001..0013 + 0015 + 0023 + 0024 + 0027 + 0043 + 0045 + 0052 + 0053" "$(adm -c "select count(*) from pgroll.migrations where name in ('0001_plan_init','0002_host_profiles','0003_outcome_indexes','0004_incidents_lineage','0005_projects','0006_fractal_scopes','0007_steward_reports_narrative','0008_key_results','0009_scope_rollup_contains','0010_work_deliverables_unique_sha','0011_limits_allowances','0012_identities_profiles','0013_runs_holds_scoreboard','0015_auth_principals','0023_channel_links','0024_incidents_0078','0027_chat_sessions','0043_initiative_deliverables','0045_steward_set_deliverables_rpc','0052_unify_scope_project_id','0053_planning_ontology_closed_enums') and done=true")" "21"
  chk "read-back: versioned schema access via search_path" "$(adm -c "select set_config('search_path', '$SCHEMA_VER, public', true); select count(*) from goals")" "0"
else
  chk "read-back: search_path set_config succeeds for lung" "$(adm -c "select set_config('search_path', 'lung, public', true); select count(*) from goals" | tail -n1)" "0"
fi

# Seed valid baseline rows for FK tests
P1='00000000-0000-7000-8000-000000000001'
P2='00000000-0000-7000-8000-000000000002'
T1='00000000-0000-7000-8000-000000000010'
G1='00000000-0000-7000-8000-000000000101'
G2='00000000-0000-7000-8000-000000000102'
A1='00000000-0000-7000-8000-000000000201'
A2='00000000-0000-7000-8000-000000000202'
ANS1='00000000-0000-7000-8000-000000000301'
I1='00000000-0000-7000-8000-000000000401'
IT1='00000000-0000-7000-8000-000000000501'
IT2='00000000-0000-7000-8000-000000000502'
IT3='00000000-0000-7000-8000-000000000503'
S1='00000000-0000-7000-8000-000000000601'

adm -c "
  insert into lung.goals (goal_id, project_id, slug, title, priority) values ('$G1', '$P1', 'g1', 'Goal 1', 1);
  insert into lung.goals (goal_id, project_id, slug, title, priority) values ('$G2', '$P2', 'g2', 'Goal 2', 1);
  insert into lung.asks (ask_id, tenant_id, project_id, question, reason_code) values ('$A1', '$T1', '$P1', 'Approve?', 'clarification');
  insert into lung.asks (ask_id, tenant_id, project_id, question, reason_code) values ('$A2', '$T1', '$P2', 'Other?', 'clarification');
  insert into lung.ask_answers (answer_id, ask_id, choice) values ('$ANS1', '$A1', 'yes');
  insert into lung.initiatives (initiative_id, project_id, goal_id, slug, title) values ('$I1', '$P1', '$G1', 'init-1', 'Init 1');
  insert into lung.items (item_id, project_id, initiative_id, slug, title) values ('$IT1', '$P1', '$I1', 'item-1', 'Item 1');
  insert into lung.items (item_id, project_id, initiative_id, slug, title) values ('$IT2', '$P1', '$I1', 'item-2', 'Item 2');
  insert into lung.items (item_id, project_id, initiative_id, slug, title) values ('$IT3', '$P2', null, 'item-3', 'Item 3');
  insert into lung.item_deps (project_id, item_id, depends_on_item_id) values ('$P1', '$IT2', '$IT1');
  insert into lung.steward_cursors (project_id, steward_identity_id) values ('$P1', '$S1');
" >/dev/null || { echo "FAIL seed baseline"; exit 1; }
chk "baseline valid rows inserted" "1" "1"

# Negative tests for every constraint:
# goals
must_fail "N1 goals: empty slug refused" "insert into lung.goals (goal_id, project_id, slug, title, priority) values (gen_random_uuid(), '$P1', '', 'T', 1)"
must_fail "N2 goals: negative target refused" "insert into lung.goals (goal_id, project_id, slug, title, target, priority) values (gen_random_uuid(), '$P1', 'g-neg', 'T', -1, 1)"
must_fail "N3 goals: duplicate (project_id, slug) refused" "insert into lung.goals (goal_id, project_id, slug, title, priority) values (gen_random_uuid(), '$P1', 'g1', 'Dup', 1)"

# asks & ask_answers
must_fail "N4 asks: invalid status refused" "insert into lung.asks (ask_id, tenant_id, project_id, question, reason_code, status) values (gen_random_uuid(), '$T1', '$P1', 'Q?', 'clarification', 'closed')"
must_fail "N5 asks: invalid stage refused" "insert into lung.asks (ask_id, tenant_id, project_id, question, reason_code, stage) values (gen_random_uuid(), '$T1', '$P1', 'Q?', 'clarification', 'done')"
must_fail "N6 asks: silence_default='accept' refused (silence never approves)" "insert into lung.asks (ask_id, tenant_id, project_id, question, reason_code, silence_default) values (gen_random_uuid(), '$T1', '$P1', 'Q?', 'clarification', 'accept')"
must_fail "N7 asks: current_answer_id from another ask refused" "update lung.asks set current_answer_id = '$ANS1' where ask_id = '$A2'"
must_fail "N8 ask_answers: invalid responder_kind refused" "insert into lung.ask_answers (answer_id, ask_id, responder_kind, choice) values (gen_random_uuid(), '$A1', 'bot', 'yes')"
must_fail "N9 ask_answers: self-superseding answer refused" "insert into lung.ask_answers (answer_id, ask_id, choice, supersedes_answer_id) values ('00000000-0000-7000-8000-000000000399', '$A1', 'no', '00000000-0000-7000-8000-000000000399')"
must_fail "N10 ask_answers: UPDATE refused (append-only)" "update lung.ask_answers set choice = 'no' where answer_id = '$ANS1'"
must_fail "N11 ask_answers: DELETE refused (append-only)" "delete from lung.ask_answers where answer_id = '$ANS1'"

# initiatives
must_fail "N12 initiatives: invalid status refused" "insert into lung.initiatives (initiative_id, project_id, goal_id, slug, title, status) values (gen_random_uuid(), '$P1', '$G1', 'bad-st', 'X', 'running')"
must_fail "N13 initiatives: invalid next_step refused" "insert into lung.initiatives (initiative_id, project_id, goal_id, slug, title, next_step) values (gen_random_uuid(), '$P1', '$G1', 'bad-ns', 'X', 'do_it')"
must_fail "N14 initiatives: invalid waiting_on_kind refused" "insert into lung.initiatives (initiative_id, project_id, goal_id, slug, title, waiting_on_kind) values (gen_random_uuid(), '$P1', '$G1', 'bad-wk', 'X', 'weather')"
must_fail "N15 initiatives: waiting_decision without waiting_ask_id refused" "insert into lung.initiatives (initiative_id, project_id, goal_id, slug, title, status) values (gen_random_uuid(), '$P1', '$G1', 'bad-wd', 'X', 'waiting_decision')"
must_fail "N16 initiatives: goal_id from another project refused" "insert into lung.initiatives (initiative_id, project_id, goal_id, slug, title) values (gen_random_uuid(), '$P1', '$G2', 'cross-g', 'X')"
must_fail "N17 initiatives: waiting_ask_id from another project refused" "insert into lung.initiatives (initiative_id, project_id, goal_id, slug, title, status, waiting_ask_id) values (gen_random_uuid(), '$P1', '$G1', 'cross-a', 'X', 'waiting_decision', '$A2')"
must_fail "N18 initiatives: non-array progress_evidence refused" "insert into lung.initiatives (initiative_id, project_id, goal_id, slug, title, progress_evidence) values (gen_random_uuid(), '$P1', '$G1', 'bad-ev', 'X', '{}'::jsonb)"
must_fail "N19 initiatives: duplicate (project_id, slug) refused" "insert into lung.initiatives (initiative_id, project_id, goal_id, slug, title) values (gen_random_uuid(), '$P1', '$G1', 'init-1', 'Dup')"

# items
must_fail "N20 items: invalid status refused" "insert into lung.items (item_id, project_id, initiative_id, slug, title, status) values (gen_random_uuid(), '$P1', '$I1', 'bad-it', 'X', 'pending')"
must_fail "N21 items: initiative_id from another project refused" "insert into lung.items (item_id, project_id, initiative_id, slug, title) values (gen_random_uuid(), '$P2', '$I1', 'cross-it', 'X')"
must_fail "N22 items: duplicate (project_id, slug) refused" "insert into lung.items (item_id, project_id, initiative_id, slug, title) values (gen_random_uuid(), '$P1', '$I1', 'item-1', 'Dup')"

# item_deps
must_fail "N23 item_deps: self-dependency refused" "insert into lung.item_deps (project_id, item_id, depends_on_item_id) values ('$P1', '$IT1', '$IT1')"
must_fail "N24 item_deps: duplicate edge refused" "insert into lung.item_deps (project_id, item_id, depends_on_item_id) values ('$P1', '$IT2', '$IT1')"
must_fail "N25 item_deps: cross-project dependency refused" "insert into lung.item_deps (project_id, item_id, depends_on_item_id) values ('$P1', '$IT1', '$IT3')"

# steward_cursors
must_fail "N26 steward_cursors: duplicate (project_id, steward_identity_id) refused" "insert into lung.steward_cursors (project_id, steward_identity_id) values ('$P1', '$S1')"
must_fail "N27 steward_cursors: negative last_seen_outcome_msg_id refused" "insert into lung.steward_cursors (project_id, steward_identity_id, last_seen_outcome_msg_id) values ('$P2', '$S1', -1)"

# provider_config: seed valid multi-provider + extensible class routes (including decision, embedding, tts, stt)
EV1='00000000-0000-7000-8000-000000000701'
adm -c "
  insert into lung.project_providers (project_id, provider_ref, provider_kind, priority, credential_source, credential_ref, allowance_id)
  values
    ('$P1', 'primary-sub', 'oauth-sub', 0, 'login', 'proj1-sub', 'proj1-sub-credits'),
    ('$P1', 'api-backup', 'api-gateway', 1, 'scope', 'proj1-api', 'proj1-api-usd');
  insert into lung.project_model_routes (project_id, model_class, hop_order, provider_ref, model_id, is_default)
  values
    ('$P1', 'fast', 0, 'primary-sub', 'model-fast-a', false),
    ('$P1', 'fast', 1, 'api-backup', 'model-fast-b', false),
    ('$P1', 'everyday', 0, 'primary-sub', 'model-everyday-a', true),
    ('$P1', 'frontier', 0, 'primary-sub', 'model-frontier-a', false),
    ('$P1', 'decision', 0, 'api-backup', 'model-decision-a', false),
    ('$P1', 'embedding', 0, 'api-backup', 'model-embed-a', false),
    ('$P1', 'tts', 0, 'api-backup', 'model-tts-a', false),
    ('$P1', 'stt', 0, 'api-backup', 'model-stt-a', false);
  insert into lung.project_provider_history (event_id, project_id, actor, action, payload, version)
  values ('$EV1', '$P1', 'operator', 'upsert_provider', '{\"provider_ref\":\"primary-sub\"}'::jsonb, 1);
" >/dev/null || { echo "FAIL seed provider_config"; exit 1; }
chk "provider_config valid rows inserted (incl. decision/embedding/tts/stt)" "1" "1"

# Negative tests for provider_config constraints:
must_fail "N28 project_providers: unsafe provider_ref refused" "insert into lung.project_providers (project_id, provider_ref, provider_kind, priority, credential_source, credential_ref, allowance_id) values ('$P2', 'bad ref;', 'api-gateway', 0, 'scope', 'p2-api', 'p2-usd')"
must_fail "N29 project_providers: invalid credential_source refused" "insert into lung.project_providers (project_id, provider_ref, provider_kind, priority, credential_source, credential_ref, allowance_id) values ('$P2', 'p2-gw', 'api-gateway', 0, 'raw_key', 'p2-api', 'p2-usd')"
must_fail "N30 project_providers: duplicate priority per project refused" "insert into lung.project_providers (project_id, provider_ref, provider_kind, priority, credential_source, credential_ref, allowance_id) values ('$P1', 'third-gw', 'api-gateway', 0, 'broker', 'p1-broker', 'p1-broker-usd')"
must_fail "N31 project_providers: shared credential_ref across projects refused" "insert into lung.project_providers (project_id, provider_ref, provider_kind, priority, credential_source, credential_ref, allowance_id) values ('$P2', 'p2-gw', 'api-gateway', 0, 'scope', 'proj1-api', 'p2-usd')"
must_fail "N32 project_providers: shared allowance_id across projects refused" "insert into lung.project_providers (project_id, provider_ref, provider_kind, priority, credential_source, credential_ref, allowance_id) values ('$P2', 'p2-gw', 'api-gateway', 0, 'scope', 'p2-api', 'proj1-api-usd')"
must_fail "N33 project_model_routes: duplicate hop_order refused" "insert into lung.project_model_routes (project_id, model_class, hop_order, provider_ref, model_id) values ('$P1', 'fast', 0, 'api-backup', 'dup-hop')"
must_fail "N34 project_model_routes: negative hop_order refused" "insert into lung.project_model_routes (project_id, model_class, hop_order, provider_ref, model_id) values ('$P1', 'vision', -1, 'api-backup', 'm-vis')"
must_fail "N35 project_model_routes: unknown provider_ref FK refused" "insert into lung.project_model_routes (project_id, model_class, hop_order, provider_ref, model_id) values ('$P1', 'vision', 0, 'missing-ref', 'm-vis')"
must_fail "N36 project_model_routes: empty model_id refused" "insert into lung.project_model_routes (project_id, model_class, hop_order, provider_ref, model_id) values ('$P1', 'vision', 0, 'api-backup', '')"
must_fail "N37 project_model_routes: unsafe model_class refused" "insert into lung.project_model_routes (project_id, model_class, hop_order, provider_ref, model_id) values ('$P1', 'bad class;', 0, 'api-backup', 'm-vis')"
must_fail "N38 project_provider_history: UPDATE refused (append-only)" "update lung.project_provider_history set actor = 'other' where event_id = '$EV1'"
must_fail "N39 project_provider_history: DELETE refused (append-only)" "delete from lung.project_provider_history where event_id = '$EV1'"

# steward_shadow_proposals & steward_reports: seed valid rows
SP1='00000000-0000-7000-8000-000000000801'
SR1='00000000-0000-7000-8000-000000000901'
adm -c "
  insert into lung.steward_shadow_proposals (proposal_id, project_id, steward_identity_id, wake_id, wake_kind, action_kind, proposed_action, plan_facts, queue_facts)
  values ('$SP1', '$P1', '$S1', 'outcome:steward:it1:1', 'outcome_wake', 'submit', '{\"entry\":\"it2\"}'::jsonb, '{\"ready\":1}'::jsonb, '{\"free_slots\":2}'::jsonb);
  insert into lung.steward_reports (report_id, project_id, steward_identity_id, recipient, report_body, summary_text, cursor_outcome_at_us, cursor_outcome_msg_id)
  values ('$SR1', '$P1', '$S1', 'owner', '{\"ready\":1}'::jsonb, 'scoreboard ok', 1000, 5);
" >/dev/null || { echo "FAIL seed steward_shadow"; exit 1; }
chk "steward_shadow valid rows inserted" "1" "1"

# Negative tests for steward_shadow_proposals & steward_reports constraints:
must_fail "N40 steward_shadow_proposals: empty wake_id refused" "insert into lung.steward_shadow_proposals (proposal_id, project_id, steward_identity_id, wake_id, wake_kind, action_kind, proposed_action, plan_facts, queue_facts) values (gen_random_uuid(), '$P1', '$S1', '', 'outcome_wake', 'submit', '{}'::jsonb, '{}'::jsonb, '{}'::jsonb)"
must_fail "N41 steward_shadow_proposals: invalid wake_kind refused" "insert into lung.steward_shadow_proposals (proposal_id, project_id, steward_identity_id, wake_id, wake_kind, action_kind, proposed_action, plan_facts, queue_facts) values (gen_random_uuid(), '$P1', '$S1', 'w1', 'cron_tick', 'submit', '{}'::jsonb, '{}'::jsonb, '{}'::jsonb)"
must_fail "N42 steward_shadow_proposals: invalid action_kind refused" "insert into lung.steward_shadow_proposals (proposal_id, project_id, steward_identity_id, wake_id, wake_kind, action_kind, proposed_action, plan_facts, queue_facts) values (gen_random_uuid(), '$P1', '$S1', 'w1', 'timer_wake', 'edit_charter', '{}'::jsonb, '{}'::jsonb, '{}'::jsonb)"
must_fail "N43 steward_shadow_proposals: non-object plan_facts refused" "insert into lung.steward_shadow_proposals (proposal_id, project_id, steward_identity_id, wake_id, wake_kind, action_kind, proposed_action, plan_facts, queue_facts) values (gen_random_uuid(), '$P1', '$S1', 'w1', 'timer_wake', 'quiet', '{}'::jsonb, '[]'::jsonb, '{}'::jsonb)"
must_fail "N44 steward_shadow_proposals: actual_outcome without actual_at refused" "insert into lung.steward_shadow_proposals (proposal_id, project_id, steward_identity_id, wake_id, wake_kind, action_kind, proposed_action, plan_facts, queue_facts, actual_outcome) values (gen_random_uuid(), '$P1', '$S1', 'w1', 'timer_wake', 'quiet', '{}'::jsonb, '{}'::jsonb, '{}'::jsonb, '{}'::jsonb)"
must_fail "N45 steward_shadow_proposals: UPDATE refused (append-only)" "update lung.steward_shadow_proposals set wake_id = 'w2' where proposal_id = '$SP1'"
must_fail "N46 steward_shadow_proposals: DELETE refused (append-only)" "delete from lung.steward_shadow_proposals where proposal_id = '$SP1'"
must_fail "N47 steward_reports: empty recipient refused" "insert into lung.steward_reports (report_id, project_id, steward_identity_id, recipient, report_body, summary_text) values (gen_random_uuid(), '$P1', '$S1', '', '{}'::jsonb, 'ok')"
must_fail "N48 steward_reports: empty summary_text refused" "insert into lung.steward_reports (report_id, project_id, steward_identity_id, recipient, report_body, summary_text) values (gen_random_uuid(), '$P1', '$S1', 'owner', '{}'::jsonb, '')"
must_fail "N49 steward_reports: non-object report_body refused" "insert into lung.steward_reports (report_id, project_id, steward_identity_id, recipient, report_body, summary_text) values (gen_random_uuid(), '$P1', '$S1', 'owner', '[]'::jsonb, 'ok')"
must_fail "N50 steward_reports: negative cursor_outcome_msg_id refused" "insert into lung.steward_reports (report_id, project_id, steward_identity_id, recipient, report_body, summary_text, cursor_outcome_msg_id) values (gen_random_uuid(), '$P1', '$S1', 'owner', '{}'::jsonb, 'ok', -1)"
must_fail "N51 steward_reports: UPDATE refused (append-only)" "update lung.steward_reports set summary_text = 'edited' where report_id = '$SR1'"
must_fail "N52 steward_reports: DELETE refused (append-only)" "delete from lung.steward_reports where report_id = '$SR1'"

# decisions & decision_links: seed imported numbered decisions + sequence-generated decision + link
D1='00000000-0000-7000-8000-000000001001'
D2='00000000-0000-7000-8000-000000001002'
D3='00000000-0000-7000-8000-000000001003'
U1='00000000-0000-7000-8000-000000002001'
adm -c "
  insert into lung.decisions (decision_id, decision_number, scope_type, scope_id, areas, title, status, sections, design_doc_refs)
  values ('$D1', 1, 'project', '$P1', array['state-db'], 'Imported decision 1', 'proposed', jsonb_build_object('context', 'c'), array['docs/studies/state-db/schema.md']);
  insert into lung.decisions (decision_id, decision_number, scope_type, scope_id, areas, title, status, decided_at, decided_by, sections)
  values ('$D2', 2, 'project', '$P1', array['state-db'], 'Imported decision 2', 'accepted', now(), '$U1', jsonb_build_object('context', 'c', 'decision', 'd'));
  select setval('lung.decision_number_seq', (select max(decision_number) from lung.decisions), true);
  insert into lung.decisions (decision_id, scope_type, scope_id, title, status, sections)
  values ('$D3', 'tenant', '$T1', 'Next generated decision', 'proposed', '{}'::jsonb);
  insert into lung.decision_links (from_decision_id, to_decision_id, link_kind)
  values ('$D2', '$D1', 'supersedes');
" >/dev/null || { echo "FAIL seed decisions"; exit 1; }
chk "decisions: imported 1..2 preserved and nextval generated 3" "$(adm -c "select decision_number from lung.decisions where decision_id='$D3'")" "3"

# Negative tests for decisions & decision_links constraints:
must_fail "N53 decisions: invalid status refused" "insert into lung.decisions (decision_id, decision_number, scope_type, scope_id, title, status) values (gen_random_uuid(), 99, 'project', '$P1', 'Bad status', 'archived')"
must_fail "N54 decisions: invalid scope_type refused" "insert into lung.decisions (decision_id, decision_number, scope_type, scope_id, title, status) values (gen_random_uuid(), 99, 'team', '$P1', 'Bad scope', 'proposed')"
must_fail "N55 decisions: accepted without decided_at/decided_by refused" "insert into lung.decisions (decision_id, decision_number, scope_type, scope_id, title, status) values (gen_random_uuid(), 99, 'project', '$P1', 'Missing decided', 'accepted')"
must_fail "N56 decisions: duplicate decision_number refused" "insert into lung.decisions (decision_id, decision_number, scope_type, scope_id, title, status) values (gen_random_uuid(), 1, 'project', '$P2', 'Dup num', 'proposed')"
must_fail "N57 decisions: non-object sections refused" "insert into lung.decisions (decision_id, decision_number, scope_type, scope_id, title, sections) values (gen_random_uuid(), 99, 'project', '$P1', 'Bad sections', '[]'::jsonb)"
must_fail "N58 decision_links: self-link refused" "insert into lung.decision_links (from_decision_id, to_decision_id, link_kind) values ('$D1', '$D1', 'amends')"
must_fail "N59 decision_links: invalid link_kind refused" "insert into lung.decision_links (from_decision_id, to_decision_id, link_kind) values ('$D3', '$D1', 'replaces')"
must_fail "N60 decision_links: unknown target decision FK refused" "insert into lung.decision_links (from_decision_id, to_decision_id, link_kind) values ('$D1', gen_random_uuid(), 'builds_on')"

# host_profiles: seed valid row + negative tests for every CHECK constraint
adm >/dev/null <<'SQL' || { echo "FAIL seed host_profiles"; exit 1; }
  insert into lung.host_profiles (host_id, labels, repos, repo_urls, repo_url_template, credentials, limits, telemetry_sink, judge)
  values (
    'worker-01',
    array['linux', 'x86_64'],
    array['alpha', 'beta'],
    '{"beta":"git@forge.example:org/beta.git"}'::jsonb,
    'git@forge.example:org/{name}.git',
    '{"oauth-sub":{"project":"alpha","login":{"store":"/var/lib/lung/oauth-store"}},"api-scope":{"project":"alpha","scope":{"launcher":["secret-exec","run","--"],"names":["secret-exec","names"]}}}'::jsonb,
    '{"calls_per_hour":300,"http_ms":90000,"py_ms":600000,"fuse_pico":1000000000000,"claim_reserve_gb":8}'::jsonb,
    '{"url":"http://127.0.0.1:8443","table":"lung.events","batch_size":64}'::jsonb,
    '{"model":"decisions-model","url":"http://127.0.0.1:8080/api","timeout_ms":100000}'::jsonb
  );
SQL
chk "host_profiles valid row inserted and updated_at populated" "$(adm -c "select count(*) from lung.host_profiles where host_id='worker-01' and updated_at is not null")" "1"

must_fail "N61 host_profiles: invalid host_id refused" "insert into lung.host_profiles (host_id) values ('bad host;')"
must_fail "N62 host_profiles: non-object repo_urls refused" "insert into lung.host_profiles (host_id, repo_urls) values ('worker-02', '[]'::jsonb)"
must_fail "N63 host_profiles: repo_url_template without {name} refused" "insert into lung.host_profiles (host_id, repo_url_template) values ('worker-02', 'git@forge.example:org/fixed.git')"
must_fail "N64 host_profiles: raw secret key in credentials refused" 'insert into lung.host_profiles (host_id, credentials) values ('worker-02', '{"k":{"project":"alpha","api_key":"raw"}}'::jsonb)'
must_fail "N65 host_profiles: non-positive limit in limits refused" 'insert into lung.host_profiles (host_id, limits) values ('worker-02', '{"calls_per_hour":0,"http_ms":90000,"py_ms":600000}'::jsonb)'
must_fail "N66 host_profiles: invalid telemetry_sink (empty url) refused" 'insert into lung.host_profiles (host_id, telemetry_sink) values ('worker-02', '{"url":"","table":"lung.events","batch_size":64}'::jsonb)'
must_fail "N67 host_profiles: invalid judge (non-positive timeout_ms) refused" 'insert into lung.host_profiles (host_id, judge) values ('worker-02', '{"model":"m","url":"http://127.0.0.1:8080/api","timeout_ms":0}'::jsonb)'
must_fail "N68 host_profiles: raw secret key in judge refused" 'insert into lung.host_profiles (host_id, judge) values ('worker-02', '{"model":"m","url":"http://127.0.0.1:8080/api","timeout_ms":1000,"api_key":"raw"}'::jsonb)'

# incidents (0078 8-state), incident_occurrences, incident_events, item_lineage: seed valid rows + negative tests
INC1='00000000-0000-7000-8000-000000003001'
INC2='00000000-0000-7000-8000-000000003002'
INC3='00000000-0000-7000-8000-000000003003'
IE1='00000000-0000-7000-8000-000000004001'
adm -c "
  insert into lung.incidents (incident_id, pattern_key, title, status, fix_item_id, project, signature_hash, signature, incident_kind, occurrence_count, first_commit, last_commit, fix_item_ids)
  values ('$INC1', 'pat:fuse:alpha', 'Repeated fuse in alpha', 'fixProposed', '$IT2', 'proj-a', 'sig:fuse:alpha', jsonb_build_object('incidentKind','failure','blockKind','fuse'), 'failure', 2, 'sha1', 'sha2', array['$IT2']);
  insert into lung.incidents (incident_id, pattern_key, title, status, fix_item_id, resolved_by_commit, resolved_at, project, signature_hash, incident_kind)
  values ('$INC2', 'pat:stale:beta', 'Resolved pattern', 'resolved', '$IT1', 'abc1234', now(), 'proj-a', 'sig:stale:beta', 'failure');
  insert into lung.incidents (incident_id, pattern_key, title, status, project, signature_hash, incident_kind, decision_ask_id)
  values ('$INC3', 'pat:meta:gamma', 'Meta escalation', 'escalated', 'proj-a', 'sig:meta:gamma', 'meta', '$A1');
  insert into lung.incident_occurrences (incident_id, q, msg_id, item_id, run_id, event_seq_start, event_seq_end, commit_sha, image_digest)
  values ('$INC1', 'pool', 101, '$IT1', 'run-101', 1, 5, 'sha1', 'img-1');
  insert into lung.incident_events (event_id, incident_id, event_kind, from_state, to_state, commit_sha, image_digest, payload)
  values ('$IE1', '$INC1', 'fixProposed', 'investigating', 'fixProposed', 'sha2', 'img-1', jsonb_build_object('fix_item_id','$IT2'));
  insert into lung.item_lineage (item_id, supersedes_item_id, remediation_note, resolved_by_item_id, resolved_by_commit)
  values ('$IT2', '$IT1', 'Retried with narrower scope', '$IT3', 'def5678');
" >/dev/null || { echo "FAIL seed incidents_lineage"; exit 1; }
chk "incidents_lineage (0078 8-state + incident_events) valid rows inserted" "1" "1"

# Negative tests for incidents (0078), incident_occurrences, incident_events, item_lineage:
must_fail "N69 incidents: invalid status refused" "insert into lung.incidents (incident_id, pattern_key, title, status) values (gen_random_uuid(), 'pat:bad', 'Bad', 'fix_queued')"
must_fail "N70 incidents: empty pattern_key refused" "insert into lung.incidents (incident_id, pattern_key, title) values (gen_random_uuid(), '', 'Empty pat')"
must_fail "N71 incidents: empty title refused" "insert into lung.incidents (incident_id, pattern_key, title) values (gen_random_uuid(), 'pat:notitle', '')"
must_fail "N72 incidents: resolved without resolved_at refused" "insert into lung.incidents (incident_id, pattern_key, title, status) values (gen_random_uuid(), 'pat:noresat', 'No resolved_at', 'resolved')"
must_fail "N73 incidents: duplicate active pattern_key refused" "insert into lung.incidents (incident_id, pattern_key, title, status) values (gen_random_uuid(), 'pat:fuse:alpha', 'Dup active', 'open')"
must_fail "N74 incidents: unknown fix_item_id FK refused" "insert into lung.incidents (incident_id, pattern_key, title, fix_item_id) values (gen_random_uuid(), 'pat:badfk', 'Bad FK', gen_random_uuid())"
must_fail "N75 incident_occurrences: unknown incident_id FK refused" "insert into lung.incident_occurrences (incident_id, q, msg_id, item_id) values (gen_random_uuid(), 'pool', 102, '$IT1')"
must_fail "N76 incident_occurrences: duplicate (incident_id, q, msg_id) refused" "insert into lung.incident_occurrences (incident_id, q, msg_id, item_id) values ('$INC1', 'pool', 101, '$IT1')"
must_fail "N77 incident_occurrences: non-positive msg_id refused" "insert into lung.incident_occurrences (incident_id, q, msg_id, item_id) values ('$INC1', 'pool', 0, '$IT1')"
must_fail "N78 item_lineage: self-supersede refused" "insert into lung.item_lineage (item_id, supersedes_item_id) values ('$IT1', '$IT1')"
must_fail "N79 item_lineage: empty lineage link refused" "insert into lung.item_lineage (item_id, remediation_note) values ('$IT1', 'orphan note')"
must_fail "N80 item_lineage: unknown item_id FK refused" "insert into lung.item_lineage (item_id, supersedes_item_id) values (gen_random_uuid(), '$IT1')"
must_fail "N81 item_lineage: unknown supersedes_item_id FK refused" "insert into lung.item_lineage (item_id, supersedes_item_id) values ('$IT1', gen_random_uuid())"
must_fail "N82 item_lineage: duplicate (item_id, supersedes_item_id) refused" "insert into lung.item_lineage (item_id, supersedes_item_id) values ('$IT2', '$IT1')"
must_fail "N83 incidents: invalid incident_kind refused" "insert into lung.incidents (incident_id, pattern_key, title, incident_kind) values (gen_random_uuid(), 'pat:badkind', 'Bad kind', 'unknown')"
must_fail "N84 incidents: meta incident not escalated refused" "insert into lung.incidents (incident_id, pattern_key, title, status, incident_kind) values (gen_random_uuid(), 'pat:metaopen', 'Meta open', 'investigating', 'meta')"
must_fail "N85 incidents: duplicate active (project, signature_hash) refused" "insert into lung.incidents (incident_id, pattern_key, title, status, project, signature_hash) values (gen_random_uuid(), 'pat:dupsig', 'Dup sig', 'open', 'proj-a', 'sig:fuse:alpha')"
must_fail "N86 incidents: non-object signature jsonb refused" "insert into lung.incidents (incident_id, pattern_key, title, signature) values (gen_random_uuid(), 'pat:badsig', 'Bad sig', '[]'::jsonb)"
must_fail "N87 incident_events: invalid event_kind refused" "insert into lung.incident_events (incident_id, event_kind, to_state) values ('$INC1', 'bogus', 'open')"
must_fail "N88 incident_events: invalid to_state refused" "insert into lung.incident_events (incident_id, event_kind, to_state) values ('$INC1', 'opened', 'fix_queued')"
must_fail "N89 incident_events: unknown incident_id FK refused" "insert into lung.incident_events (incident_id, event_kind, to_state) values (gen_random_uuid(), 'opened', 'open')"
must_fail "N90 incident_events: UPDATE refused (append-only)" "update lung.incident_events set to_state = 'resolved' where event_id = '$IE1'"
must_fail "N91 incident_events: DELETE refused (append-only)" "delete from lung.incident_events where event_id = '$IE1'"

# projects & scopes (0052_unify_scope_project_id): scope_id === project_id invariant and paused scope status
SC_PORT='00000000-0000-7000-8000-000000005001'
SC_ORG='00000000-0000-7000-8000-000000005002'
SC_OTHER='00000000-0000-7000-8000-000000005099'
adm -c "
  insert into lung.projects (project_id, slug, name, problem_statement, status)
  values
    ('$P1', 'proj-1', 'Project One', 'Test project one', 'active'),
    ('$P2', 'proj-2', 'Project Two', 'Test project two', 'active');
  insert into lung.scopes (scope_id, kind, slug, title, project_id, status)
  values
    ('$SC_PORT', 'portfolio', 'root-portfolio', 'Root Portfolio', null, 'active'),
    ('$SC_ORG', 'org_unit', 'eng-unit', 'Engineering Unit', null, 'paused'),
    ('$P1', 'project', 'proj-1', 'Project One', '$P1', 'active'),
    ('$P2', 'project', 'proj-2', 'Project Two', '$P2', 'paused');
" >/dev/null || { echo "FAIL seed projects & scopes"; exit 1; }
chk "scopes (0052): canonical project scopes (scope_id = project_id) and paused status inserted" "$(adm -c "select count(*) from lung.scopes where status='paused' and scope_id in ('$SC_ORG', '$P2')")" "2"

# Negative tests for 0052_unify_scope_project_id constraints:
must_fail "N92 scopes: kind='project' with scope_id <> project_id refused" "insert into lung.scopes (scope_id, kind, slug, title, project_id, status) values ('$SC_OTHER', 'project', 'proj-mismatch', 'Mismatch', '$P1', 'active')"
must_fail "N93 scopes: kind='project' with null project_id refused" "insert into lung.scopes (scope_id, kind, slug, title, project_id, status) values ('$SC_OTHER', 'project', 'proj-null', 'Null Proj', null, 'active')"
must_fail "N94 scopes: kind='project' with unknown project_id FK refused" "insert into lung.scopes (scope_id, kind, slug, title, project_id, status) values ('$SC_OTHER', 'project', 'proj-unknown', 'Unknown Proj', '$SC_OTHER', 'active')"
must_fail "N95 scopes: invalid status refused (only active, paused, archived allowed)" "insert into lung.scopes (scope_id, kind, slug, title, project_id, status) values (gen_random_uuid(), 'org_unit', 'bad-scope-st', 'Bad Status', null, 'suspended')"
must_fail "N96 scopes: updating project scope to break scope_id = project_id refused" "update lung.scopes set project_id = '$P2' where scope_id = '$P1'"
must_fail "N97 scopes: updating project scope to null project_id refused" "update lung.scopes set project_id = null where scope_id = '$P1'"


# PlanningOntology closed-enum CHECK constraints (0053_planning_ontology_closed_enums)
chk "PlanningOntology (0053): 8 canonical named CHECK constraints present" "$(adm -c "select count(*) from pg_constraint where contype='c' and conname in ('initiatives_status_check','initiatives_next_step_check','initiatives_waiting_on_kind_check','initiatives_deliverables_valid_check','items_status_check','notification_outbox_channel_kind_check','scope_assignments_scope_type_check','chat_events_kind_check')")" "8"

PROF1='00000000-0000-7000-8000-000000006001'
IDN1='00000000-0000-7000-8000-000000006002'
ASGN1='00000000-0000-7000-8000-000000006003'
adm >/dev/null <<SQL || { echo "FAIL seed PlanningOntology 0053"; exit 1; }
  select public.lung_steward_set_initiative_deliverables(
    'init-1',
    '[{"id":"d1","title":"Doc","status":"open"},{"id":"d2","status":"in_progress"},{"id":"d3","status":"landed"},{"id":"d4","status":"waived"},{"title":"NoStatus"}]'::jsonb
  );
  insert into lung.notification_outbox (project_id, ask_id, channel_kind, payload)
  values
    ('$P1', '$A1', 'phone', '{"to":"+15551234567"}'::jsonb),
    ('$P1', '$A1', 'webrtc', '{"room":"room-1"}'::jsonb);
  insert into lung.agent_profiles (profile_id, tenant_id, scope_type, scope_id, profile_name, default_class)
  values ('$PROF1', '$T1', 'tenant', '$T1', 'steward-default', 'everyday');
  insert into lung.identities (identity_id, tenant_id, slug, display_name, kind_label, profile_id)
  values ('$IDN1', '$T1', 'steward-tenant', 'Tenant Steward', 'portfolio_steward', '$PROF1');
  insert into lung.scope_assignments (assignment_id, tenant_id, scope_type, scope_id, identity_id)
  values ('$ASGN1', '$T1', 'tenant', '$T1', '$IDN1');
  select public.lung_chat_event_append('sess-0053', 1, 1, 'user', '{"text":"hi"}'::jsonb);
  select public.lung_chat_event_append('sess-0053', 2, 1, 'toolCall', '{"name":"read"}'::jsonb);
  select public.lung_chat_event_append('sess-0053', 3, 1, 'turnEnd', '{}'::jsonb);
  select public.lung_chat_event_append('sess-0053', 4, 1, 'refusal', '{"reason":"policy"}'::jsonb);
SQL
chk "PlanningOntology (0053): valid deliverables, phone/webrtc outbox, tenant scope_assignment, and chat_events inserted" "1" "1"

# Negative tests for 0053_planning_ontology_closed_enums constraints & RPCs:
must_fail "N98 initiatives: non-array deliverables refused" "update lung.initiatives set deliverables = '{}'::jsonb where initiative_id = '$I1'"
must_fail "N99 initiatives: non-object deliverable element refused" 'update lung.initiatives set deliverables = '''["bad"]'''::jsonb where initiative_id = ''''"$I1"'''''
must_fail "N100 initiatives: invalid deliverable status refused" 'update lung.initiatives set deliverables = '''[{"title":"X","status":"done"}]'''::jsonb where initiative_id = ''''"$I1"'''''
must_fail "N101 initiatives: non-string deliverable status refused" 'update lung.initiatives set deliverables = '''[{"title":"X","status":123}]'''::jsonb where initiative_id = ''''"$I1"'''''
must_fail "N102 RPC lung_steward_set_initiative_deliverables: invalid status refused fail-closed" 'select public.lung_steward_set_initiative_deliverables('''init-1''', '''[{"title":"X","status":"bogus"}]'''::jsonb)' 
must_fail "N103 notification_outbox: invalid channel_kind refused" "insert into lung.notification_outbox (project_id, ask_id, channel_kind) values ('$P1', '$A1', 'fax')"
must_fail "N104 scope_assignments: invalid scope_type refused" "insert into lung.scope_assignments (assignment_id, tenant_id, scope_type, scope_id, identity_id) values (gen_random_uuid(), '$T1', 'team', '$T1', '$IDN1')"
must_fail "N105 chat_events: invalid kind refused" "insert into lung.chat_events (session_id, seq, turn, kind) values ('sess-0053', 99, 1, 'bogus_kind')"
must_fail "N106 RPC lung_chat_event_append: invalid kind refused fail-closed" "select public.lung_chat_event_append('sess-0053', 100, 1, 'bogus_kind', '{}'::jsonb)"

# KeyResults & next_step parity (0008_key_results + 0020_kr_metrics_and_authoring, matching LungSpec.KeyResults)
chk "KR (0020): metric_definitions and metric_readings tables present" "$(adm -c "select count(*) from information_schema.tables where table_schema='lung' and table_name in ('metric_definitions','metric_readings')")" "2"
chk "KR (0020): 8 builtin metric_definitions seeded" "$(adm -c "select count(*) from lung.metric_definitions where source_kind='builtin'")" "8"

# 1. lung.derive_kr_status (0008) parity with LungSpec.KeyResults.deriveStatus
chk "derive_kr_status(<=, 100, 80) = met" "$(adm -c "select lung.derive_kr_status('<=', 100, 80)")" "met"
chk "derive_kr_status(<=, 100, 115) = on_track" "$(adm -c "select lung.derive_kr_status('<=', 100, 115)")" "on_track"
chk "derive_kr_status(<=, 100, 160) = at_risk" "$(adm -c "select lung.derive_kr_status('<=', 100, 160)")" "at_risk"
chk "derive_kr_status(<=, 100, 250) = red" "$(adm -c "select lung.derive_kr_status('<=', 100, 250)")" "red"
chk "derive_kr_status(<=, 0, 0) = met" "$(adm -c "select lung.derive_kr_status('<=', 0, 0)")" "met"
chk "derive_kr_status(<=, 0, 1) = at_risk" "$(adm -c "select lung.derive_kr_status('<=', 0, 1)")" "at_risk"
chk "derive_kr_status(<=, 0, 2) = red" "$(adm -c "select lung.derive_kr_status('<=', 0, 2)")" "red"
chk "derive_kr_status(>=, 10, 10) = met" "$(adm -c "select lung.derive_kr_status('>=', 10, 10)")" "met"
chk "derive_kr_status(>=, 10, 8) = on_track" "$(adm -c "select lung.derive_kr_status('>=', 10, 8)")" "on_track"
chk "derive_kr_status(>=, 10, 5) = at_risk" "$(adm -c "select lung.derive_kr_status('>=', 10, 5)")" "at_risk"
chk "derive_kr_status(>=, 10, 2) = red" "$(adm -c "select lung.derive_kr_status('>=', 10, 2)")" "red"
chk "derive_kr_status(==, 0, 0) = met" "$(adm -c "select lung.derive_kr_status('==', 0, 0)")" "met"
chk "derive_kr_status(==, 0, 1) = at_risk" "$(adm -c "select lung.derive_kr_status('==', 0, 1)")" "at_risk"
chk "derive_kr_status(==, 0, 2) = red" "$(adm -c "select lung.derive_kr_status('==', 0, 2)")" "red"
chk "derive_kr_status(==, 100, 120) = on_track" "$(adm -c "select lung.derive_kr_status('==', 100, 120)")" "on_track"
chk "derive_kr_status(==, 100, 140) = at_risk" "$(adm -c "select lung.derive_kr_status('==', 100, 140)")" "at_risk"
chk "derive_kr_status(==, 100, 200) = red" "$(adm -c "select lung.derive_kr_status('==', 100, 200)")" "red"

# 2. lung.eval_kr_status (0020) parity
chk "eval_kr_status(80, <=, 100) = met" "$(adm -c "select lung.eval_kr_status(80, '<=', 100)")" "met"
chk "eval_kr_status(150, <=, 100) = at_risk" "$(adm -c "select lung.eval_kr_status(150, '<=', 100)")" "at_risk"
chk "eval_kr_status(151, <=, 100) = red" "$(adm -c "select lung.eval_kr_status(151, '<=', 100)")" "red"
chk "eval_kr_status(10, <=, 0) = red" "$(adm -c "select lung.eval_kr_status(10, '<=', 0)")" "red"
chk "eval_kr_status(8, >=, 10) = on_track" "$(adm -c "select lung.eval_kr_status(8, '>=', 10)")" "on_track"
chk "eval_kr_status(4, >=, 10) = at_risk" "$(adm -c "select lung.eval_kr_status(4, '>=', 10)")" "at_risk"
chk "eval_kr_status(3, >=, 10) = red" "$(adm -c "select lung.eval_kr_status(3, '>=', 10)")" "red"
chk "eval_kr_status(5, ==, 5) = met" "$(adm -c "select lung.eval_kr_status(5, '==', 5)")" "met"
chk "eval_kr_status(6, ==, 5) = red" "$(adm -c "select lung.eval_kr_status(6, '==', 5)")" "red"

# 3. lung.refresh_key_results('pool') live evaluation (builtins + custom metric_readings)
adm -c "
  insert into lung.key_results (goal_id, metric_key, label, comparator, target, unit, priority) values
    ('$G1', 'open_incidents', 'Open incidents', '<=', 0, 'incidents', 0),
    ('$G1', 'open_asks', 'Open asks', '<=', 5, 'asks', 1),
    ('$G1', 'active_telemetry_hosts', 'Active telemetry hosts', '>=', 1, 'hosts', 2),
    ('$G1', 'goal_completion_pm', 'Goal completion', '>=', 500, 'permille', 3),
    ('$G1', 'custom_probe_score', 'Custom probe score', '>=', 100, 'pts', 4);
  insert into lung.metric_readings (project_id, metric_key, value, source)
  values ('$P1', 'custom_probe_score', 80, 'conformance');
" >/dev/null || { echo "FAIL seed key_results"; exit 1; }
chk "lung.refresh_key_results('pool') updates 5 KRs" "$(adm -c "select lung.refresh_key_results('pool')")" "5"
chk "refresh_key_results: open_incidents = 2 / red" "$(adm -c "select current || ':' || status from lung.key_results where goal_id='$G1' and metric_key='open_incidents'")" "2:red"
chk "refresh_key_results: open_asks = 2 / met" "$(adm -c "select current || ':' || status from lung.key_results where goal_id='$G1' and metric_key='open_asks'")" "2:met"
chk "refresh_key_results: active_telemetry_hosts = 1 / met" "$(adm -c "select current || ':' || status from lung.key_results where goal_id='$G1' and metric_key='active_telemetry_hosts'")" "1:met"
chk "refresh_key_results: goal_completion_pm = 0 / red" "$(adm -c "select current || ':' || status from lung.key_results where goal_id='$G1' and metric_key='goal_completion_pm'")" "0:red"
chk "refresh_key_results: custom_probe_score = 80 / on_track" "$(adm -c "select current || ':' || status from lung.key_results where goal_id='$G1' and metric_key='custom_probe_score'")" "80:on_track"

must_fail "N107 key_results: empty metric_key refused" "insert into lung.key_results (goal_id, metric_key, label, comparator, target) values ('$G1', '  ', 'Empty', '<=', 0)"
must_fail "N108 key_results: invalid comparator refused" "insert into lung.key_results (goal_id, metric_key, label, comparator, target) values ('$G1', 'k_bad_cmp', 'Bad', '>', 0)"
must_fail "N109 key_results: negative target refused" "insert into lung.key_results (goal_id, metric_key, label, comparator, target) values ('$G1', 'k_neg_tgt', 'Bad', '<=', -1)"
must_fail "N110 key_results: invalid status refused" "insert into lung.key_results (goal_id, metric_key, label, comparator, target, status) values ('$G1', 'k_bad_st', 'Bad', '<=', 0, 'green')"
must_fail "N111 metric_readings: negative value refused" "insert into lung.metric_readings (project_id, metric_key, value) values ('$P1', 'custom_probe_score', -1)"

# 4. lung.refresh_key_results_and_steps('pool') & next_step parity with LungSpec.KeyResults.deriveNextStep
I_COMP='00000000-0000-7000-8000-000000007001'
I_PAUSED='00000000-0000-7000-8000-000000007002'
I_WD='00000000-0000-7000-8000-000000007003'
I_BLK_ASK='00000000-0000-7000-8000-000000007004'
I_BLK_UP='00000000-0000-7000-8000-000000007005'
I_BLK_NONE='00000000-0000-7000-8000-000000007006'
I_EMPTY='00000000-0000-7000-8000-000000007007'
I_READY='00000000-0000-7000-8000-000000007008'
I_CLAIMED='00000000-0000-7000-8000-000000007009'
I_CLOSE='00000000-0000-7000-8000-000000007010'
I_CANCEL='00000000-0000-7000-8000-000000007011'
I_OPEN_ASK='00000000-0000-7000-8000-000000007012'
adm -c "
  insert into lung.initiatives (initiative_id, project_id, goal_id, slug, title, status, waiting_on_kind, waiting_ask_id) values
    ('$I_COMP',     '$P1', '$G1', 'ini-comp',     'Completed',    'completed',        'none',             null),
    ('$I_PAUSED',   '$P1', '$G1', 'ini-paused',   'Paused',       'paused',           'none',             null),
    ('$I_WD',       '$P1', '$G1', 'ini-wd',       'WaitDecision', 'waiting_decision', 'ask',              '$A1'),
    ('$I_BLK_ASK',  '$P1', '$G1', 'ini-blk-ask',  'BlkAsk',       'blocked',          'ask',              '$A1'),
    ('$I_BLK_UP',   '$P1', '$G1', 'ini-blk-up',   'BlkUpstream',  'blocked',          'upstream_project', null),
    ('$I_BLK_NONE', '$P1', '$G1', 'ini-blk-none', 'BlkNone',      'blocked',          'none',             null),
    ('$I_EMPTY',    '$P1', '$G1', 'ini-empty',    'ActiveEmpty',  'active',           'none',             null),
    ('$I_READY',    '$P1', '$G1', 'ini-ready',    'ActiveReady',  'active',           'none',             null),
    ('$I_CLAIMED',  '$P1', '$G1', 'ini-claimed',  'ActiveClaim',  'active',           'none',             null),
    ('$I_CLOSE',    '$P1', '$G1', 'ini-close',    'ActiveClose',  'active',           'none',             null),
    ('$I_CANCEL',   '$P1', '$G1', 'ini-cancel',   'ActiveCancel', 'active',           'none',             null),
    ('$I_OPEN_ASK', '$P1', '$G1', 'ini-open-ask', 'ActiveAsk',    'active',           'none',             '$A1');
  insert into lung.items (item_id, project_id, initiative_id, slug, title, status) values
    (gen_random_uuid(), '$P1', '$I_READY',   'it-ready-1',   'Ready 1',   'ready'),
    (gen_random_uuid(), '$P1', '$I_CLAIMED', 'it-claimed-1', 'Claimed 1', 'claimed'),
    (gen_random_uuid(), '$P1', '$I_CLOSE',   'it-close-1',   'Close 1',   'landed'),
    (gen_random_uuid(), '$P1', '$I_CLOSE',   'it-close-2',   'Close 2',   'cancelled'),
    (gen_random_uuid(), '$P1', '$I_CANCEL',  'it-cancel-1',  'Cancel 1',  'cancelled');
" >/dev/null || { echo "FAIL seed next_step parity initiatives"; exit 1; }
chk "refresh_key_results_and_steps('pool') updates steps" "$(adm -c "select ((lung.refresh_key_results_and_steps('pool'))->>'steps_updated')::int >= 8")" "t"
chk "next_step parity: completed -> none" "$(adm -c "select next_step from lung.initiatives where initiative_id='$I_COMP'")" "none"
chk "next_step parity: paused -> none" "$(adm -c "select next_step from lung.initiatives where initiative_id='$I_PAUSED'")" "none"
chk "next_step parity: waiting_decision -> wait_for_ask" "$(adm -c "select next_step from lung.initiatives where initiative_id='$I_WD'")" "wait_for_ask"
chk "next_step parity: blocked(ask) -> wait_for_ask" "$(adm -c "select next_step from lung.initiatives where initiative_id='$I_BLK_ASK'")" "wait_for_ask"
chk "next_step parity: blocked(upstream_project) -> wait_for_upstream" "$(adm -c "select next_step from lung.initiatives where initiative_id='$I_BLK_UP'")" "wait_for_upstream"
chk "next_step parity: blocked(none) -> plan_items" "$(adm -c "select next_step from lung.initiatives where initiative_id='$I_BLK_NONE'")" "plan_items"
chk "next_step parity: active(0 items) -> plan_items" "$(adm -c "select next_step from lung.initiatives where initiative_id='$I_EMPTY'")" "plan_items"
chk "next_step parity: active(ready) -> dispatch_ready" "$(adm -c "select next_step from lung.initiatives where initiative_id='$I_READY'")" "dispatch_ready"
chk "next_step parity: active(claimed) -> verify_outcome" "$(adm -c "select next_step from lung.initiatives where initiative_id='$I_CLAIMED'")" "verify_outcome"
chk "next_step parity: active(landed+cancelled) -> close" "$(adm -c "select next_step from lung.initiatives where initiative_id='$I_CLOSE'")" "close"
chk "next_step parity: active(cancelled only) -> plan_items" "$(adm -c "select next_step from lung.initiatives where initiative_id='$I_CANCEL'")" "plan_items"
chk "next_step parity: active(open ask) -> wait_for_ask" "$(adm -c "select next_step from lung.initiatives where initiative_id='$I_OPEN_ASK'")" "wait_for_ask"

AU=$AU_SAVED
echo "plan-conformance: $ok passed, $bad failed"
[ "$bad" = 0 ] && [ "$ok" -gt 0 ]
