#!/usr/bin/env bash
# Offline scratch-Postgres process-boundary test of DB-only plan waves (I-25):
# 1. `lung-orchestrate` in `directPlanSubmit` mode (`task_kind = "plan_wave"` or `directPlanSubmit = true`):
#    - Skips git commit and `land-direct` (`--validate` / `--push` are never invoked), even when `HEAD` does not move.
#    - Reports `outcome.outcome == "done"` and `landed == "plan_wave"` on done-type outcomes.
#    - Reports `outcome.outcome == "blocked"` and `landed == null` on non-done outcomes without invoking `land-direct`.
# 2. `lung-work` with `task_kind = "plan_wave"` against a real scratch Postgres + pgmq container:
#    - Emits `taskKind == "plan_wave"` in `orch-spec.json`.
#    - Submits the worktree plan JSON directly to `public.lung_steward_submit_plan`, attaches `plan` (`body.plan`)
#      to the worker report, and inserts `lung.items` + `lung.item_deps` + advances `lung.initiatives.next_step`.
#    - Fails closed (`outcome.outcome == "blocked"`, `outcome.kind == "runFailed"`, `landed == null`, no `plan`)
#      on missing plan file, invalid JSON, cyclic DAG rejected by trigger `0048`, and unreachable Postgres.
#    - Skips DB submission when the orchestrator did not land (`landed == null`).
export LC_ALL=C
set -euo pipefail
cd "$(dirname "$0")/.."
. .land/tool/lib/ran.sh

ORCH=$PWD/.lake/build/bin/lung-orchestrate
AGENT=$PWD/.lake/build/bin/lung-agent
WORK=$PWD/.lake/build/bin/lung-work

T=$(mktemp -d "${TMPDIR:-/tmp}/lung-db-only-plan-wave.XXXXXX")
IMG=$(cat pool/PGIMAGE)
IMG_PLAIN=$(cat pool/PGIMAGE.plain)
ID="lung-db-only-plan-wave-$$"
CID=
MOCK_LLM_PID=

cleanup() {
  trap - EXIT INT TERM HUP
  [ -n "$MOCK_LLM_PID" ] && kill "$MOCK_LLM_PID" 2>/dev/null || true
  if [ -n "$CID" ]; then
    docker rm -f -v "$ID" >/dev/null 2>&1 || true
    docker volume rm "$ID-data" >/dev/null 2>&1 || true
  fi
  rm -rf -- "$T"
}
trap cleanup EXIT
trap 'exit 143' INT TERM HUP

fail() {
  echo "tier1: db-only-plan-wave: $1" >&2
  [ ! -f "$T/err" ] || sed 's/^/     | /' "$T/err" >&2
  [ ! -f "$T/out" ] || sed 's/^/     > /' "$T/out" >&2
  exit 1
}

[ -x "$ORCH" ] || fail "missing executable $ORCH"
[ -x "$AGENT" ] || fail "missing executable $AGENT"
[ -x "$WORK" ] || fail "missing executable $WORK"

mkdir -p "$T/bin" "$T/home/runs" "$T/tmp" "$T/state" "$T/scratch" "$T/tool/scripts" "$T/tool/pool"

# --- Part 0: Scratch Postgres container with plan submission and dispatch policy migrations ---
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
  pool/migrations/0056_task_acceptance.json \
  pool/migrations/0058_acceptance_dispatch.json \
  pool/migrations/0078_item_deliverable.json
do
  python3 -c 'import json, sys; print(json.load(open(sys.argv[1]))["operations"][0]["sql"]["up"])' "$m" | \
    docker exec -i "$ID" psql -X -qtA -U postgres -d postgres -v ON_ERROR_STOP=1 >/dev/null || fail "$m failed"
done

PROJ="00000000-0000-7000-8000-000000000001"
GOAL="00000000-0000-7000-8000-000000000101"
INIT_PW="00000000-0000-7000-8000-000000000201"
INIT_CYC="00000000-0000-7000-8000-000000000202"

docker exec -i "$ID" psql -X -qtA -U postgres -d postgres -v ON_ERROR_STOP=1 <<SQL >/dev/null
insert into lung.projects (project_id, slug, name, problem_statement)
values ('$PROJ', 'proj', 'Proj', 'DB-only plan wave test project');
-- Only this disposable planning project has an explicit owner exemption.
insert into lung_acceptance.project_policies(project_id,tenant_id,revision,requirement,owner_id)
values ('$PROJ',gen_random_uuid(),1,'exempt',gen_random_uuid());
insert into lung.project_providers (project_id, provider_ref, provider_kind, priority, credential_source, credential_ref, allowance_id, adapter, version)
values ('$PROJ', 'or-primary', 'openrouter', 0, 'login', 'proj-login', 'proj-usd', '{}'::jsonb, 1);
insert into lung.project_model_routes (project_id, model_class, hop_order, provider_ref, model_id, reasoning, cache_word, is_default, version)
values ('$PROJ', 'everyday', 0, 'or-primary', 'routed/m', '{"low":"low","normal":"normal","high":"high"}'::jsonb, null, true, 1);
insert into lung.goals (goal_id, project_id, slug, title, metric, target, priority)
values ('$GOAL', '$PROJ', 'g-pw', 'Plan Wave', 'done', 100, 1);
insert into lung.initiatives (initiative_id, project_id, goal_id, slug, title, status, next_step, priority, deliverables)
values
  ('$INIT_PW', '$PROJ', '$GOAL', 'init-pw', 'Plan Wave Init', 'active', 'none', 1, '[]'::jsonb),
  ('$INIT_CYC', '$PROJ', '$GOAL', 'init-cyc', 'Cycle Init', 'active', 'none', 2, '[]'::jsonb);
SQL

# --- Part 1: `lung-orchestrate` directPlanSubmit skips git commit and land-direct ---
source scripts/mock-serve.sh
MOCK_LOG="$T/mock_llm.log" mock_serve '{"replies":[{"tool_calls":[{"name":"finish","arguments":{"outcome":"done"}}]}]}'
MOCK_LLM_PID=$srv

mkdir -p "$T/seed_done_home" "$T/seed_done_work" "$T/seed_done_state"
env LUNG_HOME="$T/seed_done_home" LUNG_BASE_URL="http://127.0.0.1:$port/v1" LUNG_MODEL=mock LUNG_API_KEY=x LUNG_CALLS_PER_HOUR=1000 \
  LUNG_JOURNAL="$T/seed_done.journal" LUNG_WORKDIR="$T/seed_done_work" LUNG_PY_STATE="$T/seed_done_state" \
  timeout 30 "$AGENT" "Seed done journal." > "$T/seed_done.out" 2>&1 || fail "seed done lung-agent failed: $(cat "$T/seed_done.out")"
kill "$MOCK_LLM_PID" 2>/dev/null || true
MOCK_LLM_PID=

MOCK_LOG="$T/mock_llm_blk.log" mock_serve '{"replies":[{"tool_calls":[{"name":"finish","arguments":{"outcome":"blocked","kind":"runFailed","reason":"planner failed"}}]}]}'
MOCK_LLM_PID=$srv

mkdir -p "$T/seed_blk_home" "$T/seed_blk_work" "$T/seed_blk_state"
env LUNG_HOME="$T/seed_blk_home" LUNG_BASE_URL="http://127.0.0.1:$port/v1" LUNG_MODEL=mock LUNG_API_KEY=x LUNG_CALLS_PER_HOUR=1000 \
  LUNG_JOURNAL="$T/seed_blk.journal" LUNG_WORKDIR="$T/seed_blk_work" LUNG_PY_STATE="$T/seed_blk_state" \
  timeout 30 "$AGENT" "Seed blocked journal." > "$T/seed_blk.out" 2>&1 || fail "seed blocked lung-agent failed: $(cat "$T/seed_blk.out")"
kill "$MOCK_LLM_PID" 2>/dev/null || true
MOCK_LLM_PID=

git init -q -b main "$T/orch_work"
(
  cd "$T/orch_work"
  git config user.email "test@example.invalid"
  git config user.name "test"
  echo "init" > README.md
  git add README.md
  git commit -qm "init"
)
HEAD_BEFORE=$(git -C "$T/orch_work" rev-parse HEAD)

cat > "$T/bin/fake-orch-agent" <<'AGENT'
#!/usr/bin/env bash
set -euo pipefail
j="${LUNG_TEST_JOURNAL:?}"
h="${LUNG_TEST_HOME:?}"
seed_prefix="${LUNG_TEST_SEED_PREFIX:?}"
seed_home="${LUNG_TEST_SEED_HOME:?}"
mkdir -p "$(dirname "$j")" "$h"
cp "${seed_prefix}.journal" "$j"
cp "${seed_prefix}.journal.sig" "$j.sig"
cp "${seed_home}/journal.key" "$h/journal.key"
# Intentionally make NO git commit in $LUNG_TEST_WORKDIR
AGENT
chmod +x "$T/bin/fake-orch-agent"

cat > "$T/bin/fake-lander" <<'LANDER'
#!/usr/bin/env bash
set -euo pipefail
printf '%s\n' "$*" >> "${LUNG_TEST_STATE_DIR:?}/orch_lander.log"
echo "land-direct must not be called in directPlanSubmit mode" >&2
exit 99
LANDER
chmod +x "$T/bin/fake-lander"

write_orch_spec() {
  local case_id="$1"
  local extra_json="$2"
  local seed_prefix="$3"
  local seed_home="$4"
  local scratch="$T/scratch/$case_id"
  mkdir -p "$scratch"
  jq -cn \
    --arg workdir "$T/orch_work" \
    --arg journal "$scratch/agent.journal" \
    --arg scratch "$scratch" \
    --arg taskId "task-$case_id" \
    --arg agent "$T/bin/fake-orch-agent" \
    --arg lander "$T/bin/fake-lander" \
    --arg sp "$seed_prefix" \
    --arg sh "$seed_home" \
    --argjson extra "$extra_json" \
    '({
      fuse: 5000000000000,
      reviewers: [],
      deadlineMs: null,
      workdir: $workdir,
      journal: $journal,
      scratch: $scratch,
      taskId: $taskId,
      prompt: "plan wave",
      lander: [$lander],
      agent: {
        command: [$agent],
        cwd: $workdir,
        session: false,
        env: {
          LUNG_TEST_JOURNAL: $journal,
          LUNG_TEST_HOME: ($scratch + "/home"),
          LUNG_TEST_SEED_PREFIX: $sp,
          LUNG_TEST_SEED_HOME: $sh
        }
      }
    } + $extra)' > "$T/spec-$case_id.json"
}

# 1a. task_kind = "plan_wave" skips git commit and land-direct, lands as "plan_wave"
: > "$T/state/orch_lander.log"
write_orch_spec "pw-taskkind" '{"task_kind":"plan_wave"}' "$T/seed_done" "$T/seed_done_home"
rc=0; LUNG_TEST_STATE_DIR="$T/state" "$ORCH" "$T/spec-pw-taskkind.json" > "$T/out" 2> "$T/err" || rc=$?
[ "$rc" = 0 ] && jq -e '.outcome.outcome == "done" and .landed == "plan_wave"' "$T/out" >/dev/null && \
  [ ! -s "$T/state/orch_lander.log" ] && \
  [ "$(git -C "$T/orch_work" rev-parse HEAD)" = "$HEAD_BEFORE" ] && ran_case || \
  fail "lung-orchestrate task_kind=plan_wave failed: rc=$rc out=$(cat "$T/out") lander=$(cat "$T/state/orch_lander.log")"

# 1b. directPlanSubmit = true skips git commit and land-direct, lands as "plan_wave"
: > "$T/state/orch_lander.log"
write_orch_spec "pw-flag" '{"directPlanSubmit":true}' "$T/seed_done" "$T/seed_done_home"
rc=0; LUNG_TEST_STATE_DIR="$T/state" "$ORCH" "$T/spec-pw-flag.json" > "$T/out" 2> "$T/err" || rc=$?
[ "$rc" = 0 ] && jq -e '.outcome.outcome == "done" and .landed == "plan_wave"' "$T/out" >/dev/null && \
  [ ! -s "$T/state/orch_lander.log" ] && \
  [ "$(git -C "$T/orch_work" rev-parse HEAD)" = "$HEAD_BEFORE" ] && ran_case || \
  fail "lung-orchestrate directPlanSubmit=true failed: rc=$rc out=$(cat "$T/out") lander=$(cat "$T/state/orch_lander.log")"

# 1c. non-done outcome in plan_wave mode reports blocked with landed=null and skips land-direct
: > "$T/state/orch_lander.log"
write_orch_spec "pw-blocked" '{"task_kind":"plan_wave"}' "$T/seed_blk" "$T/seed_blk_home"
rc=0; LUNG_TEST_STATE_DIR="$T/state" "$ORCH" "$T/spec-pw-blocked.json" > "$T/out" 2> "$T/err" || rc=$?
[ "$rc" = 0 ] && jq -e '.outcome.outcome == "blocked" and .landed == null' "$T/out" >/dev/null && \
  [ ! -s "$T/state/orch_lander.log" ] && ran_case || \
  fail "lung-orchestrate blocked plan_wave failed: rc=$rc out=$(cat "$T/out") lander=$(cat "$T/state/orch_lander.log")"

# --- Part 2: `lung-work` submits plan_wave to scratch Postgres, attaches body.plan, and fails closed ---
git init -q --bare -b main "$T/origin.git"
git clone -q "$T/origin.git" "$T/clone" 2>/dev/null
( cd "$T/clone" && git config user.email t@t && git config user.name t && echo hi > README && git add -A && git commit -qm init && git push -q origin HEAD:main )
printf '#!/bin/sh\nexit 0\n' > "$T/tool/scripts/task"; chmod +x "$T/tool/scripts/task"
printf '#!/bin/sh\nwhile [ "$1" != -- ]; do shift; done; shift; exec "$@"\n' > "$T/bin/doppler"
printf '#!/bin/sh\n[ "$1" = route ] || exit 3\necho "{\\"class\\":\\"everyday\\",\\"level\\":\\"normal\\",\\"model\\":\\"routed/m\\",\\"reasoning\\":\\"low\\",\\"classSource\\":\\"router\\",\\"levelSource\\":\\"router\\"}"\n' > "$T/bin/lung-agent"

cat > "$T/bin/psql" <<PSQL
#!/bin/sh
if [ -f "$T/pg_down_on_submit" ]; then
  q=\$(cat)
  case "\$q" in
    *lung_steward_submit_plan*) exit 2 ;;
  esac
  printf '%s\n' "\$q" | exec docker exec -i "$ID" psql -U postgres -d postgres "\$@"
fi
exec docker exec -i "$ID" psql -U postgres -d postgres "\$@"
PSQL

cat > "$T/bin/lung-orchestrate" <<'ORCHSTUB'
#!/usr/bin/env bash
set -euo pipefail
spec="$1"
wd=$(jq -r .workdir "$spec")
tid=$(jq -r .taskId "$spec")
if [ -n "${ORCH_NOT_LANDED:-}" ]; then
  echo '{"outcome":{"outcome":"blocked","kind":"fuse","reason":"budget"},"landed":null,"calls":1,"promptTokens":10,"cachedTokens":0,"spent":100,"rounds":1}'
  exit 0
fi
if [ -n "${PLAN_JSON:-}" ]; then
  mkdir -p "$wd/docs/plans"
  printf '%s\n' "$PLAN_JSON" > "$wd/docs/plans/${tid}.json"
fi
echo '{"outcome":{"outcome":"done"},"landed":"plan_wave","calls":1,"promptTokens":10,"cachedTokens":0,"spent":42,"rounds":1}'
ORCHSTUB
chmod +x "$T/bin/doppler" "$T/bin/psql" "$T/bin/lung-agent" "$T/bin/lung-orchestrate"

jq -n --arg tool "$T/tool" --arg clone "$T/clone" --arg lb "$T/bin/lung-agent" --arg oauth "$T/oauth" \
  '{id:"t1", model:"base/m", lung_bin:$lb, calls_per_hour:60, verify_rounds:6, orchestrate_fuse_usd:"2", route:1, sessions:1, orchestrate:1,
    queue:{host:"localhost", port:5432, db:"postgres"},
    credentials:{"proj-login":{project:"proj", login:{store:$oauth}}},
    repos:{lung:$tool, proj:$clone}}' > "$T/home/host.json"

claim_pw() {
  local id="$1" init_id="$2" init_slug="$3"
  jq -nc --arg id "$id" --arg proj "$PROJ" --arg iid "$init_id" --arg islug "$init_slug" \
    '{claimed:$id, msg:1, gen:1, body:{id:$id, project:"proj", project_id:$proj, item_id:$iid, initiative:$islug, task_kind:"plan_wave", intent:"plan wave", done_when:"plan submitted"}}' \
    > "$T/claim.$id.json"
}

run_work() {
  local id="$1"; shift
  mkdir -p "$T/home/runs/$id"
  rm -f "$T/report.$id.json"
  env -i PATH="$T/bin:$PATH" HOME="$T" TMPDIR="$T/tmp" LUNG_HOME="$T/home" LUNG_HOST_PROFILE="$T/home/host.json" \
    LUNG_POOL_PSQL="$T/bin/psql" LUNG_CLAIM_FROM="$T/claim.$id.json" LUNG_REPORT_FILE="$T/report.$id.json" \
    LUNG_KEEP_RUN="$T/kept" "$@" "$WORK" run > "$T/out.$id" 2>&1
}

# 2a. Happy path: submits to public.lung_steward_submit_plan, attaches body.plan, inserts items+deps, advances next_step
docker exec "$ID" psql -U postgres -d postgres -qtAc "update lung.initiatives set deliverables='[{\"id\":\"output\",\"status\":\"open\",\"done_when\":\"Return ready.\"}]' where initiative_id='$INIT_PW';"
PLAN_OK=$(jq -cn --arg iid "$INIT_PW" --arg pid "$PROJ" \
  '{initiative_id:$iid, initiative_slug:"init-pw", project_id:$pid, items:[{slug:"pw-a",title:"PW A",deliverable_id:"output",files:["a.lean"],deps:[],priority:1},{slug:"pw-b",title:"PW B",files:["b.lean"],deps:["pw-a"],priority:2}]}')
claim_pw "plan-pw-0" "$INIT_PW" "init-pw"
run_work "plan-pw-0" PLAN_JSON="$PLAN_OK" && ran_case || fail "lung-work plan_wave happy path failed: $(cat "$T/out.plan-pw-0")"

[ "$(jq -r .taskKind "$T/kept/plan-pw-0/orch-spec.json")" = "plan_wave" ] && \
  grep -q 'submitted 2 item(s) (2 inserted, 1 deps) to public.lung_steward_submit_plan' "$T/out.plan-pw-0" && \
  jq -e '.outcome.outcome == "done" and .landed == "plan_wave" and (.plan.items | length == 2) and .plan.items[0].slug == "pw-a"' "$T/report.plan-pw-0.json" >/dev/null && \
  ran_case || fail "happy path report or orch-spec mismatch: $(cat "$T/report.plan-pw-0.json") $(cat "$T/out.plan-pw-0")"

pw_items=$(docker exec "$ID" psql -U postgres -d postgres -qtAc "select count(*) from lung.items where initiative_id = '$INIT_PW' and status = 'ready';")
pw_deps=$(docker exec "$ID" psql -U postgres -d postgres -qtAc "select count(*) from lung.item_deps d join lung.items i on i.item_id = d.item_id join lung.items dep on dep.item_id = d.depends_on_item_id where d.project_id = '$PROJ' and i.slug = 'pw-b' and dep.slug = 'pw-a';")
targets=$(docker exec "$ID" psql -U postgres -d postgres -qtAc "select slug,deliverable_id from lung.items where initiative_id = '$INIT_PW' order by slug;")
[ "$targets" = $'pw-a|output\npw-b|' ] || fail "worker changed assignment targets: $targets"
pw_step=$(docker exec "$ID" psql -U postgres -d postgres -qtAc "select next_step from lung.initiatives where initiative_id = '$INIT_PW';")
[ "$pw_items" = "2" ] && [ "$pw_deps" = "1" ] && [ "$pw_step" = "dispatch_ready" ] && ran_case || \
  fail "DB state mismatch after plan_wave: items=$pw_items deps=$pw_deps step=$pw_step"

# 2b. Missing plan file fails closed (blocked/runFailed, landed=null, no body.plan)
claim_pw "plan-miss-0" "$INIT_PW" "init-pw"
run_work "plan-miss-0" && ran_case || fail "lung-work missing plan failed unexpectedly: $(cat "$T/out.plan-miss-0")"
jq -e '.outcome.outcome == "blocked" and .outcome.kind == "runFailed" and (.outcome.reason | contains("missing plan file")) and .landed == null and .plan == null' "$T/report.plan-miss-0.json" >/dev/null && \
  grep -q 'direct-DB submit failed closed' "$T/out.plan-miss-0" && ran_case || \
  fail "missing plan did not fail closed: $(cat "$T/report.plan-miss-0.json")"

# 2c. Invalid JSON plan fails closed (blocked/runFailed, landed=null, no body.plan)
claim_pw "plan-badjson-0" "$INIT_PW" "init-pw"
run_work "plan-badjson-0" PLAN_JSON="{not valid json" && ran_case || fail "lung-work bad json failed unexpectedly: $(cat "$T/out.plan-badjson-0")"
jq -e '.outcome.outcome == "blocked" and .outcome.kind == "runFailed" and (.outcome.reason | contains("invalid JSON")) and .landed == null and .plan == null' "$T/report.plan-badjson-0.json" >/dev/null && \
  ran_case || fail "bad json plan did not fail closed: $(cat "$T/report.plan-badjson-0.json")"

# 2d. Cyclic DAG rejected by Postgres trigger 0048 fails closed (no rows committed)
PLAN_CYC=$(jq -cn --arg iid "$INIT_CYC" --arg pid "$PROJ" \
  '{initiative_id:$iid, initiative_slug:"init-cyc", project_id:$pid, items:[{slug:"cyc-a",title:"Cyc A",deps:["cyc-b"]},{slug:"cyc-b",title:"Cyc B",deps:["cyc-a"]}]}')
claim_pw "plan-cyc-0" "$INIT_CYC" "init-cyc"
run_work "plan-cyc-0" PLAN_JSON="$PLAN_CYC" && ran_case || fail "lung-work cycle failed unexpectedly: $(cat "$T/out.plan-cyc-0")"
cyc_cnt=$(docker exec "$ID" psql -U postgres -d postgres -qtAc "select count(*) from lung.items where initiative_id = '$INIT_CYC';")
jq -e '.outcome.outcome == "blocked" and .outcome.kind == "runFailed" and (.outcome.reason | contains("plan_wave DB submit failed")) and .landed == null and .plan == null' "$T/report.plan-cyc-0.json" >/dev/null && \
  [ "$cyc_cnt" = "0" ] && ran_case || \
  fail "cyclic plan did not fail closed or left rows: cnt=$cyc_cnt report=$(cat "$T/report.plan-cyc-0.json")"

# 2e. Unreachable Postgres during plan_wave submit fails closed
touch "$T/pg_down_on_submit"
claim_pw "plan-pgdown-0" "$INIT_PW" "init-pw"
run_work "plan-pgdown-0" PLAN_JSON="$PLAN_OK" && ran_case || fail "lung-work pgdown failed unexpectedly: $(cat "$T/out.plan-pgdown-0")"
rm -f "$T/pg_down_on_submit"
jq -e '.outcome.outcome == "blocked" and .outcome.kind == "runFailed" and (.outcome.reason | contains("plan_wave DB submit failed")) and .landed == null and .plan == null' "$T/report.plan-pgdown-0.json" >/dev/null && \
  ran_case || fail "unreachable Postgres did not fail closed: $(cat "$T/report.plan-pgdown-0.json")"

# 2f. Orchestrator did not land -> skips DB submission and preserves report
claim_pw "plan-notland-0" "$INIT_CYC" "init-cyc"
run_work "plan-notland-0" ORCH_NOT_LANDED=1 && ran_case || fail "lung-work not-landed failed unexpectedly: $(cat "$T/out.plan-notland-0")"
notland_cnt=$(docker exec "$ID" psql -U postgres -d postgres -qtAc "select count(*) from lung.items where initiative_id = '$INIT_CYC';")
jq -e '.outcome.outcome == "blocked" and .outcome.kind == "fuse" and .landed == null and .plan == null' "$T/report.plan-notland-0.json" >/dev/null && \
  [ "$notland_cnt" = "0" ] && ran_case || \
  fail "not-landed plan_wave did not preserve report or touched DB: cnt=$notland_cnt report=$(cat "$T/report.plan-notland-0.json")"

ran_done test_db_only_plan_wave
