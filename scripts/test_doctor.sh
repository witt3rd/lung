#!/usr/bin/env bash
# Offline process-boundary test of `lung-queue doctor [--json]` (LungSpec.Doctor, Lung.PoolQueue):
# - Healthy snapshot (DB reachable, pgroll 0001..0013 done, role grants, pool + inbox_owner queues,
#   host_profiles populated, provider_credentials present, docker_images present/pulled): exits 0, all 7 checks pass.
# - Missing pgroll / missing inbox_owner / missing host_profiles / missing provider_credentials / ungranted role:
#   exits 1 with exact remediation hints.
# - Missing local credentials with DB scope provider => warns on provider_credentials (exit 0).
# - Unreachable DB (exit 2 from psql): exits 3 with db_connectivity failed and remediation hint.
# - Both `--json` and human-readable output, plus usage refusal on bogus flag (exit 2).
export LC_ALL=C
set -euo pipefail
cd "$(dirname "$0")/.."
. .land/tool/lib/ran.sh

Q=$PWD/.lake/build/bin/lung-queue
T=$(mktemp -d "${TMPDIR:-/tmp}/lung-doctor-test.XXXXXX")
trap 'rm -rf -- "$T"' EXIT

fail() { echo "tier1: doctor: $1" >&2; [ ! -f "$T/err" ] || sed 's/^/     | /' "$T/err" >&2; [ ! -f "$T/out" ] || sed 's/^/     > /' "$T/out" >&2; exit 1; }
mkdir -p "$T/bin" "$T/home"

cat > "$T/bin/psql" <<PSQL
#!/bin/sh
cat > "$T/sql.out"
cat "$T/snap.json"
PSQL
chmod +x "$T/bin/psql"

jq -n '{id:"h1", queue:{host:"localhost", port:5432, db:"postgres"}}' > "$T/profile.json"

cat > "$T/bin/docker" <<'DOCKER'
#!/bin/sh
echo "$*" >> "${DOCKER_LOG:-/dev/null}"
case "$1" in
  info) exit 0 ;;
  image)
    img="$3"
    if [ -n "${DOCKER_HAVE:-}" ] && grep -qxF "$img" "${DOCKER_HAVE}"; then
      exit 0
    fi
    exit 1
    ;;
  pull)
    img="$3"
    if [ -n "${DOCKER_FAIL_PULL:-}" ] && [ "$img" = "$DOCKER_FAIL_PULL" ]; then
      exit 1
    fi
    [ -n "${DOCKER_HAVE:-}" ] && printf '%s
' "$img" >> "${DOCKER_HAVE}"
    exit 0
    ;;
esac
exit 1
DOCKER
chmod +x "$T/bin/docker"
: > "$T/docker.have"
cat pool/PGIMAGE pool/PGIMAGE.plain > "$T/docker.have"

runq() { env -i PATH="$T/bin:$PATH" HOME="$T" LUNG_HOME="$T/home" LUNG_HOST_PROFILE="$T/profile.json" LUNG_POOL_PSQL="$T/bin/psql" LUNG_HOST=worker-01 OPENROUTER_API_KEY=x DOCKER_HAVE="$T/docker.have" DOCKER_LOG="$T/docker.log" "$Q" "$@" > "$T/out" 2> "$T/err"; }

# 1. Healthy snapshot => exit 0, all 7 checks pass (JSON + human)
jq -cn '{
  current_user: "h_worker01",
  current_db: "lung",
  pgroll_schema_exists: true,
  applied_migrations: ["0001_plan_init", "0002_host_profiles", "0003_outcome_indexes", "0004_incidents_lineage", "0005_projects", "0006_fractal_scopes", "0007_steward_reports_narrative", "0008_key_results", "0009_scope_rollup_contains", "0010_work_deliverables_unique_sha", "0011_limits_allowances", "0012_identities_profiles", "0013_runs_holds_scoreboard"],
  pending_migrations: [],
  lung_schema_exists: true,
  missing_functions: [],
  ungranted_functions: [],
  pgmq_meta_exists: true,
  existing_queues: ["inbox_owner", "pool"],
  host_profiles_exists: true,
  host_profile_count: 1,
  host_profile_ids: ["worker-01"],
  providers_table_exists: true,
  provider_count: 1,
  provider_creds: [{"credential_source": "scope", "credential_ref": "openrouter-dev-work"}]
}' > "$T/snap.json"

rc=0; runq doctor --json || rc=$?
[ "$rc" = 0 ] && jq -e '.ok == true and .pass_count == 7 and .warn_count == 0 and .fail_count == 0 and (.checks | length) == 7 and (.checks[] | select(.name == "docker_images") | .status == "pass")' "$T/out" >/dev/null && ran_case || fail "healthy doctor --json failed (exit $rc)"
grep -q "has_function_privilege" "$T/sql.out" && grep -q "pgroll.migrations" "$T/sql.out" && grep -q "inbox_owner" "$T/sql.out" && ran_case || fail "doctor probe SQL missing expected catalog checks"

rc=0; runq doctor || rc=$?
[ "$rc" = 0 ] && grep -q '^# Lung Doctor$' "$T/out" && grep -q '^doctor: 7 passed, 0 warnings, 0 failed (ok=true)$' "$T/out" && ran_case || fail "healthy human doctor failed (exit $rc)"

# 2. Missing pgroll, ungranted role, missing inbox_owner, empty host_profiles => exit 1 with exact remediation hints
jq -cn '{
  current_user: "h_unpriv",
  current_db: "lung",
  pgroll_schema_exists: false,
  applied_migrations: [],
  pending_migrations: [],
  lung_schema_exists: true,
  missing_functions: [],
  ungranted_functions: ["lung.send(text,text,jsonb,integer)"],
  pgmq_meta_exists: true,
  existing_queues: ["pool"],
  host_profiles_exists: true,
  host_profile_count: 0,
  host_profile_ids: [],
  providers_table_exists: true,
  provider_count: 0,
  provider_creds: []
}' > "$T/snap.json"

rc=0; runq doctor --json || rc=$?
[ "$rc" = 1 ] && jq -e '
  .ok == false and
  (.checks[] | select(.name == "db_connectivity") | .status == "pass") and
  (.checks[] | select(.name == "pgroll_migrations") | .status == "fail" and (.remediation | contains("pgroll"))) and
  (.checks[] | select(.name == "role_grants") | .status == "fail" and (.remediation | contains("grant lung_host to h_unpriv"))) and
  (.checks[] | select(.name == "required_queues") | .status == "fail" and (.detail | contains("inbox_owner")) and (.remediation | contains("lung-queue open inbox_owner"))) and
  (.checks[] | select(.name == "host_profiles") | .status == "fail" and (.remediation | contains("hosts import"))) and
  (.checks[] | select(.name == "provider_credentials") | .status == "warn" and (.remediation | contains("providers import")))
' "$T/out" >/dev/null && ran_case || fail "broken snapshot doctor --json failed (exit $rc)"

# 3. No local credentials + no DB providers => provider_credentials fails
jq -cn '{
  current_user: "h_worker01",
  current_db: "lung",
  pgroll_schema_exists: true,
  applied_migrations: ["0001_plan_init", "0002_host_profiles", "0003_outcome_indexes", "0004_incidents_lineage", "0005_projects", "0006_fractal_scopes", "0007_steward_reports_narrative", "0008_key_results", "0009_scope_rollup_contains", "0010_work_deliverables_unique_sha", "0011_limits_allowances", "0012_identities_profiles", "0013_runs_holds_scoreboard"],
  pending_migrations: [],
  lung_schema_exists: true,
  missing_functions: [],
  ungranted_functions: [],
  pgmq_meta_exists: true,
  existing_queues: ["inbox_owner", "pool"],
  host_profiles_exists: true,
  host_profile_count: 1,
  host_profile_ids: ["worker-01"],
  providers_table_exists: true,
  provider_count: 0,
  provider_creds: []
}' > "$T/snap.json"

rc=0; env -i PATH="$T/bin:$PATH" HOME="$T" LUNG_HOME="$T/home" LUNG_HOST_PROFILE="$T/profile.json" LUNG_POOL_PSQL="$T/bin/psql" LUNG_HOST=worker-01 "$Q" doctor --json > "$T/out" 2> "$T/err" || rc=$?
[ "$rc" = 1 ] && jq -e '.ok == false and (.checks[] | select(.name == "provider_credentials") | .status == "fail" and (.remediation | contains("providers import")))' "$T/out" >/dev/null && ran_case || fail "missing provider credentials did not fail (exit $rc)"

# 4. Unreachable DB => exit 3 with db_connectivity failed and remediation
printf '#!/bin/sh
cat > /dev/null; echo "connection refused" >&2; exit 2
' > "$T/bin/psql.down"
chmod +x "$T/bin/psql.down"
rc=0; env -i PATH="$T/bin:$PATH" HOME="$T" LUNG_HOME="$T/home" LUNG_HOST_PROFILE="$T/profile.json" LUNG_POOL_PSQL="$T/bin/psql.down" LUNG_HOST=worker-01 "$Q" doctor --json > "$T/out" 2> "$T/err" || rc=$?
[ "$rc" = 3 ] && jq -e '.ok == false and (.checks[] | select(.name == "db_connectivity") | .status == "fail" and (.remediation | contains("lung-queue ping")))' "$T/out" >/dev/null && ran_case || fail "unreachable DB doctor check failed (exit $rc)"

# 5. Missing pinned image triggers self-healing docker pull and passes; failed pull fails docker_images (exit 1)
: > "$T/docker.have"
: > "$T/docker.log"
rc=0; runq doctor --json || rc=$?
[ "$rc" = 0 ] && jq -e '.ok == true and (.checks[] | select(.name == "docker_images") | .status == "pass" and (.detail | contains("pulled missing")))' "$T/out" >/dev/null &&
  grep -q '^pull -q ' "$T/docker.log" && ran_case || fail "doctor self-healing docker pull failed (exit $rc)"

: > "$T/docker.have"
fail_img=$(tr -d '[:space:]' < pool/PGIMAGE.plain)
rc=0; env -i PATH="$T/bin:$PATH" HOME="$T" LUNG_HOME="$T/home" LUNG_HOST_PROFILE="$T/profile.json" LUNG_POOL_PSQL="$T/bin/psql" LUNG_HOST=worker-01 OPENROUTER_API_KEY=x DOCKER_HAVE="$T/docker.have" DOCKER_FAIL_PULL="$fail_img" "$Q" doctor --json > "$T/out" 2> "$T/err" || rc=$?
[ "$rc" = 1 ] && jq -e '.ok == false and (.checks[] | select(.name == "docker_images") | .status == "fail" and (.detail | contains("failed to pull")))' "$T/out" >/dev/null && ran_case || fail "doctor failed docker pull did not fail (exit $rc)"

# 6. Usage refusal on bogus flag => exit 2
rc=0; runq doctor --bogus || rc=$?
[ "$rc" = 2 ] && [ ! -s "$T/out" ] && grep -q 'doctor' "$T/err" && ran_case || fail "bogus flag did not exit 2 (got $rc)"

ran_done test_doctor
