#!/usr/bin/env bash
# Offline process-boundary test of `lung-queue project-init FILE` (LungSpec.ProjectAdmission, LungSpec.ProjectInit):
# - Enforces Problem -> Goals -> Initiatives -> Acyclic Causal Links before touching Postgres.
# - Valid project-init JSON emits transactional idempotent SQL (lung.projects, lung.goals, lung.initiatives) and prints canonical JSON.
# - Refuses empty problem_statement, zero goals, invalid goal metric, orphan initiative, self/cyclic causal link (exit 2, never calls psql).
# - Missing file exits 2 and never calls psql; unreachable store exits 3 with empty stdout.
export LC_ALL=C
set -euo pipefail
cd "$(dirname "$0")/.."
. .land/tool/lib/ran.sh

Q=$PWD/.lake/build/bin/lung-queue
T=$(mktemp -d "${TMPDIR:-/tmp}/lung-project-init-test.XXXXXX")
trap 'rm -rf -- "$T"' EXIT

fail() { echo "tier1: project_init: $1" >&2; [ ! -f "$T/err" ] || sed 's/^/     | /' "$T/err" >&2; exit 1; }
mkdir -p "$T/bin" "$T/home"

cat > "$T/bin/psql" <<PSQL
#!/bin/sh
q=\$(cat); printf '%s\n' "\$q" > "$T/sql.out"
echo "COMMIT"
PSQL
chmod +x "$T/bin/psql"

jq -n '{id:"h1", queue:{host:"x", port:6000, db:"d"}}' > "$T/profile.json"

runq() { env -i PATH="$T/bin:$PATH" HOME="$T" LUNG_HOME="$T/home" LUNG_HOST_PROFILE="$T/profile.json" LUNG_POOL_PSQL="$T/bin/psql" "$Q" "$@" > "$T/out" 2> "$T/err"; }

# 1. Valid project-init JSON (with repo_url + provider_profile)
cat > "$T/valid.json" <<'EOF'
{
  "slug": "alpha",
  "name": "Alpha Project",
  "repo_url": "git@forge.example:org/alpha.git",
  "problem_statement": "Eliminate dropped messages under failover",
  "goals": [
    { "slug": "reliability", "title": "Zero dropped messages", "metric": "drop_rate", "target": 0, "priority": 1, "horizon": "q1" }
  ],
  "initiatives": [
    { "slug": "durable-queue", "goal_slug": "reliability", "title": "Durable queue", "priority": 1 }
  ],
  "causal_links": [
    { "from_id": "durable-queue", "to_id": "reliability", "kind": "unlocks" }
  ],
  "provider_profile": {
    "providers": [
      {
        "ref": "api-1",
        "kind": "openrouter",
        "credential": { "source": "scope", "ref": "alpha-cred" },
        "allowance": { "id": "alpha-usd", "unit": "credits", "grant": { "unlimited": true }, "period": "none", "source": "counted", "overage": "refused", "check": ["claim"] }
      }
    ],
    "models": {
      "fast": [{ "providerRef": "api-1", "model": "m-fast" }],
      "everyday": [{ "providerRef": "api-1", "model": "m-everyday" }],
      "frontier": [{ "providerRef": "api-1", "model": "m-frontier" }],
      "routeDefault": "everyday"
    },
    "limits": { "fusePico": 1000000000000, "wallSeconds": 3600 }
  }
}
EOF

rm -f "$T/sql.out"
rc=0; runq project-init "$T/valid.json" || rc=$?
[ "$rc" = 0 ] && jq -e '.ok == true and .slug == "alpha" and .name == "Alpha Project" and .repo_url == "git@forge.example:org/alpha.git" and .has_provider_profile == true and .orientation.goal_count == 1 and .orientation.initiative_count == 1 and (.orientation.causal_links | length) == 1' "$T/out" >/dev/null && ran_case || fail "valid project-init failed (exit $rc)"
grep -q '^begin;$' "$T/sql.out" && grep -q 'insert into lung.projects' "$T/sql.out" && grep -q 'git@forge.example:org/alpha.git' "$T/sql.out" && grep -q 'insert into lung.goals' "$T/sql.out" && grep -q 'insert into lung.initiatives' "$T/sql.out" && grep -q 'insert into lung.project_providers' "$T/sql.out" && grep -q 'insert into lung.project_model_routes' "$T/sql.out" && grep -q '^commit;$' "$T/sql.out" && ran_case || fail "valid project-init SQL missing transactional upserts"

# 2. Refuses empty problem_statement (exit 2, psql untouched)
jq '.problem_statement = "   "' "$T/valid.json" > "$T/empty_prob.json"
rm -f "$T/sql.out"
rc=0; runq project-init "$T/empty_prob.json" || rc=$?
[ "$rc" = 2 ] && [ ! -s "$T/out" ] && [ ! -e "$T/sql.out" ] && grep -q 'empty problem_statement' "$T/err" && ran_case || fail "empty problem_statement was not refused (exit $rc)"

# 3. Refuses zero goals (exit 2, psql untouched)
jq '.goals = [] | .initiatives = []' "$T/valid.json" > "$T/no_goals.json"
rm -f "$T/sql.out"
rc=0; runq project-init "$T/no_goals.json" || rc=$?
[ "$rc" = 2 ] && [ ! -s "$T/out" ] && [ ! -e "$T/sql.out" ] && grep -q 'at least one goal' "$T/err" && ran_case || fail "zero goals was not refused (exit $rc)"

# 4. Refuses goal without metric (exit 2, psql untouched)
jq '.goals[0].metric = ""' "$T/valid.json" > "$T/no_metric.json"
rm -f "$T/sql.out"
rc=0; runq project-init "$T/no_metric.json" || rc=$?
[ "$rc" = 2 ] && [ ! -s "$T/out" ] && [ ! -e "$T/sql.out" ] && grep -q 'invalid goal' "$T/err" && ran_case || fail "goal without metric was not refused (exit $rc)"

# 5. Refuses orphan initiative (exit 2, psql untouched)
jq '.initiatives[0].goal_slug = "missing-goal"' "$T/valid.json" > "$T/orphan_init.json"
rm -f "$T/sql.out"
rc=0; runq project-init "$T/orphan_init.json" || rc=$?
[ "$rc" = 2 ] && [ ! -s "$T/out" ] && [ ! -e "$T/sql.out" ] && grep -q 'orphan initiative' "$T/err" && ran_case || fail "orphan initiative was not refused (exit $rc)"

# 6. Refuses cyclic causal links (exit 2, psql untouched)
jq '.causal_links = [{"from_id":"a","to_id":"b","kind":"unlocks"},{"from_id":"b","to_id":"a","kind":"rests_on"}]' "$T/valid.json" > "$T/cycle.json"
rm -f "$T/sql.out"
rc=0; runq project-init "$T/cycle.json" || rc=$?
[ "$rc" = 2 ] && [ ! -s "$T/out" ] && [ ! -e "$T/sql.out" ] && grep -q 'causal cycle' "$T/err" && ran_case || fail "causal cycle was not refused (exit $rc)"

# 7. Refuses missing file (exit 2, psql untouched)
rm -f "$T/sql.out"
rc=0; runq project-init "$T/does_not_exist.json" || rc=$?
[ "$rc" = 2 ] && [ ! -s "$T/out" ] && [ ! -e "$T/sql.out" ] && ran_case || fail "missing file did not exit 2 (got $rc)"

# 8. Unreachable store exits 3 with empty stdout
printf '#!/bin/sh\ncat > /dev/null; exit 2\n' > "$T/bin/psql.down"; chmod +x "$T/bin/psql.down"
rc=0; env -i PATH="$T/bin:$PATH" HOME="$T" LUNG_HOME="$T/home" LUNG_HOST_PROFILE="$T/profile.json" LUNG_POOL_PSQL="$T/bin/psql.down" "$Q" project-init "$T/valid.json" > "$T/out" 2> "$T/err" || rc=$?
[ "$rc" = 3 ] && [ ! -s "$T/out" ] && ran_case || fail "unreachable store did not exit 3 with empty stdout (got $rc)"

ran_done test_project_init
