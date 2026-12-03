#!/usr/bin/env bash
# Offline process-boundary test of `Lung.OnboardMain` `preflight`, `apply`, and `deactivate`
# (`Lung.Onboard`, `LungSpec.ServiceDecl`):
# 1. `preflight` (JSON and human): runs read-only `select 1;` + migration check, prints deterministic
#    keys/wake_key/migrations/sql without writing to the DB.
# 2. `apply` (additive, `--dry-run`, idempotent re-run): `--dry-run` returns `applied_sql=false` and
#    skips the write query; live `apply` executes the transactional upsert (`begin;...commit;`) and is
#    idempotent on re-run.
# 3. `apply` with non-additive migration: refused (exit 2, zero DB writes) by default, and allowed
#    with `--allow-non-additive` (`has_floor_cards=true`, `requires_owner_card=true`).
# 4. `deactivate` (`--dry-run` and live): soft-archives project, disables assignment, and records hold.
# 5. Fail-closed errors (exit 2, zero DB writes): inline secret in `service.json`, `operational_no_repo`
#    with `repository`, out-of-order migrations, checksum mismatch vs applied migrations, missing `--profile`.
export LC_ALL=C
set -euo pipefail
cd "$(dirname "$0")/.."
. .land/tool/lib/ran.sh

T=$(mktemp -d "${TMPDIR:-/tmp}/lung-onboard-test.XXXXXX")
cleanup() {
  rm -rf -- "$T"
}
trap cleanup EXIT

fail() {
  echo "tier1: onboard: $1" >&2
  [ ! -f "$T/err" ] || sed 's/^/     | /' "$T/err" >&2
  [ ! -f "$T/out" ] || sed 's/^/     > /' "$T/out" >&2
  exit 1
}

mkdir -p "$T/bin" "$T/state" "$T/migs_add" "$T/migs_nonadd" "$T/migs_badorder"

# Build Lung.OnboardExe and link a temporary `lung-onboard` binary (unwired in lakefile.lean)
lake build Lung.OnboardExe:c.o.export > "$T/build.out" 2> "$T/err" || { cat "$T/build.out" >&2; fail "lake build Lung.OnboardExe:c.o.export failed"; }
python3 - "$PWD" .lake/build/bin/lung-check.rsp "$PWD/.lake/build/ir/Lung/OnboardExe.c.o.export" "$T/link2.rsp" <<'PY'
import re, sys
pwd, rsp_path, exe_obj, out_path = sys.argv[1:]
out = [f'"{exe_obj}"']
for line in open(rsp_path):
    s = line.rstrip('\n')
    if '/Lung/Check.c.o' in s:
        continue
    s = re.sub(r'^"[^"]+?(/(\.lake|vendor)/)', f'"{pwd}\\1', s)
    out.append(s)
with open(out_path, 'w') as f:
    f.write('\n'.join(out) + '\n')
PY
leanc -Wl,--allow-multiple-definition -o "$T/lung-onboard" @"$T/link2.rsp" > "$T/link.out" 2> "$T/err" || { cat "$T/link.out" >&2; fail "leanc link of lung-onboard failed"; }

# Fake psql recording every SQL stdin invocation and returning configurable pgroll.migrations JSON
cat > "$T/bin/psql" <<'PSQL'
#!/usr/bin/env bash
set -euo pipefail
state="${LUNG_TEST_STATE_DIR:?}"
sql=$(cat)
printf '%s\n---END_SQL---\n' "$sql" >> "$state/psql.log"
if [ -f "$state/pg_down" ]; then
  echo "psql: error: connection refused" >&2
  exit 2
fi
if printf '%s' "$sql" | grep -q "pgroll\.migrations"; then
  if [ -f "$state/applied.json" ]; then
    cat "$state/applied.json"
  else
    echo "[]"
  fi
  exit 0
fi
if printf '%s' "$sql" | grep -q "^select 1;$"; then
  echo "1"
  exit 0
fi
if printf '%s' "$sql" | grep -q "^begin;"; then
  printf '%s\n---END_WRITE---\n' "$sql" >> "$state/writes.log"
  exit 0
fi
exit 0
PSQL
chmod +x "$T/bin/psql"

# Host profile pointing to fake psql via LUNG_POOL_PSQL
cat > "$T/host.json" <<'JSON'
{
  "id": "test-host",
  "queue": {
    "host": "127.0.0.1",
    "port": 5432,
    "db": "lung_test",
    "user": "lung_tester",
    "sslmode": "require"
  }
}
JSON

write_service() {
  local out="$1" kind="$2" scope_ref="$3" include_repo="$4"
  jq -cn \
    --arg kind "$kind" \
    --arg scope "$scope_ref" \
    --argjson inc "$include_repo" \
    '{
      version: 1,
      tenant: "acme",
      organisation: "acme-org",
      portfolio: "core",
      project: ({
        slug: "demo-svc",
        name: "Demo Service",
        kind: $kind
      } + (if $inc then {
        repository: {
          url: "https://example.invalid/acme/demo-svc.git",
          default_branch: "main",
          areas: ["spec", "impl"],
          gate_command: "scripts/tier1.sh",
          lander_mode: "land_direct"
        }
      } else {} end)),
      charter: {
        owner_principal: "owner@example.invalid",
        budget: { amount_pico: 1000000000000, window_s: 86400 },
        stall_window_s: 3600,
        limits: { fuse_pico: 500000000000, wall_seconds: 1800 },
        autonomy_cap: 2,
        silence_default: "wait"
      },
      provider: {
        providers: [
          {
            ref: "or-main",
            kind: "openrouter",
            credential: { source: "broker", ref: "OR_CRED_REF" },
            allowance: {
              id: "or-allow-1",
              unit: "money(USD)",
              grant: { entitlement: 1000 },
              period: "resetAt",
              source: "reported",
              overage: "refused",
              floor: 0,
              check: ["claim", "call"]
            }
          }
        ],
        models: {
          fast: [{ providerRef: "or-main", model: "model-fast" }],
          everyday: [{ providerRef: "or-main", model: "model-everyday" }],
          frontier: [{ providerRef: "or-main", model: "model-frontier" }],
          routeDefault: "everyday"
        }
      },
      secrets: {
        runtime_store: "doppler",
        scope_ref: $scope,
        provisioning_holder: "owner"
      },
      steward: {
        identity: "demo-steward",
        profile: "steward",
        orientation_ref: "AGENTS.md",
        memory_banks: {
          class_prefix: "class",
          domain_prefix: "domain",
          identity_bank: "demo-bank"
        },
        cadence_delay_s: 300
      },
      execution: {
        pool_kind: "cloud_container",
        pool_ref: "pool-default",
        telemetry_tenant: "acme",
        evidence_prefix: "ev/demo"
      }
    }' > "$out"
}

write_service "$T/svc_forge.json" "software_forge" "doppler-demo-scope" true
write_service "$T/svc_norepo.json" "operational_no_repo" "doppler-demo-scope" false

# Additive migration fixture
cat > "$T/migs_add/0001_init.json" <<'JSON'
{"name": "0001_init", "additive": true, "operations": []}
JSON
cat > "$T/migs_add/0002_idx.json" <<'JSON'
{"name": "0002_idx", "additive": true, "operations": []}
JSON

# Non-additive migration fixture
cp "$T/migs_add/0001_init.json" "$T/migs_nonadd/0001_init.json"
cat > "$T/migs_nonadd/0002_drop_col.json" <<'JSON'
{"name": "0002_drop_col", "additive": false, "operations": []}
JSON

# Out-of-order migration fixture (duplicate version 1)
cp "$T/migs_add/0001_init.json" "$T/migs_badorder/0001_init.json"
cat > "$T/migs_badorder/0001_dup.json" <<'JSON'
{"name": "0001_dup", "additive": true, "operations": []}
JSON

run_onboard() {
  env \
    LUNG_TEST_STATE_DIR="$T/state" \
    LUNG_POOL_PSQL="$T/bin/psql" \
    "$T/lung-onboard" "$@" > "$T/out" 2> "$T/err"
}

reset_logs() {
  : > "$T/state/psql.log"
  : > "$T/state/writes.log"
  rm -f "$T/state/applied.json" "$T/state/pg_down"
}

# 1. preflight --json and human output (no writes)
reset_logs
rc=0; run_onboard preflight "$T/svc_forge.json" --migrations "$T/migs_add" --profile "$T/host.json" --json || rc=$?
[ "$rc" = 0 ] &&
  jq -e '.keys.wake_key == "onboard:demo-svc:v1" and (.keys.project_id | length) == 36 and (.migrations | length) == 2 and ([.migrations[] | .kind == "additive" and .requires_owner_card == false] | all) and (.sql | startswith("begin;"))' "$T/out" >/dev/null &&
  [ ! -s "$T/state/writes.log" ] &&
  ran_case || fail "preflight --json failed (exit $rc)"

rc=0; run_onboard preflight "$T/svc_norepo.json" --profile "$T/host.json" || rc=$?
[ "$rc" = 0 ] &&
  grep -q '^preflight: ok (project_id=.*, migrations=0, wake_key=onboard:demo-svc:v1)$' "$T/out" &&
  [ ! -s "$T/state/writes.log" ] &&
  ran_case || fail "preflight human (operational_no_repo) failed (exit $rc)"

# 2. apply --dry-run -> applied_sql=false, zero writes
reset_logs
rc=0; run_onboard apply "$T/svc_forge.json" --migrations "$T/migs_add" --dry-run --profile "$T/host.json" --json || rc=$?
[ "$rc" = 0 ] &&
  jq -e '.applied_sql == false and .has_floor_cards == false and (.plan.migrations | length) == 2' "$T/out" >/dev/null &&
  [ ! -s "$T/state/writes.log" ] &&
  ran_case || fail "apply --dry-run failed (exit $rc)"

# 3. apply live + idempotent re-run (with 0001+0002 recorded as applied)
reset_logs
rc=0; run_onboard apply "$T/svc_forge.json" --migrations "$T/migs_add" --profile "$T/host.json" --json || rc=$?
[ "$rc" = 0 ] &&
  jq -e '.applied_sql == true and .has_floor_cards == false and (.plan.migrations | length) == 2' "$T/out" >/dev/null &&
  grep -q "insert into lung.tenants" "$T/state/writes.log" &&
  grep -q "insert into lung.steward_wakes" "$T/state/writes.log" &&
  ran_case || fail "apply live failed (exit $rc)"

first_sql=$(jq -r '.plan.sql' "$T/out")
cat > "$T/state/applied.json" <<'JSON'
[{"name": "0001_init"}, {"name": "0002_idx"}]
JSON
rc=0; run_onboard apply "$T/svc_forge.json" --migrations "$T/migs_add" --profile "$T/host.json" --json || rc=$?
second_sql=$(jq -r '.plan.sql' "$T/out")
[ "$rc" = 0 ] &&
  jq -e '.applied_sql == true and (.plan.migrations | length) == 0' "$T/out" >/dev/null &&
  [ "$first_sql" = "$second_sql" ] &&
  ran_case || fail "idempotent re-run failed (exit $rc)"

# 4. non-additive migration: refused by default (zero writes), allowed with --allow-non-additive
reset_logs
rc=0; run_onboard apply "$T/svc_forge.json" --migrations "$T/migs_nonadd" --profile "$T/host.json" --json || rc=$?
[ "$rc" = 2 ] &&
  [ ! -s "$T/state/writes.log" ] &&
  grep -q 'non-additive migration requires owner card' "$T/err" &&
  ran_case || fail "non-additive without --allow-non-additive was not refused (exit $rc)"

rc=0; run_onboard apply "$T/svc_forge.json" --migrations "$T/migs_nonadd" --allow-non-additive --profile "$T/host.json" --json || rc=$?
[ "$rc" = 0 ] &&
  jq -e '.applied_sql == true and .has_floor_cards == true and .plan.migrations[1].kind == "floor_unrecoverable" and .plan.migrations[1].requires_owner_card == true' "$T/out" >/dev/null &&
  [ -s "$T/state/writes.log" ] &&
  ran_case || fail "non-additive with --allow-non-additive failed (exit $rc)"

# 5. deactivate (--dry-run and live)
reset_logs
rc=0; run_onboard deactivate demo-svc --dry-run --profile "$T/host.json" --json || rc=$?
[ "$rc" = 0 ] &&
  jq -e '.project_slug == "demo-svc" and .dry_run == true and (.sql | contains("archived"))' "$T/out" >/dev/null &&
  [ ! -s "$T/state/writes.log" ] &&
  ran_case || fail "deactivate --dry-run failed (exit $rc)"

rc=0; run_onboard deactivate demo-svc --profile "$T/host.json" || rc=$?
[ "$rc" = 0 ] &&
  grep -q '^deactivate: deactivated (demo-svc)$' "$T/out" &&
  grep -q "update lung.projects set status = 'archived'" "$T/state/writes.log" &&
  grep -q "insert into lung.holds" "$T/state/writes.log" &&
  ran_case || fail "deactivate live failed (exit $rc)"

# 6. Fail-closed cases (exit 2, zero DB writes)
# 6a. Inline secret in service.json
reset_logs
write_service "$T/svc_secret.json" "operational_no_repo" "sk-live-secret-token" false
rc=0; run_onboard preflight "$T/svc_secret.json" --profile "$T/host.json" || rc=$?
[ "$rc" = 2 ] && [ ! -s "$T/state/psql.log" ] && grep -q 'inline secret value refused' "$T/err" &&
  ran_case || fail "inline secret was not refused pre-flight (exit $rc)"

# 6b. operational_no_repo with repository
reset_logs
write_service "$T/svc_bad_norepo.json" "operational_no_repo" "doppler-demo-scope" true
rc=0; run_onboard apply "$T/svc_bad_norepo.json" --profile "$T/host.json" || rc=$?
[ "$rc" = 2 ] && [ ! -s "$T/state/psql.log" ] && grep -q 'project.repository is forbidden' "$T/err" &&
  ran_case || fail "operational_no_repo with repository was not refused (exit $rc)"

# 6c. Out-of-order migrations
reset_logs
rc=0; run_onboard preflight "$T/svc_forge.json" --migrations "$T/migs_badorder" --profile "$T/host.json" || rc=$?
[ "$rc" = 2 ] && [ ! -s "$T/state/writes.log" ] && grep -q 'migration versions out of order' "$T/err" &&
  ran_case || fail "out-of-order migrations not refused (exit $rc)"

# 6d. Checksum mismatch vs applied migrations
reset_logs
cat > "$T/state/applied.json" <<'JSON'
[{"name": "0001_init", "checksum": "0000deadbeef"}]
JSON
rc=0; run_onboard preflight "$T/svc_forge.json" --migrations "$T/migs_add" --profile "$T/host.json" || rc=$?
[ "$rc" = 2 ] && [ ! -s "$T/state/writes.log" ] && grep -q 'checksum mismatch' "$T/err" &&
  ran_case || fail "checksum mismatch not refused (exit $rc)"

# 6e. Missing --profile
reset_logs
rc=0; run_onboard apply "$T/svc_forge.json" --profile "$T/does-not-exist.json" || rc=$?
[ "$rc" = 2 ] && [ ! -s "$T/state/psql.log" ] &&
  ran_case || fail "missing profile not refused (exit $rc)"

ran_done test_onboard
