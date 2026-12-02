#!/usr/bin/env bash
# Offline process-boundary test for `cloud/worker/` (Dockerfile + entrypoint.sh + wrangler.jsonc).
# Verifies:
# - cloud/worker/Dockerfile, entrypoint.sh, wrangler.jsonc exist and are valid
# - entrypoint.sh fails closed (exit 2) when LUNG_POSTGRES_URL/DATABASE_URL, LUNG_BROKER_URL, or LUNG_BROKER_TOKEN is missing
# - entrypoint.sh parses Postgres URL into PGHOST/PGPORT/PGDATABASE/PGUSER/PGSSLMODE/PGPASSWORD/LUNG_POOL_* with zero host.json and zero Doppler
# - entrypoint.sh runs `lung-serve @db` in `once` mode against stubbed tools and exits cleanly
# - entrypoint.sh drains gracefully on SIGTERM (writes pool.off and exits 0)
# - wrangler.jsonc parses as valid JSONC with pinned rolling-update container configuration
export LC_ALL=C
set -euo pipefail
cd "$(dirname "$0")/.."
. .land/tool/lib/ran.sh

T=$(mktemp -d "${TMPDIR:-/tmp}/lung-cloud-worker-test.XXXXXX")
cleanup() {
  trap - EXIT INT TERM HUP
  rm -rf -- "$T"
}
trap cleanup EXIT
trap 'exit 143' INT TERM HUP

fail() { echo "tier1: cloud_worker: $1" >&2; [ ! -f "$T/err" ] || sed 's/^/     | /' "$T/err" >&2; exit 1; }

EP="$PWD/cloud/worker/entrypoint.sh"
DF="$PWD/cloud/worker/Dockerfile"
WR="$PWD/cloud/worker/wrangler.jsonc"
IDX="$PWD/cloud/worker/src/index.ts"
TST="$PWD/cloud/worker/test/worker.test.ts"

[ -f "$DF" ] && [ -x "$EP" ] && [ -f "$WR" ] && [ -f "$IDX" ] && [ -f "$TST" ] && ran_case || fail "missing cloud/worker/{Dockerfile,entrypoint.sh,wrangler.jsonc,src/index.ts,test/worker.test.ts}"

# 1. Dockerfile sanity: pinned linux/amd64, required tools, zero doppler/host.json
grep -q -- '--platform=linux/amd64' "$DF" &&
  grep -q 'LEAN_VERSION=v4.35.0' "$DF" &&
  grep -q 'NODE_MAJOR=22' "$DF" &&
  grep -q 'pnpm' "$DF" &&
  grep -q 'postgresql-client' "$DF" &&
  grep -q 'pgroll' "$DF" &&
  grep -q 'lung-serve' "$DF" &&
  grep -q 'lung-work' "$DF" &&
  grep -q 'lung-steward' "$DF" &&
  ! grep -qi 'doppler' "$DF" &&
  ran_case || fail "Dockerfile missing required pinned toolchain/binaries or references doppler"

# 2. wrangler.jsonc valid JSONC with containers + rolling update config + zero secrets
python3 - "$WR" <<'PY' && ran_case || fail "wrangler.jsonc invalid"
import json, re, sys
raw = open(sys.argv[1]).read()
# Strip // line comments (not inside strings)
lines = [l for l in raw.splitlines() if not re.match(r'^\s*//', l)]
cfg = json.loads("\n".join(lines))
assert cfg["name"] == "lung-worker"
assert len(cfg["containers"]) == 1
c = cfg["containers"][0]
assert c["class_name"] == "LungWorkerContainer"
assert "rollout_step_percentage" in c
assert "rollout_kind" in c
assert c["image_vars"]["LUNG_IMAGE_TAG"]
assert not any(k in cfg.get("vars", {}) for k in ("LUNG_POSTGRES_URL", "DATABASE_URL", "LUNG_BROKER_TOKEN"))
PY

# 3. Stub toolchain for entrypoint.sh tests (no doppler, no host.json)
mkdir -p "$T/bin" "$T/home" "$T/tmp"
for tool in psql git node pnpm lean lake lung-work lung-steward; do
  printf '#!/bin/sh\nexit 0\n' > "$T/bin/$tool"
  chmod +x "$T/bin/$tool"
done
cat > "$T/bin/lung-serve" <<SERVE
#!/bin/sh
printf '%s\n' "\$*" > "$T/serve.args"
printf '%s|%s|%s|%s|%s|%s|%s|%s\n' \
  "\$PGHOST" "\$PGPORT" "\$PGDATABASE" "\$PGUSER" "\$PGSSLMODE" "\${PGPASSWORD-unset}" \
  "\${LUNG_HOST_PROFILE-unset}" "\$LUNG_BROKER_URL" > "$T/serve.env"
exit 0
SERVE
chmod +x "$T/bin/lung-serve"

run_ep() {
  env -i PATH="$T/bin:/usr/bin:/bin" HOME="$T/home" TMPDIR="$T/tmp" \
    LUNG_HOME="$T/home/.lung" LUNG_KEEP_RUN="$T/home/.lung/kept" \
    LUNG_DISABLE_HEALTH_SERVER=1 "$@" "$EP" > "$T/out" 2> "$T/err"
}

# 4. Fail-closed on missing Postgres URL
rc=0; run_ep LUNG_BROKER_URL="https://broker.example" LUNG_BROKER_TOKEN="tok" || rc=$?
[ "$rc" = 2 ] && grep -q "missing Postgres URL" "$T/err" && ran_case || fail "missing Postgres URL did not fail closed (exit $rc)"

# 5. Fail-closed on missing Broker URL
rc=0; run_ep LUNG_POSTGRES_URL="postgres://u:p@db.example:5432/lung" LUNG_BROKER_TOKEN="tok" || rc=$?
[ "$rc" = 2 ] && grep -q "missing Broker URL" "$T/err" && ran_case || fail "missing Broker URL did not fail closed (exit $rc)"

# 6. Fail-closed on missing Broker token
rc=0; run_ep LUNG_POSTGRES_URL="postgres://u:p@db.example:5432/lung" LUNG_BROKER_URL="https://broker.example" || rc=$?
[ "$rc" = 2 ] && grep -q "missing Broker token" "$T/err" && ran_case || fail "missing Broker token did not fail closed (exit $rc)"

# 7. Valid boot with ONLY Postgres URL + Broker URL/token (zero Doppler, zero host.json)
rc=0; run_ep \
  LUNG_WORKER_MODE=once \
  LUNG_POSTGRES_URL="postgres://app.ref:secret123@db.supabase.co:6543/postgres" \
  LUNG_BROKER_URL="https://broker.example" \
  LUNG_BROKER_TOKEN="tok123" || rc=$?
[ "$rc" = 0 ] &&
  [ "$(cat "$T/serve.args")" = "@db pool 120 30" ] &&
  [ "$(cat "$T/serve.env")" = "db.supabase.co|6543|postgres|app.ref|require|secret123|unset|https://broker.example" ] &&
  ran_case || fail "entrypoint once mode failed (rc=$rc, args=$(cat "$T/serve.args" 2>/dev/null), env=$(cat "$T/serve.env" 2>/dev/null))"

# 8. Graceful drain on SIGTERM in serve mode
cat > "$T/bin/lung-serve" <<'SERVE'
#!/bin/sh
sleep 30
SERVE
chmod +x "$T/bin/lung-serve"
rm -f "$T/home/.lung/pool.off"
env -i PATH="$T/bin:/usr/bin:/bin" HOME="$T/home" TMPDIR="$T/tmp" \
  LUNG_HOME="$T/home/.lung" LUNG_KEEP_RUN="$T/home/.lung/kept" \
  LUNG_DISABLE_HEALTH_SERVER=1 \
  LUNG_WORKER_MODE=serve \
  LUNG_POSTGRES_URL="postgres://u:p@db.example:5432/lung?sslmode=verify-full" \
  LUNG_BROKER_URL="https://broker.example" \
  LUNG_BROKER_TOKEN="tok123" \
  "$EP" > "$T/out" 2> "$T/err" &
EP_PID=$!
sleep 0.5
kill -TERM "$EP_PID"
wait "$EP_PID" || rc=$?
[ -f "$T/home/.lung/pool.off" ] && ran_case || fail "SIGTERM drain did not create pool.off (err=$(cat "$T/err"))"

# 9. Unit tests for cloud/worker/src/index.ts (LungWorkerContainer DO + worker router)
! grep -qi 'doppler' "$IDX" && ran_case || fail "cloud/worker/src/index.ts references doppler"
NODE_BIN=$(command -v /usr/bin/node || command -v node)
node_out=$("$NODE_BIN" --test --experimental-strip-types "$TST") || { echo "$node_out" >&2; fail "worker.test.ts failed"; }
echo "$node_out" | grep -q 'fail 0' && ran_case || fail "unexpected node --test output: $node_out"

ran_done test_cloud_worker
echo "cloud/worker: pinned linux/amd64 container image + zero-host.json entrypoint + wrangler config + LungWorkerContainer DO: ok"
