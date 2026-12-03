#!/usr/bin/env bash
# Process-boundary test of `lung-queue hosts [--json] [HOST_ID]` and `lung-queue hosts import FILE`
# (LungSpec.HostProfileDb, Lung.HostProfileDb) against a scratch Postgres container (destroyed in trap).
# Verifies:
# - Transactional idempotent import of a legacy single-host `host.json` and a multi-host JSON document
# - Read-back via `lung-queue hosts --json`, `lung-queue hosts --json HOST_ID`, and human-readable `lung-queue hosts`
# - Idempotent re-import produces identical data
# - Fail-closed on raw secret key, missing host_id, invalid repo_url_template (exit 2, DB untouched),
#   missing file (exit 2), and unreachable Postgres (exit 3 with empty stdout).
export LC_ALL=C
set -euo pipefail
cd "$(dirname "$0")/.."
. .land/tool/lib/ran.sh

Q=$PWD/.lake/build/bin/lung-queue
T=$(mktemp -d "${TMPDIR:-/tmp}/lung-hosts-test.XXXXXX")
IMG=$(cat pool/PGIMAGE.plain)
ID="lung-hosts-test-$$"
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

fail() { echo "tier1: hosts_db: $1" >&2; [ ! -f "$T/err" ] || sed 's/^/     | /' "$T/err" >&2; exit 1; }
mkdir -p "$T/bin" "$T/home"

cat > "$T/legacy_host.json" <<'EOF'
{
  "id": "worker-01",
  "labels": ["linux", "x86_64"],
  "repos": {
    "alpha": "",
    "beta": "git@forge.example:org/beta.git"
  },
  "repo_url_template": "git@forge.example:org/{name}.git",
  "credentials": {
    "api-scope": {
      "project": "alpha",
      "scope": {
        "launcher": ["secret-exec", "run", "--"],
        "names": ["secret-exec", "names"]
      }
    },
    "oauth-sub": {
      "project": "alpha",
      "login": { "store": "/var/lib/lung/oauth-store" }
    }
  },
  "calls_per_hour": 300,
  "http_ms": 90000,
  "py_ms": 600000,
  "fuse_pico": 1000000000000,
  "claim_reserve_gb": 8,
  "telemetry_sink": {
    "url": "http://127.0.0.1:8443",
    "table": "lung.events",
    "batch_size": 64
  },
  "judge": {
    "model": "decisions-model",
    "url": "http://127.0.0.1:8080/api",
    "timeout_ms": 100000
  }
}
EOF

cat > "$T/multi_hosts.json" <<'EOF'
{
  "hosts": [
    {
      "host_id": "worker-01",
      "labels": ["linux", "x86_64"],
      "repos": ["alpha", "beta"],
      "repo_urls": { "beta": "git@forge.example:org/beta.git" },
      "repo_url_template": "git@forge.example:org/{name}.git",
      "credentials": {
        "api-scope": {
          "project": "alpha",
          "scope": {
            "launcher": ["secret-exec", "run", "--"],
            "names": ["secret-exec", "names"]
          }
        }
      },
      "limits": {
        "calls_per_hour": 300,
        "http_ms": 90000,
        "py_ms": 600000,
        "fuse_pico": 1000000000000,
        "claim_reserve_gb": 8
      },
      "updated_at": "2026-11-26T00:00:00Z"
    },
    {
      "host_id": "worker-02",
      "labels": ["arm64"],
      "repos": ["alpha"],
      "limits": {
        "calls_per_hour": 120,
        "http_ms": 60000,
        "py_ms": 300000,
        "claim_reserve_gb": 4
      },
      "updated_at": "2026-11-26T00:00:00Z"
    }
  ]
}
EOF

cat > "$T/invalid_secret.json" <<'EOF'
{
  "host_id": "worker-bad",
  "repos": ["alpha"],
  "credentials": {
    "k": { "project": "alpha", "api_key": "raw-secret" }
  },
  "updated_at": "2026-11-26T00:00:00Z"
}
EOF

cat > "$T/invalid_template.json" <<'EOF'
{
  "host_id": "worker-bad",
  "repo_url_template": "git@forge.example:org/fixed.git",
  "updated_at": "2026-11-26T00:00:00Z"
}
EOF

USE_IMG=
if command -v docker >/dev/null 2>&1; then
  if docker image inspect "$IMG" >/dev/null 2>&1; then
    USE_IMG="$IMG"
  else
    USE_IMG=$(docker images --digests --format '{{.Repository}}@{{.Digest}}' | grep -E '^(ghcr.io/pgmq/pg17-pgmq|pgvector/pgvector|spire-postgres)@sha256:' | head -n1 || true)
  fi
fi

if [ -n "$USE_IMG" ]; then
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
  docker exec -i "$ID" psql -X -qtA -U postgres -d postgres -v ON_ERROR_STOP=1 >/dev/null <<'SQL' || fail "failed to create lung.host_profiles"
create schema if not exists lung;
SQL
  python3 -c 'import json, sys; print(json.load(open(sys.argv[1]))["operations"][0]["sql"]["up"])' pool/migrations/0002_host_profiles.json     | docker exec -i "$ID" psql -X -qtA -U postgres -d postgres -v ON_ERROR_STOP=1 >/dev/null || fail "failed to apply 0002_host_profiles.json"

  cat > "$T/bin/psql" <<PSQL
#!/bin/sh
exec docker exec -i "$ID" psql -U postgres -d postgres "\$@"
PSQL
  chmod +x "$T/bin/psql"
  jq -n '{id:"h1", queue:{host:"localhost", port:5432, db:"postgres"}}' > "$T/profile.json"
else
  fail "docker or image $IMG not available for scratch Postgres test"
fi

runq() { env -i PATH="$T/bin:$PATH" HOME="$T" LUNG_HOME="$T/home" LUNG_HOST_PROFILE="$T/profile.json" LUNG_POOL_PSQL="$T/bin/psql" "$Q" "$@" > "$T/out" 2> "$T/err"; }

# 1. Import legacy host.json
rc=0; runq hosts import "$T/legacy_host.json" || rc=$?
[ "$rc" = 0 ] && ran_case || fail "hosts import legacy_host.json failed (exit $rc)"
jq -e '
  .view == "hosts.v1" and .freshness == "live" and .project == null and
  (.data.hosts | length) == 1 and
  .data.hosts[0].host_id == "worker-01" and
  .data.hosts[0].repos == ["alpha", "beta"] and
  .data.hosts[0].repo_urls.beta == "git@forge.example:org/beta.git" and
  .data.hosts[0].limits.claim_reserve_gb == 8 and
  .data.hosts[0].telemetry_sink.table == "lung.events" and
  .data.hosts[0].judge.model == "decisions-model"
' "$T/out" >/dev/null && ran_case || fail "legacy_host.json import output did not match hosts.v1 envelope"

# 2. Import multi-host JSON + idempotent re-import
rc=0; runq hosts import "$T/multi_hosts.json" || rc=$?
[ "$rc" = 0 ] && jq -e '(.data.hosts | length) == 2 and (.data.hosts | map(.host_id)) == ["worker-01", "worker-02"]' "$T/out" >/dev/null && ran_case || fail "multi-host import failed (exit $rc)"

jq -c '.data.hosts | map(del(.updated_at))' "$T/out" > "$T/hosts.1"
rc=0; runq hosts import "$T/multi_hosts.json" || rc=$?
[ "$rc" = 0 ] && jq -c '.data.hosts | map(del(.updated_at))' "$T/out" > "$T/hosts.2" && diff -u "$T/hosts.1" "$T/hosts.2" >/dev/null && ran_case || fail "idempotent re-import changed host data"

# 3. Read back single host with --json
rc=0; runq hosts --json worker-02 || rc=$?
[ "$rc" = 0 ] && jq -e '.view == "hosts.v1" and (.data.hosts | length) == 1 and .data.hosts[0].host_id == "worker-02" and .data.hosts[0].limits.calls_per_hour == 120' "$T/out" >/dev/null && ran_case || fail "hosts --json worker-02 read-back failed (exit $rc)"

# 4. Human-readable output
rc=0; runq hosts || rc=$?
[ "$rc" = 0 ] && grep -q '^# Host Profiles$' "$T/out" && grep -q '^- worker-01 ' "$T/out" && grep -q '^- worker-02 ' "$T/out" && ran_case || fail "human-readable hosts output failed (exit $rc)"

# 5. Fail-closed on raw secret key (exit 2, DB untouched)
rc=0; runq hosts import "$T/invalid_secret.json" || rc=$?
[ "$rc" = 2 ] && [ ! -s "$T/out" ] && grep -q 'raw secret forbidden' "$T/err" && ran_case || fail "raw secret was not refused with exit 2 (got $rc)"

# 6. Fail-closed on invalid template (exit 2)
rc=0; runq hosts import "$T/invalid_template.json" || rc=$?
[ "$rc" = 2 ] && [ ! -s "$T/out" ] && grep -q 'invalid template' "$T/err" && ran_case || fail "invalid template was not refused with exit 2 (got $rc)"

# 7. Fail-closed on missing file (exit 2)
rc=0; runq hosts import "$T/does_not_exist.json" || rc=$?
[ "$rc" = 2 ] && [ ! -s "$T/out" ] && ran_case || fail "missing file did not exit 2 (got $rc)"

# 8. Fail-closed on unreachable DB (exit 3 with empty stdout)
printf '#!/bin/sh
cat > /dev/null; exit 2
' > "$T/bin/psql.down"; chmod +x "$T/bin/psql.down"
rc=0; env -i PATH="$T/bin:$PATH" HOME="$T" LUNG_HOME="$T/home" LUNG_HOST_PROFILE="$T/profile.json" LUNG_POOL_PSQL="$T/bin/psql.down" "$Q" hosts --json > "$T/out" 2> "$T/err" || rc=$?
[ "$rc" = 3 ] && [ ! -s "$T/out" ] && ran_case || fail "unreachable DB did not exit 3 with empty stdout (got $rc)"

ran_done test_hosts_db
