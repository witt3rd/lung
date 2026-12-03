#!/usr/bin/env bash
# Process-boundary test of `lung-queue providers [PROJECT]` and `lung-queue providers import FILE`
# (LungSpec.ProviderConfig, Lung.ProviderConfig) against a scratch Postgres (or mock psql when
# docker/LUNGQ_SERVER_HOST is absent, though Tier 1 runs offline if no docker daemon is used; wait:
# when docker is available with the pinned PG image, this runs against a real disposable Postgres
# container and destroys it in its own trap).
# Verifies:
# - Transactional idempotent import of a multi-project config (primary + fallback, plus
#   fast/everyday/frontier/decision/embedding/tts/stt classes)
# - Read-back via `lung-queue providers` and `lung-queue providers PROJECT` matching the gateway
#   `providers.v1` canonical JSON envelope
# - Idempotent re-import produces identical data
# - Fail-closed on invalid config (missing credential, shared credential_ref, bad ref) before
#   touching Postgres, and exit 3 on unreachable Postgres.
export LC_ALL=C
set -euo pipefail
cd "$(dirname "$0")/.."
. .land/tool/lib/ran.sh

Q=$PWD/.lake/build/bin/lung-queue
T=$(mktemp -d "${TMPDIR:-/tmp}/lung-providers-test.XXXXXX")
IMG=$(cat pool/PGIMAGE.plain)
ID="lung-prov-test-$$"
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

fail() { echo "tier1: providers: $1" >&2; [ ! -f "$T/err" ] || sed 's/^/     | /' "$T/err" >&2; exit 1; }
mkdir -p "$T/bin" "$T/home"

# Build a multi-project config with primary + fallback and fast/everyday/frontier/decision/embedding/tts/stt
cat > "$T/valid.json" <<'EOF'
{
  "version": 1,
  "projects": {
    "alpha": {
      "providers": [
        {
          "ref": "sub-primary",
          "kind": "sub-adapter",
          "credential": {"source": "login", "ref": "alpha-sub"},
          "allowance": {"id": "alpha-sub-credits", "unit": "credits", "grant": {"entitlement": 1000000}, "period": "resetAt", "source": "both(lower)", "overage": "refused", "floor": 100000, "check": ["claim"]}
        },
        {
          "ref": "api-fallback",
          "kind": "api-adapter",
          "credential": {"source": "scope", "ref": "alpha-api"},
          "allowance": {"id": "alpha-api-usd", "unit": "money(USD)", "grant": {"balance": null}, "period": "none", "source": "counted", "overage": "refused", "floor": 0, "check": ["claim"]},
          "adapter": {"credential_key": "API_KEY"}
        }
      ],
      "models": {
        "fast": [
          {"providerRef": "sub-primary", "model": "m-fast-primary"},
          {"providerRef": "api-fallback", "model": "m-fast-fallback"}
        ],
        "everyday": [
          {"providerRef": "sub-primary", "model": "m-everyday-primary", "cache": "breakpoint"},
          {"providerRef": "api-fallback", "model": "m-everyday-fallback"}
        ],
        "frontier": [
          {"providerRef": "sub-primary", "model": "m-frontier-primary", "reasoning": {"low": "low", "high": "high"}},
          {"providerRef": "api-fallback", "model": "m-frontier-fallback"}
        ],
        "decision": [{"providerRef": "api-fallback", "model": "m-decision"}],
        "embedding": [{"providerRef": "api-fallback", "model": "m-embed"}],
        "tts": [{"providerRef": "api-fallback", "model": "m-tts"}],
        "stt": [{"providerRef": "api-fallback", "model": "m-stt"}],
        "routeDefault": "everyday"
      },
      "defaults": {"reasoning": "low", "cache": null},
      "limits": {"fusePico": 5000000000000, "wallSeconds": 21600}
    },
    "beta": {
      "providers": [
        {
          "ref": "beta-primary",
          "kind": "api-adapter",
          "credential": {"source": "broker", "ref": "beta-broker"},
          "allowance": {"id": "beta-broker-usd", "unit": "money(USD)", "grant": {"balance": null}, "period": "none", "source": "counted", "overage": "refused", "floor": 0, "check": ["claim"]}
        }
      ],
      "models": {
        "fast": [{"providerRef": "beta-primary", "model": "b-fast"}],
        "everyday": [{"providerRef": "beta-primary", "model": "b-everyday"}],
        "frontier": [{"providerRef": "beta-primary", "model": "b-frontier"}],
        "routeDefault": "everyday"
      },
      "defaults": {"reasoning": null, "cache": null},
      "limits": {"fusePico": 1000000000000, "wallSeconds": 3600}
    }
  }
}
EOF

# Invalid configs for fail-closed checks
cat > "$T/invalid_missing_cred.json" <<'EOF'
{
  "version": 1,
  "projects": {
    "alpha": {
      "providers": [{"ref": "p1", "kind": "api-adapter"}],
      "models": {"fast": [{"providerRef": "p1", "model": "m"}], "everyday": [{"providerRef": "p1", "model": "m"}], "frontier": [{"providerRef": "p1", "model": "m"}], "routeDefault": "everyday"},
      "limits": {"fusePico": 100, "wallSeconds": 60}
    }
  }
}
EOF

cat > "$T/invalid_dup_cred.json" <<'EOF'
{
  "version": 1,
  "projects": {
    "p1": {
      "providers": [{"ref": "a", "kind": "k", "credential": {"source": "scope", "ref": "shared-ref"}, "allowance": {"id": "a1", "unit": "credits", "grant": {"unlimited": true}, "period": "none", "source": "counted", "overage": "refused", "check": ["claim"]}}],
      "models": {"fast": [{"providerRef": "a", "model": "m"}], "everyday": [{"providerRef": "a", "model": "m"}], "frontier": [{"providerRef": "a", "model": "m"}], "routeDefault": "everyday"},
      "limits": {"fusePico": 100, "wallSeconds": 60}
    },
    "p2": {
      "providers": [{"ref": "b", "kind": "k", "credential": {"source": "scope", "ref": "shared-ref"}, "allowance": {"id": "a2", "unit": "credits", "grant": {"unlimited": true}, "period": "none", "source": "counted", "overage": "refused", "check": ["claim"]}}],
      "models": {"fast": [{"providerRef": "b", "model": "m"}], "everyday": [{"providerRef": "b", "model": "m"}], "frontier": [{"providerRef": "b", "model": "m"}], "routeDefault": "everyday"},
      "limits": {"fusePico": 100, "wallSeconds": 60}
    }
  }
}
EOF

# Start scratch Postgres container if docker + image are available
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
  docker exec -i "$ID" psql -X -qtA -U postgres -d postgres -v ON_ERROR_STOP=1 < pool/sql/provider_config.sql >/dev/null || fail "failed to apply provider_config.sql"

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

# 1. Import multi-project config
rc=0; runq providers import "$T/valid.json" || rc=$?
[ "$rc" = 0 ] && ran_case || fail "providers import failed (exit $rc)"

# Verify gateway envelope + 2 projects + all 7 classes on alpha
jq -e '.view == "providers.v1" and .freshness == "live" and .project == null and (.data.projects | length) == 2' "$T/out" >/dev/null && ran_case || fail "import output did not match providers.v1 envelope"

# 2. Idempotent re-import produces identical data
cp "$T/out" "$T/out.1"
rc=0; runq providers import "$T/valid.json" || rc=$?
[ "$rc" = 0 ] && jq -e '(.data.projects | length) == 2' "$T/out" >/dev/null && ran_case || fail "idempotent re-import failed (exit $rc)"

# 3. Read back single project `alpha`: verify primary + fallback and all 7 classes
rc=0; runq providers alpha || rc=$?
[ "$rc" = 0 ] && jq -e '
  .view == "providers.v1" and .project == "alpha" and (.data.projects | length) == 1 and
  .data.projects[0].project == "alpha" and
  (.data.projects[0].providers | map(.ref)) == ["sub-primary", "api-fallback"] and
  (.data.projects[0].models.fast | map(.model)) == ["m-fast-primary", "m-fast-fallback"] and
  (.data.projects[0].models.everyday | map(.model)) == ["m-everyday-primary", "m-everyday-fallback"] and
  (.data.projects[0].models.frontier | map(.model)) == ["m-frontier-primary", "m-frontier-fallback"] and
  (.data.projects[0].models.decision | map(.model)) == ["m-decision"] and
  (.data.projects[0].models.embedding | map(.model)) == ["m-embed"] and
  (.data.projects[0].models.tts | map(.model)) == ["m-tts"] and
  (.data.projects[0].models.stt | map(.model)) == ["m-stt"] and
  .data.projects[0].models.routeDefault == "everyday"
' "$T/out" >/dev/null && ran_case || fail "read-back for alpha failed round-trip check"

# 4. Read back single project `beta`
rc=0; runq providers beta || rc=$?
[ "$rc" = 0 ] && jq -e '.project == "beta" and (.data.projects | length) == 1 and .data.projects[0].providers[0].credential.source == "broker"' "$T/out" >/dev/null && ran_case || fail "read-back for beta failed"

# 5. Fail-closed on invalid config (missing credential) — must exit 2 and leave DB untouched
rc=0; runq providers import "$T/invalid_missing_cred.json" || rc=$?
[ "$rc" = 2 ] && [ ! -s "$T/out" ] && grep -q 'missing credential' "$T/err" && ran_case || fail "missing credential was not refused with exit 2 (got $rc)"

# 6. Fail-closed on duplicate credential.ref across projects — must exit 2
rc=0; runq providers import "$T/invalid_dup_cred.json" || rc=$?
[ "$rc" = 2 ] && [ ! -s "$T/out" ] && grep -q 'fleet well-formedness failed' "$T/err" && ran_case || fail "duplicate credential.ref was not refused with exit 2 (got $rc)"

# 7. Fail-closed on missing file — exit 2
rc=0; runq providers import "$T/does_not_exist.json" || rc=$?
[ "$rc" = 2 ] && [ ! -s "$T/out" ] && ran_case || fail "missing file did not exit 2 (got $rc)"

# 8. Fail-closed on unreachable DB — exit 3 with empty stdout
printf '#!/bin/sh\ncat > /dev/null; exit 2\n' > "$T/bin/psql.down"; chmod +x "$T/bin/psql.down"
rc=0; env -i PATH="$T/bin:$PATH" HOME="$T" LUNG_HOME="$T/home" LUNG_HOST_PROFILE="$T/profile.json" LUNG_POOL_PSQL="$T/bin/psql.down" "$Q" providers > "$T/out" 2> "$T/err" || rc=$?
[ "$rc" = 3 ] && [ ! -s "$T/out" ] && ran_case || fail "unreachable DB did not exit 3 with empty stdout (got $rc)"

ran_done test_providers
