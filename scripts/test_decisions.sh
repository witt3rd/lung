#!/usr/bin/env bash
# Process-boundary test of `lung-queue decisions [--json] [PROJECT]` and `lung-queue decisions import FILE_OR_DIR`
# (LungSpec.Decisions, LungSpec.DecisionsRun, Lung.PoolQueue.decisionsPorts) against a scratch Postgres container (destroyed in trap).
# Verifies:
# - Transactional idempotent import of `docs/decisions/00*.md` preserving existing numbers 0001..N and advancing `decision_number_seq`
# - Read-back via `lung-queue decisions --json`, `lung-queue decisions --json PROJECT`, and human-readable `lung-queue decisions`
# - Idempotent re-import produces identical data
# - JSON import (records + links) and project-scoped filtering
# - Fail-closed on invalid record (accepted without decided_at/decided_by), missing path (exit 2), and unreachable Postgres (exit 3).
export LC_ALL=C
set -euo pipefail
cd "$(dirname "$0")/.."
. .land/tool/lib/ran.sh

Q=$PWD/.lake/build/bin/lung-queue
T=$(mktemp -d "${TMPDIR:-/tmp}/lung-decisions-test.XXXXXX")
IMG=$(cat pool/PGIMAGE.plain)
ID="lung-dec-test-$$"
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

fail() { echo "tier1: decisions: $1" >&2; [ ! -f "$T/err" ] || sed 's/^/     | /' "$T/err" >&2; exit 1; }
mkdir -p "$T/bin" "$T/home"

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
  docker exec -i "$ID" psql -X -qtA -U postgres -d postgres -v ON_ERROR_STOP=1 < pool/sql/decisions.sql >/dev/null || fail "failed to apply decisions.sql"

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

# 1. Import docs/decisions markdown directory
rc=0; runq decisions import docs/decisions || rc=$?
[ "$rc" = 0 ] && ran_case || fail "decisions import docs/decisions failed (exit $rc)"

jq -e '.view == "decisions.v1" and .freshness == "live" and .project == null and (.data.decisions | length) >= 1' "$T/out" >/dev/null && ran_case || fail "import output did not match decisions.v1 envelope"

# Verify 0080 and 0082 are present as accepted, ordered by decision_number, and non-accepted decisions (e.g. superseded 0075) are excluded
jq -e '
  (.data.decisions | map(.decision_number)) as $nums |
  ($nums == ($nums | sort)) and
  ($nums | index(80) != null) and
  ($nums | index(82) != null) and
  ($nums | index(75) == null) and
  (.data.decisions | all(.status == "accepted"))
' "$T/out" >/dev/null && ran_case || fail "imported binding decisions failed ordering/status check"

# 2. Verify decision_number_seq was advanced past max imported number (83)
next_num=$(docker exec "$ID" psql -U postgres -d postgres -qtAc "select nextval('lung.decision_number_seq')")
[ "$next_num" -gt 83 ] && ran_case || fail "decision_number_seq was not advanced past 83 (got $next_num)"

# 3. Idempotent re-import produces identical data
jq -c '.data.decisions' "$T/out" > "$T/dec.1"
rc=0; runq decisions import docs/decisions || rc=$?
[ "$rc" = 0 ] && jq -c '.data.decisions' "$T/out" > "$T/dec.2" && diff -u "$T/dec.1" "$T/dec.2" >/dev/null && ran_case || fail "idempotent re-import changed decisions data"

# 4. Human-readable output
rc=0; runq decisions || rc=$?
[ "$rc" = 0 ] && grep -q '^# Binding Decisions$' "$T/out" && grep -qE '^- 0080 \[accepted\] ' "$T/out" && ran_case || fail "human-readable decisions output failed (exit $rc)"

# 5. JSON import with project scope + links + proposed record
cat > "$T/proj.json" <<'EOF'
{
  "decisions": [
    {
      "decision_id": "00000000-0000-7000-8000-000000009001",
      "decision_number": 901,
      "scope_type": "project",
      "scope_id": "00000000-0000-7000-8000-000000000042",
      "areas": ["api"],
      "title": "Project accepted decision",
      "status": "accepted",
      "decided_at": "2026-11-24T00:00:00Z",
      "decided_by": "00000000-0000-7000-8000-000000002001",
      "sections": {
        "context": "Need API rule.",
        "decision": "Use typed JSON.",
        "consequences": "Deterministic.",
        "open_questions": "",
        "alternatives_considered": ""
      },
      "design_doc_refs": []
    },
    {
      "decision_id": "00000000-0000-7000-8000-000000009002",
      "decision_number": 902,
      "scope_type": "project",
      "scope_id": "00000000-0000-7000-8000-000000000042",
      "areas": ["api"],
      "title": "Project proposed decision",
      "status": "proposed",
      "decided_at": null,
      "decided_by": null,
      "sections": {
        "context": "Future.",
        "decision": "Maybe later.",
        "consequences": "",
        "open_questions": "",
        "alternatives_considered": ""
      },
      "design_doc_refs": []
    }
  ],
  "links": [
    {
      "from_decision_id": "00000000-0000-7000-8000-000000009002",
      "to_decision_id": "00000000-0000-7000-8000-000000009001",
      "link_kind": "builds_on"
    }
  ]
}
EOF

rc=0; runq decisions import "$T/proj.json" || rc=$?
[ "$rc" = 0 ] && ran_case || fail "JSON decisions import failed (exit $rc)"

rc=0; runq decisions --json 00000000-0000-7000-8000-000000000042 || rc=$?
[ "$rc" = 0 ] && jq -e '.view == "decisions.v1" and .project == "00000000-0000-7000-8000-000000000042" and (.data.decisions | length) == 1 and .data.decisions[0].decision_number == 901' "$T/out" >/dev/null && ran_case || fail "project-scoped read-back failed"

# 6. Fail-closed on invalid accepted decision (missing decided_at/decided_by) — exit 2
cat > "$T/invalid.json" <<'EOF'
{
  "decision_id": "00000000-0000-7000-8000-000000009003",
  "decision_number": 903,
  "scope_type": "project",
  "scope_id": "00000000-0000-7000-8000-000000000042",
  "areas": [],
  "title": "Invalid accepted",
  "status": "accepted",
  "decided_at": null,
  "decided_by": null,
  "sections": {"context": "", "decision": "x", "consequences": "", "open_questions": "", "alternatives_considered": ""},
  "design_doc_refs": []
}
EOF
rc=0; runq decisions import "$T/invalid.json" || rc=$?
[ "$rc" = 2 ] && [ ! -s "$T/out" ] && grep -q 'decided_at' "$T/err" && ran_case || fail "invalid accepted decision was not refused with exit 2 (got $rc)"

# 7. Fail-closed on missing path — exit 2
rc=0; runq decisions import "$T/does_not_exist.json" || rc=$?
[ "$rc" = 2 ] && [ ! -s "$T/out" ] && ran_case || fail "missing path did not exit 2 (got $rc)"

# 8. Fail-closed on unreachable DB — exit 3 with empty stdout
printf '#!/bin/sh\ncat > /dev/null; exit 2\n' > "$T/bin/psql.down"; chmod +x "$T/bin/psql.down"
rc=0; env -i PATH="$T/bin:$PATH" HOME="$T" LUNG_HOME="$T/home" LUNG_HOST_PROFILE="$T/profile.json" LUNG_POOL_PSQL="$T/bin/psql.down" "$Q" decisions --json > "$T/out" 2> "$T/err" || rc=$?
[ "$rc" = 3 ] && [ ! -s "$T/out" ] && ran_case || fail "unreachable DB did not exit 3 with empty stdout (got $rc)"

ran_done test_decisions
