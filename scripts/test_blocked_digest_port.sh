#!/usr/bin/env bash
# Offline process-boundary test for `Lung.BlockedDigestPort` (I-19):
# - Verifies `ClosureGate` reports 0 deciding glue on `Lung.BlockedDigestPort` (`--entry Lung.BlockedDigestPort.runWake`).
# - Drives `Lung.BlockedDigestPort.runWake` via `lake env lean --run` against a fake `psql` boundary script in `$T`:
#   1. Quiet-on-empty: no outcomes and no exhausted snapshot items -> `quiet (0, 0)`, no `lung.send` / `steward_cursors` transaction.
#   2. Blocked outcome + exhausted snapshot item with no prior cursor row -> `woken`, single transactional `BEGIN; ... COMMIT;`
#      calling `lung.send` with `kind = "blocked_digest_wake"`, deterministic `idempotencyKey`, `to = recipient`, and upserting
#      `lung.steward_cursors` to `(2000, 11)`.
#   3. Cursor-advance idempotency: re-running `runWake` with the advanced cursor `(2000, 11)` and the same outcomes (no exhausted
#      snapshot items) -> `quiet (2000, 11)` and no second `lung.send` transaction.
#   4. Unreachable store (`psql` exit 2) -> `.error (.unreachable ...)`, no transaction emitted.
export LC_ALL=C
set -euo pipefail
cd "$(dirname "$0")/.."
. .land/tool/lib/ran.sh

T=$(mktemp -d "${TMPDIR:-/tmp}/lung-blocked-digest-port.XXXXXX")
trap 'rm -rf -- "$T"' EXIT
fail() { echo "tier1: blocked-digest-port: $1" >&2; [ ! -f "$T/err" ] || sed 's/^/     | /' "$T/err" >&2; exit 1; }
mkdir -p "$T/bin" "$T/home"

# 0. Ensure Lung.BlockedDigestPort is built (unwired module: not imported by Lung.lean or any exe yet)
flock .lake/test-build.lock lake build Lung.BlockedDigestPort LungSpec Lung LandLedger > "$T/build.out" 2> "$T/err" || { cat "$T/build.out" >&2; fail "lake build Lung.BlockedDigestPort failed"; }

# 1. ClosureGate 0-deciding check on Lung.BlockedDigestPort
lake env lean --run scripts/ClosureGate.lean --module Lung.BlockedDigestPort --entry Lung.BlockedDigestPort.runWake --json > "$T/gate.out" 2> "$T/err"   || fail "ClosureGate failed on Lung.BlockedDigestPort"
gate_json=$(grep '^{' "$T/gate.out" | head -n1 || true)
[ -n "$gate_json" ] || fail "ClosureGate emitted no JSON line"
[ "$(jq -r '.deciding' <<<"$gate_json")" = "0" ] && [ "$(jq -r '.decidingDefs' <<<"$gate_json")" = "0" ] && ran_case   || fail "expected 0 deciding glue on Lung.BlockedDigestPort, got: $gate_json"

# 2. Fake psql boundary script driven via LUNG_TEST_STATE_DIR
cat > "$T/bin/psql" <<'PSQL'
#!/usr/bin/env bash
set -euo pipefail
state="${LUNG_TEST_STATE_DIR:?}"
vars_log=""
for a in "$@"; do
  case "$a" in
    -v) ;;
    ON_ERROR_STOP=1) ;;
    *=*) vars_log="${vars_log}${a}"$'
' ;;
  esac
done
sql=$(cat)
printf '%s
---VARS---
%s
===END===
' "$sql" "$vars_log" >> "$state/psql.log"

if [ -f "$state/down" ]; then
  echo "psql: error: connection to server failed" >&2
  exit 2
fi

case "$sql" in
  *"from lung.steward_cursors"*)
    if [ -s "$state/cursor.json" ]; then
      cat "$state/cursor.json"
    fi
    ;;
  *"from lung.outcomes"*)
    if [ -s "$state/outcomes.jsonl" ]; then
      cat "$state/outcomes.jsonl"
    fi
    ;;
  *"from lung.snapshot"*)
    if [ -s "$state/snapshot.jsonl" ]; then
      cat "$state/snapshot.jsonl"
    fi
    ;;
  *"lung.send("* )
    printf '%s
' "$sql" > "$state/tx.sql"
    printf '%s' "$vars_log" > "$state/tx.vars"
    # Extract at_us, msg_id, and body from -v key=val arguments
    at_us=$(printf '%s' "$vars_log" | sed -n 's/^at_us=//p' | head -n1)
    msg_id=$(printf '%s' "$vars_log" | sed -n 's/^msg_id=//p' | head -n1)
    body=$(printf '%s' "$vars_log" | sed -n 's/^body=//p' | head -n1)
    printf '%s
' "$body" > "$state/wake.body.json"
    printf '{"at_us":%s,"msg_id":%s}
' "${at_us:-0}" "${msg_id:-0}" > "$state/cursor.json"
    echo "77"
    ;;
esac
PSQL
chmod +x "$T/bin/psql"

# Lean driver script invoking Lung.BlockedDigestPort.runWake directly
cat > "$T/driver.lean" <<'LEAN'
import Lung.BlockedDigestPort
import LeanJson.Compat

open Lung.BlockedDigestPort Lung.PoolQueue LeanJson.Compat

def main (args : List String) : IO UInt32 := do
  let psqlPath := args.headD "psql"
  let c : Conn := { psql := #[psqlPath] }
  let cfg : Config :=
    { projectId := "00000000-0000-7000-8000-000000000001"
      stewardIdentityId := "00000000-0000-7000-8000-000000000002"
      recipient := "steward:proj"
      targetInbox := "inbox_steward_proj"
      poolQueue := "pool"
      requeue := false }
  match ← runWake c cfg with
  | .error (.unreachable msg) =>
    IO.println (Json.mkObj [("status", .str "unreachable"), ("msg", .str msg)]).compress
    pure 3
  | .error (.refused msg) =>
    IO.println (Json.mkObj [("status", .str "refused"), ("msg", .str msg)]).compress
    pure 2
  | .ok (.quiet (atUs, msgId)) =>
    IO.println (Json.mkObj [("status", .str "quiet"), ("at_us", toJson atUs), ("msg_id", toJson msgId)]).compress
    pure 0
  | .ok (.woken wake (atUs, msgId) sentId) =>
    IO.println (Json.mkObj
      [ ("status", .str "woken")
      , ("idempotency_key", .str wake.idempotencyKey)
      , ("next_at_us", toJson atUs)
      , ("next_msg_id", toJson msgId)
      , ("sent_msg_id", toJson sentId)
      , ("blocked_count", toJson wake.notice.blocked.length)
      , ("exhausted_count", toJson wake.notice.exhausted.length)
      ]).compress
    pure 0
LEAN

run_driver() {
  LUNG_TEST_STATE_DIR="$T/state" lake env lean --run "$T/driver.lean" "$T/bin/psql" > "$T/out" 2> "$T/err"
}

mkdir -p "$T/state"
: > "$T/state/cursor.json"
: > "$T/state/outcomes.jsonl"
: > "$T/state/snapshot.jsonl"

# Case 1: Quiet-on-empty (no cursor row, no outcomes, no exhausted snapshot items)
rc=0; run_driver || rc=$?
[ "$rc" = 0 ] && [ "$(jq -r '.status' "$T/out")" = "quiet" ]   && [ "$(jq -r '.at_us' "$T/out")" = "0" ] && [ "$(jq -r '.msg_id' "$T/out")" = "0" ]   && [ ! -e "$T/state/tx.sql" ] && ran_case   || fail "quiet-on-empty failed (rc=$rc, out=$(cat "$T/out"))"

# Case 2: Blocked outcome + exhausted snapshot item -> atomic send + cursor upsert
cat > "$T/state/outcomes.jsonl" <<'EOF'
{"msg_id":10,"id":"item-10","host":"h1","at":0.001,"body":{"outcome":"landed","kind":"verified","what":"","rounds":1,"calls":1,"spentPico":0}}
{"msg_id":11,"id":"item-11","host":"h1","at":0.002,"body":{"outcome":"blocked","kind":"runFailed","what":"boom","rounds":2,"calls":3,"spentPico":0}}
EOF
cat > "$T/state/snapshot.jsonl" <<'EOF'
{"msg_id":12,"gen":3,"visible":true,"exhausted":true,"body":{"id":"item-12","host":"h1"}}
EOF

rc=0; run_driver || rc=$?
[ "$rc" = 0 ] && [ "$(jq -r '.status' "$T/out")" = "woken" ]   && [ "$(jq -r '.next_at_us' "$T/out")" = "2000" ] && [ "$(jq -r '.next_msg_id' "$T/out")" = "11" ]   && [ "$(jq -r '.sent_msg_id' "$T/out")" = "77" ]   && [ "$(jq -r '.blocked_count' "$T/out")" = "1" ] && [ "$(jq -r '.exhausted_count' "$T/out")" = "1" ]   && ran_case || fail "woken case failed (rc=$rc, out=$(cat "$T/out"))"

# Verify transactional SQL & parameterised -v variables & wake JSON body
grep -q '^begin;$' "$T/state/tx.sql" && grep -q '^commit;$' "$T/state/tx.sql"   && grep -q 'insert into lung.steward_cursors' "$T/state/tx.sql"   && grep -q 'on conflict (project_id, steward_identity_id) do update' "$T/state/tx.sql"   && [ "$(jq -r '.kind' "$T/state/wake.body.json")" = "blocked_digest_wake" ]   && [ "$(jq -r '.to' "$T/state/wake.body.json")" = "steward:proj" ]   && [ "$(jq -r '.id' "$T/state/wake.body.json")" = "blocked-digest:steward:proj:0:0:2000:11" ]   && [ "$(jq -r '.blocked_count' "$T/state/wake.body.json")" = "1" ]   && [ "$(jq -r '.exhausted_count' "$T/state/wake.body.json")" = "1" ]   && ran_case || fail "transaction SQL or wake body mismatch"

# Case 3: Cursor-advance idempotency: re-run with advanced cursor (2000, 11) and cleared snapshot -> quiet, no second tx
: > "$T/state/snapshot.jsonl"
rm -f "$T/state/tx.sql" "$T/state/wake.body.json"
rc=0; run_driver || rc=$?
[ "$rc" = 0 ] && [ "$(jq -r '.status' "$T/out")" = "quiet" ]   && [ "$(jq -r '.at_us' "$T/out")" = "2000" ] && [ "$(jq -r '.msg_id' "$T/out")" = "11" ]   && [ ! -e "$T/state/tx.sql" ] && ran_case   || fail "cursor-advance idempotency failed (rc=$rc, out=$(cat "$T/out"))"

# Case 4: Unreachable store (psql exits 2) -> exit 3 with unreachable status, no transaction
: > "$T/state/down"
rc=0; run_driver || rc=$?
[ "$rc" = 3 ] && [ "$(jq -r '.status' "$T/out")" = "unreachable" ]   && [ ! -e "$T/state/tx.sql" ] && ran_case   || fail "unreachable store case failed (rc=$rc, out=$(cat "$T/out"))"

ran_done test_blocked_digest_port
