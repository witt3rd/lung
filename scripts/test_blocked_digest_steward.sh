#!/usr/bin/env bash
# Offline process-boundary test for `lung-steward` blocked-digest wiring (I-19):
# 1. `lung-steward blocked-digest ...` (wired via `BlockedDigestPort.runWake`):
#    - Quiet-on-empty: no outcomes and no exhausted snapshot items -> `status = "quiet"`, no `lung.send` tx.
#    - Blocked outcome + exhausted snapshot item -> `status = "woken"`, single `BEGIN; ... COMMIT;` tx
#      calling `lung.send` with `kind = "blocked_digest_wake"` and upserting `lung.steward_cursors`.
# 2. `lung-steward --wake-file ...` on the emitted `blocked_digest_wake` (wired via `BlockedDigestSteward`):
#    - Live mode records a `blocked_digest_notice` in `lung.steward_reports`, notifies `inbox_owner`
#      (never sends to `pool`, never emits another `blocked_digest_wake`), and saves cursor.
#    - Replay with the same `wake_id` in `seenWakes` is deduplicated (`duplicate = true`, `notified = false`,
#      no new report or `inbox_owner` send).
#    - Empty `to` (`recipient`) fails closed with exit 2 and no writes.
# 3. `BlockedDigestSteward.wakeForSafe` non-looping check on `blocked_digest_wake` and `StewardWakes` kinds.
export LC_ALL=C
set -euo pipefail
cd "$(dirname "$0")/.."
. .land/tool/lib/ran.sh

S=$PWD/.lake/build/bin/lung-steward
T=$(mktemp -d "${TMPDIR:-/tmp}/lung-blocked-digest-steward.XXXXXX")
trap 'rm -rf -- "$T"' EXIT
fail() { echo "tier1: blocked-digest-steward: $1" >&2; [ ! -f "$T/err" ] || sed 's/^/     | /' "$T/err" >&2; exit 1; }
mkdir -p "$T/bin" "$T/home" "$T/state"

[ -x "$S" ] || fail "missing $S (build lung-steward first)"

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

case "$sql" in
  *"from lung.steward_cursors"*)
    [ -s "$state/cursor.json" ] && cat "$state/cursor.json" || true
    ;;
  *"from lung.outcomes"*)
    [ -s "$state/outcomes.jsonl" ] && cat "$state/outcomes.jsonl" || true
    ;;
  *"from lung.snapshot"*)
    [ -s "$state/snapshot.jsonl" ] && cat "$state/snapshot.jsonl" || true
    ;;
  *"begin;"*"lung.send("*)
    printf '%s
' "$sql" > "$state/tx.sql"
    printf '%s' "$vars_log" > "$state/tx.vars"
    at_us=$(printf '%s' "$vars_log" | sed -n 's/^at_us=//p' | head -n1)
    msg_id=$(printf '%s' "$vars_log" | sed -n 's/^msg_id=//p' | head -n1)
    body=$(printf '%s' "$vars_log" | sed -n 's/^body=//p' | head -n1)
    printf '%s
' "$body" > "$state/wake.body.json"
    printf '{"at_us":%s,"msg_id":%s}
' "${at_us:-0}" "${msg_id:-0}" > "$state/cursor.json"
    echo "88"
    ;;
  *"from lung.steward_shadow_proposals"*)
    [ -s "$state/seen_wakes.txt" ] && cat "$state/seen_wakes.txt" || true
    ;;
  *"insert into lung.steward_reports"*)
    report_body=$(printf '%s' "$vars_log" | sed -n 's/^report_body=//p' | head -n1)
    wake_id=$(printf '%s' "$report_body" | jq -r '.wake_id // empty')
    printf '%s
' "$report_body" >> "$state/reports.jsonl"
    if [ -n "$wake_id" ]; then
      printf '%s
' "$wake_id" >> "$state/seen_wakes.txt"
    fi
    ;;
  *"lung.send("*)
    q=$(printf '%s' "$vars_log" | sed -n 's/^q=//p' | head -n1)
    id=$(printf '%s' "$vars_log" | sed -n 's/^id=//p' | head -n1)
    body=$(printf '%s' "$vars_log" | sed -n 's/^body=//p' | head -n1)
    printf '%s	%s	%s
' "$q" "$id" "$body" >> "$state/sent.tsv"
    echo "99"
    ;;
  *"insert into lung.steward_cursors"*)
    at_us=$(printf '%s' "$vars_log" | sed -n 's/^at_us=//p' | head -n1)
    msg_id=$(printf '%s' "$vars_log" | sed -n 's/^msg_id=//p' | head -n1)
    printf '{"at_us":%s,"msg_id":%s}
' "${at_us:-0}" "${msg_id:-0}" > "$state/cursor.json"
    ;;
esac
PSQL
chmod +x "$T/bin/psql"

jq -n '{id:"h1", queue:{host:"localhost", port:5432, db:"postgres"}}' > "$T/profile.json"
runs() {
  env -i PATH="$T/bin:$PATH" HOME="$T" LUNG_HOME="$T/home" LUNG_HOST_PROFILE="$T/profile.json"     LUNG_POOL_PSQL="$T/bin/psql" LUNG_TEST_STATE_DIR="$T/state" "$S" "$@" > "$T/out" 2> "$T/err"
}

PROJ="00000000-0000-7000-8000-000000000001"
STW_ID="00000000-0000-7000-8000-000000000002"
: > "$T/state/cursor.json"
: > "$T/state/outcomes.jsonl"
: > "$T/state/snapshot.jsonl"
: > "$T/state/seen_wakes.txt"
: > "$T/state/reports.jsonl"
: > "$T/state/sent.tsv"

# 1. `lung-steward blocked-digest`: quiet-on-empty
rc=0; runs blocked-digest --project-id "$PROJ" --steward-id "$STW_ID" --recipient "steward:proj" --target-inbox "inbox_steward_proj" || rc=$?
[ "$rc" = 0 ] && jq -e '.status == "quiet" and .at_us == 0 and .msg_id == 0' "$T/out" >/dev/null   && [ ! -e "$T/state/tx.sql" ] && ran_case || fail "blocked-digest quiet-on-empty failed (rc=$rc, out=$(cat "$T/out"))"

# 2. `lung-steward blocked-digest`: blocked outcome + exhausted snapshot -> emits blocked_digest_wake
cat > "$T/state/outcomes.jsonl" <<'EOF'
{"msg_id":10,"id":"item-10","host":"h1","at":0.001,"body":{"outcome":"landed","kind":"verified","what":"","rounds":1,"calls":1,"spentPico":0}}
{"msg_id":11,"id":"item-11","host":"h1","at":0.002,"body":{"outcome":"blocked","kind":"runFailed","what":"boom","rounds":2,"calls":3,"spentPico":0}}
EOF
cat > "$T/state/snapshot.jsonl" <<'EOF'
{"msg_id":12,"gen":3,"visible":true,"exhausted":true,"body":{"id":"item-12","host":"h1"}}
EOF

rc=0; runs blocked-digest --project-id "$PROJ" --steward-id "$STW_ID" --recipient "steward:proj" --target-inbox "inbox_steward_proj" || rc=$?
[ "$rc" = 0 ] && jq -e '.status == "woken" and .next_at_us == 2000 and .next_msg_id == 11 and .sent_msg_id == 88 and .blocked_count == 1 and .exhausted_count == 1' "$T/out" >/dev/null   && [ -s "$T/state/wake.body.json" ] && ran_case || fail "blocked-digest woken failed (rc=$rc, out=$(cat "$T/out"))"

# 3. `lung-steward --wake-file` handles the emitted blocked_digest_wake (records report, notifies owner, saves cursor, never sends to pool)
jq --arg pid "$PROJ" '. + {project_id: $pid, deliberate_quiet: true}' "$T/state/wake.body.json" > "$T/wake.json"
rc=0; runs --wake-file "$T/wake.json" || rc=$?
[ "$rc" = 0 ] && jq -e '.mode == "live" and .kind == "blocked_digest_wake" and .duplicate == false and .notified == true and .successor_posted == false and .blocked_count == 1 and .exhausted_count == 1' "$T/out" >/dev/null   && [ "$(wc -l < "$T/state/reports.jsonl")" = "1" ]   && [ "$(wc -l < "$T/state/sent.tsv")" = "1" ]   && grep -q '^inbox_owner	' "$T/state/sent.tsv"   && ! grep -q '^pool	' "$T/state/sent.tsv"   && ran_case || fail "blocked_digest_wake handling failed (rc=$rc, out=$(cat "$T/out"))"

# 4. Idempotency: replaying the same blocked_digest_wake produces duplicate=true and zero new reports or inbox sends
rc=0; runs --wake-file "$T/wake.json" || rc=$?
[ "$rc" = 0 ] && jq -e '.duplicate == true and .notified == false and .successor_posted == false' "$T/out" >/dev/null   && [ "$(wc -l < "$T/state/reports.jsonl")" = "1" ]   && [ "$(wc -l < "$T/state/sent.tsv")" = "1" ]   && ran_case || fail "blocked_digest_wake replay was not idempotent (rc=$rc, out=$(cat "$T/out"))"

# 5. Fail-closed: empty recipient in blocked_digest_wake is refused with exit 2 and writes nothing
jq '.to = ""' "$T/wake.json" > "$T/bad_wake.json"
rc=0; runs --wake-file "$T/bad_wake.json" || rc=$?
[ "$rc" = 2 ] && [ ! -s "$T/out" ] && [ "$(wc -l < "$T/state/reports.jsonl")" = "1" ] && ran_case   || fail "empty-recipient blocked_digest_wake was not refused with exit 2 (rc=$rc)"

# 6. Non-looping check: BlockedDigestSteward.wakeForSafe returns none for the emitted blocked_digest_wake
cat > "$T/check_loop.lean" <<'LEAN'
import LungSpec.BlockedDigestSteward
import LeanJson.Compat
open LeanJson.Compat LungSpec.BlockedDigestSteward
def main (args : List String) : IO UInt32 := do
  let raw ← IO.FS.readFile (args.headD "")
  match Json.parse raw with
  | .error e => IO.eprintln e; pure 2
  | .ok j =>
    match wakeForSafe j with
    | none => pure 0
    | some s => IO.eprintln s!"unexpected wakeForSafe: {s}"; pure 1
LEAN
lake env lean --run "$T/check_loop.lean" "$T/wake.json" > "$T/loop.out" 2> "$T/err" && ran_case   || fail "wakeForSafe did not return none on blocked_digest_wake"

ran_done test_blocked_digest_steward
