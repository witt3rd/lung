#!/usr/bin/env bash
# Offline test of `lung-queue register` and `lung-queue register import` (LungSpec.RegisterView, LungSpec.RegisterRun):
# - `register` reads goals, initiatives, and open asks rows from the store and prints the deterministic, sorted work register.
# - `register` is invariant to the order of rows returned by the store.
# - `register import` reads `docs/seed/register-seed.json`, emits transactional idempotent SQL, reads back the rows, and prints all 6 goals and 19 initiatives.
# - Unreachable store exits 3 with nothing on stdout; missing seed file exits 2 and touches no store.
set -euo pipefail
cd "$(dirname "$0")/.."
. .land/tool/lib/ran.sh
Q=$PWD/.lake/build/bin/lung-queue
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
fail() { echo "tier1: register: $1" >&2; [ ! -f "$T/err" ] || sed 's/^/     | /' "$T/err" >&2; exit 1; }
mkdir -p "$T/bin" "$T/home"

cat > "$T/bin/psql" <<PSQL
#!/bin/sh
q=\$(cat); printf '%s\n' "\$q" >> "$T/log"
case "\$q" in
  *"begin;"*) printf '%s\n' "\$q" > "$T/imported.sql"; echo "COMMIT" ;;
  *"from lung.goals"*) cat "$T/goals" ;;
  *"from lung.initiatives"*) cat "$T/initiatives" ;;
  *"from lung.asks"*) cat "$T/asks" ;;
esac
PSQL
chmod +x "$T/bin/psql"

jq -n '{id:"h1", queue:{host:"x", port:6000, db:"d"}}' > "$T/profile.json"

cat > "$T/goals" <<'EOF'
{"slug":"P1","title":"State in Postgres","priority":1}
{"slug":"P0","title":"Fleet healthy","priority":0}
EOF
cat > "$T/initiatives" <<'EOF'
{"slug":"I-02","goal_slug":"P1","title":"Second","status":"queued","next_step":"do2","waits_on":"(none)","priority":1}
{"slug":"I-01","goal_slug":"P0","title":"First","status":"active","next_step":"do1","waits_on":"I-02","priority":0}
EOF
cat > "$T/asks" <<'EOF'
{"ask_id":"A-1","question":"Approve?","reason_code":"clarification","status":"open","priority_rank":0}
EOF

runq() { env -i PATH="$T/bin:$PATH" HOME="$T" LUNG_HOME="$T/home" LUNG_HOST_PROFILE="$T/profile.json" LUNG_POOL_PSQL="$T/bin/psql" "$Q" "$@" > "$T/out" 2> "$T/err"; }

# 1. `register` renders goals, initiatives, and open asks deterministically
rc=0; runq register || rc=$?
[ "$rc" = 0 ] && grep -q '^# Work Register$' "$T/out" && grep -q '^- P0 (p0): Fleet healthy$' "$T/out" && grep -q '^- I-01 \[P0\] First' "$T/out" && grep -q '^- A-1 (clarification, p0): Approve?$' "$T/out" && ran_case || fail "register did not render expected sections (exit $rc)"

# 2. Order invariance: reversing store rows produces identical output
cp "$T/out" "$T/out.1"
tac "$T/goals" > "$T/goals.rev" && mv "$T/goals.rev" "$T/goals"
tac "$T/initiatives" > "$T/initiatives.rev" && mv "$T/initiatives.rev" "$T/initiatives"
rc=0; runq register || rc=$?
[ "$rc" = 0 ] && diff -u "$T/out.1" "$T/out" > /dev/null && ran_case || fail "register output depended on row order (exit $rc)"

# 2b. `register --json` emits valid canonical JSON with gateway envelope and all goals, initiatives, and open asks
rc=0; runq register --json || rc=$?
[ "$rc" = 0 ] && jq -e . "$T/out" > /dev/null && ran_case || fail "register --json did not emit valid JSON (exit $rc)"
[ "$(jq -r '.view' "$T/out")" = "register.v1" ]   && [ "$(jq -r '.freshness' "$T/out")" = "live" ]   && [ "$(jq -c '.data.goals | map(.slug)' "$T/out")" = '["P0","P1"]' ]   && [ "$(jq -c '.data.initiatives | map(.slug)' "$T/out")" = '["I-01","I-02"]' ]   && [ "$(jq -c '.data.open_asks | map(.ask_id)' "$T/out")" = '["A-1"]' ]   && ran_case || fail "register --json missing envelope or sorted goals/initiatives/open_asks: $(cat "$T/out")"

# 2c. `register --json` order invariance: reversing store rows produces byte-identical canonical JSON
cp "$T/out" "$T/json.1"
tac "$T/goals" > "$T/goals.rev" && mv "$T/goals.rev" "$T/goals"
tac "$T/initiatives" > "$T/initiatives.rev" && mv "$T/initiatives.rev" "$T/initiatives"
rc=0; runq register --json || rc=$?
[ "$rc" = 0 ] && diff -u "$T/json.1" "$T/out" > /dev/null && ran_case || fail "register --json depended on row order (exit $rc)"

# 3. `register import` against docs/seed/register-seed.json: verify SQL is transactional & idempotent, and read-back renders all 6 goals + 19 initiatives
# Populate mock read-back tables from the seed JSON using jq so the round-trip is checked end-to-end
jq -c '.goals[] | {slug: .id, title: .text, priority: .priority}' docs/seed/register-seed.json > "$T/goals"
jq -c '.initiatives | to_entries[] | {slug: .value.id, goal_slug: .value.goal, title: .value.title, status: .value.status, next_step: .value.next, waits_on: .value.waits_on, priority: .key}' docs/seed/register-seed.json > "$T/initiatives"
: > "$T/asks"

rc=0; runq register import docs/seed/register-seed.json || rc=$?
[ "$rc" = 0 ] && grep -q '^begin;$' "$T/imported.sql" && grep -q '^commit;$' "$T/imported.sql" && grep -q 'on conflict (project_id, slug) do update' "$T/imported.sql" && ran_case || fail "register import did not emit transactional idempotent SQL (exit $rc)"

gcount=$(grep -cE '^- (P[0-3]|G[12]) \(p' "$T/out" || true)
icount=$(grep -cE '^- I-[0-9]{2} \[' "$T/out" || true)
[ "$gcount" = 6 ] && [ "$icount" = 19 ] && ran_case || fail "register import read-back expected 6 goals and 19 initiatives, got $gcount goals and $icount initiatives"

# 4. Missing seed file exits 2 and touches no store
rm -f "$T/log"
rc=0; runq register import "$T/nonexistent.json" || rc=$?
[ "$rc" = 2 ] && [ ! -s "$T/out" ] && [ ! -e "$T/log" ] && ran_case || fail "missing seed file was not refused with exit 2 (got $rc)"

# 5. Unreachable store exits 3 with no output
printf '#!/bin/sh\ncat > /dev/null; exit 2\n' > "$T/bin/psql.down"; chmod +x "$T/bin/psql.down"
rc=0; env -i PATH="$T/bin:$PATH" HOME="$T" LUNG_HOME="$T/home" LUNG_HOST_PROFILE="$T/profile.json" LUNG_POOL_PSQL="$T/bin/psql.down" "$Q" register > "$T/out" 2> "$T/err" || rc=$?
[ "$rc" = 3 ] && [ ! -s "$T/out" ] && ran_case || fail "unreachable store was not exit 3 with no output (got $rc)"

ran_done test_register
