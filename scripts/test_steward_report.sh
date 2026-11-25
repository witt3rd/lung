#!/usr/bin/env bash
# Offline test of `lung-queue steward-report [PROJECT]` (LungSpec.StewardAgreement):
# - Computes per-proposal agree / disagree / missed_must_ask / idle_with_ready_work from recorded shadow proposals.
# - Evaluates the sequential evidence gate and raises a 7-part DecisionCard when decisive.
# - Unreachable store exits 3 with nothing on stdout; invalid policy exits 2.
set -euo pipefail
cd "$(dirname "$0")/.."
. .land/tool/lib/ran.sh
Q=$PWD/.lake/build/bin/lung-queue
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
fail() { echo "tier1: steward-report: $1" >&2; [ ! -f "$T/err" ] || sed 's/^/     | /' "$T/err" >&2; exit 1; }
mkdir -p "$T/bin" "$T/home"

cat > "$T/bin/psql" <<PSQL
#!/bin/sh
q=\$(cat); printf '%s\n' "\$q" >> "$T/log"
cat "$T/rows"
PSQL
chmod +x "$T/bin/psql"

jq -n '{id:"h1", queue:{host:"x", port:6000, db:"d"}}' > "$T/profile.json"

# 1. 10 agreeing proposals with policy => gate.status = promote and decision_card non-null
: > "$T/rows"
for i in $(seq 1 10); do
  jq -cn --arg id "p$i" '{proposal_id:$id, project_id:"00000000-0000-7000-8000-000000000001", wake_id:"w", action_kind:"submit", proposed_action:{entries:["a"]}, plan_facts:{ready:1}, queue_facts:{free_slots:2}, actual_outcome:{submitted:["a"], owner_had_to_decide:false, outcome:"landed"}}' >> "$T/rows"
done

POL='{"min_samples":10,"target_permille":800,"margin_coeff":1000,"silence_default":"wait"}'
rc=0; env -i PATH="$T/bin:$PATH" HOME="$T" LUNG_HOME="$T/home" LUNG_HOST_PROFILE="$T/profile.json" LUNG_POOL_PSQL="$T/bin/psql" LUNG_STEWARD_GATE_POLICY="$POL" "$Q" steward-report > "$T/out" 2> "$T/err" || rc=$?
[ "$rc" = 0 ] && jq -e '.total == 10 and .agreed == 10 and .missed_must_asks == 0 and .idle_with_ready_work == 0 and .gate.status == "promote" and .decision_card.recommended == "promote_to_autonomous"' "$T/out" >/dev/null && ran_case || fail "promote gate check failed (exit $rc)"

# 2. Add one missed must-ask => gate.status = fail, reason = missed_must_ask
jq -cn '{proposal_id:"p11", project_id:"00000000-0000-7000-8000-000000000001", wake_id:"w2", action_kind:"submit", proposed_action:{entries:["a"]}, plan_facts:{ready:1}, queue_facts:{free_slots:2}, actual_outcome:{submitted:[], owner_had_to_decide:true}}' >> "$T/rows"
rc=0; env -i PATH="$T/bin:$PATH" HOME="$T" LUNG_HOME="$T/home" LUNG_HOST_PROFILE="$T/profile.json" LUNG_POOL_PSQL="$T/bin/psql" LUNG_STEWARD_GATE_POLICY="$POL" "$Q" steward-report 00000000-0000-7000-8000-000000000001 > "$T/out" 2> "$T/err" || rc=$?
[ "$rc" = 0 ] && jq -e '.total == 11 and .missed_must_asks == 1 and .gate.status == "fail" and .gate.reason == "missed_must_ask" and .decision_card.reason_code == "steward_shadow_decisive_fail_missed_must_ask"' "$T/out" >/dev/null && ran_case || fail "missed_must_ask gate check failed (exit $rc)"

# 3. Invalid policy exits 2
rc=0; env -i PATH="$T/bin:$PATH" HOME="$T" LUNG_HOME="$T/home" LUNG_HOST_PROFILE="$T/profile.json" LUNG_POOL_PSQL="$T/bin/psql" LUNG_STEWARD_GATE_POLICY='bad' "$Q" steward-report > "$T/out" 2> "$T/err" || rc=$?
[ "$rc" = 2 ] && [ ! -s "$T/out" ] && ran_case || fail "invalid policy did not exit 2 (got $rc)"

# 4. Unreachable store exits 3
printf '#!/bin/sh\ncat > /dev/null; exit 2\n' > "$T/bin/psql.down"; chmod +x "$T/bin/psql.down"
rc=0; env -i PATH="$T/bin:$PATH" HOME="$T" LUNG_HOME="$T/home" LUNG_HOST_PROFILE="$T/profile.json" LUNG_POOL_PSQL="$T/bin/psql.down" "$Q" steward-report > "$T/out" 2> "$T/err" || rc=$?
[ "$rc" = 3 ] && [ ! -s "$T/out" ] && ran_case || fail "unreachable store did not exit 3 (got $rc)"

ran_done test_steward_report
