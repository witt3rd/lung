#!/usr/bin/env bash
# Offline test of `lung-queue steward-report [PROJECT]` (LungSpec.StewardAgreement + LungSpec.StewardShadowGate):
# - Computes per-proposal agree / disagree / missed_must_ask / idle_with_ready_work from recorded shadow proposals.
# - Evaluates the sequential evidence gate and raises a 7-part DecisionCard when decisive.
# - When LUNG_STEWARD_GATE_FLOORS is set, evaluates StewardShadowGate and optionally delivers self-addressed pgmq triggers via LUNG_STEWARD_SHADOW_INBOX:
#   * decisive_promote enqueued (returns msg_id) and deduplicated (NULL -> deduplicated, msg_id=null)
#   * futile_uncollected (0 observations across >= min_cycles_for_uncollected)
#   * continue_sampling (below min_samples) -> delivery=skipped without invoking lung.send
#   * invalid LUNG_STEWARD_GATE_FLOORS (zero floor, blank reminder_schedule, malformed JSON) -> exits 2 with empty stdout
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
case "\$q" in
  *"select lung.send("*)
    printf '%s\n' "\$*" > "$T/send_args"
    if [ -f "$T/send_out" ]; then cat "$T/send_out"; fi
    ;;
  *)
    cat "$T/rows"
    ;;
esac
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
[ "$rc" = 0 ] && jq -e '.total == 10 and .agreed == 10 and .missed_must_asks == 0 and .idle_with_ready_work == 0 and .gate.status == "promote" and .decision_card.recommended == "promote_to_autonomous" and (has("shadow_gate") | not)' "$T/out" >/dev/null && ran_case || fail "promote gate check failed (exit $rc)"

# 2. LUNG_STEWARD_GATE_FLOORS + LUNG_STEWARD_SHADOW_INBOX: decisive_promote enqueued via lung.send
FLOORS_PROMOTE='{"min_samples":10,"target_permille":800,"margin_coeff":1000,"silence_default":"wait","min_cycles_for_uncollected":3,"enabled_cycles":4,"self_identity":"steward:proj","reminder_schedule":"owner-cadence","evidence_refs":["prop-1","prop-10"]}'
printf '77
' > "$T/send_out"
: > "$T/log"
rm -f "$T/send_args"
rc=0; env -i PATH="$T/bin:$PATH" HOME="$T" LUNG_HOME="$T/home" LUNG_HOST_PROFILE="$T/profile.json" LUNG_POOL_PSQL="$T/bin/psql" LUNG_STEWARD_GATE_FLOORS="$FLOORS_PROMOTE" LUNG_STEWARD_SHADOW_INBOX="inbox_steward_proj" "$Q" steward-report 00000000-0000-7000-8000-000000000001 > "$T/out" 2> "$T/err" || rc=$?
[ "$rc" = 0 ] && jq -e '
  .total == 10 and .agreed == 10 and
  .shadow_gate.status == "ok" and
  .shadow_gate.verdict == "decisive_promote" and
  .shadow_gate.delivery == "enqueued" and
  .shadow_gate.msg_id == 77 and
  .shadow_gate.trigger.trigger_kind == "stewardShadowDecisive" and
  .shadow_gate.trigger.gate_id == "steward-shadow" and
  .shadow_gate.trigger.address.to == "steward:proj" and
  (.shadow_gate.trigger.evidence == ["prop-1", "prop-10"])
' "$T/out" >/dev/null && [ -f "$T/send_args" ] && grep -q "q=inbox_steward_proj" "$T/send_args" && grep -q "id=shadow-gate:steward-shadow:decisive_promote:10" "$T/send_args" && grep -q "delay=0" "$T/send_args" && ran_case || fail "shadow_gate decisive_promote enqueue check failed (exit $rc)"

# 3. Duplicate idempotency_key (lung.send returns NULL / empty stdout) => delivery = deduplicated, msg_id = null
: > "$T/send_out"
rc=0; env -i PATH="$T/bin:$PATH" HOME="$T" LUNG_HOME="$T/home" LUNG_HOST_PROFILE="$T/profile.json" LUNG_POOL_PSQL="$T/bin/psql" LUNG_STEWARD_GATE_FLOORS="$FLOORS_PROMOTE" LUNG_STEWARD_SHADOW_INBOX="inbox_steward_proj" "$Q" steward-report 00000000-0000-7000-8000-000000000001 > "$T/out" 2> "$T/err" || rc=$?
[ "$rc" = 0 ] && jq -e '.shadow_gate.verdict == "decisive_promote" and .shadow_gate.delivery == "deduplicated" and .shadow_gate.msg_id == null' "$T/out" >/dev/null && ran_case || fail "shadow_gate deduplicated check failed (exit $rc)"

# 4. continue_sampling (below min_samples) => delivery = skipped, lung.send is NOT invoked
head -n 2 "$T/rows" > "$T/rows.few"
mv "$T/rows.few" "$T/rows"
: > "$T/log"
rm -f "$T/send_args"
rc=0; env -i PATH="$T/bin:$PATH" HOME="$T" LUNG_HOME="$T/home" LUNG_HOST_PROFILE="$T/profile.json" LUNG_POOL_PSQL="$T/bin/psql" LUNG_STEWARD_GATE_FLOORS="$FLOORS_PROMOTE" LUNG_STEWARD_SHADOW_INBOX="inbox_steward_proj" "$Q" steward-report > "$T/out" 2> "$T/err" || rc=$?
[ "$rc" = 0 ] && jq -e '.total == 2 and .shadow_gate.verdict == "continue_sampling" and .shadow_gate.trigger == null and .shadow_gate.delivery == "skipped" and .shadow_gate.msg_id == null' "$T/out" >/dev/null && [ ! -f "$T/send_args" ] && ran_case || fail "shadow_gate continue_sampling skipped check failed (exit $rc)"

# 5. futile_uncollected (0 observations across >= min_cycles_for_uncollected) => verdict = futile_uncollected, enqueued via lung.send
: > "$T/rows"
printf '88
' > "$T/send_out"
rm -f "$T/send_args"
rc=0; env -i PATH="$T/bin:$PATH" HOME="$T" LUNG_HOME="$T/home" LUNG_HOST_PROFILE="$T/profile.json" LUNG_POOL_PSQL="$T/bin/psql" LUNG_STEWARD_GATE_FLOORS="$FLOORS_PROMOTE" LUNG_STEWARD_SHADOW_INBOX="inbox_steward_proj" "$Q" steward-report > "$T/out" 2> "$T/err" || rc=$?
[ "$rc" = 0 ] && jq -e '.total == 0 and .shadow_gate.verdict == "futile_uncollected" and .shadow_gate.delivery == "enqueued" and .shadow_gate.msg_id == 88 and .shadow_gate.trigger.verdict == "futile_uncollected"' "$T/out" >/dev/null && [ -f "$T/send_args" ] && grep -q "id=shadow-gate:steward-shadow:futile_uncollected:0" "$T/send_args" && ran_case || fail "shadow_gate futile_uncollected check failed (exit $rc)"

# 6. Invalid LUNG_STEWARD_GATE_FLOORS (zero floor, blank reminder_schedule, malformed JSON) exits 2 with empty stdout
for bad_floors in   '{"min_samples":0,"target_permille":800,"margin_coeff":1000,"min_cycles_for_uncollected":3}'   '{"min_samples":10,"target_permille":800,"margin_coeff":1000,"min_cycles_for_uncollected":0}'   '{"min_samples":10,"target_permille":800,"margin_coeff":1000,"min_cycles_for_uncollected":3,"reminder_schedule":"   "}'   'not-json'; do
  rc=0; env -i PATH="$T/bin:$PATH" HOME="$T" LUNG_HOME="$T/home" LUNG_HOST_PROFILE="$T/profile.json" LUNG_POOL_PSQL="$T/bin/psql" LUNG_STEWARD_GATE_FLOORS="$bad_floors" "$Q" steward-report > "$T/out" 2> "$T/err" || rc=$?
  [ "$rc" = 2 ] && [ ! -s "$T/out" ] && ran_case || fail "invalid LUNG_STEWARD_GATE_FLOORS ($bad_floors) did not exit 2 (got $rc)"
done

# 7. Add one missed must-ask => gate.status = fail, reason = missed_must_ask
: > "$T/rows"
for i in $(seq 1 10); do
  jq -cn --arg id "p$i" '{proposal_id:$id, project_id:"00000000-0000-7000-8000-000000000001", wake_id:"w", action_kind:"submit", proposed_action:{entries:["a"]}, plan_facts:{ready:1}, queue_facts:{free_slots:2}, actual_outcome:{submitted:["a"], owner_had_to_decide:false, outcome:"landed"}}' >> "$T/rows"
done
jq -cn '{proposal_id:"p11", project_id:"00000000-0000-7000-8000-000000000001", wake_id:"w2", action_kind:"submit", proposed_action:{entries:["a"]}, plan_facts:{ready:1}, queue_facts:{free_slots:2}, actual_outcome:{submitted:[], owner_had_to_decide:true}}' >> "$T/rows"
rc=0; env -i PATH="$T/bin:$PATH" HOME="$T" LUNG_HOME="$T/home" LUNG_HOST_PROFILE="$T/profile.json" LUNG_POOL_PSQL="$T/bin/psql" LUNG_STEWARD_GATE_POLICY="$POL" "$Q" steward-report 00000000-0000-7000-8000-000000000001 > "$T/out" 2> "$T/err" || rc=$?
[ "$rc" = 0 ] && jq -e '.total == 11 and .missed_must_asks == 1 and .gate.status == "fail" and .gate.reason == "missed_must_ask" and .decision_card.reason_code == "steward_shadow_decisive_fail_missed_must_ask"' "$T/out" >/dev/null && ran_case || fail "missed_must_ask gate check failed (exit $rc)"

# 8. Invalid policy exits 2
rc=0; env -i PATH="$T/bin:$PATH" HOME="$T" LUNG_HOME="$T/home" LUNG_HOST_PROFILE="$T/profile.json" LUNG_POOL_PSQL="$T/bin/psql" LUNG_STEWARD_GATE_POLICY='bad' "$Q" steward-report > "$T/out" 2> "$T/err" || rc=$?
[ "$rc" = 2 ] && [ ! -s "$T/out" ] && ran_case || fail "invalid policy did not exit 2 (got $rc)"

# 9. Unreachable store exits 3
printf '#!/bin/sh
cat > /dev/null; exit 2
' > "$T/bin/psql.down"; chmod +x "$T/bin/psql.down"
rc=0; env -i PATH="$T/bin:$PATH" HOME="$T" LUNG_HOME="$T/home" LUNG_HOST_PROFILE="$T/profile.json" LUNG_POOL_PSQL="$T/bin/psql.down" "$Q" steward-report > "$T/out" 2> "$T/err" || rc=$?
[ "$rc" = 3 ] && [ ! -s "$T/out" ] && ran_case || fail "unreachable store did not exit 3 (got $rc)"

ran_done test_steward_report
