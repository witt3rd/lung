#!/usr/bin/env bash
# Offline process-boundary test of `lung-judge-report [TRAIL]` (LungSpec.JudgeReport + LungSpec.JudgeShadowGate + LungSpec.CallProgressReport):
# - Baseline report output (no gate floors): prints JudgeReport JSON with rounds/ends/judge/decision_model and no shadow_gate or call_progress_gate.
# - Usage / missing trail / extra args: exits 2 with empty stdout.
# - LUNG_JUDGE_GATE_FLOORS configured: merges `shadow_gate` into the output JSON and evaluates sequential verdicts:
#   * decisive_promote (non-worse stops, non-zero disagreements, resolved band) -> decisive=true + judgeShadowDecisive self-trigger
#   * decisive_delete (worse wrong_stops/right_stops after sample floor) -> decisive=true + judgeShadowDecisive self-trigger
#   * futile_zero_disagreement (sample floor met, 0 disagreements) -> decisive=true + judgeShadowDecisive self-trigger
#   * futile_uncollected (0 shadow records across >= min_cycles_for_uncollected) -> decisive=true + judgeShadowDecisive self-trigger
#   * continue_sampling (below min_samples or band_resolved=false) -> decisive=false + trigger=null
# - Invalid LUNG_JUDGE_GATE_FLOORS (malformed JSON, zero min_samples/min_cycles_for_uncollected, blank reminder_schedule): exits 2 with empty stdout.
# - LUNG_CALL_PROGRESS_GATE_FLOORS configured: merges `call_progress_gate` into the output JSON and evaluates sequential verdicts (decisive_promote, decisive_delete, futile_zero_disagreement, futile_uncollected, continue_sampling, LUNG_HOST fallback, invalid/zero floors exit 2).
# - Default trail path via LUNG_HOME/judgments.jsonl when no TRAIL arg is passed.
export LC_ALL=C
set -euo pipefail
cd "$(dirname "$0")/.."
. .land/tool/lib/ran.sh

BIN=$PWD/.lake/build/bin/lung-judge-report
T=$(mktemp -d "${TMPDIR:-/tmp}/lung-judge-report-test.XXXXXX")
trap 'rm -rf -- "$T"' EXIT
fail() {
  echo "tier1: judge-report: $1" >&2
  [ ! -f "$T/out" ] || { echo "--- stdout ---" >&2; head -c 500 "$T/out" >&2; echo >&2; }
  [ ! -f "$T/err" ] || { echo "--- stderr ---" >&2; head -c 500 "$T/err" >&2; echo >&2; }
  exit 1
}

run_jr() {
  env -i PATH="$PATH" HOME="$T" LUNG_HOME="$T/home" "$@" "$BIN" "${ARGS[@]+"${ARGS[@]}"}" > "$T/out" 2> "$T/err"
}

mkdir -p "$T/home"

# Helper to write a trail file from compact JSON lines
mk_round() {
  local task=$1 round=$2 jdec=$3 mdec=${4:-}
  if [ -n "$mdec" ]; then
    jq -cn --arg t "$task" --argjson r "$round" --arg jd "$jdec" --arg md "$mdec"       '{round:{task:$t, round:$r, feedback_kind:"checksFailed", judge:{would_decide:$jd}, decision_model:{would_decide:$md}}}'
  else
    jq -cn --arg t "$task" --argjson r "$round" --arg jd "$jdec"       '{round:{task:$t, round:$r, feedback_kind:"checksFailed", judge:{would_decide:$jd}}}'
  fi
}

mk_end() {
  local task=$1 outcome=$2 kind=${3:-} landed=${4:-}
  if [ -n "$landed" ]; then
    jq -cn --arg t "$task" --arg o "$outcome" --arg l "$landed"       '{end:{task:$t, outcome:$o, landed:$l}}'
  elif [ -n "$kind" ]; then
    jq -cn --arg t "$task" --arg o "$outcome" --arg k "$kind"       '{end:{task:$t, outcome:$o, kind:$k}}'
  else
    jq -cn --arg t "$task" --arg o "$outcome"       '{end:{task:$t, outcome:$o}}'
  fi
}

# Build promote trail: t1 (judge=stuck, model=progressing, landed -> judge wrong_stop=1, shadow wrong_stop=0),
# t2 (judge=progressing, model=stuck, blocked -> judge right_stop=0, shadow right_stop=1).
{
  mk_round t1 1 stuck progressing
  mk_round t2 1 progressing stuck
  mk_end t1 done "" main
  mk_end t2 blocked checksFailed
} > "$T/promote.jsonl"

# 1. Baseline (no LUNG_JUDGE_GATE_FLOORS): prints JudgeReport JSON without shadow_gate
ARGS=("$T/promote.jsonl")
rc=0; run_jr || rc=$?
[ "$rc" = 0 ] && jq -e '.rounds == 2 and .ends == 2 and .judge.tasks_would_stop == 1 and .decision_model.tasks_would_stop == 1 and has("shadow_gate") == false and has("call_progress_gate") == false' "$T/out" >/dev/null && ran_case   || fail "baseline report check failed (exit $rc)"

# 2. Default trail path ($LUNG_HOME/judgments.jsonl) when no positional TRAIL arg is passed
cp "$T/promote.jsonl" "$T/home/judgments.jsonl"
ARGS=()
rc=0; run_jr || rc=$?
[ "$rc" = 0 ] && jq -e '.rounds == 2 and .ends == 2' "$T/out" >/dev/null && ran_case   || fail "default LUNG_HOME/judgments.jsonl check failed (exit $rc)"

# 3. decisive_promote with judgeShadowDecisive self-addressed trigger
ARGS=("$T/promote.jsonl")
FLOORS_PROMOTE='{"min_samples":2,"min_cycles_for_uncollected":2,"enabled_cycles":3,"band_resolved":true,"self_identity":"steward:proj","silence_default":"wait","reminder_schedule":"owner-cadence","evidence_refs":["round-t1-1","round-t2-1"]}'
rc=0; run_jr LUNG_JUDGE_GATE_FLOORS="$FLOORS_PROMOTE" || rc=$?
[ "$rc" = 0 ] && jq -e '
  .rounds == 2 and .ends == 2 and
  .shadow_gate.verdict == "decisive_promote" and
  .shadow_gate.decisive == true and
  .shadow_gate.paired_samples == 2 and
  .shadow_gate.disagreements == 2 and
  .shadow_gate.shadow_records == 2 and
  .shadow_gate.judge_wrong_stops == 1 and
  .shadow_gate.judge_right_stops == 0 and
  .shadow_gate.shadow_wrong_stops == 0 and
  .shadow_gate.shadow_right_stops == 1 and
  .shadow_gate.band_resolved == true and
  .shadow_gate.trigger.trigger_kind == "judgeShadowDecisive" and
  .shadow_gate.trigger.gate_id == "judge-progress" and
  .shadow_gate.trigger.verdict == "decisive_promote" and
  .shadow_gate.trigger.address.to == "steward:proj" and
  (.shadow_gate.trigger.address | has("reply_to") | not) and
  (.shadow_gate.trigger.address | has("profile") | not) and
  .shadow_gate.trigger.silence_default == "wait" and
  (.shadow_gate.trigger.evidence == ["round-t1-1", "round-t2-1"])
' "$T/out" >/dev/null && ran_case   || fail "decisive_promote verdict/trigger check failed (exit $rc)"

# 4. continue_sampling when band_resolved=false (even with sample floor met) -> trigger is null
FLOORS_UNRES='{"min_samples":2,"min_cycles_for_uncollected":2,"enabled_cycles":3,"band_resolved":false,"self_identity":"steward:proj"}'
rc=0; run_jr LUNG_JUDGE_GATE_FLOORS="$FLOORS_UNRES" || rc=$?
[ "$rc" = 0 ] && jq -e '
  .shadow_gate.verdict == "continue_sampling" and
  .shadow_gate.decisive == false and
  .shadow_gate.band_resolved == false and
  .shadow_gate.trigger == null
' "$T/out" >/dev/null && ran_case   || fail "continue_sampling (band_resolved=false) check failed (exit $rc)"

# 5. continue_sampling when paired_samples < min_samples -> trigger is null
FLOORS_BELOW='{"min_samples":5,"min_cycles_for_uncollected":2,"enabled_cycles":1,"band_resolved":true,"self_identity":"steward:proj"}'
rc=0; run_jr LUNG_JUDGE_GATE_FLOORS="$FLOORS_BELOW" || rc=$?
[ "$rc" = 0 ] && jq -e '
  .shadow_gate.verdict == "continue_sampling" and
  .shadow_gate.decisive == false and
  .shadow_gate.paired_samples == 2 and
  .shadow_gate.trigger == null
' "$T/out" >/dev/null && ran_case   || fail "continue_sampling (below min_samples) check failed (exit $rc)"

# 6. decisive_delete when shadow has worse wrong_stops/right_stops after sample floor
{
  mk_round t1 1 progressing stuck
  mk_round t2 1 stuck progressing
  mk_end t1 done "" main
  mk_end t2 blocked checksFailed
} > "$T/delete.jsonl"
ARGS=("$T/delete.jsonl")
rc=0; run_jr LUNG_JUDGE_GATE_FLOORS="$FLOORS_PROMOTE" || rc=$?
[ "$rc" = 0 ] && jq -e '
  .shadow_gate.verdict == "decisive_delete" and
  .shadow_gate.decisive == true and
  .shadow_gate.shadow_wrong_stops == 1 and
  .shadow_gate.judge_wrong_stops == 0 and
  .shadow_gate.shadow_right_stops == 0 and
  .shadow_gate.judge_right_stops == 1 and
  .shadow_gate.trigger.trigger_kind == "judgeShadowDecisive" and
  .shadow_gate.trigger.verdict == "decisive_delete"
' "$T/out" >/dev/null && ran_case   || fail "decisive_delete verdict/trigger check failed (exit $rc)"

# 7. futile_zero_disagreement when sample floor met and disagreements == 0
{
  mk_round t1 1 stuck stuck
  mk_round t2 1 progressing progressing
  mk_end t1 done "" main
  mk_end t2 blocked checksFailed
} > "$T/zerodis.jsonl"
ARGS=("$T/zerodis.jsonl")
rc=0; run_jr LUNG_JUDGE_GATE_FLOORS="$FLOORS_PROMOTE" || rc=$?
[ "$rc" = 0 ] && jq -e '
  .shadow_gate.verdict == "futile_zero_disagreement" and
  .shadow_gate.decisive == true and
  .shadow_gate.disagreements == 0 and
  .shadow_gate.trigger.trigger_kind == "judgeShadowDecisive" and
  .shadow_gate.trigger.verdict == "futile_zero_disagreement"
' "$T/out" >/dev/null && ran_case   || fail "futile_zero_disagreement verdict/trigger check failed (exit $rc)"

# 8. futile_uncollected when 0 shadow records across >= min_cycles_for_uncollected cycles
{
  mk_round t1 1 stuck
  mk_end t1 done "" main
} > "$T/uncollected.jsonl"
ARGS=("$T/uncollected.jsonl")
FLOORS_UNCOLL='{"min_samples":2,"min_cycles_for_uncollected":2,"enabled_cycles":2,"self_identity":"steward:proj","silence_default":"decline_and_park"}'
rc=0; run_jr LUNG_JUDGE_GATE_FLOORS="$FLOORS_UNCOLL" || rc=$?
[ "$rc" = 0 ] && jq -e '
  .shadow_gate.verdict == "futile_uncollected" and
  .shadow_gate.decisive == true and
  .shadow_gate.shadow_records == 0 and
  .shadow_gate.enabled_cycles == 2 and
  .shadow_gate.trigger.trigger_kind == "judgeShadowDecisive" and
  .shadow_gate.trigger.verdict == "futile_uncollected" and
  .shadow_gate.trigger.silence_default == "decline_and_park"
' "$T/out" >/dev/null && ran_case   || fail "futile_uncollected verdict/trigger check failed (exit $rc)"

# 9. self_identity defaults to LUNG_HOST when omitted from LUNG_JUDGE_GATE_FLOORS
ARGS=("$T/promote.jsonl")
FLOORS_NO_SELF='{"min_samples":2,"min_cycles_for_uncollected":2,"enabled_cycles":3}'
rc=0; run_jr LUNG_HOST="host-alpha" LUNG_JUDGE_GATE_FLOORS="$FLOORS_NO_SELF" || rc=$?
[ "$rc" = 0 ] && jq -e '.shadow_gate.trigger.address.to == "host-alpha"' "$T/out" >/dev/null && ran_case   || fail "LUNG_HOST fallback for self_identity failed (exit $rc)"

# 10. Refusal paths: zero min_samples, zero min_cycles_for_uncollected, blank reminder_schedule, malformed JSON -> exit 2, empty stdout
for bad_floors in   '{"min_samples":0,"min_cycles_for_uncollected":2}'   '{"min_samples":2,"min_cycles_for_uncollected":0}'   '{"min_samples":2,"min_cycles_for_uncollected":2,"reminder_schedule":"   "}'   'not-json'; do
  rc=0; run_jr LUNG_JUDGE_GATE_FLOORS="$bad_floors" || rc=$?
  [ "$rc" = 2 ] && [ ! -s "$T/out" ] && grep -q 'invalid LUNG_JUDGE_GATE_FLOORS' "$T/err" && ran_case     || fail "invalid LUNG_JUDGE_GATE_FLOORS ($bad_floors) did not exit 2 with empty stdout (got $rc)"
done

# 11. CLI refusal paths: missing trail file and extra positional arguments -> exit 2, empty stdout
ARGS=("$T/does-not-exist.jsonl")
rc=0; run_jr || rc=$?
[ "$rc" = 2 ] && [ ! -s "$T/out" ] && grep -q 'cannot read' "$T/err" && ran_case   || fail "missing trail did not exit 2 with empty stdout (got $rc)"

ARGS=("$T/promote.jsonl" "$T/extra.jsonl")
rc=0; run_jr || rc=$?
[ "$rc" = 2 ] && [ ! -s "$T/out" ] && grep -q 'usage: lung-judge-report' "$T/err" && ran_case   || fail "extra args did not exit 2 with empty stdout (got $rc)"


# 12. LUNG_CALL_PROGRESS_GATE_FLOORS: Call Progress Watch boundary tests (LungSpec.CallProgressReport)
mk_cp() {
  local task=$1 asked=$2 answer=$3 action=$4
  if [ -n "$task" ]; then
    jq -cn --arg t "$task" --argjson k "$asked" --arg ans "$answer" --arg act "$action" \
      '{call_progress:{task:$t, asked:$k, answer:$ans, action:$act}}'
  else
    jq -cn --argjson k "$asked" --arg ans "$answer" --arg act "$action" \
      '{call_progress:{asked:$k, answer:$ans, action:$act}}'
  fi
}

# 12a. decisive_promote: 2 watched calls, 0 false-stuck, shadow_provider_stalls=0 < baseline_provider_stalls=3
{
  mk_cp t1 0 progressing wait
  mk_cp t2 0 progressing wait
  mk_end t1 done "" main
  mk_end t2 done "" main
} > "$T/cp_promote.jsonl"
ARGS=("$T/cp_promote.jsonl")
CP_PROMOTE='{"min_samples":2,"min_cycles_for_uncollected":2,"max_false_stuck_permille":50,"baseline_provider_stalls":3,"enabled_cycles":3,"self_identity":"steward:proj","silence_default":"wait","reminder_schedule":"owner-cadence","evidence_refs":["cp-t1-0","cp-t2-0"]}'
rc=0; run_jr LUNG_CALL_PROGRESS_GATE_FLOORS="$CP_PROMOTE" || rc=$?
[ "$rc" = 0 ] && jq -e '
  has("shadow_gate") == false and
  .call_progress_gate.verdict == "decisive_promote" and
  .call_progress_gate.decisive == true and
  .call_progress_gate.watched_calls == 2 and
  .call_progress_gate.stuck_retries == 0 and
  .call_progress_gate.false_stuck_retries == 0 and
  .call_progress_gate.false_stuck_permille == 0 and
  .call_progress_gate.baseline_provider_stalls == 3 and
  .call_progress_gate.shadow_provider_stalls == 0 and
  .call_progress_gate.shadow_landed == 2 and
  .call_progress_gate.stall_drop == 3 and
  .call_progress_gate.enabled_cycles == 3 and
  .call_progress_gate.trigger.trigger_kind == "callProgressDecisive" and
  .call_progress_gate.trigger.gate_id == "call-progress-watch" and
  .call_progress_gate.trigger.verdict == "decisive_promote" and
  .call_progress_gate.trigger.address.to == "steward:proj" and
  (.call_progress_gate.trigger.address | has("reply_to") | not) and
  (.call_progress_gate.trigger.address | has("profile") | not) and
  .call_progress_gate.trigger.silence_default == "wait" and
  (.call_progress_gate.trigger.evidence == ["cp-t1-0", "cp-t2-0"])
' "$T/out" >/dev/null && ran_case \
  || fail "call_progress_gate decisive_promote check failed (exit $rc)"

# 12b. decisive_delete: false_stuck_permille (500) > max_false_stuck_permille (50)
{
  mk_cp t1 1 stuck resume
  mk_cp t2 0 progressing wait
  mk_end t1 done "" main
  mk_end t2 done "" main
} > "$T/cp_delete.jsonl"
ARGS=("$T/cp_delete.jsonl")
rc=0; run_jr LUNG_CALL_PROGRESS_GATE_FLOORS="$CP_PROMOTE" || rc=$?
[ "$rc" = 0 ] && jq -e '
  .call_progress_gate.verdict == "decisive_delete" and
  .call_progress_gate.decisive == true and
  .call_progress_gate.watched_calls == 2 and
  .call_progress_gate.stuck_retries == 1 and
  .call_progress_gate.false_stuck_retries == 1 and
  .call_progress_gate.false_stuck_permille == 500 and
  .call_progress_gate.trigger.trigger_kind == "callProgressDecisive" and
  .call_progress_gate.trigger.verdict == "decisive_delete"
' "$T/out" >/dev/null && ran_case \
  || fail "call_progress_gate decisive_delete check failed (exit $rc)"

# 12c. futile_zero_disagreement: shadow_provider_stalls == baseline_provider_stalls (stall_drop == 0)
{
  mk_cp t1 0 progressing wait
  mk_cp t2 0 progressing wait
  mk_end t1 blocked providerStall
  mk_end t2 blocked providerStall
  mk_end t3 blocked providerStall
} > "$T/cp_zerodrop.jsonl"
ARGS=("$T/cp_zerodrop.jsonl")
rc=0; run_jr LUNG_CALL_PROGRESS_GATE_FLOORS="$CP_PROMOTE" || rc=$?
[ "$rc" = 0 ] && jq -e '
  .call_progress_gate.verdict == "futile_zero_disagreement" and
  .call_progress_gate.decisive == true and
  .call_progress_gate.shadow_provider_stalls == 3 and
  .call_progress_gate.baseline_provider_stalls == 3 and
  .call_progress_gate.stall_drop == 0 and
  .call_progress_gate.trigger.trigger_kind == "callProgressDecisive" and
  .call_progress_gate.trigger.verdict == "futile_zero_disagreement"
' "$T/out" >/dev/null && ran_case \
  || fail "call_progress_gate futile_zero_disagreement check failed (exit $rc)"

# 12d. futile_uncollected: 0 call_progress records across >= min_cycles_for_uncollected cycles
: > "$T/cp_uncollected.jsonl"
ARGS=("$T/cp_uncollected.jsonl")
CP_UNCOLL='{"min_samples":2,"min_cycles_for_uncollected":2,"max_false_stuck_permille":50,"baseline_provider_stalls":3,"enabled_cycles":2,"self_identity":"steward:proj","silence_default":"decline_and_park"}'
rc=0; run_jr LUNG_CALL_PROGRESS_GATE_FLOORS="$CP_UNCOLL" || rc=$?
[ "$rc" = 0 ] && jq -e '
  .call_progress_gate.verdict == "futile_uncollected" and
  .call_progress_gate.decisive == true and
  .call_progress_gate.watched_calls == 0 and
  .call_progress_gate.enabled_cycles == 2 and
  .call_progress_gate.trigger.trigger_kind == "callProgressDecisive" and
  .call_progress_gate.trigger.verdict == "futile_uncollected" and
  .call_progress_gate.trigger.silence_default == "decline_and_park"
' "$T/out" >/dev/null && ran_case \
  || fail "call_progress_gate futile_uncollected check failed (exit $rc)"

# 12e. continue_sampling when watched_calls < min_samples -> trigger is null
{
  mk_cp t1 0 progressing wait
} > "$T/cp_continue.jsonl"
ARGS=("$T/cp_continue.jsonl")
CP_BELOW='{"min_samples":5,"min_cycles_for_uncollected":2,"max_false_stuck_permille":50,"baseline_provider_stalls":3,"enabled_cycles":1,"self_identity":"steward:proj"}'
rc=0; run_jr LUNG_CALL_PROGRESS_GATE_FLOORS="$CP_BELOW" || rc=$?
[ "$rc" = 0 ] && jq -e '
  .call_progress_gate.verdict == "continue_sampling" and
  .call_progress_gate.decisive == false and
  .call_progress_gate.watched_calls == 1 and
  .call_progress_gate.trigger == null
' "$T/out" >/dev/null && ran_case \
  || fail "call_progress_gate continue_sampling check failed (exit $rc)"

# 12f. self_identity defaults to LUNG_HOST when omitted from LUNG_CALL_PROGRESS_GATE_FLOORS
ARGS=("$T/cp_promote.jsonl")
CP_NO_SELF='{"min_samples":2,"min_cycles_for_uncollected":2,"max_false_stuck_permille":50,"baseline_provider_stalls":3,"enabled_cycles":3}'
rc=0; run_jr LUNG_HOST="host-beta" LUNG_CALL_PROGRESS_GATE_FLOORS="$CP_NO_SELF" || rc=$?
[ "$rc" = 0 ] && jq -e '.call_progress_gate.trigger.address.to == "host-beta"' "$T/out" >/dev/null && ran_case \
  || fail "LUNG_HOST fallback for call_progress_gate self_identity failed (exit $rc)"

# 12g. Both LUNG_JUDGE_GATE_FLOORS and LUNG_CALL_PROGRESS_GATE_FLOORS configured -> merges both gates
{
  cat "$T/promote.jsonl"
  cat "$T/cp_promote.jsonl"
} > "$T/both.jsonl"
ARGS=("$T/both.jsonl")
rc=0; run_jr LUNG_JUDGE_GATE_FLOORS="$FLOORS_PROMOTE" LUNG_CALL_PROGRESS_GATE_FLOORS="$CP_PROMOTE" || rc=$?
[ "$rc" = 0 ] && jq -e '
  .shadow_gate.verdict == "decisive_promote" and
  .call_progress_gate.verdict == "decisive_promote"
' "$T/out" >/dev/null && ran_case \
  || fail "combined shadow_gate + call_progress_gate check failed (exit $rc)"

# 12h. Refusal paths for LUNG_CALL_PROGRESS_GATE_FLOORS: zero min_samples, zero min_cycles_for_uncollected, blank reminder_schedule, missing required field, malformed JSON -> exit 2, empty stdout
ARGS=("$T/cp_promote.jsonl")
for bad_cp_floors in \
  '{"min_samples":0,"min_cycles_for_uncollected":2,"max_false_stuck_permille":50,"baseline_provider_stalls":3}' \
  '{"min_samples":2,"min_cycles_for_uncollected":0,"max_false_stuck_permille":50,"baseline_provider_stalls":3}' \
  '{"min_samples":2,"min_cycles_for_uncollected":2,"max_false_stuck_permille":50,"baseline_provider_stalls":3,"reminder_schedule":"   "}' \
  '{"min_samples":2,"min_cycles_for_uncollected":2}' \
  'not-json'; do
  rc=0; run_jr LUNG_CALL_PROGRESS_GATE_FLOORS="$bad_cp_floors" || rc=$?
  [ "$rc" = 2 ] && [ ! -s "$T/out" ] && grep -q 'invalid LUNG_CALL_PROGRESS_GATE_FLOORS' "$T/err" && ran_case \
    || fail "invalid LUNG_CALL_PROGRESS_GATE_FLOORS ($bad_cp_floors) did not exit 2 with empty stdout (got $rc)"
done

ran_done test_judge_report
