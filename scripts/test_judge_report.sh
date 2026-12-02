#!/usr/bin/env bash
# Offline process-boundary test of `lung-judge-report [TRAIL]` (LungSpec.JudgeReport + LungSpec.JudgeShadowGate):
# - Baseline report output (no LUNG_JUDGE_GATE_FLOORS): prints JudgeReport JSON with rounds/ends/judge/decision_model and no shadow_gate.
# - Usage / missing trail / extra args: exits 2 with empty stdout.
# - LUNG_JUDGE_GATE_FLOORS configured: merges `shadow_gate` into the output JSON and evaluates sequential verdicts:
#   * decisive_promote (non-worse stops, non-zero disagreements, resolved band) -> decisive=true + judgeShadowDecisive self-trigger
#   * decisive_delete (worse wrong_stops/right_stops after sample floor) -> decisive=true + judgeShadowDecisive self-trigger
#   * futile_zero_disagreement (sample floor met, 0 disagreements) -> decisive=true + judgeShadowDecisive self-trigger
#   * futile_uncollected (0 shadow records across >= min_cycles_for_uncollected) -> decisive=true + judgeShadowDecisive self-trigger
#   * continue_sampling (below min_samples or band_resolved=false) -> decisive=false + trigger=null
# - Invalid LUNG_JUDGE_GATE_FLOORS (malformed JSON, zero min_samples/min_cycles_for_uncollected, blank reminder_schedule): exits 2 with empty stdout.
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
[ "$rc" = 0 ] && jq -e '.rounds == 2 and .ends == 2 and .judge.tasks_would_stop == 1 and .decision_model.tasks_would_stop == 1 and has("shadow_gate") == false' "$T/out" >/dev/null && ran_case   || fail "baseline report check failed (exit $rc)"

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

ran_done test_judge_report
