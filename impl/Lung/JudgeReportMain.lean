import LungSpec.JudgeReport
import LungSpec.JudgeRead
import LungSpec.JudgeShadowGate
import LungSpec.CliPlan
/-! # `lung-judge-report [TRAIL]`: how often the shadow would have said `stuck`, and how those tasks ended

Reads the judge's trail (`$LUNG_HOME/judgments.jsonl`, or the file named) and prints the report as ONE JSON line (`LungSpec.JudgeReport`).
When `LUNG_JUDGE_GATE_FLOORS` is configured (JSON object with `min_samples`, `min_cycles_for_uncollected`, and optional `enabled_cycles`,
`band_resolved`, `self_identity`, `silence_default`, `reminder_schedule`, `evidence_refs`), also evaluates `LungSpec.JudgeShadowGate`
and merges `shadow_gate` (verdict, comparison counts, and optional `judgeShadowDecisive` self-trigger JSON) into the output object.
Read-only: it runs nothing and asks no model. -/
namespace Lung.JudgeReportMain

open LeanJson.Compat

private def emit (o : LungSpec.CliPlan.Output) : IO UInt32 := do
  o.err.forM IO.eprintln
  o.out.forM IO.println
  pure o.exit.toUInt32

private def readText? (path : String) : IO (Option String) := do
  try return some (← IO.FS.readFile path) catch _ => return none

private def linesJson (text : String) : List Json :=
  let flush (acc : List Json) (cur : String) : List Json :=
    match (Json.parse cur).toOption with
    | some j => j :: acc
    | none => acc
  let (acc, last) := text.foldl (fun (st : List Json × String) (c : Char) =>
    match c with
    | '\n' => (flush st.1 st.2, "")
    | _ => (st.1, st.2.push c)) ([], "")
  (flush acc last).reverse

private def evalGateJson (text rawFloors : String) (hostOpt : Option String) : Except String Json := do
  let j ← Json.parse rawFloors
  let minSamples ← j.getObjValAs? Nat "min_samples"
  let minCycles ← j.getObjValAs? Nat "min_cycles_for_uncollected"
  let enabledCycles := (j.getObjValAs? Nat "enabled_cycles").toOption.getD 0
  let bandResolved := (j.getObjValAs? Bool "band_resolved").toOption.getD true
  let sched := (j.getObjValAs? String "reminder_schedule").toOption.getD "owner-cadence"
  let silence :=
    ((j.getObjValAs? String "silence_default").toOption.bind LungSpec.ImpactCard.SilenceDefault.ofName?).getD .wait
  let evRefs := (j.getObjValAs? (List String) "evidence_refs").toOption.getD []
  let selfId :=
    ((j.getObjValAs? String "self_identity").toOption).getD (hostOpt.getD "judge-shadow-gate")
  let floors ←
    match LungSpec.ShadowGate.mkGateFloors? minSamples minCycles silence sched with
    | .ok f => .ok f
    | .error _ => .error "zero floor or blank reminder_schedule"
  let inp := LungSpec.JudgeShadowGate.ofLines (linesJson text) enabledCycles bandResolved evRefs
  let cmp := LungSpec.JudgeShadowGate.compare inp
  let (verdict, trig?) ←
    match LungSpec.JudgeShadowGate.evaluateAndTrigger selfId floors inp with
    | .ok res => .ok res
    | .error _ => .error "gate evaluation refused"
  let trigJson :=
    match trig? with
    | some msg => msg.toJson
    | none => Json.null
  pure <| Json.mkObj
    [ ("verdict", verdict.toJson)
    , ("decisive", Json.bool verdict.isDecisive)
    , ("paired_samples", (cmp.pairedSamples : Json))
    , ("disagreements", (cmp.disagreements : Json))
    , ("shadow_records", (cmp.shadowRecords : Json))
    , ("enabled_cycles", (cmp.enabledCycles : Json))
    , ("judge_wrong_stops", (cmp.judgeWrongStops : Json))
    , ("judge_right_stops", (cmp.judgeRightStops : Json))
    , ("shadow_wrong_stops", (cmp.shadowWrongStops : Json))
    , ("shadow_right_stops", (cmp.shadowRightStops : Json))
    , ("band_resolved", Json.bool cmp.bandResolved)
    , ("trigger", trigJson) ]

def main (args : List String) : IO UInt32 := do
  let trail := LungSpec.JudgeRead.trailOf (← IO.getEnv "LUNG_HOME") (← IO.getEnv "HOME")
  match LungSpec.JudgeReport.pathOf args trail with
  | none => emit LungSpec.JudgeReport.usage
  | some p =>
    match ← readText? p with
    | none => emit (LungSpec.JudgeReport.say p none)
    | some text =>
      let floorsEnv := (← IO.getEnv "LUNG_JUDGE_GATE_FLOORS").filter LungSpec.ImpactKey.isNonEmpty
      match floorsEnv with
      | none => emit (LungSpec.JudgeReport.say p (some text))
      | some rawFloors =>
        let hostOpt := (← IO.getEnv "LUNG_HOST").filter LungSpec.ImpactKey.isNonEmpty
        match evalGateJson text rawFloors hostOpt with
        | .error msg =>
          IO.eprintln s!"judge-report: invalid LUNG_JUDGE_GATE_FLOORS: {msg}"
          pure 2
        | .ok gateJ =>
          let rep := LungSpec.JudgeReport.reportOfText text
          IO.println (rep.mergeObj (Json.mkObj [("shadow_gate", gateJ)])).compress
          pure 0

end Lung.JudgeReportMain
