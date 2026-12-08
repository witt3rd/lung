import LeanJson.Compat
import LungSpec.CallProgressReport
import LungSpec.JudgeReport
import LungSpec.JudgeRead
import LungSpec.JudgeShadowGate
import LungSpec.CliPlan
/-! # `lung-judge-report [TRAIL]`: how often the shadow would have said `stuck`, and how those tasks ended

Reads the judge's trail (`$LUNG_HOME/judgments.jsonl`, or the file named) and prints the report as ONE JSON line (`LungSpec.JudgeReport`).
When `LUNG_JUDGE_GATE_FLOORS` is configured, evaluates `LungSpec.JudgeShadowGate` and merges `shadow_gate` into the output object.
When `LUNG_CALL_PROGRESS_GATE_FLOORS` is configured, evaluates `LungSpec.CallProgressReport` and merges `call_progress_gate` into the output object.
Read-only: it runs nothing and asks no model. -/
namespace Lung.JudgeReportMain

private def emit (o : LungSpec.CliPlan.Output) : IO UInt32 := do
  o.err.forM IO.eprintln
  o.out.forM IO.println
  pure o.exit.toUInt32

private def readText? (path : String) : IO (Option String) := do
  try return some (← IO.FS.readFile path) catch _ => return none

private def evalGateOpt (key errPrefix : String)
    (fn : String → String → Option String → Except String LeanJson.Compat.Json)
    (text : String) (floorsEnv hostEnv : Option String) :
    Except String (Option (String × LeanJson.Compat.Json)) := do
  match LungSpec.CallProgressReport.nonEmptyEnv floorsEnv with
  | none => pure none
  | some rawFloors =>
    match fn text rawFloors (LungSpec.CallProgressReport.nonEmptyEnv hostEnv) with
    | .error msg => throw (errPrefix ++ msg)
    | .ok j => pure (some (key, j))

private def evalReportWithGates (text : String)
    (judgeFloors cpFloors hostEnv : Option String) : Except String String := do
  let jGate ← evalGateOpt "shadow_gate" "judge-report: invalid LUNG_JUDGE_GATE_FLOORS: "
    LungSpec.JudgeShadowGate.evalGateJson text judgeFloors hostEnv
  let cpGate ← evalGateOpt "call_progress_gate" "judge-report: invalid LUNG_CALL_PROGRESS_GATE_FLOORS: "
    LungSpec.CallProgressReport.evalGateJson text cpFloors hostEnv
  let extras := [jGate, cpGate].filterMap id
  let rep := LungSpec.JudgeReport.reportOfText text
  pure (rep.mergeObj (LeanJson.Compat.Json.mkObj extras)).compress

def main (args : List String) : IO UInt32 := do
  let trail := LungSpec.JudgeRead.trailOf (← IO.getEnv "LUNG_HOME") (← IO.getEnv "HOME")
  match LungSpec.JudgeReport.pathOf args trail with
  | none => emit LungSpec.JudgeReport.usage
  | some p =>
    match ← readText? p with
    | none => emit (LungSpec.JudgeReport.say p none)
    | some text =>
      let jFloors ← IO.getEnv "LUNG_JUDGE_GATE_FLOORS"
      let cpFloors ← IO.getEnv "LUNG_CALL_PROGRESS_GATE_FLOORS"
      let host ← IO.getEnv "LUNG_HOST"
      match evalReportWithGates text jFloors cpFloors host with
      | .error msg =>
        IO.eprintln msg
        pure 2
      | .ok line =>
        IO.println line
        pure 0

end Lung.JudgeReportMain
