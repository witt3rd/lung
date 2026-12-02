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

private def emit (o : LungSpec.CliPlan.Output) : IO UInt32 := do
  o.err.forM IO.eprintln
  o.out.forM IO.println
  pure o.exit.toUInt32

private def readText? (path : String) : IO (Option String) := do
  try return some (← IO.FS.readFile path) catch _ => return none

def main (args : List String) : IO UInt32 := do
  let trail := LungSpec.JudgeRead.trailOf (← IO.getEnv "LUNG_HOME") (← IO.getEnv "HOME")
  match LungSpec.JudgeReport.pathOf args trail with
  | none => emit LungSpec.JudgeReport.usage
  | some p =>
    emit (LungSpec.JudgeShadowGate.runOutput p (← readText? p)
      (← IO.getEnv "LUNG_JUDGE_GATE_FLOORS") (← IO.getEnv "LUNG_HOST"))

end Lung.JudgeReportMain
