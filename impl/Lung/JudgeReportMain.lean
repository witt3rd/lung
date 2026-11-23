import LungSpec.JudgeReport
import LungSpec.JudgeRead
import LungSpec.CliPlan
/-! # `lung-judge-report [TRAIL]`: how often the shadow would have said `stuck`, and how those tasks ended

Reads the judge's trail (`$LUNG_HOME/judgments.jsonl`, or the file named) and prints the report as ONE JSON line (`LungSpec.JudgeReport`). Read-only: it runs nothing and asks no model. Every decision (which file, what an unreadable file says, the
report itself) is `LungSpec.JudgeReport`'s; this reads the file and prints what the spec says. -/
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
  | some p => emit (LungSpec.JudgeReport.say p (← readText? p))

end Lung.JudgeReportMain
