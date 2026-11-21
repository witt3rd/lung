import LungSpec.JudgeReport
import Lung.Judge
/-! # `lung-judge-report [TRAIL]`: how often the shadow would have said `stuck`, and how those tasks ended

Reads the judge's trail (`$LUNG_HOME/judgments.jsonl`, or the file named) and prints the report as ONE JSON line (`LungSpec.JudgeReport`). Read-only: it runs nothing and asks no model. Every decision (which file, what an unreadable file says, the
report itself) is `LungSpec.JudgeReport`'s; this reads the file and prints what the spec says. -/
namespace Lung.JudgeReportMain

def main (args : List String) : IO UInt32 := do
  match LungSpec.JudgeReport.pathOf args (← Lung.Judge.trailPath) with
  | none => Lung.Judge.emit LungSpec.JudgeReport.usage
  | some p => Lung.Judge.emit (LungSpec.JudgeReport.say p (← Lung.Judge.readText? p))

end Lung.JudgeReportMain
