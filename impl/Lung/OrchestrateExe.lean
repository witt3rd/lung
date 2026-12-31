import Lung.OrchestrateMain
import Lung.SpecialistJudge
import LungSpec.Publication
/-! The root of the `lung-orchestrate` executable: only its `main`, so that the library module `Lung.OrchestrateMain` (imported by the suites) carries none. -/
def main : List String → IO UInt32
  | ["authorize"] => do
    let input ← IO.getStdin
    let line ← input.getLine
    let some reply := LungSpec.Publication.authorize line (← input.readToEnd) | return 2
    IO.print reply
    return 0
  | ["select", request, repo] => Lung.SpecialistJudge.main request repo
  | ["review", request, repo] => Lung.ReviewLaunch.main request repo
  | args => Lung.OrchestrateMain.main args
