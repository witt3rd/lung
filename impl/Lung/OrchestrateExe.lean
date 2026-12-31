import Lung.OrchestrateMain
import Lung.SpecialistJudge
/-! The root of the `lung-orchestrate` executable: only its `main`, so that the library module `Lung.OrchestrateMain` (imported by the suites) carries none. -/
def main : List String → IO UInt32
  | ["select", request, repo] => Lung.SpecialistJudge.main request repo
  | ["review", request, repo] => Lung.ReviewLaunch.main request repo
  | args => Lung.OrchestrateMain.main args
