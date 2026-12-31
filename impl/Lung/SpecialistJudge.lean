import Lung.ReviewLaunch
import Lung.Judge
import LungSpec.JudgeSteps
import LungSpec.SpecialistJudge

/-! One authorized decision-model invocation. Bindings and endpoint access
come from the trusted operator launcher, never the reviewed repository. -/
namespace Lung.SpecialistJudge
open LeanJson.Compat LungSpec.SpecialistJudge

def main (request repo : String) : IO UInt32 := do
  try
    let some raw ← IO.getEnv "LUNG_SELECTION_BINDING" | return 2
    let .ok binding := Json.parse raw | return 2
    let .ok req := Json.parse request | return 2
    let some g := grant binding req | return 2
    let diff ← ReviewLaunch.checkedDiff repo g.base g.commit g.tree
    let cfg ← Judge.config
    let some boundMs := cfg.deadline | return 2
    let state := Json.mkObj [("diff", .str diff)]
    let some (deadline, body) := LungSpec.JudgeSteps.callOf boundMs g.model cfg.key state g.questions | return 2
    let reply ← Judge.send cfg.url cfg.key deadline (some body)
    let record := audit g (Judge.stateHash state.compress) reply
    appendDurable g.trail (LungSpec.JudgeSteps.trailLine record)
    let some selected := settle g reply | return 1
    IO.println (Json.mkObj [("request",g.request),("selected",toJson selected)]).compress
    return 0
  catch _ => return 2
end Lung.SpecialistJudge
