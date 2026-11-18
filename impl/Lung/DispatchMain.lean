import Lung.DispatchTick
import Lung.DispatchRunCli
import LungSpec.DispatchTickRead
/-! `lung-dispatch`: `tick PROFILE QUEUE LEASE_S` (a host's tick) and `run SPEC.json` (supervise one claimed item). Which of the two a line is, is `LungSpec.DispatchTickRead.runArgs`'s. -/
namespace Lung.DispatchMain

def main (args : List String) : IO UInt32 := do
  match LungSpec.DispatchTickRead.runArgs args with
  | some rest =>
    let conn ← match ← Lung.PoolQueue.connFromHost with
      | .ok c => pure c
      | .error why => do IO.eprintln s!"dispatch: {why}"; return 2
    Lung.DispatchRunCli.main conn rest
  | none => Lung.DispatchTick.main args

end Lung.DispatchMain
