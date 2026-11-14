import Lung.DispatchTick
import Lung.DispatchRunCli
/-! `lung-dispatch`: `tick PROFILE QUEUE LEASE_S` (a host's tick) and `run SPEC.json` (supervise one claimed item). -/
namespace Lung.DispatchMain

def main (args : List String) : IO UInt32 := do
  match args with
  | "run" :: rest =>
    let some conn ← Lung.PoolQueue.connFromEnv | IO.eprintln "dispatch: no database host: set LUNG_POOL_HOST"; pure 2
    Lung.DispatchRunCli.main conn rest
  | _ => Lung.DispatchTick.main args

end Lung.DispatchMain
