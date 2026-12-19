import Lung.DispatchTick
import Lung.DispatchFinding
import Lung.DispatchRunCli
import LungSpec.DispatchTickRead
/-! `lung-dispatch`: `tick PROFILE QUEUE LEASE_S` (a host's tick) and `run SPEC.json` (supervise one claimed item). Which of the two a line is, is `LungSpec.DispatchTickRead.runArgs`'s. -/
namespace Lung.DispatchMain

def main : List String → IO UInt32
  | "finding" :: rest => Lung.DispatchFinding.main rest
  | args => LungSpec.DispatchTickRead.ioDispatchMain args
      Lung.PoolQueue.connFromHost
      (fun conn rest => Lung.DispatchRunCli.main conn rest)
      Lung.DispatchTick.main

end Lung.DispatchMain
