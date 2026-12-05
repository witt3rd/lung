import Lung.DispatchTick
import Lung.DispatchRunCli
import LungSpec.DispatchTickRead
/-! `lung-dispatch`: `tick PROFILE QUEUE LEASE_S` (a host's tick) and `run SPEC.json` (supervise one claimed item). Which of the two a line is, is `LungSpec.DispatchTickRead.runArgs`'s. -/
namespace Lung.DispatchMain

def main (args : List String) : IO UInt32 :=
  LungSpec.DispatchTickRead.dispatchMainM args
    Lung.PoolQueue.connFromHost
    (fun conn rest => Lung.DispatchRunCli.main conn rest)
    Lung.DispatchTick.main
    IO.eprintln

end Lung.DispatchMain
