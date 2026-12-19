import Lung.DispatchTick
import Lung.DispatchFinding
import Lung.DispatchRunCli
import LungSpec.DispatchTickRead
import LungSpec.FindingSource
/-! `lung-dispatch`: `tick PROFILE QUEUE LEASE_S` (a host's tick) and `run SPEC.json` (supervise one claimed item). Which of the two a line is, is `LungSpec.DispatchTickRead.runArgs`'s. -/
namespace Lung.DispatchMain

/-- Supervisor-owned local Git repository in the current directory. No
    inherited Git overrides, credential helpers from home or lazy fetching.
    Read bytes before UTF-8 decoding; never replace malformed source. -/
private def git (args : Array String) : IO (Option String) := do
  let child ← IO.Process.spawn {
    cmd := "/usr/bin/env", stdin := .null, stdout := .piped, stderr := .null
    args := #["-i", "PATH=/usr/bin:/bin", "GIT_CONFIG_NOSYSTEM=1", "git"] ++ args }
  let out ← child.stdout.readBinToEnd
  let code ← child.wait
  return if code == 0 then String.fromUTF8? out else none

private def source (args : List String) : IO UInt32 := do
  try
    let some packet ← LungSpec.FindingSource.prepare args (← (← IO.getStdin).readToEnd) git | return 2
    IO.println packet
    return 0
  catch _ => return 3

def main : List String → IO UInt32
  | "finding-source" :: rest => source rest
  | "finding" :: rest => Lung.DispatchFinding.main rest
  | args => LungSpec.DispatchTickRead.ioDispatchMain args
      Lung.PoolQueue.connFromHost
      (fun conn rest => Lung.DispatchRunCli.main conn rest)
      Lung.DispatchTick.main

end Lung.DispatchMain
