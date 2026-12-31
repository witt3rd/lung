import LungSpec.DelegatedReplay
import Lung.Jnl

/-! The authenticated launcher owns both environment inputs and the lifetime
of the authority process. Its only argument is a nonsecret binding, never
journal contents, tool arguments, a bearer or model input. -/
namespace Lung.Delegation
open LungSpec DelegatedReplay

private def observe (cmd binding : String) : IO IO.Process.Output := do
  try
    IO.Process.output {cmd := "/usr/bin/env", cwd := some "/", args := #["-i",cmd,binding]}
  catch _ => return ⟨1,"",""⟩

def authorize (signed : Bool) (prior : Option (List Entry)) : IO (Except String (Option Entry)) := do
  check observe (← IO.getEnv variableName) (← IO.getEnv portName) signed prior

/-- A delegated fresh reissue must not reset a previous journal. Acquire
without truncating it and check emptiness under the same fence. -/
def fresh (path : String) (signed : Bool) : IO Jnl.Journal := do
  let assigned := (← IO.getEnv variableName).isSome || (← IO.getEnv portName).isSome
  let (jr, es) ← Jnl.Journal.open (← Jnl.fileLogFenced path) (some path)
    (fresh := !assigned) (requireSig := signed)
  if assigned && !es.isEmpty then
    Jnl.Journal.release jr
    throw (IO.userError refusal)
  return jr

/-- The caller holds the writer fence. Reopen the signed snapshot only for
assigned runs; removal on a subsequent launch is checked at fenced admission. -/
def transport (path : String) : IO (IO String → IO String) := do
  let raw ← IO.getEnv variableName
  let port ← IO.getEnv portName
  if raw.isNone && port.isNone then return id
  let (_, entries) ← Jnl.Journal.open (Jnl.fileLog path) (some path) (writer := false) (requireSig := true)
  let prior := entries.toList
  return fun send => beforeSend observe raw port true prior
    (fun why => throw (IO.userError ("lung:interrupted:-1:" ++ why))) (fun _ => send)
end Lung.Delegation
