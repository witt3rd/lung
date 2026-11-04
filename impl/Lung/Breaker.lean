import LungSpec.Policy
/-! The call breaker: a hard, machine-wide ceiling on model calls, kept outside any agent.

Why it exists: a recursive steward once made 585+ paid model calls in 33 minutes because nothing bounded the *number of
calls* (the budget bounds cost in tokens, which a stream of tiny calls barely moves, and Copilot bills per request).
Every model call, from any lung process on this machine, first appends to one shared log and is refused when the last hour
already holds `cap` calls. The decision is `LungSpec.Policy.allow`, with its bound proved; this file only reads and appends the log. -/
namespace Lung.Breaker

def logPath : IO System.FilePath := do
  pure (((← IO.getEnv "LUNG_HOME").getD (((← IO.getEnv "HOME").getD ".") ++ "/.lung")) ++ "/calls.log")

def nowMs : IO Nat := do
  let out ← IO.Process.output { cmd := "date", args := #["+%s%3N"] }
  pure (out.stdout.trimAscii.toString.toNat?.getD 0)

/-- Check and record one call against the cap setting `capEnv` (the raw `LUNG_CALLS_PER_HOUR`) and the log at `path`. -/
def checkAt (capEnv : Option String) (path : System.FilePath) : IO (Except String Unit) := do
  let cap := (capEnv.bind String.toNat?).getD 300
  IO.FS.createDirAll (path.parent.getD ".")
  let now ← nowMs
  let log : List Nat ← if ← path.pathExists then
      pure (((← IO.FS.readFile path).splitOn "\n").filterMap (·.trimAscii.toString.toNat?))
    else pure []
  if LungSpec.Policy.allow log now 3600000 cap then
    let h ← IO.FS.Handle.mk path .append
    h.putStr (toString now ++ "\n"); h.flush
    pure (.ok ())
  else
    pure (.error s!"call breaker open: {LungSpec.Policy.recent log now 3600000} model calls in the last hour on this machine (cap {cap}; LUNG_CALLS_PER_HOUR)")

/-- Check and record one call. `Except.error` carries the refusal (never retried: it is a quota failure). -/
def check : IO (Except String Unit) := do
  checkAt (← IO.getEnv "LUNG_CALLS_PER_HOUR") (← logPath)

end Lung.Breaker
