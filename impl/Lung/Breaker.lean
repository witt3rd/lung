import LungSpec.Breaker
/-! The call breaker: a hard, machine-wide ceiling on model calls, kept outside any agent.

Why it exists: a recursive steward once made 585+ paid model calls in 33 minutes because nothing bounded the *number of
calls* (the budget bounds cost in tokens, which a stream of tiny calls barely moves, and Copilot bills per request).
Every model call, from any lung process on this machine, first appends to one shared log and is refused when the last hour
already holds `cap` calls. The decision is `LungSpec.Breaker.permit`, with its bound proved; this file only reads and appends the log. -/
namespace Lung.Breaker

def logPath : IO System.FilePath := do
  pure (((← IO.getEnv "LUNG_HOME").getD (((← IO.getEnv "HOME").getD ".") ++ "/.lung")) ++ "/calls.log")

def nowMs : IO Nat := do
  let out ← IO.Process.output { cmd := "date", args := #["+%s%3N"] }
  pure (out.stdout.trimAscii.toString.toNat?.getD 0)

/-- Check and record one call against the cap setting `capEnv` (the raw `LUNG_CALLS_PER_HOUR`) and the log at `path`: read the log, ask
`LungSpec.Breaker.permit`, append the line it returns. Nothing here decides. -/
def checkAt (capEnv : Option String) (path : System.FilePath) : IO (Except String Unit) := do
  IO.FS.createDirAll (path.parent.getD ".")
  let now ← nowMs
  let text ← if ← path.pathExists then IO.FS.readFile path else pure ""
  match LungSpec.Breaker.permit capEnv text now with
  | .ok line =>
    let h ← IO.FS.Handle.mk path .append
    h.putStr line; h.flush
    pure (.ok ())
  | .error why => pure (.error why)

/-- Check and record one call. `Except.error` carries the refusal (never retried: it is a quota failure). -/
def check : IO (Except String Unit) := do
  checkAt (← IO.getEnv "LUNG_CALLS_PER_HOUR") (← logPath)

end Lung.Breaker
