/-! The call breaker: a hard, machine-wide ceiling on model calls, kept outside any agent.

Why it exists: a recursive steward once made 585+ paid model calls in 33 minutes because nothing bounded the *number of
calls* (the budget bounds cost in tokens, which a stream of tiny calls barely moves, and Copilot bills per request).
Every model call, from any lung process on this machine, first appends to one shared log and is refused when the last hour
already holds `cap` calls. The decision is a pure function (`allow`) with its bound proved. -/
namespace Lung.Breaker

/-- Calls recorded in the window `[now - window, now]`. -/
def recent (log : List Nat) (now window : Nat) : Nat := (log.filter fun t => now ≤ t + window).length

/-- A call is allowed only while the window holds fewer than `cap` calls. -/
def allow (log : List Nat) (now window cap : Nat) : Bool := decide (recent log now window < cap)

/-- **Bounded**: admitting a call keeps the window at most `cap`. -/
theorem allow_bounded (log : List Nat) (now window cap : Nat) (h : allow log now window cap = true) :
    recent (now :: log) now window ≤ cap := by
  simp only [allow, decide_eq_true_eq] at h
  simp only [recent, List.filter_cons] at *
  split <;> simp_all <;> omega

def logPath : IO System.FilePath := do
  pure (((← IO.getEnv "LUNG_HOME").getD (((← IO.getEnv "HOME").getD ".") ++ "/.lung")) ++ "/calls.log")

def nowMs : IO Nat := do
  let out ← IO.Process.output { cmd := "date", args := #["+%s%3N"] }
  pure (out.stdout.trimAscii.toString.toNat?.getD 0)

/-- Check and record one call. `Except.error` carries the refusal (never retried: it is a quota failure). -/
def check : IO (Except String Unit) := do
  let cap := ((← IO.getEnv "LUNG_CALLS_PER_HOUR").bind String.toNat?).getD 300
  let path ← logPath
  IO.FS.createDirAll (path.parent.getD ".")
  let now ← nowMs
  let log : List Nat ← if ← path.pathExists then
      pure (((← IO.FS.readFile path).splitOn "\n").filterMap (·.trimAscii.toString.toNat?))
    else pure []
  if allow log now 3600000 cap then
    let h ← IO.FS.Handle.mk path .append
    h.putStr (toString now ++ "\n"); h.flush
    pure (.ok ())
  else
    pure (.error s!"call breaker open: {recent log now 3600000} model calls in the last hour on this machine (cap {cap}; LUNG_CALLS_PER_HOUR)")

end Lung.Breaker
