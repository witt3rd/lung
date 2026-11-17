import LungSpec.CopilotNetRead
/-! # The next step of the Copilot device-code login, computed by the spec (decision 0043)

`Lung.CopilotNet.login` is a sequence of effects: ask for a code, show it, then loop (sleep, poll, store). The loop's only decision was whether to
go on and for how long to sleep; it is here as one total function of typed data, so the interpreter holds no branch of its own.

* **`nap`** is the next step of the wait: `some ms` (sleep that long, then poll) while the grant is alive, `none` (the flow is over) once its lifetime has passed
  (`nap_alive`, `nap_expired`). The sleep is always the interval in force (`nap_sleeps_interval`).
* **`expiredMessage`** and **`loggedInMessage`** are the two things the flow ends by saying; the expiry is a refusal, never a default token.

Not proved: that the interpreter sleeps and polls when told to (it needs the real service). `Lung.CopilotNet` is covered by `DeviceFlowCheck` for the reading it composes. -/
namespace LungSpec.CopilotNetFlow
open LungSpec.CopilotNetRead

/-- The next step of the wait: how long to sleep before the next poll (milliseconds), or `none` when the grant's lifetime (seconds) has passed since `t0` (monotonic milliseconds). -/
def nap (t0 now expiresIn interval : Nat) : Option UInt32 :=
  (if withinLife t0 now expiresIn then some (sleepMs interval) else none)

theorem nap_alive {t0 now e i : Nat} (h : withinLife t0 now e = true) : nap t0 now e i = some (sleepMs i) := by
  simp [nap, h]

theorem nap_expired {t0 now e i : Nat} (h : withinLife t0 now e = false) : nap t0 now e i = none := by
  simp [nap, h]

theorem nap_sleeps_interval (t0 now e i : Nat) (ms : UInt32) (h : nap t0 now e i = some ms) : ms = sleepMs i := by
  unfold nap at h
  by_cases hw : withinLife t0 now e = true
  · simp [hw] at h; exact h.symm
  · simp [hw] at h

example : nap 100 100 900 5 = some 5000 := by decide
example : nap 100 900100 900 5 = none := by decide

/-- What the flow says when the grant ran out before the user approved. -/
def expiredMessage : String := "device code expired; try again"

/-- What the flow says when a token was stored. -/
def loggedInMessage : String := "Logged in."

example : loggedInMessage = "Logged in." := rfl
example : expiredMessage ≠ loggedInMessage := by decide

end LungSpec.CopilotNetFlow
