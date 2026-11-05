import LungSpec.Handoff
import LungSpec.Turn
import LungSpec.Provider
import LungSpec.Supervisor
/-! # The off switch is read where work starts, not only where a tick starts (the incident on chef: a steward leaked past a running tick)

`queue.off` was read once, at the start of a chief's tick; a tick already running, and the stewards it had started, never read it again. The owner's off switch
(`LUNG_QUEUE=off`, or the file `$LUNG_HOME/queue.off`) is now read at every **call boundary** (before a model call is sent) and at every **member spawn**.

* **Off is one word** (`isOff`): the environment says `off`, or the file exists.
* **A call is refused when off, and only then** (`callGate_iff`): a typed `llmFailed` of the class `off` (`callGate_failed`); the call is not sent.
* **A refused call ends the turn and issues nothing further** (`off_ends_agent`, `off_ends_turn`, `off_no_call`): `off` is not retryable, so the agent fails with the kind
  `off` and its one effect is the report to its commissioner. So after the switch is set the model is asked for **at most the call already in flight**: the next boundary
  refuses and the agent stops; a failure of kind `off` is never restarted (`supervise_off_escalates`).
* **No member starts when off** (`spawnAllowed_off`): a verb that would start a process is refused whole, before any of its effects (`spawnRefusal`); when on, the gate changes
  nothing (`spawnAllowed_on`, `spawnAllowed_none`).

Not proved: that the handler reads the file and the environment as `isOff` is given them and asks the gate at every boundary (one `if let` in `callModel`, one `if` in each spawn
path; the incident test runs the shape end to end), and that the provider request already in flight ends (its own timeout bounds it). -/
namespace LungSpec.Off
open LungSpec LungSpec.System

/-! ### The word -/

/-- The off switch: `LUNG_QUEUE=off`, or the file `$LUNG_HOME/queue.off` exists. -/
def isOff (queueEnv : Option String) (offFile : Bool) : Bool := queueEnv == some "off" || offFile

theorem isOff_other (v : String) (h : v ≠ "off") : isOff (some v) false = false := by simp [isOff, h]

/-! ### The call boundary -/

/-- The words printed for a call the off switch refused. -/
def offSay : String := "[core] the off switch is set (LUNG_QUEUE=off or queue.off): the call is not sent (off)"

/-- The event a refused call is answered with: the class `off`, no wait asked for. -/
def callEvent : SEvent := .llmFailed ⟨.off, none⟩

/-- **The call boundary**: when off, the refusal (the line printed and the event); when on, nothing. -/
def callGate (off : Bool) : Option (String × SEvent) := if off then some (offSay, callEvent) else none

theorem callGate_iff (off : Bool) : (callGate off).isSome = true ↔ off = true := by
  unfold callGate; cases off <;> simp

theorem callGate_failed (off : Bool) (x : String × SEvent) (h : callGate off = some x) : x.2 = .llmFailed ⟨.off, none⟩ := by
  unfold callGate at h; split at h
  · simp at h; subst h; rfl
  · simp at h

theorem callGate_off : callGate true = some (offSay, callEvent) := rfl
theorem callGate_on : callGate false = none := rfl

/-- `off` is never retried and never walks the provider chain: the owner said stop. -/
theorem off_not_retryable : ProviderClass.off.retryable = false := rfl
theorem off_not_walking : ProviderClass.off.walksChain = false := rfl
/-- The kind the refusal is reported as, and not the restartable `provider`. -/
theorem off_kind : ProviderClass.off.kind = .off := rfl
theorem off_not_provider : FailureKind.off ≠ .provider := by decide
/-- A supervisor never restarts a member that stopped for `off`. -/
theorem supervise_off_escalates (m u : Nat) : supervise m u .off = .escalate := permanent_never_restarted m u .off off_not_provider

/-- **A refused call ends the agent, and no call follows.** An agent waiting for its call (not cancelled, which would end it `interrupted`) that is answered with the off
refusal fails with the kind `off`, and the one effect is the report to its commissioner. -/
theorem off_ends_agent (k : Payload → Bool) (s : Agent) (r : Option Nat) (hp : s.phase = .awaitLlm) (hc : s.cancelled = false) :
    agentStep k s (.sys (.llmFailed ⟨.off, r⟩)) = s.failWith .off s.parent := by
  simp [agentStep, hp, hc, ProviderClass.retryable, ProviderClass.kind]

theorem off_ends_agentH (k : Payload → Bool) (s : Agent) (r : Option Nat) (hp : s.phase = .awaitLlm) (hc : s.cancelled = false) :
    agentStepH k s (.sys (.llmFailed ⟨.off, r⟩)) = s.failWith .off s.parent := by
  have h : ¬ overflowApplies s ⟨.off, r⟩ := by simp [overflowApplies]
  simp [agentStepH, h, off_ends_agent k s r hp hc]

/-- **The turn after a refused call asks for nothing more**: the agent is `failed`, and no effect is a model call (the report to the commissioner is the only effect). -/
theorem off_ends_turn (p : Profile) (t : Turn) (r : Option Nat) (hh : t.held = none) (hp : t.agent.phase = .awaitLlm) (hc : t.agent.cancelled = false) :
    (turnStep p t (.llmFailed ⟨.off, r⟩)).1.agent.phase = .failed ∧
    ∀ x ∈ (turnStep p t (.llmFailed ⟨.off, r⟩)).2, ∀ q, x ≠ .callLlm q := by
  simp only [turnStep, hh, Option.isSome_none, Bool.false_eq_true, ite_false, delegate, off_ends_agentH _ _ r hp hc, Agent.failWith]
  refine ⟨trivial, ?_⟩
  intro x hx q
  simp [liftEff] at hx
  subst hx
  simp

theorem off_no_call (k : Payload → Bool) (s : Agent) (r : Option Nat) (hp : s.phase = .awaitLlm) (hc : s.cancelled = false) :
    ∀ x ∈ (agentStep k s (.sys (.llmFailed ⟨.off, r⟩))).2, ∀ q, x ≠ .callLlm q := by
  rw [off_ends_agent k s r hp hc]
  intro x hx q
  simp [Agent.failWith] at hx
  subst hx
  simp

/-! ### The spawn boundary -/

/-- May a verb that would start `starts` members go on? Not when the switch is set and it would start one. -/
def spawnAllowed (off : Bool) (starts : Nat) : Bool := !off || starts == 0

/-- The words of a refused spawn: bracketed like every refusal, naming the verb; nothing was started and nothing was recorded. -/
def spawnRefusal (verb : String) : String :=
  "[refused: the off switch is set (LUNG_QUEUE=off or queue.off): " ++ verb ++ " would start a member, so it did nothing; the owner lifts the switch]"

theorem spawnAllowed_off (n : Nat) (h : 0 < n) : spawnAllowed true n = false := by
  simp [spawnAllowed]; omega

theorem spawnAllowed_on (n : Nat) : spawnAllowed false n = true := by simp [spawnAllowed]
theorem spawnAllowed_none (off : Bool) : spawnAllowed off 0 = true := by simp [spawnAllowed]

theorem spawnRefusal_names (v : String) : ∃ x y, spawnRefusal v = x ++ v ++ y :=
  ⟨"[refused: the off switch is set (LUNG_QUEUE=off or queue.off): ", " would start a member, so it did nothing; the owner lifts the switch]", by
    simp only [spawnRefusal, String.append_assoc]⟩

end LungSpec.Off
