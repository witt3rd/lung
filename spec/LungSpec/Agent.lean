import LungSpec.Actor
/-! # The agent loop (docs/decisions/0001-direction.md)

A single agent as a pure total `step`. It is commissioned with a prompt, calls the model, and
either reports the reply to its commissioner or loops (when `continues` says the reply asks for
another call) while it has call budget. Locked specification.
-/
namespace LungSpec

inductive Phase where
  | idle | awaitLlm | done | failed
  deriving DecidableEq, Repr

structure Agent where
  phase  : Phase
  parent : ActorId   -- who commissioned us; the only actor we ever address
  budget : Nat       -- LLM calls remaining
  deriving Repr

def Agent.init (budget : Nat) : Agent := ⟨.idle, 0, budget⟩

/-- Report codes (placeholder encoding until payloads are structured). -/
def failedCode : Payload := 0
def exhaustedCode : Payload := 1

/-- `continues x` : does reply `x` ask for another model call (e.g. a tool round-trip)? -/
def agentStep (continues : Payload → Bool) (s : Agent) : Event → Agent × List Effect
  | .deliver e =>
    match s.phase with
    | .idle =>
      match s.budget with
      | 0 => ({ s with phase := .failed, parent := e.sender }, [.send e.sender exhaustedCode])
      | b + 1 => (⟨.awaitLlm, e.sender, b⟩, [.callLlm e.payload])
    | _ => (s, [])
  | .sys (.llmReply x) =>
    match s.phase with
    | .awaitLlm =>
      if continues x then
        match s.budget with
        | 0 => ({ s with phase := .done }, [.send s.parent x])
        | b + 1 => ({ s with budget := b }, [.callLlm x])
      else ({ s with phase := .done }, [.send s.parent x])
    | _ => (s, [])
  | .sys .llmFailed =>
    match s.phase with
    | .awaitLlm => ({ s with phase := .failed }, [.send s.parent failedCode])
    | _ => (s, [])
  | .sys (.refused _ _) => (s, [])

section
variable (continues : Payload → Bool) (s : Agent) (ev : Event)

/-- One step requests at most one effect. -/
theorem step_at_most_one : ((agentStep continues s ev).2).length ≤ 1 := by
  cases ev with
  | deliver e =>
    simp only [agentStep]; split
    · split <;> simp
    · simp
  | sys se =>
    cases se <;> simp only [agentStep] <;> (try split) <;> (try split) <;> (try split) <;> simp

/-- The budget never grows. -/
theorem step_budget_le : (agentStep continues s ev).1.budget ≤ s.budget := by
  cases ev with
  | deliver e =>
    simp only [agentStep]; split
    · split <;> simp_all
    · simp
  | sys se =>
    cases se <;> simp only [agentStep] <;> (try split) <;> (try split) <;> (try split)
      <;> simp_all

/-- A model call costs exactly one unit of budget, and is impossible with none. -/
theorem call_costs_budget {p : Payload} (h : Effect.callLlm p ∈ (agentStep continues s ev).2) :
    s.budget = (agentStep continues s ev).1.budget + 1 := by
  cases ev with
  | deliver e =>
    simp only [agentStep] at h ⊢; split at h
    · split at h <;> simp_all
    · simp at h
  | sys se =>
    cases se <;> simp only [agentStep] at h ⊢ <;> (try split at h) <;> (try split at h)
      <;> (try split at h) <;> simp_all

/-- Issuing a call puts the agent in `awaitLlm`. -/
theorem call_sets_await {p : Payload} (h : Effect.callLlm p ∈ (agentStep continues s ev).2) :
    (agentStep continues s ev).1.phase = .awaitLlm := by
  cases ev with
  | deliver e =>
    simp only [agentStep] at h ⊢; split at h
    · split at h <;> simp_all
    · simp at h
  | sys se =>
    cases se <;> simp only [agentStep] at h ⊢ <;> (try split at h) <;> (try split at h)
      <;> (try split at h) <;> simp_all

/-- Pairing: a call is only ever issued from `idle` on a commission, or from `awaitLlm` on the
reply to the previous call. So calls never overlap. -/
theorem call_only_when_ready {p : Payload} (h : Effect.callLlm p ∈ (agentStep continues s ev).2) :
    (s.phase = .idle ∧ ∃ e, ev = .deliver e) ∨ (s.phase = .awaitLlm ∧ ∃ x, ev = .sys (.llmReply x)) := by
  cases ev with
  | deliver e =>
    left
    simp only [agentStep] at h; split at h
    · rename_i hp; exact ⟨hp, e, rfl⟩
    · simp at h
  | sys se =>
    right
    cases se with
    | refused _ _ => simp [agentStep] at h
    | llmFailed => simp only [agentStep] at h; split at h <;> simp_all
    | llmReply x =>
      simp only [agentStep] at h; split at h
      · rename_i hp; exact ⟨hp, x, rfl⟩
      · simp at h

/-- `done` and `failed` are absorbing. -/
theorem terminal_absorbing (h : s.phase = .done ∨ s.phase = .failed) :
    agentStep continues s ev = (s, []) := by
  rcases h with h | h <;>
  · cases ev with
    | deliver e => simp [agentStep, h]
    | sys se => cases se <;> simp [agentStep, h]

/-- The agent only ever addresses its commissioner. -/
theorem sends_only_to_parent {to p : Payload} (h : Effect.send to p ∈ (agentStep continues s ev).2) :
    to = (agentStep continues s ev).1.parent := by
  cases ev with
  | deliver e =>
    simp only [agentStep] at h ⊢; split at h
    · split at h <;> simp_all
    · simp at h
  | sys se =>
    cases se <;> simp only [agentStep] at h ⊢ <;> (try split at h) <;> (try split at h)
      <;> (try split at h) <;> simp_all
end

/-! Sanity: the spec is not vacuous. -/
example : (agentStep (fun _ => false) (Agent.init 2) (.deliver ⟨7, 42⟩)).1.phase = .awaitLlm := rfl
example : (agentStep (fun _ => false) (Agent.init 0) (.deliver ⟨7, 42⟩)).1.phase = .failed := rfl
example : (agentStep (fun _ => false) ⟨.awaitLlm, 7, 1⟩ (.sys (.llmReply 5))).1.phase = .done := rfl
example : (agentStep (fun _ => true) ⟨.awaitLlm, 7, 1⟩ (.sys (.llmReply 5))).1.budget = 0 := rfl

end LungSpec
