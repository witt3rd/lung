import LungSpec.System
import LungSpec.Handoff
/-! # The existing agent step, as an instance of `Core` (decision 0007, migration step 2)

`agentCore` runs today's proved step (`agentStepH`) behind the closed alphabets of `System`. Events that the step does
not yet handle (tool results, memory, ticks) leave the state unchanged and emit nothing: they are the migration's
remaining work, each to be moved into the step with its own proofs. Observer deliveries are refused. -/
namespace LungSpec.System
open LungSpec

def liftEff : Effect → SEffect
  | .send t p => .send t p
  | .callLlm r => .callLlm r

def liftStep (r : Agent × List Effect) : Agent × List SEffect := (r.1, r.2.map liftEff)

def agentInit (p : Profile) : Agent :=
  Agent.init p.limits.budget p.limits.reserve p.limits.admitCap p.limits.window p.limits.followCap

/-- The agent's step over the closed alphabets. -/
def agentStepS (continues : Payload → Bool) (s : Agent) : SEvent → Agent × List SEffect
  | .deliver .observer e => (s, [.send e.sender (.failure .forbidden)])
  | .deliver _ e => liftStep (agentStepH continues s (.deliver e))
  | .llmReply t u _ _ => liftStep (agentStepH continues s (.sys (.llmReply t u)))
  | .llmFailed f => liftStep (agentStepH continues s (.sys (.llmFailed f)))
  | .cancel => liftStep (agentStepH continues s .cancel)
  | _ => (s, [])

/-- Today's agent permits exactly what it emits: sends and model calls. Everything else is denied until its
migration step gives it a policy. -/
def agentPolicy : Policy Agent where
  permitted _ _ x := match x with
    | .send _ _ => True
    | .callLlm _ => True
    | _ => False

/-- Spending never increases, through handoff and overflow recovery as well. -/
theorem failWith_spent (t : Agent) (k : FailureKind) (to : ActorId) : (t.failWith k to).1.spent = t.spent := by
  rfl

theorem stepH_spent_le (continues : Payload → Bool) (s : Agent) (ev : Event) :
    (agentStepH continues s ev).1.spent ≤ s.spent := by
  unfold agentStepH
  split
  · rename_i x u
    split
    · unfold handoffReply
      split
      · have h1 := charge_spent_le s u
        simp only [Agent.proceed]
        split
        · have h2 := issue_spent_le ((s.charge u).rebase x)
          have e : ((s.charge u).rebase x).spent = (s.charge u).spent := by
            simp [Agent.spent, rebase_budget, rebase_grace]
          omega
        · have e : ((s.charge u).rebase x).spent = (s.charge u).spent := by
            simp [Agent.spent, rebase_budget, rebase_grace]
          have := failWith_spent ((s.charge u).rebase x) .budgetExhausted ((s.charge u).rebase x).parent
          omega
      · have h1 := charge_spent_le s u
        have := failWith_spent (s.charge u) .oversized s.parent
        omega
    · exact step_spent_le _ _ _
  · rename_i f
    split
    · unfold overflowRecover
      have h := issue_spent_le ({ s with limit := ctxSize s.ctx * 3 / 4 } : Agent)
      simpa [Agent.spent] using h
    · exact step_spent_le _ _ _
  · exact step_spent_le _ _ _

theorem agentStepS_effs (continues : Payload → Bool) (s : Agent) (e : SEvent) :
    ∀ x ∈ (agentStepS continues s e).2, (∃ t p, x = SEffect.send t p) ∨ (∃ r, x = SEffect.callLlm r) := by
  intro x hx
  have key : ∀ r : Agent × List Effect, x ∈ (liftStep r).2 → (∃ t p, x = SEffect.send t p) ∨ (∃ r, x = SEffect.callLlm r) := by
    intro r hr
    simp only [liftStep, List.mem_map] at hr
    obtain ⟨y, _, rfl⟩ := hr
    cases y <;> simp [liftEff]
  cases e with
  | deliver ch env =>
    cases ch <;> simp only [agentStepS] at hx
    all_goals first | exact key _ hx | (simp at hx; subst hx; left; exact ⟨_, _, rfl⟩)
  | llmReply t u _ _ => exact key _ hx
  | llmFailed f => exact key _ hx
  | cancel => exact key _ hx
  | toolDone _ _ _ => simp [agentStepS] at hx
  | memoryReply _ _ => simp [agentStepS] at hx
  | tick _ => simp [agentStepS] at hx
  | gateDone _ _ _ => simp [agentStepS] at hx

theorem agentStepS_state (continues : Payload → Bool) (s : Agent) (e : SEvent) (hw : s.Wf) :
    (agentStepS continues s e).1.Wf ∧ (agentStepS continues s e).1.spent ≤ s.spent := by
  have key : ∀ ev : Event, (liftStep (agentStepH continues s ev)).1.Wf ∧ (liftStep (agentStepH continues s ev)).1.spent ≤ s.spent :=
    fun ev => ⟨stepH_wf hw, stepH_spent_le continues s ev⟩
  cases e with
  | deliver ch env => cases ch <;> simp only [agentStepS] <;> first | exact key _ | exact ⟨hw, Nat.le_refl _⟩
  | llmReply t u _ _ => exact key _
  | llmFailed f => exact key _
  | cancel => exact key _
  | toolDone _ _ _ => exact ⟨hw, Nat.le_refl _⟩
  | memoryReply _ _ => exact ⟨hw, Nat.le_refl _⟩
  | tick _ => exact ⟨hw, Nat.le_refl _⟩
  | gateDone _ _ _ => exact ⟨hw, Nat.le_refl _⟩

def agentInv (p : Profile) (s : Agent) : Prop := s.Wf ∧ s.spent ≤ p.limits.spendCap

/-- The existing agent is a `Core`: every law is discharged from the theorems it already had. -/
def agentCore (continues : Payload → Bool) : Core where
  State := Agent
  init := agentInit
  step _ s e := agentStepS continues s e
  policy := agentPolicy
  Inv := agentInv
  left := Agent.spent
  inv_init := fun p hp => ⟨Agent.init_wf _ _ _ _ _ _, by simp [agentInit, Agent.init, Agent.spent]; exact hp⟩
  left_init := fun p hp => by simp [agentInit, Agent.init, Agent.spent]; exact hp
  inv_step := fun p s e h => ⟨(agentStepS_state continues s e h.1).1, Nat.le_trans (agentStepS_state continues s e h.1).2 h.2⟩
  effects_permitted := fun p s e _ x hx => by
    rcases agentStepS_effs continues s e x hx with ⟨t, q, rfl⟩ | ⟨r, rfl⟩ <;> simp [agentPolicy]
  an_observer_cannot_prompt := fun p s env _ x hx => by simp [agentStepS, SEffect.acts] at hx ⊢; subst hx; rfl
  left_step := fun p s e h => (agentStepS_state continues s e h.1).2
  commission_is_a_kid := fun p s e _ x hx q b hxb => by
    rcases agentStepS_effs continues s e x hx with ⟨t, q', rfl⟩ | ⟨r, rfl⟩ <;> cases hxb
  cancel_starts_nothing := fun p s _ x hx => by
    have := (cancel_step (continues := continues) (s := s)).1
    simp [agentStepS, liftStep, agentStepH, this] at hx

/-- The system theorem, instantiated: the existing agent never overruns the spend cap its profile gave it, in any execution. -/
theorem agent_left_within_cap (continues : Payload → Bool) (p : Profile) (hp : p.Wf) {s : Agent}
    (h : Reach (agentCore continues) p s) : s.spent ≤ p.limits.spendCap :=
  reach_left_within_cap (agentCore continues) p hp h

/-- And its invariant holds in every execution. -/
theorem agent_inv_reach (continues : Payload → Bool) (p : Profile) (hp : p.Wf) {s : Agent}
    (h : Reach (agentCore continues) p s) : s.Wf := (reach_inv (agentCore continues) p hp h).1

/-- rung-fleet `an-observer-cannot-prompt`, for the existing agent: a delivery from an observer starts no work. -/
theorem agent_observer_cannot_prompt (continues : Payload → Bool) (p : Profile) (s : Agent) (env : Envelope)
    (h : (agentCore continues).Inv p s) :
    ∀ x ∈ ((agentCore continues).step p s (.deliver .observer env)).2, x.acts = false :=
  (agentCore continues).an_observer_cannot_prompt p s env h

/-- A cancel starts no work, for the existing agent. -/
theorem agent_cancel_starts_nothing (continues : Payload → Bool) (p : Profile) (s : Agent)
    (h : (agentCore continues).Inv p s) :
    ∀ x ∈ ((agentCore continues).step p s .cancel).2, x.acts = false :=
  (agentCore continues).cancel_starts_nothing p s h

end LungSpec.System
