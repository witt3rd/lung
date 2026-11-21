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

/-- A result from a handler: its excerpted text if it fits the agent's admission cap, a typed failure otherwise, so
admission can never refuse it and the call stays paired. -/
def resultPayload (cap handle size : Nat) : Payload :=
  if size ≤ cap then .ref handle size else .failure .oversized

theorem resultPayload_size (cap handle size : Nat) : (resultPayload cap handle size).size ≤ cap := by
  unfold resultPayload; split <;> simp_all [Payload.size]

/-- **Remember** (`memoryReply`): a recalled memory block enters the context as ONE block, appended at the end, through the same admission door as a tool result (`resultPayload`: whole if its stored
text fits the cap, a typed `oversized` failure otherwise, never refused, never a hole). Nothing but `ctx` changes (`remember_ctx_only`): not the phase, the budget, the pending steers, the follow-ups, the call in
flight or the cancel flag. So it cannot start, steer or stop work, and no effect comes with it. Before the commission (`idle`) the block goes in ahead of the brief, which is how a recall precedes the first call;
while a call is in flight it is appended behind that call's context (`Wf`'s prefix clause is kept) and ahead of its reply; after the end (`done`, `failed`) it is dropped: nothing reads that context again. The
source stamped on it is the commissioner's, as every machine-made block's is (a tool result, a handoff note): the quotation fence of `MemoryWire.render` is what marks it as data. -/
def _root_.LungSpec.Agent.remember (s : Agent) (h n : Nat) : Agent :=
  match s.phase with
  | .idle | .awaitLlm => { s with ctx := s.ctx ++ [.user s.parent (resultPayload s.admitCap h n)] }
  | .done | .failed => s

/-- **Only the context changes**: whatever the phase, putting the context back as it was gives the agent it was. The phase, budget, grace, attempts, call in flight, epoch, cancel flag, steers and follow-ups are all
untouched, so a memory block starts no call, steers nothing and stops nothing. -/
theorem remember_ctx_only (s : Agent) (h n : Nat) : { s.remember h n with ctx := s.ctx } = s := by
  unfold Agent.remember; split <;> rfl

theorem remember_spent (s : Agent) (h n : Nat) : (s.remember h n).spent = s.spent := by
  unfold Agent.remember; split <;> rfl

theorem remember_phase (s : Agent) (h n : Nat) : (s.remember h n).phase = s.phase := by
  unfold Agent.remember; split <;> rfl

/-- The invariant survives: the block is admitted (it fits the cap or is a typed failure) and the call in flight keeps its prefix. -/
theorem remember_wf {s : Agent} (hw : s.Wf) (h n : Nat) : (s.remember h n).Wf := by
  unfold Agent.remember
  split
  all_goals first | exact hw | skip
  all_goals
    obtain ⟨h1, h2, h3, h4, h4e, h5⟩ := hw
    refine ⟨h1, h2, h3, fun hp => (h4 hp).trans (List.prefix_append _ _), h4e, ?_⟩
    intro b hb
    simp only [List.mem_append, List.mem_singleton] at hb
    rcases hb with ((hb | rfl) | hb) | hb
    · exact h5 b (by simp [hb])
    · exact resultPayload_size _ _ _
    · exact h5 b (by simp [hb])
    · exact h5 b (by simp [hb])

/-- The agent's step over the closed alphabets. -/
def agentStepS (continues : Payload → Bool) (s : Agent) : SEvent → Agent × List SEffect
  | .deliver .observer e => (s, [.send e.sender (.failure .forbidden)])
  | .deliver _ e => liftStep (agentStepH continues s (.deliver e))
  | .llmReply t u _ _ => liftStep (agentStepH continues s (.sys (.llmReply t u)))
  | .llmFailed f => liftStep (agentStepH continues s (.sys (.llmFailed f)))
  | .cancel => liftStep (agentStepH continues s .cancel)
  | .memoryReply _ h n => (s.remember h n, [])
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
  | memoryReply _ _ _ => simp [agentStepS] at hx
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
  | memoryReply _ h n => exact ⟨remember_wf hw h n, Nat.le_of_eq (remember_spent s h n)⟩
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
  memory_records_only := fun _ _ _ _ _ _ x hx => by simp [agentStepS] at hx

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
