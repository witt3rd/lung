import LungSpec.Verifier
/-! # More of the system theorem (decision 0007 section 3)

* **A model call needs budget.** A new model call is emitted only when the agent can still pay for it (`canCall`); the one exception is
  the retry of the call already in flight, after a transient failure, which spends nothing new. So the spend cap is a hard stop.
* **The channel rule over the closed alphabets.** The machine addresses only its commissioner (or the sender of an input it refused).

Every conditional theorem has a concrete non-vacuity witness at the bottom of the file. -/

namespace LungSpec.System
open LungSpec

theorem canCall_iff (s : Agent) : s.canCall = true ↔ 0 < s.spent := by
  unfold Agent.canCall Agent.spent
  cases s.grace <;> simp

theorem charge_canCall (s : Agent) (u : Nat) (h : (s.charge u).canCall = true) : s.canCall = true := by
  simp only [Agent.canCall, Agent.charge, Bool.or_eq_true, decide_eq_true_eq] at h ⊢
  rcases h with h | h
  · left; have h' := of_decide_eq_true h; omega
  · right; exact h

/-- A call is emitted by a step only if the agent could pay for it, except the retry of the call in flight (a transient failure). -/
theorem call_needs_budget (continues : Payload → Bool) (s : Agent) (ev : Event) {r : LlmReq}
    (h : Effect.callLlm r ∈ (agentStep continues s ev).2) :
    (∃ f, ev = .sys (.llmFailed f)) ∨ s.canCall = true := by
  cases ev with
  | deliver e =>
    right
    revert h
    simp only [agentStep]
    repeat' split
    all_goals intro h
    all_goals first | (simp [Agent.issue, Agent.failWith] at h; done) | skip
    all_goals simp_all [Agent.canCall]
  | cancel => simp only [agentStep] at h; repeat' split at h; all_goals simp at h
  | sys se =>
    cases se with
    | refused _ _ _ => simp [agentStep] at h
    | llmFailed f => left; exact ⟨f, rfl⟩
    | llmReply x u =>
      right
      revert h
      simp only [agentStep]
      repeat' split
      all_goals intro h
      all_goals first | (simp [Agent.issue, Agent.failWith] at h; done) | skip
      all_goals first | (simp at h; done) | skip
      all_goals first | exact charge_canCall s u (by simp_all [Agent.canCall, Agent.charge]) | skip
      all_goals simp_all [Agent.canCall, Agent.charge]
      all_goals omega

theorem stepH_call_needs_budget (continues : Payload → Bool) (s : Agent) (ev : Event) {r : LlmReq}
    (h : Effect.callLlm r ∈ (agentStepH continues s ev).2) :
    (∃ f, ev = .sys (.llmFailed f)) ∨ s.canCall = true := by
  unfold agentStepH at h
  split at h
  · rename_i x u
    split at h
    · right
      unfold handoffReply at h
      split at h
      · simp only [Agent.proceed] at h
        split at h
        · rename_i hc
          apply charge_canCall s u
          simpa [Agent.canCall, rebase_budget, rebase_grace] using hc
        · simp [Agent.failWith] at h
      · simp [Agent.failWith] at h
    · exact call_needs_budget continues s _ h
  · rename_i f; left; exact ⟨f, rfl⟩
  · exact call_needs_budget continues s _ h

/-- Buffering a delivery for an agent waiting on a call changes neither its budget nor its grace call. -/
theorem stepH_deliver_pay (a : Agent) (e : Envelope) (h : a.phase = .awaitLlm) :
    (agentStepH (fun _ => false) a (.deliver e)).1.budget = a.budget ∧
    (agentStepH (fun _ => false) a (.deliver e)).1.grace = a.grace := by
  simp only [agentStepH, agentStep, h]
  repeat' split
  all_goals simp_all

theorem injectAll_canCall (ps : List Payload) : ∀ (a : Agent), a.phase = .awaitLlm →
    (injectAll a ps).canCall = a.canCall := by
  induction ps with
  | nil => intro a _; simp [injectAll]
  | cons x xs ih =>
    intro a h
    have k := stepH_deliver_keeps a ⟨a.parent, x⟩ h
    have pay := stepH_deliver_pay a ⟨a.parent, x⟩ h
    have ih' := ih (agentStepH (fun _ => false) a (.deliver ⟨a.parent, x⟩)).1 k.1
    simp only [injectAll, List.foldl_cons] at ih' ⊢
    rw [ih']
    simp [Agent.canCall, pay.1, pay.2]

theorem lift_call {r : LlmReq} {r0 : Agent × List Effect} (h : SEffect.callLlm r ∈ r0.2.map liftEff) : Effect.callLlm r ∈ r0.2 := by
  simp only [List.mem_map] at h
  obtain ⟨y, hy, hl⟩ := h
  cases y <;> simp [liftEff] at hl
  subst hl; exact hy

theorem settle_call (t : Turn) {r : LlmReq} (h : SEffect.callLlm r ∈ (Turn.settle t).2) (hp : t.agent.phase = .awaitLlm) :
    t.agent.canCall = true := by
  unfold Turn.settle at h
  split at h
  · simp at h
  · rename_i x u _
    have := stepH_call_needs_budget (fun _ => true) (injectAll t.agent (orderedResults t.batch t.got)) (.sys (.llmReply x u)) (lift_call h)
    rcases this with ⟨f, hf⟩ | hc
    · cases hf
    · rw [injectAll_canCall _ _ hp] at hc; exact hc

theorem settleGate_call (t : Turn) (pass : Bool) (fb : Payload) {r : LlmReq}
    (h : SEffect.callLlm r ∈ (Turn.settleGate t pass fb).2) (hp : t.agent.phase = .awaitLlm) : t.agent.canCall = true := by
  unfold Turn.settleGate at h
  split at h
  · simp at h
  · rename_i x u _
    by_cases hpass : pass = true
    · simp only [hpass, ite_true] at h
      have := stepH_call_needs_budget (fun _ => false) t.agent (.sys (.llmReply x u)) (lift_call h)
      rcases this with ⟨f, hf⟩ | hc
      · cases hf
      · exact hc
    · have hp' : pass = false := by simpa using hpass
      simp only [hp', Bool.false_eq_true, ite_false] at h
      have := stepH_call_needs_budget (fun _ => true) (injectAll t.agent [fb]) (.sys (.llmReply x u)) (lift_call h)
      rcases this with ⟨f, hf⟩ | hc
      · cases hf
      · rw [injectAll_canCall _ _ hp] at hc; exact hc

/-- **A model call needs budget.** The tool-carrying machine emits a model call only if the agent can still pay for it, except the retry
of the call in flight after a failure. With the invariant that spend only falls, the cap is a hard stop. -/
theorem settleOr_call (p : Profile) (t : Turn) {r : LlmReq} (h : SEffect.callLlm r ∈ (Turn.settleOr p t).2) (hp : t.agent.phase = .awaitLlm) :
    t.agent.canCall = true := by
  by_cases he : Turn.endsRun p t = true
  · simp only [Turn.settleOr, he, ite_true, Turn.settleEnd] at h
    exact settleGate_call t true (.failure .config) h hp
  · have he' : Turn.endsRun p t = false := by simpa using he
    rw [Turn.settleOr_of_not_ends he'] at h
    exact settle_call t h hp

theorem turnStep_call_needs_budget (p : Profile) (t : Turn) (hI : Turn.Inv p t) (e : SEvent) {r : LlmReq}
    (h : SEffect.callLlm r ∈ (turnStep p t e).2) : (∃ f, e = .llmFailed f) ∨ 0 < t.agent.spent := by
  have hheld : t.held.isSome → t.agent.phase = .awaitLlm := hI.2.2.1
  have fin : ∀ (r0 : Agent × List Effect), SEffect.callLlm r ∈ r0.2.map liftEff → Effect.callLlm r ∈ r0.2 := fun r0 h0 => lift_call h0
  cases e with
  | deliver ch env =>
    right
    cases ch <;> simp only [turnStep, delegate] at h
    · rcases stepH_call_needs_budget (fun _ => false) t.agent (.deliver env) (fin _ h) with ⟨f, hf⟩ | hc
      · cases hf
      · exact (canCall_iff _).1 hc
    · rcases stepH_call_needs_budget (fun _ => false) t.agent (.deliver env) (fin _ h) with ⟨f, hf⟩ | hc
      · cases hf
      · exact (canCall_iff _).1 hc
    · simp at h
  | cancel =>
    right
    simp only [turnStep, delegate] at h
    rcases stepH_call_needs_budget (fun _ => false) t.agent .cancel (fin _ h) with ⟨f, hf⟩ | hc
    · cases hf
    · exact (canCall_iff _).1 hc
  | llmFailed f => left; exact ⟨f, rfl⟩
  | llmReply x u calls trunc =>
    right
    simp only [turnStep] at h
    split at h
    · simp at h
    · split at h
      · rename_i htt
        have hp : t.agent.phase = .awaitLlm := by
          simp only [toolTurn, Bool.and_eq_true, decide_eq_true_eq] at htt; exact htt.1.1.1.1.1
        split at h
        · have hc := settleOr_call p _ h hp
          exact (canCall_iff _).1 hc
        · simp at h
      · split at h
        · simp at h
        · rcases stepH_call_needs_budget (fun _ => false) t.agent (.sys (.llmReply x u)) (fin _ h) with ⟨f, hf⟩ | hc
          · cases hf
          · exact (canCall_iff _).1 hc
  | toolDone r' hd n =>
    right
    simp only [turnStep] at h
    split at h
    · rename_i hout
      have hh : t.held.isSome := by simp [outstanding] at hout; exact hout.1.1
      split at h
      · have hc := settleOr_call p _ h (hheld hh)
        exact (canCall_iff _).1 hc
      · simp at h
    · simp at h
  | gateDone pass hd n =>
    right
    simp only [turnStep] at h
    split at h
    · rename_i hc
      have hh : t.held.isSome := by simp at hc; exact hc.2
      have hc := settleGate_call _ _ _ h (hheld hh)
      exact (canCall_iff _).1 hc
    · simp at h
  | memoryReply _ _ _ => simp [turnStep] at h
  | tick _ => simp [turnStep] at h

/-- The statement of `CallsNeedBudget` (System.lean) holds for the tool-carrying machine. -/
theorem turnCore_calls_need_budget : CallsNeedBudget turnCore := by
  intro p t e hI x hx r hxr
  subst hxr
  exact turnStep_call_needs_budget p t hI e hx

/-! ## The channel rule over the closed alphabets -/

theorem rebase_parent (t : Agent) (n : Payload) : (t.rebase n).parent = t.parent := by
  cases hc : t.ctx <;> simp [Agent.rebase, hc]

theorem stepH_sends (continues : Payload → Bool) (s : Agent) (ev : Event) {to : ActorId} {p : Payload}
    (h : Effect.send to p ∈ (agentStepH continues s ev).2) :
    to = (agentStepH continues s ev).1.parent ∨ ∃ e, ev = .deliver e ∧ to = e.sender := by
  revert h
  unfold agentStepH
  split
  · rename_i x u
    split
    · intro h
      left
      unfold handoffReply at h ⊢
      by_cases hcap : x.size ≤ s.admitCap
      · simp only [hcap, ↓reduceIte] at h ⊢
        simp only [Agent.proceed] at h ⊢
        by_cases hc : ((s.charge u).rebase x).canCall = true
        · simp only [hc, ↓reduceIte] at h
          simp [Agent.issue] at h
        · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h ⊢
          simp_all [Agent.failWith, Agent.charge, rebase_parent]
      · simp only [hcap, ↓reduceIte] at h ⊢
        simp_all [Agent.failWith, Agent.charge]
    · intro h; exact sends_only_to_parent_or_sender continues s _ h
  · rename_i f
    split
    · intro h; left; simp [overflowRecover, Agent.issue] at h
    · intro h; exact sends_only_to_parent_or_sender continues s _ h
  · intro h; exact sends_only_to_parent_or_sender continues s _ h

theorem lift_send {to : ActorId} {pl : Payload} {r0 : Agent × List Effect} (h : SEffect.send to pl ∈ r0.2.map liftEff) :
    Effect.send to pl ∈ r0.2 := by
  simp only [List.mem_map] at h
  obtain ⟨y, hy, hl⟩ := h
  cases y <;> simp [liftEff] at hl
  obtain ⟨rfl, rfl⟩ := hl; exact hy

theorem settle_sends (t : Turn) {to : ActorId} {pl : Payload} (h : SEffect.send to pl ∈ (Turn.settle t).2) :
    to = (Turn.settle t).1.agent.parent := by
  unfold Turn.settle at h ⊢
  split at h
  · simp at h
  · rename_i x u _
    rcases stepH_sends (fun _ => true) (injectAll t.agent (orderedResults t.batch t.got)) (.sys (.llmReply x u)) (lift_send h) with h1 | ⟨e, he, _⟩
    · simpa using h1
    · cases he

theorem settleGate_sends (t : Turn) (pass : Bool) (fb : Payload) {to : ActorId} {pl : Payload}
    (h : SEffect.send to pl ∈ (Turn.settleGate t pass fb).2) : to = (Turn.settleGate t pass fb).1.agent.parent := by
  unfold Turn.settleGate at h ⊢
  split at h
  · simp at h
  · rename_i x u _
    by_cases hp : pass = true
    · simp only [hp, ite_true] at h ⊢
      rcases stepH_sends (fun _ => false) t.agent (.sys (.llmReply x u)) (lift_send h) with h1 | ⟨e, he, _⟩
      · simpa using h1
      · cases he
    · have hp' : pass = false := by simpa using hp
      simp only [hp', Bool.false_eq_true, ite_false] at h ⊢
      rcases stepH_sends (fun _ => true) (injectAll t.agent [fb]) (.sys (.llmReply x u)) (lift_send h) with h1 | ⟨e, he, _⟩
      · simpa using h1
      · cases he

theorem settleOr_sends (p : Profile) (t : Turn) {to : ActorId} {pl : Payload} (h : SEffect.send to pl ∈ (Turn.settleOr p t).2) :
    to = (Turn.settleOr p t).1.agent.parent := by
  by_cases he : Turn.endsRun p t = true
  · simp only [Turn.settleOr, he, ite_true, Turn.settleEnd] at h ⊢
    exact settleGate_sends t true (.failure .config) h
  · have he' : Turn.endsRun p t = false := by simpa using he
    rw [Turn.settleOr_of_not_ends he'] at h ⊢
    exact settle_sends t h

theorem pair_eq {α β : Type} {a : α × β} {x : α} {y : β} (h : a = (x, y)) : a.1 = x ∧ a.2 = y := ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩

/-- **The channel rule, over the closed alphabets.** The tool-carrying machine sends only to its commissioner, or back to the sender of an
input it refused. -/
theorem turnStep_sends (p : Profile) (t : Turn) (e : SEvent) {to : ActorId} {pl : Payload}
    (h : SEffect.send to pl ∈ (turnStep p t e).2) :
    to = (turnStep p t e).1.agent.parent ∨ ∃ ch env, e = .deliver ch env ∧ to = env.sender := by
  generalize hts : turnStep p t e = r at h ⊢
  obtain ⟨t', effs⟩ := r
  simp only [] at h ⊢
  cases e with
  | deliver ch env =>
    cases ch <;> simp only [turnStep, delegate] at hts
    · simp only [Prod.mk.injEq] at hts
      obtain ⟨rfl, rfl⟩ := hts
      rcases stepH_sends (fun _ => false) t.agent (.deliver env) (lift_send h) with h1 | ⟨e', he, hs⟩
      · left; exact h1
      · right; cases he; exact ⟨.owner, env, rfl, hs⟩
    · simp only [Prod.mk.injEq] at hts
      obtain ⟨rfl, rfl⟩ := hts
      rcases stepH_sends (fun _ => false) t.agent (.deliver env) (lift_send h) with h1 | ⟨e', he, hs⟩
      · left; exact h1
      · right; cases he; exact ⟨.peer, env, rfl, hs⟩
    · simp only [Prod.mk.injEq] at hts
      obtain ⟨rfl, rfl⟩ := hts
      right; simp at h; exact ⟨.observer, env, rfl, h.1⟩
  | cancel =>
    simp only [turnStep, delegate, Prod.mk.injEq] at hts
    obtain ⟨rfl, rfl⟩ := hts
    have := lift_send h
    simp [agentStepH, agentStep] at this
    repeat' split at this
    all_goals simp at this
  | llmFailed f =>
    left
    simp only [turnStep] at hts
    split at hts
    · simp only [Prod.mk.injEq] at hts; obtain ⟨rfl, rfl⟩ := hts; simp at h
    · simp only [delegate, Prod.mk.injEq] at hts; obtain ⟨rfl, rfl⟩ := hts
      rcases stepH_sends (fun _ => false) t.agent (.sys (.llmFailed f)) (lift_send h) with h1 | ⟨e', he, _⟩
      · exact h1
      · cases he
  | llmReply x u calls trunc =>
    left
    simp only [turnStep] at hts
    split at hts
    · simp only [Prod.mk.injEq] at hts; obtain ⟨rfl, rfl⟩ := hts; simp at h
    · split at hts
      · split at hts
        · obtain ⟨h1, h2⟩ := pair_eq hts
          rw [← h1]; rw [← h2] at h; exact settleOr_sends p _ h
        · simp only [Prod.mk.injEq] at hts; obtain ⟨rfl, rfl⟩ := hts; simp at h
      · split at hts
        · simp only [Prod.mk.injEq] at hts; obtain ⟨rfl, rfl⟩ := hts; simp at h
        · simp only [delegate, Prod.mk.injEq] at hts; obtain ⟨rfl, rfl⟩ := hts
          rcases stepH_sends (fun _ => false) t.agent (.sys (.llmReply x u)) (lift_send h) with h1 | ⟨e', he, _⟩
          · exact h1
          · cases he
  | toolDone r hd n =>
    left
    simp only [turnStep] at hts
    split at hts
    · split at hts
      · obtain ⟨h1, h2⟩ := pair_eq hts
        rw [← h1]; rw [← h2] at h; exact settleOr_sends p _ h
      · simp only [Prod.mk.injEq] at hts; obtain ⟨rfl, rfl⟩ := hts; simp at h
    · simp only [Prod.mk.injEq] at hts; obtain ⟨rfl, rfl⟩ := hts; simp at h
  | gateDone pass hd n =>
    left
    simp only [turnStep] at hts
    split at hts
    · obtain ⟨h1, h2⟩ := pair_eq hts
      rw [← h1]; rw [← h2] at h; exact settleGate_sends _ _ _ h
    · simp only [Prod.mk.injEq] at hts; obtain ⟨rfl, rfl⟩ := hts; simp at h
  | memoryReply _ _ _ => simp only [turnStep, Prod.mk.injEq] at hts; obtain ⟨rfl, rfl⟩ := hts; simp at h
  | tick _ => simp only [turnStep, Prod.mk.injEq] at hts; obtain ⟨rfl, rfl⟩ := hts; simp at h

/-! ## The remaining clauses, stated for the machine that runs -/

/-- **Every effect the machine emits is permitted by its profile's policy**, for the tool-carrying machine and for the journaled one. -/
theorem turnCore_effects_permitted (p : Profile) (t : Turn) (e : SEvent) (h : turnCore.Inv p t) :
    ∀ x ∈ (turnCore.step p t e).2, turnCore.policy.permitted p t x := turnCore.effects_permitted p t e h

theorem journaled_turn_effects_permitted (p : Profile) (t : Turn) (e : SEvent) (h : turnCore.Inv p t) :
    ∀ x ∈ ((journaled turnCore).step p t e).2, (journaled turnCore).policy.permitted p t x :=
  (journaled turnCore).effects_permitted p t e h

/-- **The stop says why.** When the agent cannot pay for the next call it ends, and tells its commissioner that the budget is exhausted. -/
theorem proceed_exhausted (s3 : Agent) (h : s3.canCall = false) : s3.proceed = s3.failWith .budgetExhausted s3.parent := by
  simp [Agent.proceed, h]

/-! ### Non-vacuity witnesses -/

private def witnessAgentIdle : Agent :=
  { agentInit witnessProfile with parent := 1 }

private def witnessAgentAwait : Agent :=
  { witnessAgentIdle with phase := .awaitLlm, attempts := 3 }

private def witnessAgentZero : Agent :=
  { witnessAgentAwait with budget := 0, grace := false }

private def witnessTurnAwait : Turn :=
  { agent := witnessAgentAwait }

private def witnessCall1 : ToolCall :=
  ⟨1, 1, 5⟩

private def witnessTurnHeld : Turn :=
  { agent := witnessAgentAwait
    batch := [witnessCall1]
    got := [(⟨1, .ok 1⟩, .ref 1 1)]
    held := some (.ref 2 2, 1) }

private def witnessTurnHeldZero : Turn :=
  { witnessTurnHeld with agent := witnessAgentZero }

private def witnessTurnChecking : Turn :=
  { agent := witnessAgentAwait
    held := some (.ref 2 2, 1)
    checking := true }

private def witnessEndProfile : Profile :=
  { witnessProfile with finishTool := 99 }

private def witnessTurnHeldEnd : Turn :=
  { agent := witnessAgentAwait
    batch := [⟨1, 99, 0⟩]
    got := [(⟨1, .ok 0⟩, .ref 1 0)]
    held := some (.ref 2 2, 1) }

private def witnessFail : ProviderFailure :=
  ⟨.transport, none⟩

private def witnessEnv : Envelope :=
  ⟨7, .ref 3 3⟩

/-- Non-vacuity for `canCall_iff`, `charge_canCall`, and `proceed_exhausted`:
    `witnessAgentIdle` can pay (`0 < spent`), charging preserves `canCall`, and `witnessAgentZero` cannot pay and fails with `budgetExhausted`. -/
example :
    witnessAgentIdle.canCall = true ∧ 0 < witnessAgentIdle.spent ∧
    (witnessAgentAwait.charge 1).canCall = true ∧
    witnessAgentZero.canCall = false ∧
    witnessAgentZero.proceed = witnessAgentZero.failWith .budgetExhausted witnessAgentZero.parent := by
  refine ⟨rfl, by decide, by decide, rfl, proceed_exhausted witnessAgentZero rfl⟩

/-- Non-vacuity for `call_needs_budget`, `stepH_call_needs_budget`, and `lift_call`:
    both a budget-backed delivery and a retry on `llmFailed` emit `callLlm` (and lift through `liftEff`). -/
example :
    (∃ r, Effect.callLlm r ∈ (agentStep (fun _ => false) witnessAgentIdle (.deliver witnessEnv)).2 ∧
      SEffect.callLlm r ∈ (agentStep (fun _ => false) witnessAgentIdle (.deliver witnessEnv)).2.map liftEff) ∧
    (∃ r, Effect.callLlm r ∈ (agentStepH (fun _ => false) witnessAgentZero (.sys (.llmFailed witnessFail))).2) := by
  refine ⟨⟨(agentStep (fun _ => false) witnessAgentIdle (.deliver witnessEnv)).1.req, ?_, ?_⟩,
    ⟨{ witnessAgentZero.req with delayMs := retryDelay (maxAttempts - 3) witnessFail }, ?_⟩⟩
  · simp [agentStep, witnessAgentIdle, witnessEnv, Agent.canCall, Agent.issue, Agent.fit, Agent.fitCtx,
      Agent.init, ctxSize, Policy.elideAtOf, agentInit, witnessProfile, Payload.size]
  · simp [agentStep, liftEff, witnessAgentIdle, witnessEnv, Agent.canCall, Agent.issue, Agent.fit, Agent.fitCtx,
      Agent.init, ctxSize, Policy.elideAtOf, agentInit, witnessProfile, Payload.size]
  · simp [agentStepH, overflowApplies, agentStep, witnessAgentZero, witnessAgentAwait, witnessAgentIdle,
      agentInit, witnessProfile, Agent.init, witnessFail, ProviderClass.retryable, ProviderClass.floor]

/-- Non-vacuity for `stepH_deliver_pay` and `injectAll_canCall`:
    buffering a delivery while `awaitLlm` leaves budget, grace, and `canCall` unchanged. -/
example :
    witnessAgentAwait.phase = .awaitLlm ∧
    (agentStepH (fun _ => false) witnessAgentAwait (.deliver witnessEnv)).1.budget = witnessAgentAwait.budget ∧
    (agentStepH (fun _ => false) witnessAgentAwait (.deliver witnessEnv)).1.grace = witnessAgentAwait.grace ∧
    (injectAll witnessAgentAwait [.ref 1 1]).canCall = witnessAgentAwait.canCall :=
  ⟨rfl,
    (stepH_deliver_pay witnessAgentAwait witnessEnv rfl).1,
    (stepH_deliver_pay witnessAgentAwait witnessEnv rfl).2,
    injectAll_canCall [.ref 1 1] witnessAgentAwait rfl⟩

/-- Non-vacuity for `settle_call`, `settleGate_call`, and `settleOr_call`:
    settling a held tool turn, a refused finish gate, or `settleOr` emits `SEffect.callLlm` when `awaitLlm`. -/
example :
    witnessTurnHeld.agent.phase = .awaitLlm ∧
    (∃ r, SEffect.callLlm r ∈ (Turn.settle witnessTurnHeld).2) ∧
    (∃ r, SEffect.callLlm r ∈ (Turn.settleGate witnessTurnChecking false (.failure .config)).2) ∧
    (∃ r, SEffect.callLlm r ∈ (Turn.settleOr witnessProfile witnessTurnHeld).2) := by
  refine ⟨rfl,
    ⟨(Turn.settle witnessTurnHeld).1.agent.req, ?_⟩,
    ⟨(Turn.settleGate witnessTurnChecking false (.failure .config)).1.agent.req, ?_⟩,
    ⟨(Turn.settleOr witnessProfile witnessTurnHeld).1.agent.req, ?_⟩⟩
  · simp [Turn.settle, witnessTurnHeld, orderedResults, witnessCall1, injectAll, agentStepH, agentStep,
      witnessAgentAwait, witnessAgentIdle, agentInit, witnessProfile, Agent.init, Agent.charge,
      Agent.canCall, Agent.issue, Agent.fit, Agent.fitCtx, Agent.wouldStop, ctxSize, Policy.elideAtOf,
      Payload.size, Block.size, liftEff]
  · simp [Turn.settleGate, witnessTurnChecking, injectAll, agentStepH, agentStep,
      witnessAgentAwait, witnessAgentIdle, agentInit, witnessProfile, Agent.init, Agent.charge,
      Agent.canCall, Agent.issue, Agent.fit, Agent.fitCtx, Agent.wouldStop, ctxSize, Policy.elideAtOf,
      Payload.size, Block.size, liftEff]
  · simp [Turn.settleOr, Turn.endsRun, witnessProfile, Turn.settle, witnessTurnHeld, orderedResults,
      witnessCall1, injectAll, agentStepH, agentStep, witnessAgentAwait, witnessAgentIdle, agentInit,
      Agent.init, Agent.charge, Agent.canCall, Agent.issue, Agent.fit, Agent.fitCtx, Agent.wouldStop,
      ctxSize, Policy.elideAtOf, Payload.size, Block.size, liftEff]

/-- Non-vacuity for `turnStep_call_needs_budget` and `turnCore_calls_need_budget`:
    delivering to an idle turn satisfies `Turn.Inv`, emits `SEffect.callLlm`, and has `0 < spent`. -/
example :
    Turn.Inv witnessProfile { agent := witnessAgentIdle } ∧
    (∃ r, SEffect.callLlm r ∈ (turnStep witnessProfile { agent := witnessAgentIdle } (.deliver .owner witnessEnv)).2) ∧
    0 < witnessAgentIdle.spent := by
  have hI : Turn.Inv witnessProfile { agent := witnessAgentIdle } := by
    refine ⟨⟨Agent.init_wf 1000 100 250 1000 8 true, ?_⟩, ?_, ?_, ?_⟩
    · simp [witnessAgentIdle, agentInit, Agent.init, Agent.spent, witnessProfile]
    · intro _; exact ⟨rfl, rfl⟩
    · intro h; simp at h
    · intro h; simp at h
  refine ⟨hI, ⟨(turnStep witnessProfile { agent := witnessAgentIdle } (.deliver .owner witnessEnv)).1.agent.req, ?_⟩, by decide⟩
  simp [turnStep, delegate, agentStepH, agentStep, witnessAgentIdle, witnessEnv, Agent.canCall, Agent.issue,
    Agent.fit, Agent.fitCtx, Agent.init, ctxSize, Policy.elideAtOf, agentInit, witnessProfile, Payload.size, liftEff]

/-- Non-vacuity for `rebase_parent`, `stepH_sends`, `lift_send`, `settle_sends`, `settleGate_sends`,
    `settleOr_sends`, `pair_eq`, and `turnStep_sends`:
    replies send to the commissioner (`parent`) and observer deliveries refuse back to `sender`. -/
example :
    (witnessAgentAwait.rebase (.ref 1 1)).parent = witnessAgentAwait.parent ∧
    (∃ p, Effect.send witnessAgentAwait.parent p ∈ (agentStepH (fun _ => false) witnessAgentAwait (.sys (.llmReply (.ref 1 1) 1))).2 ∧
      SEffect.send witnessAgentAwait.parent p ∈ (agentStepH (fun _ => false) witnessAgentAwait (.sys (.llmReply (.ref 1 1) 1))).2.map liftEff) ∧
    (∃ p, SEffect.send (Turn.settle witnessTurnHeldZero).1.agent.parent p ∈ (Turn.settle witnessTurnHeldZero).2) ∧
    (∃ p, SEffect.send (Turn.settleGate witnessTurnChecking true (.failure .config)).1.agent.parent p ∈
      (Turn.settleGate witnessTurnChecking true (.failure .config)).2) ∧
    (∃ p, SEffect.send (Turn.settleOr witnessEndProfile witnessTurnHeldEnd).1.agent.parent p ∈
      (Turn.settleOr witnessEndProfile witnessTurnHeldEnd).2) ∧
    ((1, 2) : Nat × Nat).1 = 1 ∧
    SEffect.send witnessEnv.sender (.failure .forbidden) ∈
      (turnStep witnessProfile witnessTurnAwait (.deliver .observer witnessEnv)).2 := by
  refine ⟨rebase_parent _ _, ⟨.ref 1 1, ?_, ?_⟩, ⟨.failure .budgetExhausted, ?_⟩, ⟨.ref 2 2, ?_⟩, ⟨.ref 2 2, ?_⟩,
    (pair_eq (rfl : ((1, 2) : Nat × Nat) = (1, 2))).1, ?_⟩
  · simp [agentStepH, agentStep, witnessAgentAwait, witnessAgentIdle, agentInit, witnessProfile, Agent.init,
      Agent.charge, Agent.wouldStop]
  · simp [agentStepH, agentStep, liftEff, witnessAgentAwait, witnessAgentIdle, agentInit, witnessProfile,
      Agent.init, Agent.charge, Agent.wouldStop]
  · simp [Turn.settle, witnessTurnHeldZero, witnessTurnHeld, orderedResults, witnessCall1, injectAll,
      agentStepH, agentStep, witnessAgentZero, witnessAgentAwait, witnessAgentIdle, agentInit, witnessProfile,
      Agent.init, Agent.charge, Agent.canCall, Agent.failWith, Agent.wouldStop, Payload.size, liftEff]
  · simp [Turn.settleGate, witnessTurnChecking, agentStepH, agentStep, witnessAgentAwait, witnessAgentIdle,
      agentInit, witnessProfile, Agent.init, Agent.charge, Agent.wouldStop, liftEff]
  · simp [Turn.settleOr, Turn.endsRun, witnessEndProfile, witnessTurnHeldEnd, ToolOutcome.isOk, Turn.settleEnd,
      Turn.settleGate, agentStepH, agentStep, witnessAgentAwait, witnessAgentIdle, agentInit, witnessProfile,
      Agent.init, Agent.charge, Agent.wouldStop, liftEff]
  · simp [turnStep]

/-- Non-vacuity for `turnCore_effects_permitted` and `journaled_turn_effects_permitted`:
    `turnCore.Inv` holds on the initial turn and every emitted effect is permitted by the policy. -/
example :
    turnCore.Inv witnessProfile (turnCore.init witnessProfile) ∧
    (∀ x ∈ (turnCore.step witnessProfile (turnCore.init witnessProfile) (.deliver .owner witnessEnv)).2,
      turnCore.policy.permitted witnessProfile (turnCore.init witnessProfile) x) ∧
    (∀ x ∈ ((journaled turnCore).step witnessProfile (turnCore.init witnessProfile) (.deliver .owner witnessEnv)).2,
      (journaled turnCore).policy.permitted witnessProfile (turnCore.init witnessProfile) x) := by
  have hI : turnCore.Inv witnessProfile (turnCore.init witnessProfile) :=
    turnCore.inv_init witnessProfile witnessProfile_wf
  exact ⟨hI,
    turnCore_effects_permitted witnessProfile (turnCore.init witnessProfile) (.deliver .owner witnessEnv) hI,
    journaled_turn_effects_permitted witnessProfile (turnCore.init witnessProfile) (.deliver .owner witnessEnv) hI⟩

end LungSpec.System
