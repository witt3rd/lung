import LungSpec.Laws
/-! # Every commission ends (decision 0007 section 3, clause 5)

Under the handlers' promise (every effect is answered, by a reply or a typed failure, a tool call by its result, a finish by the
verifier's verdict), with no new input from outside, a run is finite: there is a measure that every answer strictly lowers, until the
agent has ended (`done` or `failed`). The measure is lexicographic: what is left to spend, then where the turn is (a model call in flight,
or a held turn waiting for answers), then what is outstanding (attempts left for the call in flight, or answers still owed).

* a reply spends budget (`loop_call_spends`, `handoff_spends`), or ends the agent;
* a transient failure spends an attempt, or ends the agent;
* a tool answer lowers what is owed, until the last one releases the held reply (which then spends or ends);
* a verdict releases the held finish (which then spends or ends), and a refusal is bounded (`turn_rounds_reach`).

Every conditional theorem has a concrete non-vacuity witness at the bottom of the file. -/
namespace LungSpec.System
open LungSpec

def Terminal (a : Agent) : Prop := a.phase = .done ∨ a.phase = .failed

/-- A reply to the call in flight either ends the agent or strictly lowers what is left to spend. -/
theorem reply_no_call_terminal (continues : Payload → Bool) (s : Agent) (x : Payload) (u : Nat) (hp : s.phase = .awaitLlm)
    (h : ∀ r, Effect.callLlm r ∉ (agentStep continues s (.sys (.llmReply x u))).2) :
    Terminal (agentStep continues s (.sys (.llmReply x u))).1 := by
  simp only [Terminal]
  revert h
  simp only [agentStep, hp]
  repeat' split
  all_goals intro h
  all_goals first | (simp [Agent.failWith]; done) | skip
  all_goals first | (simp; done) | skip
  all_goals first | (simp [Agent.issue] at h; done) | skip

theorem handoff_no_call_terminal (s : Agent) (x : Payload) (u : Nat) (h : ∀ r, Effect.callLlm r ∉ (handoffReply s x u).2) :
    Terminal (handoffReply s x u).1 := by
  simp only [Terminal]
  revert h
  unfold handoffReply
  split
  · simp only [Agent.proceed]
    split
    · intro h; simp [Agent.issue] at h
    · intro _; simp [Agent.failWith]
  · intro _; simp [Agent.failWith]

/-- **A reply progresses**: the agent has ended, or what is left to spend fell. (Through compaction too.) -/
theorem stepH_reply_progress (continues : Payload → Bool) (s : Agent) (x : Payload) (u : Nat) (hw : s.Wf) (hp : s.phase = .awaitLlm) :
    Terminal (agentStepH continues s (.sys (.llmReply x u))).1 ∨ (agentStepH continues s (.sys (.llmReply x u))).1.spent < s.spent := by
  by_cases hh : s.phase = .awaitLlm ∧ s.cancelled = false ∧ s.req.handoff = true
  · simp only [agentStepH, hh, and_self, ↓reduceIte]
    by_cases hc : ∃ r, Effect.callLlm r ∈ (handoffReply s x u).2
    · obtain ⟨r, hr⟩ := hc
      right; exact handoff_spends hw hr
    · left
      exact handoff_no_call_terminal s x u (by intro r hr; exact hc ⟨r, hr⟩)
  · simp only [agentStepH, hh, ↓reduceIte]
    by_cases hc : ∃ r, Effect.callLlm r ∈ (agentStep continues s (.sys (.llmReply x u))).2
    · obtain ⟨r, hr⟩ := hc
      right; exact loop_call_spends continues s hp hw hr
    · left
      exact reply_no_call_terminal continues s x u hp (by intro r hr; exact hc ⟨r, hr⟩)

/-- **A failure progresses**: the agent has ended, or the call is retried having spent an attempt (never more budget). -/
theorem stepH_failed_progress (continues : Payload → Bool) (s : Agent) (f : ProviderFailure) (hp : s.phase = .awaitLlm) :
    Terminal (agentStepH continues s (.sys (.llmFailed f))).1 ∨
    (agentStepH continues s (.sys (.llmFailed f))).1.spent < s.spent ∨
    ((agentStepH continues s (.sys (.llmFailed f))).1.spent = s.spent ∧ (agentStepH continues s (.sys (.llmFailed f))).1.phase = .awaitLlm ∧
      (agentStepH continues s (.sys (.llmFailed f))).1.attempts < s.attempts) := by
  by_cases ho : overflowApplies s f
  · simp only [agentStepH, ho, ↓reduceIte]
    obtain ⟨_, _, _, _, ha, _⟩ := ho
    have hle : (overflowRecover s).1.spent ≤ s.spent := by
      unfold overflowRecover
      have := issue_spent_le ({ s with limit := ctxSize s.ctx * 3 / 4 } : Agent)
      simpa [Agent.spent] using this
    rcases Nat.lt_or_eq_of_le hle with h | h
    · right; left; exact h
    · right; right
      refine ⟨h, by simp [overflowRecover, Agent.issue], ?_⟩
      simp [overflowRecover]; omega
  · simp only [agentStepH, ho, ↓reduceIte]
    by_cases hc : s.cancelled = true
    · left; simp [agentStep, hp, hc, Agent.failWith, Terminal]
    · have hc' : s.cancelled = false := by simpa using hc
      by_cases hr : f.cls.retryable = true ∧ f.cls.floor < s.attempts
      · right; right
        have := retry_step continues s hp hc' f hr.1 hr.2
        refine ⟨?_, ?_, ?_⟩
        · simp [agentStep, hp, hc', hr.1, hr.2, Agent.spent]
        · simp [agentStep, hp, hc', hr.1, hr.2]
        · omega
      · left
        rw [failure_reported continues s hp hc' f hr]
        simp [Agent.failWith, Terminal]

/-! ## The measure -/

/-- Answers still owed by a held turn: the tool calls not yet answered, and the verdict if the verifier was asked. -/
def Turn.pending (t : Turn) : Nat :=
  (t.batch.filter fun c => !(t.got.any (·.1.callId == c.id))).length + (if t.checking then 1 else 0)

/-- Lexicographic: what is left to spend; where the turn is (2: a model call in flight, 1: a held turn waiting); what is outstanding there
(attempts left, or answers owed). An agent that has ended is least. -/
def Turn.mu (t : Turn) : Nat × Nat × Nat :=
  if t.agent.phase = .done ∨ t.agent.phase = .failed then (0, 0, 0)
  else if t.held.isSome then (t.agent.spent, 1, t.pending)
  else (t.agent.spent, 2, t.agent.attempts)

def MuLt (a b : Nat × Nat × Nat) : Prop := a.1 < b.1 ∨ (a.1 = b.1 ∧ (a.2.1 < b.2.1 ∨ (a.2.1 = b.2.1 ∧ a.2.2 < b.2.2)))

/-- The answers a handler may give: to the call in flight, to a held tool batch, to a held finish. -/
inductive Enabled (t : Turn) : SEvent → Prop
  | reply (x : Payload) (u : Nat) (calls : List ToolCall) (trunc : Bool) : t.agent.phase = .awaitLlm → t.held = none → Enabled t (.llmReply x u calls trunc)
  | fail (f : ProviderFailure) : t.agent.phase = .awaitLlm → t.held = none → Enabled t (.llmFailed f)
  | tool (r : ToolResult) (h n : Nat) : outstanding t r.callId = true → Enabled t (.toolDone r h n)
  | gate (pass : Bool) (h n : Nat) : t.checking = true → t.held.isSome → Enabled t (.gateDone pass h n)

theorem mu_free (t : Turn) (hnt : ¬ (t.agent.phase = .done ∨ t.agent.phase = .failed)) (hf : t.held = none) :
    t.mu = (t.agent.spent, 2, t.agent.attempts) := by
  simp [Turn.mu, hnt, hf]

theorem mu_held (t : Turn) (hnt : ¬ (t.agent.phase = .done ∨ t.agent.phase = .failed)) (hh : t.held.isSome) :
    t.mu = (t.agent.spent, 1, t.pending) := by
  simp [Turn.mu, hnt, hh]

theorem mu_term (t : Turn) (h : t.agent.phase = .done ∨ t.agent.phase = .failed) : t.mu = (0, 0, 0) := by
  simp [Turn.mu, h]

theorem mu_fst (t : Turn) (hnt : ¬ (t.agent.phase = .done ∨ t.agent.phase = .failed)) : t.mu.1 = t.agent.spent := by
  by_cases hh : t.held.isSome <;> simp [Turn.mu, hnt, hh]

theorem mu_rank_pos (t : Turn) (hnt : ¬ (t.agent.phase = .done ∨ t.agent.phase = .failed)) : 0 < t.mu.2.1 := by
  by_cases hh : t.held.isSome <;> simp [Turn.mu, hnt, hh]

/-- An agent step that ended the agent or lowered what is left to spend lowers the measure. -/
theorem mu_lt_of_progress (t t' : Turn) (hnt : ¬ (t.agent.phase = .done ∨ t.agent.phase = .failed))
    (hprog : Terminal t'.agent ∨ t'.agent.spent < t.agent.spent) : MuLt t'.mu t.mu := by
  by_cases ht' : t'.agent.phase = .done ∨ t'.agent.phase = .failed
  · rw [mu_term t' ht']
    have h1 := mu_fst t hnt
    have h2 := mu_rank_pos t hnt
    simp only [MuLt]
    by_cases h0 : t.agent.spent = 0
    · right; refine ⟨by simp [h1, h0], Or.inl h2⟩
    · left; omega
  · have h := hprog.resolve_left (by simpa [Terminal] using ht')
    left
    rw [mu_fst t' ht', mu_fst t hnt]; exact h

theorem settle_progress (t : Turn) (hh : t.held.isSome) (hw : t.agent.Wf) (hp : t.agent.phase = .awaitLlm) :
    Terminal (Turn.settle t).1.agent ∨ (Turn.settle t).1.agent.spent < t.agent.spent := by
  unfold Turn.settle
  split
  · rename_i hn; simp [hn] at hh
  · rename_i x u _
    have w1 := injectAll_wf (orderedResults t.batch t.got) t.agent hw
    have k := injectAll_keeps (orderedResults t.batch t.got) t.agent hp
    have s1 := injectAll_spent (orderedResults t.batch t.got) t.agent
    rcases stepH_reply_progress (fun _ => true) (injectAll t.agent (orderedResults t.batch t.got)) x u w1 k.1 with h | h
    · left; exact h
    · right; exact Nat.lt_of_lt_of_le h s1

theorem settleGate_progress (t : Turn) (pass : Bool) (fb : Payload) (hh : t.held.isSome) (hw : t.agent.Wf) (hp : t.agent.phase = .awaitLlm) :
    Terminal (Turn.settleGate t pass fb).1.agent ∨ (Turn.settleGate t pass fb).1.agent.spent < t.agent.spent := by
  unfold Turn.settleGate
  split
  · rename_i hn; simp [hn] at hh
  · rename_i x u _
    by_cases hpass : pass = true
    · simp only [hpass, ite_true]
      exact stepH_reply_progress (fun _ => false) t.agent x u hw hp
    · have hp' : pass = false := by simpa using hpass
      simp only [hp', Bool.false_eq_true, ite_false]
      have w1 := injectAll_wf [fb] t.agent hw
      have k := injectAll_keeps [fb] t.agent hp
      have s1 := injectAll_spent [fb] t.agent
      rcases stepH_reply_progress (fun _ => true) (injectAll t.agent [fb]) x u w1 k.1 with h | h
      · left; exact h
      · right; exact Nat.lt_of_lt_of_le h s1

theorem settleOr_progress (p : Profile) (t : Turn) (hh : t.held.isSome) (hw : t.agent.Wf) (hp : t.agent.phase = .awaitLlm) :
    Terminal (Turn.settleOr p t).1.agent ∨ (Turn.settleOr p t).1.agent.spent < t.agent.spent := by
  unfold Turn.settleOr
  split
  · exact settleGate_progress t true (.failure .config) hh hw hp
  · exact settle_progress t hh hw hp

theorem filter_len_le {α : Type} (l : List α) (p q : α → Bool) (h : ∀ x ∈ l, q x = true → p x = true) :
    (l.filter q).length ≤ (l.filter p).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ih' := ih (fun y hy hqy => h y (by simp [hy]) hqy)
    have ha := h a (by simp)
    cases hqa : q a <;> cases hpa : p a <;> simp [hqa, hpa] <;> first | omega | (have := ha hqa; simp_all)

/-- Answering an owed call lowers what the held turn is still owed. -/
theorem filter_len_lt {α : Type} (l : List α) (p q : α → Bool) (h : ∀ x ∈ l, q x = true → p x = true)
    (hx : ∃ x ∈ l, p x = true ∧ q x = false) : (l.filter q).length < (l.filter p).length := by
  induction l with
  | nil => obtain ⟨x, hx, _⟩ := hx; simp at hx
  | cons a l ih =>
    obtain ⟨x, hxm, hpx, hqx⟩ := hx
    have hle := filter_len_le l p q (fun y hy hqy => h y (by simp [hy]) hqy)
    have ha := h a (by simp)
    simp only [List.mem_cons] at hxm
    rcases hxm with rfl | hxl
    · cases hqa : q x <;> cases hpa : p x <;> simp_all <;> omega
    · have hlt := ih (fun y hy hqy => h y (by simp [hy]) hqy) ⟨x, hxl, hpx, hqx⟩
      cases hqa : q a <;> cases hpa : p a <;> simp [hqa, hpa] <;> first | omega | (have := ha hqa; simp_all)

theorem mu_free_to_held (t t' : Turn) (hnt : ¬ (t.agent.phase = .done ∨ t.agent.phase = .failed)) (hf : t.held = none)
    (hnt' : ¬ (t'.agent.phase = .done ∨ t'.agent.phase = .failed)) (hh' : t'.held.isSome) (hs : t'.agent.spent = t.agent.spent) :
    MuLt t'.mu t.mu := by
  rw [mu_held t' hnt' hh', mu_free t hnt hf]
  right; exact ⟨hs, Or.inl (by show 1 < 2; decide)⟩

theorem mu_free_to_free (t t' : Turn) (hnt : ¬ (t.agent.phase = .done ∨ t.agent.phase = .failed)) (hf : t.held = none)
    (hnt' : ¬ (t'.agent.phase = .done ∨ t'.agent.phase = .failed)) (hf' : t'.held = none) (hs : t'.agent.spent = t.agent.spent)
    (ha : t'.agent.attempts < t.agent.attempts) : MuLt t'.mu t.mu := by
  rw [mu_free t' hnt' hf', mu_free t hnt hf]
  right; exact ⟨hs, Or.inr ⟨rfl, ha⟩⟩

theorem mu_held_to_held (t t' : Turn) (hnt : ¬ (t.agent.phase = .done ∨ t.agent.phase = .failed)) (hh : t.held.isSome)
    (hnt' : ¬ (t'.agent.phase = .done ∨ t'.agent.phase = .failed)) (hh' : t'.held.isSome) (hs : t'.agent.spent = t.agent.spent)
    (hp : t'.pending < t.pending) : MuLt t'.mu t.mu := by
  rw [mu_held t' hnt' hh', mu_held t hnt hh]
  right; exact ⟨hs, Or.inr ⟨rfl, hp⟩⟩

/-- **Every enabled answer lowers the measure.** -/
theorem mu_decreases (p : Profile) (t : Turn) (hI : Turn.Inv p t) (e : SEvent) (hE : Enabled t e) :
    MuLt (turnStep p t e).1.mu t.mu := by
  have hw : t.agent.Wf := hI.1.1
  have hheld : t.held.isSome → t.agent.phase = .awaitLlm := hI.2.2.1
  cases hE with
  | reply x u calls trunc hp hn =>
    have hnt : ¬ (t.agent.phase = .done ∨ t.agent.phase = .failed) := by simp [hp]
    have hnone : t.held.isSome = false := by simp [hn]
    simp only [turnStep, hnone, Bool.false_eq_true, ↓reduceIte]
    split
    · rename_i htt
      split
      · exact mu_lt_of_progress t _ hnt (settleOr_progress p _ (by simp) hw hp)
      · exact mu_free_to_held t _ hnt hn (by simpa using hnt) (by simp) rfl
    · split
      · exact mu_free_to_held t _ hnt hn (by simpa using hnt) (by simp) rfl
      · exact mu_lt_of_progress t _ hnt (stepH_reply_progress (fun _ => false) t.agent x u hw hp)
  | fail f hp hn =>
    have hnt : ¬ (t.agent.phase = .done ∨ t.agent.phase = .failed) := by simp [hp]
    have hnone : t.held.isSome = false := by simp [hn]
    simp only [turnStep, hnone, Bool.false_eq_true, ↓reduceIte, delegate]
    rcases stepH_failed_progress (fun _ => false) t.agent f hp with h | h | ⟨h1, h2, h3⟩
    · exact mu_lt_of_progress t _ hnt (Or.inl h)
    · exact mu_lt_of_progress t _ hnt (Or.inr h)
    · exact mu_free_to_free t _ hnt hn (by simp [h2]) hn h1 h3
  | tool r hd n hout =>
    have hh : t.held.isSome := by simp [outstanding] at hout; exact hout.1.1
    have hp := hheld hh
    have hnt : ¬ (t.agent.phase = .done ∨ t.agent.phase = .failed) := by simp [hp]
    simp only [turnStep, hout, ↓reduceIte]
    split
    · exact mu_lt_of_progress t _ hnt (settleOr_progress p _ hh hw hp)
    · rename_i hc
      refine mu_held_to_held t _ hnt hh hnt hh rfl ?_
      simp only [Turn.pending]
      have : ((t.batch.filter fun c => !((t.got ++ [(r, resultPayload t.agent.admitCap hd n)]).any (·.1.callId == c.id))).length) <
          (t.batch.filter fun c => !(t.got.any (·.1.callId == c.id))).length := by
        apply filter_len_lt
        · intro c _ hq
          have h1 : (t.got.any (·.1.callId == c.id) || ([(r, resultPayload t.agent.admitCap hd n)].any (·.1.callId == c.id))) = false := by
            simpa [List.any_append] using hq
          simpa using (Bool.or_eq_false_iff.mp h1).1
        · simp only [outstanding, Bool.and_eq_true, List.any_eq_true, beq_iff_eq, Bool.not_eq_true'] at hout
          obtain ⟨⟨_, c, hcm, hcid⟩, hng⟩ := hout
          refine ⟨c, hcm, ?_, ?_⟩
          · have : t.got.any (·.1.callId == c.id) = false := by
              rw [Bool.eq_false_iff]
              intro hany
              obtain ⟨g, hg, hgc⟩ := List.any_eq_true.mp hany
              simp only [beq_iff_eq] at hgc
              rw [hcid] at hgc
              have h2 : t.got.any (·.1.callId == r.callId) = true := List.any_eq_true.mpr ⟨g, hg, by simpa using hgc⟩
              rw [hng] at h2
              exact absurd h2 (by simp)
            simpa using this
          · simp [List.any_append, hcid]
      omega
  | gate pass hd n hc hh =>
    have hp := hheld hh
    have hnt : ¬ (t.agent.phase = .done ∨ t.agent.phase = .failed) := by simp [hp]
    simp only [turnStep, hc, hh, Bool.and_self, ↓reduceIte]
    exact mu_lt_of_progress t _ hnt (settleGate_progress _ _ _ hh hw hp)

theorem muLt_wf : WellFounded MuLt := by
  refine Subrelation.wf (r := fun a b : Nat × Nat × Nat => (WellFoundedRelation.rel : (Nat × Nat × Nat) → (Nat × Nat × Nat) → Prop) a b) ?_ (WellFoundedRelation.wf)
  intro a b h
  obtain ⟨a1, a2, a3⟩ := a
  obtain ⟨b1, b2, b3⟩ := b
  show Prod.Lex _ _ _ _
  rw [Prod.lex_def]
  simp only [MuLt] at h
  rcases h with h | ⟨h1, h⟩
  · left; exact h
  · right; refine ⟨h1, ?_⟩
    show Prod.Lex _ _ _ _
    rw [Prod.lex_def]
    rcases h with h | ⟨h2, h⟩
    · left; exact h
    · right; exact ⟨h2, h⟩

/-- One answer: the handler gives an enabled answer to what the machine is waiting for, and the machine takes it. -/
def AnswerStep (p : Profile) (t' t : Turn) : Prop := Turn.Inv p t ∧ ∃ e, Enabled t e ∧ t' = (turnStep p t e).1

/-- **Every commission ends.** There is no infinite run of answers: the relation "t' follows t by an answer" is well founded, so a run
that is answered at every step, and gets no new input from outside, is finite. -/
theorem commission_ends (p : Profile) : WellFounded (AnswerStep p) :=
  Subrelation.wf (fun {t' t} h => by obtain ⟨hI, e, hE, rfl⟩ := h; exact mu_decreases p t hI e hE) (InvImage.wf Turn.mu muLt_wf)

/-- **And it is never stuck waiting for nothing**: a running agent that has not ended always has an answer the handler can give. -/
theorem answer_exists (p : Profile) (t : Turn) (hI : Turn.Inv p t) (hp : t.agent.phase = .awaitLlm) : ∃ e, Enabled t e := by
  by_cases hh : t.held.isSome
  · have hw := hI.2.2.2 hh
    by_cases hc : t.checking = true
    · exact ⟨.gateDone true 0 0, .gate true 0 0 hc hh⟩
    · have hnc : complete t = false := by simpa [Turn.waiting, hc] using hw
      have hn : ¬ (t.batch.all fun c => t.got.any (·.1.callId == c.id)) = true := by simp [complete] at hnc; simpa [complete] using hnc
      have hfalse : (t.batch.all fun c => t.got.any (·.1.callId == c.id)) = false := Bool.eq_false_iff.mpr hn
      simp only [List.all_eq_false] at hfalse
      obtain ⟨c, hcm, hca_false⟩ := hfalse
      have hca : ¬ (t.got.any (·.1.callId == c.id) = true) := by simp [hca_false]
      refine ⟨.toolDone ⟨c.id, .failed⟩ 0 0, .tool _ 0 0 ?_⟩
      simp only [outstanding, Bool.and_eq_true, List.any_eq_true, beq_iff_eq, Bool.not_eq_true']
      refine ⟨⟨hh, c, hcm, rfl⟩, ?_⟩
      simpa using hca
  · have hn : t.held = none := by cases hx : t.held <;> simp_all
    exact ⟨.llmFailed ⟨.transport, none⟩, .fail _ hp hn⟩

/-! ### Non-vacuity witnesses -/

private def liveAgentAwait : Agent :=
  { agentInit witnessProfile with phase := .awaitLlm, attempts := 3 }

private def liveAgentZero : Agent :=
  { liveAgentAwait with budget := 0, grace := false }

private def liveTurnAwait : Turn :=
  { agent := liveAgentAwait }

private def liveTurnHeld : Turn :=
  { agent := liveAgentAwait
    batch := [⟨1, 1, 5⟩]
    got := []
    held := some (.ref 2 2, 1) }

private def liveTurnHeldDone : Turn :=
  { liveTurnHeld with got := [(⟨1, .ok 1⟩, .ref 1 1)] }

private def liveTurnChecking : Turn :=
  { agent := liveAgentAwait
    held := some (.ref 2 2, 1)
    checking := true }

private theorem liveAgentAwait_wf : liveAgentAwait.Wf := by
  have h := Agent.init_wf 1000 100 250 1000 8 true
  simp only [Agent.Wf, Agent.paceBounded, Agent.init, Agent.later, liveAgentAwait, agentInit, witnessProfile] at h ⊢
  refine ⟨by decide, by decide, fun _ => by decide, fun _ => List.nil_prefix, fun _ => trivial, h.2.2.2.2.2⟩

private theorem liveTurnAwait_inv : Turn.Inv witnessProfile liveTurnAwait := by
  refine ⟨⟨liveAgentAwait_wf, ?_⟩, ?_, ?_, ?_⟩
  · simp [liveTurnAwait, liveAgentAwait, agentInit, witnessProfile, Agent.init, Agent.spent]
  · intro _; exact ⟨rfl, rfl⟩
  · intro h; simp [liveTurnAwait] at h
  · intro h; simp [liveTurnAwait] at h

/-- Non-vacuity for `reply_no_call_terminal`, `handoff_no_call_terminal`, `stepH_reply_progress`, and `stepH_failed_progress`:
    a stopping reply reaches `Terminal`, a zero-budget handoff reaches `Terminal`, a continuing reply lowers `spent`,
    and a retryable failure lowers `attempts` at unchanged `spent`. -/
example :
    Terminal (agentStep (fun _ => false) liveAgentAwait (.sys (.llmReply (.ref 1 1) 1))).1 ∧
    Terminal (handoffReply liveAgentZero (.ref 1 1) 1).1 ∧
    (agentStepH (fun _ => true) liveAgentAwait (.sys (.llmReply (.ref 1 1) 1))).1.spent < liveAgentAwait.spent ∧
    (agentStepH (fun _ => false) liveAgentAwait (.sys (.llmFailed ⟨.transport, none⟩))).1.attempts < liveAgentAwait.attempts := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · left; simp [agentStep, liveAgentAwait, agentInit, witnessProfile, Agent.init, Agent.wouldStop]
  · right; simp [handoffReply, liveAgentZero, liveAgentAwait, agentInit, witnessProfile, Agent.init,
      Agent.charge, Agent.proceed, Agent.canCall, Agent.failWith, Payload.size, Agent.rebase]
  · simp [agentStepH, agentStep, liveAgentAwait, agentInit, witnessProfile, Agent.init, Agent.wouldStop,
      Agent.charge, Agent.canCall, Agent.issue, Agent.spent]
  · simp [agentStepH, overflowApplies, agentStep, liveAgentAwait, agentInit, witnessProfile, Agent.init,
      ProviderClass.retryable, ProviderClass.floor]

/-- Non-vacuity for `mu_free`, `mu_held`, `mu_term`, `mu_fst`, `mu_rank_pos`, `mu_lt_of_progress`,
    `mu_free_to_held`, `mu_free_to_free`, and `mu_held_to_held`:
    every branch of `Turn.mu` and every `MuLt` transition is inhabited. -/
example :
    liveTurnAwait.mu = (liveTurnAwait.agent.spent, 2, liveTurnAwait.agent.attempts) ∧
    liveTurnHeld.mu = (liveTurnHeld.agent.spent, 1, liveTurnHeld.pending) ∧
    ({ agent := { liveAgentAwait with phase := .done } } : Turn).mu = (0, 0, 0) ∧
    liveTurnAwait.mu.1 = liveTurnAwait.agent.spent ∧
    0 < liveTurnAwait.mu.2.1 ∧
    MuLt ({ agent := { liveAgentAwait with phase := .done } } : Turn).mu liveTurnAwait.mu ∧
    MuLt liveTurnHeld.mu liveTurnAwait.mu ∧
    MuLt ({ agent := { liveAgentAwait with attempts := 2 } } : Turn).mu liveTurnAwait.mu ∧
    MuLt liveTurnHeldDone.mu liveTurnHeld.mu := by
  refine ⟨mu_free liveTurnAwait (by simp [liveTurnAwait, liveAgentAwait]) rfl,
    mu_held liveTurnHeld (by simp [liveTurnHeld, liveAgentAwait]) (by simp [liveTurnHeld]),
    mu_term _ (Or.inl rfl),
    mu_fst liveTurnAwait (by simp [liveTurnAwait, liveAgentAwait]),
    mu_rank_pos liveTurnAwait (by simp [liveTurnAwait, liveAgentAwait]),
    mu_lt_of_progress liveTurnAwait { agent := { liveAgentAwait with phase := .done } }
      (by simp [liveTurnAwait, liveAgentAwait]) (Or.inl (Or.inl rfl)),
    mu_free_to_held liveTurnAwait liveTurnHeld (by simp [liveTurnAwait, liveAgentAwait]) rfl
      (by simp [liveTurnHeld, liveAgentAwait]) (by simp [liveTurnHeld]) rfl,
    mu_free_to_free liveTurnAwait { agent := { liveAgentAwait with attempts := 2 } }
      (by simp [liveTurnAwait, liveAgentAwait]) rfl (by simp [liveAgentAwait]) rfl rfl (by decide),
    mu_held_to_held liveTurnHeld liveTurnHeldDone (by simp [liveTurnHeld, liveAgentAwait])
      (by simp [liveTurnHeld]) (by simp [liveTurnHeldDone, liveTurnHeld, liveAgentAwait])
      (by simp [liveTurnHeldDone, liveTurnHeld]) rfl (by decide)⟩

/-- Non-vacuity for `settle_progress`, `settleGate_progress`, `settleOr_progress`, `filter_len_le`, and `filter_len_lt`:
    settling a held turn or gate progresses, and filtering a stricter predicate strictly reduces length. -/
example :
    (Turn.settle liveTurnHeldDone).1.agent.spent < liveTurnHeldDone.agent.spent ∧
    Terminal (Turn.settleGate liveTurnChecking true (.failure .config)).1.agent ∧
    (Turn.settleOr witnessProfile liveTurnHeldDone).1.agent.spent < liveTurnHeldDone.agent.spent ∧
    ([1, 2, 3].filter (· == 1)).length ≤ ([1, 2, 3].filter (· < 3)).length ∧
    ([1, 2, 3].filter (· == 1)).length < ([1, 2, 3].filter (· < 3)).length := by
  refine ⟨?_, ?_, ?_, by decide, by decide⟩
  · simp [Turn.settle, liveTurnHeldDone, liveTurnHeld, orderedResults, injectAll, agentStepH, agentStep,
      liveAgentAwait, agentInit, witnessProfile, Agent.init, Agent.charge, Agent.canCall, Agent.issue,
      Agent.wouldStop, Agent.spent, Payload.size]
  · left; simp [Turn.settleGate, liveTurnChecking, agentStepH, agentStep, liveAgentAwait, agentInit,
      witnessProfile, Agent.init, Agent.wouldStop]
  · simp [Turn.settleOr, Turn.endsRun, witnessProfile, Turn.settle, liveTurnHeldDone, liveTurnHeld,
      orderedResults, injectAll, agentStepH, agentStep, liveAgentAwait, agentInit, Agent.init, Agent.charge,
      Agent.canCall, Agent.issue, Agent.wouldStop, Agent.spent, Payload.size]

/-- Non-vacuity for `mu_decreases`, `muLt_wf`, `commission_ends`, and `answer_exists`:
    `liveTurnAwait` satisfies `Turn.Inv`, has an enabled answer, takes an `AnswerStep`, and strictly lowers `Turn.mu`. -/
example :
    Turn.Inv witnessProfile liveTurnAwait ∧
    (∃ e, Enabled liveTurnAwait e) ∧
    AnswerStep witnessProfile (turnStep witnessProfile liveTurnAwait (.llmFailed ⟨.transport, none⟩)).1 liveTurnAwait ∧
    MuLt (turnStep witnessProfile liveTurnAwait (.llmFailed ⟨.transport, none⟩)).1.mu liveTurnAwait.mu := by
  have hE : Enabled liveTurnAwait (.llmFailed ⟨.transport, none⟩) := .fail ⟨.transport, none⟩ rfl rfl
  exact ⟨liveTurnAwait_inv,
    answer_exists witnessProfile liveTurnAwait liveTurnAwait_inv rfl,
    ⟨liveTurnAwait_inv, .llmFailed ⟨.transport, none⟩, hE, rfl⟩,
    mu_decreases witnessProfile liveTurnAwait liveTurnAwait_inv (.llmFailed ⟨.transport, none⟩) hE⟩

end LungSpec.System
