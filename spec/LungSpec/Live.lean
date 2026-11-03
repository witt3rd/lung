import LungSpec.Agent
/-! # No lost wakeup (docs/decisions/0001-direction.md)

STATUS: standing design, not wired into System or lung-agent (as of 2026-11-03); disposition pending: wire / keep as design / retire

World-level invariant linking each agent's phase to the runtime's outstanding LLM request:
an agent is `awaitLlm` exactly when its call is in flight or its completion is queued, and a
completion always has room to be queued. So an awaiting agent is never stranded.
Locked specification.
-/
set_option linter.unusedSimpArgs false

namespace LungSpec

def isLlm : SysEvent → Bool
  | .llmReply _ _ => true
  | .llmFailed _ => true
  | .refused _ _ _ => false

def llmCount (l : List SysEvent) : Nat := l.countP isLlm

/-- Exactly one of: idle-like; call in flight (with room reserved); completion queued. -/
def Shape (cap : Nat) (w : World Agent) (a : ActorId) : Prop :=
  ((w.state a).phase ≠ .awaitLlm ∧ w.llm a = none ∧ llmCount (w.sys a) = 0) ∨
  ((w.state a).phase = .awaitLlm ∧ (∃ p, w.llm a = some p) ∧ llmCount (w.sys a) = 0 ∧
      (w.sys a).length < cap) ∨
  ((w.state a).phase = .awaitLlm ∧ w.llm a = none ∧ llmCount (w.sys a) = 1)

def Live (cap : Nat) (w : World Agent) : Prop := ∀ a, Shape cap w a

/-- The invariant holds in any world of idle agents with nothing outstanding. -/
theorem live_init {cap : Nat} {w : World Agent} (hp : ∀ a, (w.state a).phase = .idle)
    (hl : ∀ a, w.llm a = none) (hs : ∀ a, w.sys a = []) : Live cap w := by
  intro a
  left
  refine ⟨by simp [hp a], hl a, by simp [hs a, llmCount]⟩

/-! ## What the runtime's effects do to one actor's slots -/

theorem pushRefusal_state {S : Type} (cap : Nat) (w : World S) (a : ActorId) (s : SysEvent) :
    (pushRefusal cap w a s).state = w.state := by
  unfold pushRefusal; split <;> rfl

theorem pushRefusal_llm {S : Type} (cap : Nat) (w : World S) (a : ActorId) (s : SysEvent) :
    (pushRefusal cap w a s).llm = w.llm := by
  unfold pushRefusal; split <;> rfl

theorem pushRefusal_sys_other {S : Type} (cap : Nat) (w : World S) (a b : ActorId) (s : SysEvent)
    (h : b ≠ a) : (pushRefusal cap w a s).sys b = w.sys b := by
  unfold pushRefusal; split
  · simp [upd, h]
  · rfl

theorem pushRefusal_sys_len {S : Type} {cap : Nat} {w : World S} {a : ActorId} (s : SysEvent)
    (h : (w.sys a).length < cap) : ((pushRefusal cap w a s).sys a).length < cap := by
  unfold pushRefusal; split
  · rename_i hh; simpa [upd] using hh
  · exact h

theorem pushRefusal_count {S : Type} {cap : Nat} {w : World S} {a : ActorId} {s : SysEvent}
    (hs : isLlm s = false) : llmCount ((pushRefusal cap w a s).sys a) = llmCount (w.sys a) := by
  unfold pushRefusal; split
  · simp [upd, llmCount, List.countP_append, hs]
  · rfl

theorem perform_state {S : Type} (t : Topology) (cap : Nat) (a : ActorId) (w : World S)
    (eff : Effect) : (perform t cap a w eff).state = w.state := by
  cases eff with
  | send to p =>
    simp only [perform]; split <;> first | rfl | exact pushRefusal_state _ _ _ _
  | callLlm p =>
    simp only [perform]; split <;> first | rfl | exact pushRefusal_state _ _ _ _

/-- How many LLM completions an event consumes from the queue. -/
def evw : Event → Nat
  | .sys s => if isLlm s then 1 else 0
  | .deliver _ => 0
  | .cancel => 0

theorem perform_send_origin {S : Type} {t : Topology} {cap : Nat} {a to : ActorId} {p : Payload}
    {w : World S} (hlen : (w.sys a).length < cap) :
    (perform t cap a w (.send to p)).llm a = w.llm a ∧
    llmCount ((perform t cap a w (.send to p)).sys a) = llmCount (w.sys a) ∧
    ((perform t cap a w (.send to p)).sys a).length < cap := by
  simp only [perform]
  split
  · exact ⟨rfl, rfl, hlen⟩
  · refine ⟨by rw [pushRefusal_llm], pushRefusal_count rfl, pushRefusal_sys_len _ hlen⟩

theorem perform_call_origin {S : Type} {t : Topology} {cap : Nat} {a : ActorId} {r : LlmReq}
    {w : World S} (hnone : w.llm a = none) :
    (perform t cap a w (.callLlm r)).llm a = some r ∧
    (perform t cap a w (.callLlm r)).sys a = w.sys a := by
  simp only [perform, hnone]
  simp [upd]

/-! ## What `agentStep` can do, in the terms the invariant needs -/
section
variable (c : Payload → Bool) (s : Agent) (ev : Event)

theorem agentStep_noeffect (h : (agentStep c s ev).2 = []) :
    ((agentStep c s ev).1.phase = .awaitLlm ↔ s.phase = .awaitLlm) := by
  revert h
  cases ev with
  | deliver e =>
    simp only [agentStep]
    repeat' split
    all_goals intro h
    all_goals first | (simp [Agent.issue, Agent.failWith] at h; done) | skip
    all_goals simp
  | cancel =>
    simp only [agentStep]
    repeat' split
    all_goals (intro h; simp_all)
  | sys se =>
    cases se
    all_goals (simp only [agentStep]; repeat' split)
    all_goals intro h
    all_goals first | (simp [Agent.issue, Agent.failWith] at h; done) | skip
    all_goals first | (simp at h; done) | skip
    all_goals simp

/-- A single `send` is either a phase transition out of `awaitLlm` (commission failure, a reply
or failure that ends the turn) or a refusal notice that leaves the phase unchanged. -/
theorem agentStep_send {to : ActorId} {p : Payload}
    (h : (agentStep c s ev).2 = [.send to p]) :
    ((agentStep c s ev).1.phase ≠ .awaitLlm ∧
      ((s.phase = .idle ∧ ∃ e, ev = .deliver e) ∨
       (s.phase = .awaitLlm ∧ ∃ se, ev = .sys se ∧ isLlm se = true))) ∨
    ((agentStep c s ev).1.phase = s.phase ∧ ∃ e, ev = .deliver e) := by
  revert h
  cases ev with
  | deliver e =>
    simp only [agentStep]
    repeat' split
    all_goals intro h
    all_goals first | (simp [Agent.issue, Agent.failWith] at h; done) | skip
    all_goals simp_all [Agent.failWith]
  | cancel =>
    simp only [agentStep]
    repeat' split
    all_goals (intro h; simp at h)
  | sys se =>
    cases se with
    | refused _ _ _ => simp [agentStep]
    | llmReply x u =>
      simp only [agentStep]
      repeat' split
      all_goals intro h
      all_goals first | (simp [Agent.issue, Agent.failWith] at h; done) | skip
      all_goals first | (simp at h; done) | skip
      all_goals simp_all [Agent.failWith, Agent.charge, isLlm]
    | llmFailed f =>
      simp only [agentStep]
      repeat' split
      all_goals intro h
      all_goals first | (simp [Agent.issue, Agent.failWith] at h; done) | skip
      all_goals first | (simp at h; done) | skip
      all_goals simp_all [Agent.failWith, isLlm]

theorem agentStep_llm_nonempty (hph : s.phase = .awaitLlm) (se : SysEvent) (hl : isLlm se = true)
    (hev : ev = .sys se) : (agentStep c s ev).2 ≠ [] := by
  subst hev
  cases se with
  | refused _ _ _ => simp [isLlm] at hl
  | llmFailed f =>
    simp only [agentStep, hph]
    repeat' split
    all_goals simp [Agent.failWith]
  | llmReply x u =>
    simp only [agentStep, hph]
    repeat' split
    all_goals simp [Agent.issue, Agent.failWith]

/-- The two ways a call can be issued, in the terms the invariant needs. -/
theorem call_ready {r : LlmReq} (h : Effect.callLlm r ∈ (agentStep c s ev).2) :
    (s.phase = .idle ∧ ∃ e, ev = .deliver e) ∨
    (s.phase = .awaitLlm ∧ ∃ se, ev = .sys se ∧ isLlm se = true) := by
  rcases call_only_when_ready c s ev h with h1 | ⟨hp, ⟨x, u, he⟩ | ⟨f, he⟩⟩
  · exact Or.inl h1
  · exact Or.inr ⟨hp, .llmReply x u, he, rfl⟩
  · exact Or.inr ⟨hp, .llmFailed f, he, rfl⟩

end

/-- One actor's step keeps that actor's `Shape`. `w1` is the world after the event was taken off
its queue; the state is then replaced by the step's result and the effects performed. -/
theorem run_shape_origin (c : Payload → Bool) (t : Topology) (cap : Nat)
    (w w1 : World Agent) (a : ActorId) (ev : Event)
    (hsh : Shape cap w a)
    (hll : w1.llm a = w.llm a)
    (hcnt : llmCount (w.sys a) = llmCount (w1.sys a) + evw ev)
    (hlen : (w1.sys a).length < cap)
    (hdel : (∃ e, ev = .deliver e) → llmCount (w.sys a) = 0) :
    Shape cap ((agentStep c (w.state a) ev).2.foldl (perform t cap a)
      { w1 with state := upd w.state a (agentStep c (w.state a) ev).1 }) a := by
  have hle := step_at_most_one c (w.state a) ev
  have hevw : (∃ e, ev = .deliver e) → evw ev = 0 := by
    rintro ⟨e, rfl⟩; rfl
  rcases hl : (agentStep c (w.state a) ev).2 with _ | ⟨eff, rest⟩
  · -- no effects: nothing changes for this actor
    have hno := agentStep_noeffect c (w.state a) ev hl
    have hev0 : evw ev = 0 := by
      cases ev with
      | deliver e => rfl
      | cancel => rfl
      | sys se =>
        refine Decidable.byContradiction fun hne => ?_
        have hse : isLlm se = true := by simp [evw] at hne; exact hne
        rcases hsh with ⟨hph, _, hc⟩ | ⟨hph, _, hc, _⟩ | ⟨hph, _, _⟩
        · simp [evw, hse] at hcnt; omega
        · simp [evw, hse] at hcnt; omega
        · exact agentStep_llm_nonempty c (w.state a) (.sys se) hph se hse rfl hl
    simp only [List.foldl_nil, Shape, upd, ite_true]
    rcases hsh with ⟨hph, hn, hc⟩ | ⟨hph, hq, hc, hlw⟩ | ⟨hph, hn, hc⟩
    · exact Or.inl ⟨fun h => hph (hno.mp h), by rw [hll, hn], by omega⟩
    · exact Or.inr (Or.inl ⟨hno.mpr hph, by rw [hll]; exact hq, by omega, hlen⟩)
    · exact Or.inr (Or.inr ⟨hno.mpr hph, by rw [hll, hn], by omega⟩)
  · have hrest : rest = [] := by
      rw [hl] at hle; simpa using hle
    subst hrest
    simp only [List.foldl_cons, List.foldl_nil]
    cases eff with
    | send to p =>
      have hP := perform_send_origin (t := t) (cap := cap) (a := a) (to := to) (p := p)
        (w := { w1 with state := upd w.state a (agentStep c (w.state a) ev).1 }) hlen
      have hst := perform_state t cap a
        { w1 with state := upd w.state a (agentStep c (w.state a) ev).1 } (.send to p)
      rcases agentStep_send c (w.state a) ev hl with ⟨hph', hcases⟩ | ⟨hphsame, e, he⟩
      · -- all sends land in the idle-like shape
        refine Or.inl ⟨?_, ?_, ?_⟩
        · rw [hst]; simpa [upd] using hph'
        · rw [hP.1]
          show w1.llm a = none
          rw [hll]
          rcases hcases with ⟨hp, e, he⟩ | ⟨hp, se, he, hse⟩
          · rcases hsh with ⟨_, hn, _⟩ | ⟨hph, _⟩ | ⟨hph, _⟩
            · exact hn
            · rw [hp] at hph; cases hph
            · rw [hp] at hph; cases hph
          · rcases hsh with ⟨hph, _⟩ | ⟨_, _, hc, _⟩ | ⟨_, hn, _⟩
            · rw [hp] at hph; exact absurd hph (by decide)
            · subst he; simp [evw, hse] at hcnt; omega
            · exact hn
        · rw [hP.2.1]
          show llmCount (w1.sys a) = 0
          rcases hcases with ⟨hp, e, he⟩ | ⟨hp, se, he, hse⟩
          · have := hdel ⟨e, he⟩; have := hevw ⟨e, he⟩; omega
          · subst he; simp [evw, hse] at hcnt
            rcases hsh with ⟨hph, _⟩ | ⟨_, _, hc, _⟩ | ⟨_, _, hc⟩
            · rw [hp] at hph; exact absurd hph (by decide)
            · omega
            · omega

      · -- a refusal notice: the phase is unchanged, the call state is untouched
        subst he
        have hc0 : llmCount (w.sys a) = 0 := hdel ⟨e, rfl⟩
        have hcnt' : llmCount (w1.sys a) = 0 := by simp [evw] at hcnt; omega
        have hphw : ((perform t cap a
            { w1 with state := upd w.state a (agentStep c (w.state a) (.deliver e)).1 } (.send to p)).state a).phase
              = (w.state a).phase := by
          rw [hst]; simp only [upd, ite_true]; exact hphsame
        rcases hsh with ⟨hph, hn, hc⟩ | ⟨hph, ⟨q, hq⟩, hc, hlw⟩ | ⟨hph, hn, hc⟩
        · refine Or.inl ⟨by rw [hphw]; exact hph, ?_, ?_⟩
          · rw [hP.1]; show w1.llm a = none; rw [hll]; exact hn
          · rw [hP.2.1]; exact hcnt'
        · refine Or.inr (Or.inl ⟨by rw [hphw]; exact hph, ⟨q, ?_⟩, ?_, hP.2.2⟩)
          · rw [hP.1]; show w1.llm a = some q; rw [hll]; exact hq
          · rw [hP.2.1]; exact hcnt'
        · omega
    | callLlm p =>
      have hph' := call_sets_await c (w.state a) ev (r := p) (by rw [hl]; simp)
      have hcases := call_ready c (w.state a) ev (r := p) (by rw [hl]; simp)
      have hnone : w1.llm a = none := by
        rw [hll]
        rcases hcases with ⟨hp, e, he⟩ | ⟨hp, se, he, hse⟩
        · rcases hsh with ⟨_, hn, _⟩ | ⟨hph, _⟩ | ⟨hph, _⟩
          · exact hn
          · rw [hp] at hph; cases hph
          · rw [hp] at hph; cases hph
        · rcases hsh with ⟨hph, _⟩ | ⟨_, _, hc, _⟩ | ⟨_, hn, _⟩
          · rw [hp] at hph; exact absurd hph (by decide)
          · subst he; simp [evw, hse] at hcnt; omega
          · exact hn
      have hP := perform_call_origin (t := t) (cap := cap) (a := a) (r := p)
        (w := { w1 with state := upd w.state a (agentStep c (w.state a) ev).1 }) hnone
      have hst := perform_state t cap a
        { w1 with state := upd w.state a (agentStep c (w.state a) ev).1 } (.callLlm p)
      refine Or.inr (Or.inl ⟨?_, ⟨p, hP.1⟩, ?_, ?_⟩)
      · rw [hst]; simpa [upd] using hph'
      · rw [hP.2]
        show llmCount (w1.sys a) = 0
        rcases hcases with ⟨hp, e, he⟩ | ⟨hp, se, he, hse⟩
        · have := hdel ⟨e, he⟩; have := hevw ⟨e, he⟩; omega
        · subst he; simp [evw, hse] at hcnt
          rcases hsh with ⟨hph, _⟩ | ⟨_, _, hc, _⟩ | ⟨_, _, hc⟩
          · rw [hp] at hph; exact absurd hph (by decide)
          · omega
          · omega
      · rw [hP.2]; exact hlen

theorem shape_congr {cap : Nat} {w w' : World Agent} {b : ActorId}
    (hs : (w'.state b) = w.state b) (hl : w'.llm b = w.llm b) (hy : w'.sys b = w.sys b)
    (h : Shape cap w b) : Shape cap w' b := by
  unfold Shape at *; rw [hs, hl, hy]; exact h

theorem perform_other {S : Type} {t : Topology} {cap : Nat} {a b : ActorId} (hb : b ≠ a)
    (w : World S) (eff : Effect) :
    (perform t cap a w eff).llm b = w.llm b ∧ (perform t cap a w eff).sys b = w.sys b := by
  cases eff with
  | send to p =>
    simp only [perform]; split
    · exact ⟨rfl, rfl⟩
    · exact ⟨by rw [pushRefusal_llm], pushRefusal_sys_other _ _ _ _ _ hb⟩
  | callLlm p =>
    simp only [perform]; split
    · exact ⟨by simp [upd, hb], rfl⟩
    · exact ⟨by rw [pushRefusal_llm], pushRefusal_sys_other _ _ _ _ _ hb⟩

theorem foldl_other {S : Type} {t : Topology} {cap : Nat} {a b : ActorId} (hb : b ≠ a)
    (effs : List Effect) : ∀ (w : World S),
    (effs.foldl (perform t cap a) w).llm b = w.llm b ∧
    (effs.foldl (perform t cap a) w).sys b = w.sys b ∧
    (effs.foldl (perform t cap a) w).state = w.state := by
  induction effs with
  | nil => intro w; exact ⟨rfl, rfl, rfl⟩
  | cons eff rest ih =>
    intro w
    obtain ⟨h1, h2, h3⟩ := ih (perform t cap a w eff)
    obtain ⟨h4, h5⟩ := perform_other (t := t) (cap := cap) hb w eff
    exact ⟨by rw [List.foldl_cons, h1, h4], by rw [List.foldl_cons, h2, h5],
      by rw [List.foldl_cons, h3, perform_state]⟩

/-- The outside world completing an LLM call preserves the invariant. -/
theorem live_llmComplete {cap : Nat} {w : World Agent} (hl : Live cap w) (a : ActorId)
    (r : Completion) : Live cap (llmComplete cap w a r) := by
  intro b
  by_cases hb : b = a
  · subst hb
    unfold llmComplete
    split
    · exact hl b
    · rename_i q hq
      dsimp only
      have hsh := hl b
      rcases hsh with ⟨_, hn, _⟩ | ⟨hph, _, hc, hlen⟩ | ⟨_, hn, _⟩
      · rw [hn] at hq; cases hq
      · have hlt : ((({ w with llm := upd w.llm b none } : World Agent)).sys b).length < cap := hlen
        simp only [hlt, ite_true, Shape, upd, ite_true]
        refine Or.inr (Or.inr ⟨hph, trivial, ?_⟩)
        cases r <;> simp [llmCount, isLlm, List.countP_append] at hc ⊢ <;> omega
      · rw [hn] at hq; cases hq
  · have hs := hl b
    have e1 : (llmComplete cap w a r).state b = w.state b := by
      unfold llmComplete; split
      · rfl
      · dsimp only; split <;> rfl
    have e2 : (llmComplete cap w a r).llm b = w.llm b := by
      unfold llmComplete; split
      · rfl
      · dsimp only; split <;> simp [upd, hb]
    have e3 : (llmComplete cap w a r).sys b = w.sys b := by
      unfold llmComplete; split
      · rfl
      · dsimp only; split <;> simp [upd, hb]
    exact shape_congr e1 e2 e3 hs

/-- **No lost wakeup.** A step of any actor preserves `Live`: every agent that is `awaitLlm`
still has its call in flight or its completion queued (with room reserved), and every other
agent has neither. -/
theorem live_runOne (c : Payload → Bool) {t : Topology} {cap : Nat} (hcap : 0 < cap)
    {w : World Agent} (hl : Live cap w) (hb : Bounded cap w) (a : ActorId) :
    Live cap (runOne (agentStep c) t cap w a) := by
  unfold runOne
  dsimp only
  split
  · -- a pending cancel: the step has no effects and keeps the awaiting/not-awaiting class
    rename_i hcn
    have hno := (cancel_step c (w.state a)).1
    rw [hno]
    simp only [List.foldl_nil]
    intro b
    by_cases hba : b = a
    · subst hba
      have hcls := (cancel_step c (w.state b)).2
      rcases hl b with ⟨hph, hn, hc⟩ | ⟨hph, hq, hc, hlw⟩ | ⟨hph, hn, hc⟩
      · exact Or.inl ⟨by simpa [upd] using hcls.2 hph, hn, hc⟩
      · exact Or.inr (Or.inl ⟨by simpa [upd] using hcls.1 hph, hq, hc, hlw⟩)
      · exact Or.inr (Or.inr ⟨by simpa [upd] using hcls.1 hph, hn, hc⟩)
    · refine shape_congr ?_ ?_ ?_ (hl b)
      · simp [upd, hba]
      · rfl
      · rfl
  · split
    · rename_i s rest hs
      intro b
      by_cases hba : b = a
      · subst hba
        have hlen : rest.length < cap := by
          have := hb.2 b; rw [hs] at this; simp at this; omega
        refine run_shape_origin c t cap w { w with sys := upd w.sys b rest } b (.sys s) (hl b) rfl
          ?_ (by simpa [upd] using hlen) (by rintro ⟨e, he⟩; cases he)
        simp only [upd, ite_true, hs, llmCount, List.countP_cons, evw]
      · obtain ⟨h1, h2, h3⟩ := foldl_other (t := t) (cap := cap) hba
          (agentStep c (w.state a) (.sys s)).2
          { { w with sys := upd w.sys a rest } with
            state := upd w.state a (agentStep c (w.state a) (.sys s)).1 }
        apply shape_congr (w := w) _ _ _ (hl b)
        · rw [h3]; simp [upd, hba]
        · rw [h1]
        · rw [h2]; simp [upd, hba]
    · rename_i e rest hs hm
      intro b
      by_cases hba : b = a
      · subst hba
        refine run_shape_origin c t cap w { w with mail := upd w.mail b rest } b (.deliver e)
          (hl b) rfl (by simp [evw]) (by simp [hs, hcap]) (fun _ => by simp [hs, llmCount])
      · obtain ⟨h1, h2, h3⟩ := foldl_other (t := t) (cap := cap) hba
          (agentStep c (w.state a) (.deliver e)).2
          { { w with mail := upd w.mail a rest } with
            state := upd w.state a (agentStep c (w.state a) (.deliver e)).1 }
        apply shape_congr (w := w) _ _ _ (hl b)
        · rw [h3]; simp [upd, hba]
        · rw [h1]
        · rw [h2]
    · exact hl


end LungSpec
