import LungSpec.Turn
/-! # The journal as a port, and journal-before-effect by construction (decision 0007, sections 8 and 11)

`LogPort` is the contract any journal backend (a file with a hash chain, SQLite, a replicated log, a ledger) promises; the
theorems below hold for **every** backend that keeps it. `journaled C` is any core with the one extra duty that makes recovery
possible: every step's first effect is to record the input event, and the step's other effects wait for that record's
acknowledgement (a promise of the interpreter, stated in `HandlerSpec`). Recovery is then a fold of the machine over the log. -/
namespace LungSpec.System
open LungSpec

/-- The journal port's contract. A log is read as the events appended, in order. -/
structure LogPort where
  Log   : Type
  empty : Log
  append : Log → SEvent → Log           -- returns when the entry is durable (the acknowledgement)
  read  : Log → List SEvent
  crash : Log → Log                     -- power loss between operations
  head  : Log → Nat                     -- a digest that binds the whole prefix
  read_empty  : read empty = []
  append_read : ∀ l e, read (append l e) = read l ++ [e]            -- total order, nothing else added or lost
  durable     : ∀ l, read (crash l) = read l                        -- an acknowledged entry survives a crash
  head_binds  : ∀ l m, head l = head m → read l = read m            -- the backend's integrity claim (for a hash chain: collision resistance, an assumption of the implementation)

/-- Any core, journaled: the first effect of every step records the input event. -/
def journaled (C : Core) : Core where
  State := C.State
  init := C.init
  step p s e := ((C.step p s e).1, SEffect.persist e :: (C.step p s e).2)
  policy := { permitted := fun p s x => match x with | .persist _ => True | _ => C.policy.permitted p s x }
  Inv := C.Inv
  left := C.left
  inv_init := C.inv_init
  left_init := C.left_init
  inv_step := C.inv_step
  effects_permitted := fun p s e h x hx => by
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · trivial
    · have := C.effects_permitted p s e h x hx
      cases x <;> first | exact this | trivial
  an_observer_cannot_prompt := fun p s env h x hx => by
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · rfl
    · exact C.an_observer_cannot_prompt p s env h x hx
  left_step := C.left_step
  commission_is_a_kid := fun p s e h x hx q b hxb => by
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · cases hxb
    · exact C.commission_is_a_kid p s e h x hx q b hxb
  cancel_starts_nothing := fun p s h x hx => by
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · rfl
    · exact C.cancel_starts_nothing p s h x hx
  -- the journaled step is `persist e` then the step's own effects: for a memory block, the record of the block and nothing else
  memory_records_only := fun p s k h n hi x hx => by
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ⟨_, rfl⟩
    · exact C.memory_records_only p s k h n hi x hx

/-- **Journal-before-effect.** The first effect of every step is the record of its input. -/
theorem journaled_persists_first (C : Core) (p : Profile) (s : C.State) (e : SEvent) :
    ((journaled C).step p s e).2.head? = some (SEffect.persist e) := rfl

/-- The journal records the whole input, and the wrapper changes nothing else: the same state, the same effects after it. -/
theorem journaled_step_state (C : Core) (p : Profile) (s : C.State) (e : SEvent) :
    ((journaled C).step p s e).1 = (C.step p s e).1 := rfl

theorem journaled_step_effects (C : Core) (p : Profile) (s : C.State) (e : SEvent) :
    ((journaled C).step p s e).2 = SEffect.persist e :: (C.step p s e).2 := rfl

/-! ## Recovery is a fold -/

/-- The state the machine reaches from its start by taking these events in order. -/
def replay (C : Core) (p : Profile) (es : List SEvent) : C.State :=
  es.foldl (fun s e => (C.step p s e).1) (C.init p)

def logAll (L : LogPort) (es : List SEvent) : L.Log := es.foldl L.append L.empty

theorem read_logAll (L : LogPort) (es : List SEvent) : L.read (logAll L es) = es := by
  suffices ∀ (l : L.Log) (es : List SEvent), L.read (es.foldl L.append l) = L.read l ++ es by
    simpa [logAll, L.read_empty] using this L.empty es
  intro l es
  induction es generalizing l with
  | nil => simp
  | cons e es ih => simp [List.foldl_cons, ih, L.append_read]

/-- **Recovery reproduces the live state.** Whatever backend, once every event has been acknowledged, a crash and a replay of
what the log returns reach exactly the state the running machine had. -/
theorem recover_eq (L : LogPort) (C : Core) (p : Profile) (es : List SEvent) :
    replay C p (L.read (L.crash (logAll L es))) = replay C p es := by
  rw [L.durable, read_logAll]

/-- The journaled machine reaches the same states as the bare one, so recovery of either is the same fold. -/
theorem journaled_replay (C : Core) (p : Profile) (es : List SEvent) :
    replay (journaled C) p es = replay C p es := rfl

/-- Two logs with the same head are the same log (integrity), so a verified head pins the state a replay reaches. -/
theorem head_pins_state (L : LogPort) (C : Core) (p : Profile) (l m : L.Log) (h : L.head l = L.head m) :
    replay C p (L.read l) = replay C p (L.read m) := by
  rw [L.head_binds l m h]

/-- The system theorem still holds for the journaled machine (it is a `Core`). -/
theorem journaled_inv_reach (C : Core) (p : Profile) (hp : p.Wf) {s : C.State} (h : Reach (journaled C) p s) :
    C.Inv p s := reach_inv (journaled C) p hp h

/-- And so does the spend cap. -/
theorem journaled_left_within_cap (C : Core) (p : Profile) (hp : p.Wf) {s : C.State} (h : Reach (journaled C) p s) :
    C.left s ≤ p.limits.spendCap := reach_left_within_cap (journaled C) p hp h

/-! ## What recovery injects -/

/-- Nothing may wait on a call that died with the process. Recovery cancels the turn and fails each call that never answered
(`h`, `n` name the stored text that says so), or fails the model call that was in flight as `interrupted`: never re-issued, it
may have been billed. The settled turn then reports, it does not continue. -/
def Turn.settleEvents (t : Turn) (h n : Nat) : List SEvent :=
  if t.held.isSome then
    if t.checking then [SEvent.cancel, SEvent.gateDone false h n]          -- a finish waiting for the verifier: cancel, refuse
    else SEvent.cancel :: (t.batch.filter fun c => !(t.got.any (·.1.callId == c.id))).map fun c => SEvent.toolDone ⟨c.id, .failed⟩ h n
  else if t.agent.phase = .awaitLlm then [SEvent.llmFailed ⟨.interrupted, none⟩]
  else []

/-! ## Settling leaves nothing waiting -/

/-- Run the machine over events, collecting the effects it asks for. -/
def settleFold (p : Profile) : Turn → List SEvent → Turn × List SEffect
  | t, [] => (t, [])
  | t, e :: es =>
    let r := turnStep p t e
    let r2 := settleFold p r.1 es
    (r2.1, r.2 ++ r2.2)

/-- With nothing held, answers to tool calls change nothing. -/
theorem settleFold_idle (p : Profile) : ∀ (es : List SEvent) (t : Turn), t.held = none →
    (∀ e ∈ es, ∃ r h n, e = SEvent.toolDone r h n) → settleFold p t es = (t, []) := by
  intro es
  induction es with
  | nil => intro t _ _; rfl
  | cons e es ih =>
    intro t hn he
    obtain ⟨r, h, n, rfl⟩ := he e (by simp)
    have : turnStep p t (.toolDone r h n) = (t, []) := by simp [turnStep, outstanding, hn]
    simp only [settleFold, this]
    rw [ih t hn (fun e' he' => he e' (by simp [he']))]
    simp

/-- A delivery to an agent waiting on a call leaves it waiting, and does not change whether it was cancelled. -/
theorem stepH_deliver_keeps (a : Agent) (e : Envelope) (h : a.phase = .awaitLlm) :
    (agentStepH (fun _ => false) a (.deliver e)).1.phase = .awaitLlm ∧
    (agentStepH (fun _ => false) a (.deliver e)).1.cancelled = a.cancelled := by
  simp only [agentStepH, agentStep, h]
  repeat' split
  all_goals simp_all

theorem injectAll_keeps (ps : List Payload) : ∀ (a : Agent), a.phase = .awaitLlm →
    (injectAll a ps).phase = .awaitLlm ∧ (injectAll a ps).cancelled = a.cancelled := by
  induction ps with
  | nil => intro a h; simp [injectAll, h]
  | cons x xs ih =>
    intro a h
    have k := stepH_deliver_keeps a ⟨a.parent, x⟩ h
    have ih' := ih (agentStepH (fun _ => false) a (.deliver ⟨a.parent, x⟩)).1 k.1
    simp only [injectAll, List.foldl_cons] at ih' ⊢
    exact ⟨ih'.1, by rw [ih'.2, k.2]⟩

/-- Settling a held reply whose agent was cancelled ends the agent as interrupted and holds nothing. -/
theorem settle_cancelled (t : Turn) (x : Payload) (u : Nat) (hh : t.held = some (x, u))
    (hph : t.agent.phase = .awaitLlm) (hc : t.agent.cancelled = true) :
    (Turn.settle t).1.held = none ∧ (Turn.settle t).1.agent.phase = .failed ∧
    ∀ y ∈ (Turn.settle t).2, y.acts = false := by
  have k := injectAll_keeps (orderedResults t.batch t.got) t.agent hph
  have hp1 := k.1
  have hc1 : (injectAll t.agent (orderedResults t.batch t.got)).cancelled = true := by rw [k.2]; exact hc
  simp only [Turn.settle, hh, agentStepH]
  simp [agentStep, hp1, hc1, Agent.failWith, SEffect.acts, liftEff]

/-- A finish waiting for the verifier, whose agent was cancelled, ends as interrupted whatever the verdict. -/
theorem settleGate_cancelled (t : Turn) (pass : Bool) (fb : Payload) (x : Payload) (u : Nat) (hh : t.held = some (x, u))
    (hph : t.agent.phase = .awaitLlm) (hc : t.agent.cancelled = true) :
    (Turn.settleGate t pass fb).1.held = none ∧ (Turn.settleGate t pass fb).1.agent.phase = .failed ∧
    ∀ y ∈ (Turn.settleGate t pass fb).2, y.acts = false := by
  simp only [Turn.settleGate, hh]
  by_cases hp : pass = true
  · simp [hp, agentStepH, agentStep, hph, hc, Agent.failWith, SEffect.acts, liftEff]
  · have hp' : pass = false := by simpa using hp
    have k := injectAll_keeps [fb] t.agent hph
    have hc1 : (injectAll t.agent [fb]).cancelled = true := by rw [k.2]; exact hc
    simp [hp', agentStepH, agentStep, k.1, hc1, Agent.failWith, SEffect.acts, liftEff]

/-- The same for a settle that ends the run (the finish ran): a cancelled agent still ends as interrupted. -/
theorem settleOr_cancelled (p : Profile) (t : Turn) (x : Payload) (u : Nat) (hh : t.held = some (x, u))
    (hph : t.agent.phase = .awaitLlm) (hc : t.agent.cancelled = true) :
    (Turn.settleOr p t).1.held = none ∧ (Turn.settleOr p t).1.agent.phase = .failed ∧
    ∀ y ∈ (Turn.settleOr p t).2, y.acts = false := by
  unfold Turn.settleOr
  split
  · have := settleGate_cancelled t true (.failure .config) x u hh hph hc
    simpa [Turn.settleEnd] using this
  · exact settle_cancelled t x u hh hph hc

/-- Failing each unanswered call of a cancelled, held turn settles it: nothing is held, the agent has ended, and nothing was started. -/
theorem settleFold_held (p : Profile) (h n : Nat) : ∀ (L : List ToolCall) (s : Turn),
    s.held.isSome = true → s.agent.phase = .awaitLlm → s.agent.cancelled = true → complete s = false →
    (∀ c ∈ L, c ∈ s.batch) → (∀ c ∈ s.batch, s.got.any (·.1.callId == c.id) = true ∨ c ∈ L) →
    (settleFold p s (L.map fun c => SEvent.toolDone ⟨c.id, .failed⟩ h n)).1.held = none ∧
    (settleFold p s (L.map fun c => SEvent.toolDone ⟨c.id, .failed⟩ h n)).1.agent.phase = .failed ∧
    ∀ y ∈ (settleFold p s (L.map fun c => SEvent.toolDone ⟨c.id, .failed⟩ h n)).2, y.acts = false := by
  intro L
  induction L with
  | nil =>
    intro s _ _ _ hnc _ hcov
    exfalso
    have : complete s = true := by
      simp only [complete, List.all_eq_true]
      intro c hc
      rcases hcov c hc with h1 | h1
      · exact h1
      · simp at h1
    simp [this] at hnc
  | cons c rest ih =>
    intro s hh hph hcan hnc hL hcov
    obtain ⟨x, u, hxu⟩ : ∃ x u, s.held = some (x, u) := by
      cases hs : s.held with
      | none => simp [hs] at hh
      | some v => exact ⟨v.1, v.2, rfl⟩
    have hcb : c ∈ s.batch := hL c (by simp)
    simp only [List.map_cons, settleFold]
    by_cases hout : outstanding s c.id = true
    · have hstep : turnStep p s (SEvent.toolDone ⟨c.id, .failed⟩ h n) =
          (let t1 : Turn := { s with got := s.got ++ [(⟨c.id, .failed⟩, resultPayload s.agent.admitCap h n)] }
           if complete t1 then Turn.settleOr p t1 else (t1, [])) := by
        simp [turnStep, hout]
      rw [hstep]
      by_cases hcomp : complete { s with got := s.got ++ [(⟨c.id, .failed⟩, resultPayload s.agent.admitCap h n)] } = true
      · simp only [hcomp, ite_true]
        have hs := settleOr_cancelled p { s with got := s.got ++ [(⟨c.id, .failed⟩, resultPayload s.agent.admitCap h n)] } x u (by simpa using hxu) hph hcan
        have hidle := settleFold_idle p (rest.map fun c => SEvent.toolDone ⟨c.id, .failed⟩ h n)
          (Turn.settleOr p { s with got := s.got ++ [(⟨c.id, .failed⟩, resultPayload s.agent.admitCap h n)] }).1 hs.1
          (by intro e he; simp only [List.mem_map] at he; obtain ⟨c', _, rfl⟩ := he; exact ⟨_, _, _, rfl⟩)
        rw [hidle]
        refine ⟨hs.1, hs.2.1, ?_⟩
        intro y hy; simp at hy; exact hs.2.2 y hy
      · have hnc1 : complete { s with got := s.got ++ [(⟨c.id, .failed⟩, resultPayload s.agent.admitCap h n)] } = false := by simpa using hcomp
        simp only [hcomp]
        simp only [Bool.false_eq_true, ite_false]
        have := ih { s with got := s.got ++ [(⟨c.id, .failed⟩, resultPayload s.agent.admitCap h n)] }
          (by simpa using hh) hph hcan hnc1 (fun c' hc' => hL c' (by simp [hc'])) (by
            intro c' hc'
            rcases hcov c' hc' with h1 | h1
            · left; simp [List.any_append, h1]
            · simp only [List.mem_cons] at h1
              rcases h1 with rfl | h1
              · left; simp [List.any_append]
              · right; exact h1)
        simpa using this
    · have hno : turnStep p s (SEvent.toolDone ⟨c.id, .failed⟩ h n) = (s, []) := by
        simp [turnStep, hout]
      rw [hno]
      have hans : s.got.any (·.1.callId == c.id) = true := by
        simp only [outstanding, hh, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true'] at hout
        have hb : s.batch.any (·.id == c.id) = true := by
          simp only [List.any_eq_true, beq_iff_eq]; exact ⟨c, hcb, rfl⟩
        simp only [hb] at hout
        simpa using hout
      have := ih s hh hph hcan hnc (fun c' hc' => hL c' (by simp [hc'])) (by
        intro c' hc'
        rcases hcov c' hc' with h1 | h1
        · left; exact h1
        · simp only [List.mem_cons] at h1
          rcases h1 with rfl | h1
          · left; exact hans
          · right; exact h1)
      simpa using this

/-- **Recovery leaves nothing waiting.** After the events recovery injects, no tool turn is held and no model call is in flight,
and nothing was started: the effects are only the report to the commissioner. A crash never causes a call to be re-issued. -/
theorem settle_quiet (p : Profile) (t : Turn) (h n : Nat) (hI : Turn.Inv p t) :
    (settleFold p t (t.settleEvents h n)).1.held = none ∧
    (settleFold p t (t.settleEvents h n)).1.agent.phase ≠ .awaitLlm ∧
    ∀ y ∈ (settleFold p t (t.settleEvents h n)).2, y.acts = false := by
  obtain ⟨_, _, h2, h3⟩ := hI
  by_cases hh : t.held.isSome = true
  · have hph := h2 hh
    have hnc := h3 hh
    have hcan : turnStep p t .cancel = ({ t with agent := { t.agent with cancelled := true } }, []) := by
      simp [turnStep, delegate, agentStepH, agentStep, hph]
    by_cases hchk : t.checking = true
    · -- a finish waiting for the verifier
      obtain ⟨x, u, hxu⟩ : ∃ x u, t.held = some (x, u) := by
        cases hs : t.held with
        | none => simp [hs] at hh
        | some v => exact ⟨v.1, v.2, rfl⟩
      have hev : t.settleEvents h n = [SEvent.cancel, SEvent.gateDone false h n] := by simp [Turn.settleEvents, hh, hchk]
      have hg := settleGate_cancelled { t with agent := { t.agent with cancelled := true } } false (resultPayload t.agent.admitCap h n) x u
        (by simpa using hxu) hph rfl
      have hgate : turnStep p { t with agent := { t.agent with cancelled := true } } (SEvent.gateDone false h n) =
          Turn.settleGate { t with agent := { t.agent with cancelled := true } } false (resultPayload t.agent.admitCap h n) := by
        simp [turnStep, hchk, hh]
      rw [hev]
      simp only [settleFold, hcan, hgate, List.nil_append, List.append_nil]
      exact ⟨hg.1, by rw [hg.2.1]; simp, hg.2.2⟩
    · have hnc' : complete t = false := by simpa [Turn.waiting, hchk] using hnc
      have hev : t.settleEvents h n = SEvent.cancel :: ((t.batch.filter fun c => !(t.got.any (·.1.callId == c.id))).map
          fun c => SEvent.toolDone ⟨c.id, .failed⟩ h n) := by simp [Turn.settleEvents, hh, hchk]
      rw [hev]
      simp only [settleFold, hcan, List.nil_append]
      have := settleFold_held p h n (t.batch.filter fun c => !(t.got.any (·.1.callId == c.id)))
        { t with agent := { t.agent with cancelled := true } } (by simpa using hh) hph rfl (by simpa [complete] using hnc')
        (by intro c hc; simpa using (List.mem_filter.mp hc).1)
        (by
          intro c hc
          by_cases ha : t.got.any (·.1.callId == c.id) = true
          · left; simpa using ha
          · right; exact List.mem_filter.mpr ⟨hc, by simpa using ha⟩)
      exact ⟨this.1, by rw [this.2.1]; simp, this.2.2⟩
  · have hnone : t.held = none := by simpa using hh
    by_cases hph : t.agent.phase = .awaitLlm
    · by_cases hcn : t.agent.cancelled = true <;>
        simp [Turn.settleEvents, hph, settleFold, turnStep, delegate, agentStepH, overflowApplies, agentStep, hnone, hcn,
          Agent.failWith, ProviderClass.retryable, SEffect.acts, liftEff]
    · simp [Turn.settleEvents, hph, settleFold, hnone]

end LungSpec.System
