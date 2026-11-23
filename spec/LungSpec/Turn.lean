import LungSpec.AgentCore
/-! # The tool turn, inside the step (decision 0007, migration step 2)

Today the driver runs tools around the agent: it steers each result into the agent's pending buffer *before* applying the
model's reply, so the context stays append-only (assistant call, then results). This module is that protocol as a pure
state machine, so it is proved instead of trusted:

* a reply with tool calls is **held**; every call is checked (known, valid, granted, not a repeat, batch well-formed) and the
  refused ones are answered at once; the runnable ones leave as **one batch** (`runTools`), to run in parallel;
* results arrive in any order, one `toolDone` per call; when every call is answered the results are delivered to the agent in
  **call order** and the held reply is applied, so the next model call sees assistant, then result 1..n;
* no call runs unless the profile permits it; no call is answered twice; nothing is lost. -/
namespace LungSpec.System
open LungSpec

structure Turn where
  agent : Agent
  batch : List ToolCall := []                    -- the calls of the reply being held, in the model's order
  got   : List (ToolResult × Payload) := []      -- answers so far (refusals first), with the payload that goes in the context
  held  : Option (Payload × Nat) := none         -- the reply (text, usage), applied once every call is answered
  hist  : List (ToolName × Nat) := []            -- read-only calls answered since the last state-changing call, for the doom-loop guard
  checking : Bool := false                       -- the held reply is a finish waiting for the verifier
  rounds : Nat := 0                              -- finishes the verifier has refused so far

/-- A batch is well formed when the reply was not cut off and its call ids are distinct. -/
def batchOk (calls : List ToolCall) (truncated : Bool) : Bool :=
  !truncated && decide ((calls.map (·.id)).Nodup)

/-- Whether a call is a repeat of an identical call already answered with no state-changing call since. -/
def isRepeated (hist : List (ToolName × Nat)) (c : ToolCall) : Bool :=
  hist.contains (c.tool, c.args)

/-- Why a call is answered without running, if it is. -/
def refusal (p : Profile) (hist : List (ToolName × Nat)) (ok : Bool) (c : ToolCall) : Option ToolOutcome :=
  if ok = false then some .badArgs
  else if isRepeated hist c then some .repeated
  else if p.reg.known c.tool = false then some .unknownTool
  else if p.reg.valid c.tool c.args = false then some .badArgs
  else if verdict p.rules c.tool = .deny then some .denied
  else none

/-- The context payload of a refusal: a typed failure, never nothing (pairing needs a result for every call). -/
def refusalPayload : ToolOutcome → Payload
  | .denied => .failure .forbidden
  | .repeated => .failure .doomLoop
  | _ => .failure .config

/-- A reply with calls runs them on a normal turn; on the final call only when the profile has a finish tool (the contract: the last call keeps the edit tool, `LungSpec.Outcome`). -/
def toolTurn (p : Profile) (t : Turn) (calls : List ToolCall) : Bool :=
  decide (t.agent.phase = .awaitLlm) && !t.agent.cancelled && (!t.agent.req.final || decide (p.finishTool ≠ 0)) && !t.agent.req.handoff &&
    !calls.isEmpty && t.held.isNone

def outstanding (t : Turn) (id : Nat) : Bool :=
  t.held.isSome && t.batch.any (·.id == id) && !t.got.any (·.1.callId == id)

def complete (t : Turn) : Bool := t.batch.all fun c => t.got.any (·.1.callId == c.id)

/-- A held reply is waiting: for a tool answer it has not got, or for the verifier's verdict. -/
def Turn.waiting (t : Turn) : Bool := t.checking || !complete t

/-- A reply that would end the run, when the profile has a verifier and it has not refused too many times: the reply is held and
the verifier asked, instead of letting the agent finish. -/
def gateTurn (p : Profile) (t : Turn) (calls : List ToolCall) : Bool :=
  decide (t.agent.phase = .awaitLlm) && !t.agent.cancelled && !t.agent.req.final && !t.agent.req.handoff &&
    calls.isEmpty && t.held.isNone && decide (t.rounds < p.gateRounds)

/-- The payloads of the answers, in the order of the calls. -/
def orderedResults (batch : List ToolCall) (got : List (ToolResult × Payload)) : List Payload :=
  batch.filterMap fun c => (got.find? (·.1.callId == c.id)).map (·.2)

/-- Deliver each result to the agent as a steer from its commissioner (buffered, in order). -/
def injectAll (a : Agent) (ps : List Payload) : Agent :=
  ps.foldl (fun a x => (agentStepH (fun _ => false) a (.deliver ⟨a.parent, x⟩)).1) a

def delegate (t : Turn) (r : Agent × List Effect) : Turn × List SEffect :=
  ({ t with agent := r.1 }, r.2.map liftEff)

/-- Every call is answered: deliver the results in call order, then apply the held reply, which continues the loop. -/
def Turn.settle (t : Turn) : Turn × List SEffect :=
  match t.held with
  | none => (t, [])
  | some (x, u) =>
    let r := agentStepH (fun _ => true) (injectAll t.agent (orderedResults t.batch t.got)) (.sys (.llmReply x u))
    ({ t with agent := r.1, batch := [], got := [], held := none }, r.2.map liftEff)

/-- The verifier has judged the held finish. A pass lets the reply stand (the agent finishes). A refusal delivers the verifier's
feedback to the agent as a steer and applies the reply as a continuing turn, so the loop goes on and the refusal is counted. -/
def Turn.settleGate (t : Turn) (pass : Bool) (feedback : Payload) : Turn × List SEffect :=
  match t.held with
  | none => (t, [])
  | some (x, u) =>
    if pass then
      let r := agentStepH (fun _ => false) t.agent (.sys (.llmReply x u))
      ({ t with agent := r.1, batch := [], got := [], held := none, checking := false }, r.2.map liftEff)
    else
      let r := agentStepH (fun _ => true) (injectAll t.agent [feedback]) (.sys (.llmReply x u))
      ({ t with agent := r.1, batch := [], got := [], held := none, checking := false, rounds := t.rounds + 1 }, r.2.map liftEff)

/-- A call's result is a success (the port ran and its result is stored). -/
def _root_.LungSpec.ToolOutcome.isOk : ToolOutcome → Bool
  | .ok _ => true
  | _ => false

/-- **The held reply ends the run**: its first call to the profile's finish tool has run and succeeded (a refused or failed finish, bad arguments or an unknown cited call, does not end it: the agent is told and goes on). -/
def Turn.endsRun (p : Profile) (t : Turn) : Bool :=
  decide (p.finishTool ≠ 0) &&
    match t.batch.find? fun c => c.tool == p.finishTool with
    | none => false
    | some c => t.got.any fun g => g.1.callId == c.id && g.1.outcome.isOk

/-- Every call is answered, and the finish ran: the reply is applied as a pass of the gate is, with nothing buffered, as the run's end (the results of the batch are not delivered: the run is over, the journal holds them). -/
def Turn.settleEnd (t : Turn) : Turn × List SEffect :=
  let r := t.settleGate true (.failure .config)
  (r.1, r.2)

/-- Every call is answered: end the run if the finish ran, else deliver the results and go on. -/
def Turn.settleOr (p : Profile) (t : Turn) : Turn × List SEffect := if Turn.endsRun p t then t.settleEnd else t.settle

def turnStep (p : Profile) (t : Turn) : SEvent → Turn × List SEffect
  | .deliver .observer e => (t, [.send e.sender (.failure .forbidden)])
  | .deliver _ e => delegate t (agentStepH (fun _ => false) t.agent (.deliver e))
  | .cancel => delegate t (agentStepH (fun _ => false) t.agent .cancel)
  | .llmReply x u calls trunc =>
    if t.held.isSome then (t, [])          -- no call is in flight
    else if toolTurn p t calls then
      let ok := batchOk calls trunc
      let imm : List (ToolResult × Payload) :=
        calls.filterMap fun c => (refusal p t.hist ok c).map fun o => (⟨c.id, o⟩, refusalPayload o)
      let todo := calls.filter fun c => (refusal p t.hist ok c).isNone
      let t1 : Turn := { t with batch := calls, got := imm, held := some (x, u),
                                hist := if todo.any (fun c => !p.reg.readOnly c.tool) then [] else t.hist ++ todo.map fun c => (c.tool, c.args) }
      if todo.isEmpty then Turn.settleOr p t1 else (t1, [.runTools todo])
    else if gateTurn p t calls then
      ({ t with held := some (x, u), checking := true }, [.gate x])
    else delegate t (agentStepH (fun _ => false) t.agent (.sys (.llmReply x u)))
  | .llmFailed f =>
    if t.held.isSome then (t, [])
    else delegate t (agentStepH (fun _ => false) t.agent (.sys (.llmFailed f)))
  | .toolDone r h n =>
    if outstanding t r.callId then
      let t1 : Turn := { t with got := t.got ++ [(r, resultPayload t.agent.admitCap h n)] }
      if complete t1 then Turn.settleOr p t1 else (t1, [])
    else (t, [])
  | .gateDone pass h n =>
    if t.checking && t.held.isSome then t.settleGate pass (resultPayload t.agent.admitCap h n) else (t, [])
  | .memoryReply _ h n => ({ t with agent := t.agent.remember h n }, [])   -- a recalled block is appended to the context; nothing is asked of the world, and nothing about the turn (held reply, batch, answers, finish check) changes
  | _ => (t, [])

/-! ## Invariant -/

def Turn.Inv (p : Profile) (t : Turn) : Prop :=
  agentInv p t.agent ∧
  (t.held = none → t.batch = [] ∧ t.got = []) ∧
  (t.held.isSome → t.agent.phase = .awaitLlm) ∧
  (t.held.isSome → t.waiting = true)               -- a held turn is waiting: for a tool answer, or for the verifier

theorem injectAll_wf (ps : List Payload) : ∀ (a : Agent), a.Wf → (injectAll a ps).Wf := by
  induction ps with
  | nil => intro a h; simpa [injectAll] using h
  | cons x xs ih =>
    intro a h
    simp only [injectAll, List.foldl_cons]
    exact ih _ (stepH_wf h)

theorem injectAll_spent (ps : List Payload) : ∀ (a : Agent), (injectAll a ps).spent ≤ a.spent := by
  induction ps with
  | nil => intro a; simp [injectAll]
  | cons x xs ih =>
    intro a
    simp only [injectAll, List.foldl_cons]
    exact Nat.le_trans (ih _) (stepH_spent_le _ _ _)

/-- A delivery or a cancel to an agent waiting on a call leaves it waiting (input is buffered, a cancel only flags). -/
theorem stepH_deliver_phase (a : Agent) (e : Envelope) (h : a.phase = .awaitLlm) :
    (agentStepH (fun _ => false) a (.deliver e)).1.phase = .awaitLlm := by
  simp only [agentStepH, agentStep, h]
  repeat' split
  all_goals simp_all

theorem stepH_cancel_phase (a : Agent) (h : a.phase = .awaitLlm) :
    (agentStepH (fun _ => false) a .cancel).1.phase = .awaitLlm := by
  simp only [agentStepH]
  exact (cancel_step (fun _ => false) a).2.1 h

theorem settle_inv (p : Profile) (t : Turn) (h : agentInv p t.agent) (hh : t.held.isSome) : (Turn.settle t).1.Inv p := by
  unfold Turn.settle
  split
  · rename_i hn; simp [hn] at hh
  · rename_i x u _
    obtain ⟨hw, hs⟩ := h
    have w1 := injectAll_wf (orderedResults t.batch t.got) t.agent hw
    have s1 := injectAll_spent (orderedResults t.batch t.got) t.agent
    refine ⟨⟨stepH_wf w1, Nat.le_trans (stepH_spent_le _ _ _) (Nat.le_trans s1 hs)⟩, ?_, ?_, ?_⟩
    · intro _; exact ⟨rfl, rfl⟩
    · intro h; simp at h
    · intro h; simp at h

/-- Delegating an event to the agent keeps the invariant when no reply is being held (so any phase is fine), or when the event
leaves a waiting agent waiting. -/
theorem delegate_inv (p : Profile) (t : Turn) (ev : Event) (h : Turn.Inv p t)
    (hph : t.held.isSome → (agentStepH (fun _ => false) t.agent ev).1.phase = .awaitLlm) :
    (delegate t (agentStepH (fun _ => false) t.agent ev)).1.Inv p := by
  obtain ⟨⟨hw, hs⟩, h1, h2, h3⟩ := h
  refine ⟨⟨stepH_wf hw, Nat.le_trans (stepH_spent_le _ _ _) hs⟩, ?_, ?_, ?_⟩
  · intro hn; simpa [delegate] using h1 hn
  · intro hh; simpa [delegate] using hph hh
  · intro hh; simpa [delegate, Turn.waiting, complete] using h3 hh

theorem inv_held (p : Profile) (t1 : Turn) (hi : agentInv p t1.agent) (hph : t1.agent.phase = .awaitLlm)
    (hh : t1.held.isSome) (hc : t1.waiting = true) : Turn.Inv p t1 :=
  ⟨hi, fun hn => by simp [hn] at hh, fun _ => hph, fun _ => hc⟩

theorem nodup_map_inj {α β : Type} (f : α → β) : ∀ (l : List α), (l.map f).Nodup → ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y := by
  intro l
  induction l with
  | nil => intro _ x hx; simp at hx
  | cons a l ih =>
    intro hnd x hx y hy hxy
    rw [List.map_cons, List.nodup_cons] at hnd
    simp only [List.mem_cons] at hx hy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · rfl
    · exact absurd (by rw [hxy]; exact List.mem_map_of_mem hy) hnd.1
    · exact absurd (by rw [← hxy]; exact List.mem_map_of_mem hx) hnd.1
    · exact ih hnd.2 x hx y hy hxy

/-- A reply that leaves a call to run is waiting: some call has no answer yet. -/
theorem not_complete_of_todo (p : Profile) (hist : List (ToolName × Nat)) (trunc : Bool) (calls : List ToolCall)
    (hne : (calls.filter fun c => (refusal p hist (batchOk calls trunc) c).isNone) ≠ []) :
    (calls.all fun c => (calls.filterMap fun c => (refusal p hist (batchOk calls trunc) c).map
      fun o => ((⟨c.id, o⟩ : ToolResult), refusalPayload o)).any (·.1.callId == c.id)) = false := by
  obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _ hne
  rw [List.mem_filter] at hc
  have hnone : refusal p hist (batchOk calls trunc) c = none := by simpa using hc.2
  have hok : batchOk calls trunc = true := by
    cases hb : batchOk calls trunc
    · simp [refusal, hb] at hnone
    · rfl
  have hnd : (calls.map (·.id)).Nodup := by
    simp only [batchOk, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hok
    exact hok.2
  rw [Bool.eq_false_iff]
  intro hall
  simp only [List.all_eq_true, List.any_eq_true, List.mem_filterMap, beq_iff_eq, Option.map_eq_some_iff] at hall
  obtain ⟨g, ⟨c', hc', o, ho, rfl⟩, hg⟩ := hall c hc.1
  have : c' = c := nodup_map_inj _ calls hnd c' hc' c hc.1 hg
  subst this
  simp [hnone] at ho

theorem waiting_of_not_complete (t : Turn) (h : complete t = false) : t.waiting = true := by simp [Turn.waiting, h]

theorem settleGate_inv (p : Profile) (t : Turn) (pass : Bool) (fb : Payload) (h : agentInv p t.agent) (hh : t.held.isSome) :
    (Turn.settleGate t pass fb).1.Inv p := by
  unfold Turn.settleGate
  split
  · rename_i hn; simp [hn] at hh
  · rename_i x u _
    obtain ⟨hw, hs⟩ := h
    by_cases hp : pass = true
    · simp only [hp, ite_true]
      exact ⟨⟨stepH_wf hw, Nat.le_trans (stepH_spent_le _ _ _) hs⟩, fun _ => ⟨rfl, rfl⟩, fun h => by simp at h, fun h => by simp at h⟩
    · have hp' : pass = false := by simpa using hp
      simp only [hp', Bool.false_eq_true, ite_false]
      have w1 := injectAll_wf [fb] t.agent hw
      have s1 := injectAll_spent [fb] t.agent
      exact ⟨⟨stepH_wf w1, Nat.le_trans (stepH_spent_le _ _ _) (Nat.le_trans s1 hs)⟩, fun _ => ⟨rfl, rfl⟩, fun h => by simp at h, fun h => by simp at h⟩

theorem Turn.settleOr_of_not_ends {p : Profile} {t : Turn} (h : Turn.endsRun p t = false) : Turn.settleOr p t = t.settle := by simp [Turn.settleOr, h]

theorem Turn.endsRun_false_of_got (p : Profile) (t : Turn) (h : ∀ g ∈ t.got, g.1.outcome.isOk = false) : Turn.endsRun p t = false := by
  unfold Turn.endsRun
  split
  · simp
  · rename_i c _
    have : (t.got.any fun g => g.1.callId == c.id && g.1.outcome.isOk) = false := by
      simp only [List.any_eq_false, Bool.and_eq_true]
      intro g hg hh
      simp [h g hg] at hh
    simp [this]

/-- **A refusal is never a success**: the calls the machine answers at once do not end the run. -/
theorem refusal_not_ok (p : Profile) (hist : List (ToolName × Nat)) (ok : Bool) (c : ToolCall) (o : ToolOutcome) (h : refusal p hist ok c = some o) : o.isOk = false := by
  unfold refusal at h
  split at h <;> try (simp at h; subst h; rfl)
  split at h <;> try (simp at h; subst h; rfl)
  split at h <;> try (simp at h; subst h; rfl)
  split at h <;> try (simp at h; subst h; rfl)
  split at h <;> try (simp at h; subst h; rfl)
  simp at h

theorem settleOr_inv (p : Profile) (t : Turn) (h : agentInv p t.agent) (hh : t.held.isSome) : (Turn.settleOr p t).1.Inv p := by
  unfold Turn.settleOr
  split
  · exact settleGate_inv p t true (.failure .config) h hh
  · exact settle_inv p t h hh

theorem turnStep_inv (p : Profile) (t : Turn) (h : Turn.Inv p t) (e : SEvent) : (turnStep p t e).1.Inv p := by
  have hheld : t.held.isSome → t.agent.phase = .awaitLlm := h.2.2.1
  cases e with
  | deliver ch env =>
    cases ch
    · exact delegate_inv p t _ h (fun hh => stepH_deliver_phase _ _ (hheld hh))
    · exact delegate_inv p t _ h (fun hh => stepH_deliver_phase _ _ (hheld hh))
    · simpa [turnStep] using h
  | cancel => exact delegate_inv p t _ h (fun hh => stepH_cancel_phase _ (hheld hh))
  | llmReply x u calls trunc =>
    simp only [turnStep]
    split
    · exact h
    · rename_i hn
      have hnone : t.held = none := by simpa using hn
      split
      · rename_i htt
        have hph : t.agent.phase = .awaitLlm := by
          simp only [toolTurn, Bool.and_eq_true, decide_eq_true_eq] at htt; exact htt.1.1.1.1.1
        have hi := h.1
        split
        · exact settleOr_inv p _ hi (by simp)
        · rename_i hne
          exact inv_held p _ hi hph (by simp) (waiting_of_not_complete _ (by
            simp only [complete]
            exact not_complete_of_todo p t.hist trunc calls (by simpa using hne)))
      · split
        · rename_i hgt
          have hph : t.agent.phase = .awaitLlm := by
            simp only [gateTurn, Bool.and_eq_true, decide_eq_true_eq] at hgt; exact hgt.1.1.1.1.1.1
          exact inv_held p _ h.1 hph (by simp) (by simp [Turn.waiting])
        · exact delegate_inv p t _ h (fun hh => by simp [hnone] at hh)
  | llmFailed f =>
    simp only [turnStep]
    split
    · exact h
    · rename_i hn
      have hnone : t.held = none := by simpa using hn
      exact delegate_inv p t _ h (fun hh => by simp [hnone] at hh)
  | toolDone r hd n =>
    simp only [turnStep]
    split
    · rename_i hout
      have hh : t.held.isSome := by simp [outstanding] at hout; exact hout.1.1
      obtain ⟨hi, _, hp, _⟩ := h
      have hph : t.agent.phase = .awaitLlm := hp hh
      split
      · exact settleOr_inv p _ hi (by simpa using hh)
      · rename_i hnc
        exact inv_held p _ hi hph hh (waiting_of_not_complete _ (by simpa using hnc))
    · exact h
  | memoryReply _ hd n =>
    obtain ⟨⟨hw, hs⟩, h1, h2, h3⟩ := h
    simp only [turnStep]
    refine ⟨⟨remember_wf hw hd n, ?_⟩, h1, ?_, h3⟩
    · simpa [remember_spent] using hs
    · intro hh; rw [show ({ t with agent := t.agent.remember hd n } : Turn).agent.phase = t.agent.phase from remember_phase _ _ _]; exact h2 hh
  | tick _ => simpa [turnStep] using h
  | gateDone pass hd n =>
    simp only [turnStep]
    split
    · rename_i hc
      have hh : t.held.isSome := by simp at hc; exact hc.2
      exact settleGate_inv p _ pass _ h.1 hh
    · exact h

/-! ## Policy: what the turn may ask the world to do -/

def turnPolicy : Policy Turn where
  permitted p _ x := match x with
    | .send _ _ => True
    | .callLlm _ => True
    | .runTools b => b ≠ [] ∧ ∀ c ∈ b, p.reg.known c.tool = true ∧ p.reg.valid c.tool c.args = true ∧ verdict p.rules c.tool = .allow
    | .gate _ => 0 < p.gateRounds
    | _ => False

/-- A call that was not refused is known, valid and granted. -/
theorem refusal_none {p : Profile} {hist : List (ToolName × Nat)} {ok : Bool} {c : ToolCall}
    (h : refusal p hist ok c = none) :
    p.reg.known c.tool = true ∧ p.reg.valid c.tool c.args = true ∧ verdict p.rules c.tool = .allow := by
  unfold refusal at h
  split at h <;> try (simp at h; done)
  split at h <;> try (simp at h; done)
  split at h <;> try (simp at h; done)
  split at h <;> try (simp at h; done)
  split at h <;> try (simp at h; done)
  rename_i h1 h2 h3 h4 h5
  refine ⟨by simpa using h3, by simpa using h4, ?_⟩
  cases hv : verdict p.rules c.tool <;> simp_all

def EffOk (p : Profile) (x : SEffect) : Prop :=
  (∃ t q, x = SEffect.send t q) ∨ (∃ r, x = SEffect.callLlm r) ∨
  (∃ b, x = SEffect.runTools b ∧ b ≠ [] ∧ ∀ c ∈ b, p.reg.known c.tool = true ∧ p.reg.valid c.tool c.args = true ∧ verdict p.rules c.tool = .allow) ∨
  (∃ r, x = SEffect.gate r ∧ 0 < p.gateRounds)

theorem liftStep_effOk (p : Profile) (r : Agent × List Effect) : ∀ x ∈ r.2.map liftEff, EffOk p x := by
  intro x hx
  simp only [List.mem_map] at hx
  obtain ⟨y, _, rfl⟩ := hx
  cases y <;> simp [liftEff, EffOk]

theorem turnStep_effOk (p : Profile) (t : Turn) (e : SEvent) : ∀ x ∈ (turnStep p t e).2, EffOk p x := by
  intro x hx
  have settle : ∀ t1 : Turn, ∀ x ∈ (Turn.settleOr p t1).2, EffOk p x := by
    intro t1 x hx
    unfold Turn.settleOr at hx
    split at hx
    · unfold Turn.settleEnd Turn.settleGate at hx
      split at hx
      · simp at hx
      · exact liftStep_effOk p _ x hx
    · unfold Turn.settle at hx
      split at hx
      · simp at hx
      · exact liftStep_effOk p _ x hx
  cases e with
  | deliver ch env =>
    cases ch <;> simp only [turnStep] at hx
    all_goals first
      | exact liftStep_effOk p _ x hx
      | (simp at hx; subst hx; exact Or.inl ⟨_, _, rfl⟩)
  | cancel => exact liftStep_effOk p _ x hx
  | llmReply xx u calls trunc =>
    simp only [turnStep] at hx
    split at hx
    · simp at hx
    · split at hx
      · split at hx
        · exact settle _ x hx
        · rename_i htodo
          simp at hx; subst hx
          refine Or.inr (Or.inr (Or.inl ⟨_, rfl, ?_, ?_⟩))
          · intro hnil; simp [hnil] at htodo
          · intro c hc
            simp only [List.mem_filter, Option.isNone_iff_eq_none] at hc
            exact refusal_none hc.2
      · split at hx
        · rename_i hgt
          simp at hx; subst hx
          refine Or.inr (Or.inr (Or.inr ⟨_, rfl, ?_⟩))
          simp only [gateTurn, Bool.and_eq_true, decide_eq_true_eq] at hgt
          exact Nat.lt_of_le_of_lt (Nat.zero_le _) hgt.2
        · exact liftStep_effOk p _ x hx
  | llmFailed f =>
    simp only [turnStep] at hx
    split at hx
    · simp at hx
    · exact liftStep_effOk p _ x hx
  | toolDone r hd n =>
    simp only [turnStep] at hx
    split at hx
    · split at hx
      · exact settle _ x hx
      · simp at hx
    · simp at hx
  | memoryReply _ _ _ => simp [turnStep] at hx
  | tick _ => simp [turnStep] at hx
  | gateDone pass hd n =>
    simp only [turnStep] at hx
    split at hx
    · unfold Turn.settleGate at hx
      split at hx
      · simp at hx
      · split at hx
        · exact liftStep_effOk p _ x hx
        · exact liftStep_effOk p _ x hx
    · simp at hx

/-! ## Spending never rises -/

theorem settleGate_spent (t : Turn) (pass : Bool) (fb : Payload) : (Turn.settleGate t pass fb).1.agent.spent ≤ t.agent.spent := by
  unfold Turn.settleGate
  split
  · exact Nat.le_refl _
  · by_cases hp : pass = true
    · simp only [hp, ite_true]; exact stepH_spent_le _ _ _
    · have hp' : pass = false := by simpa using hp
      simp only [hp', Bool.false_eq_true, ite_false]
      exact Nat.le_trans (stepH_spent_le _ _ _) (injectAll_spent _ _)

theorem settle_spent (t : Turn) : (Turn.settle t).1.agent.spent ≤ t.agent.spent := by
  unfold Turn.settle
  split
  · exact Nat.le_refl _
  · exact Nat.le_trans (stepH_spent_le _ _ _) (injectAll_spent _ _)

theorem settleOr_spent (p : Profile) (t : Turn) : (Turn.settleOr p t).1.agent.spent ≤ t.agent.spent := by
  unfold Turn.settleOr
  split
  · exact settleGate_spent t true _
  · exact settle_spent t

theorem turnStep_spent (p : Profile) (t : Turn) (e : SEvent) : (turnStep p t e).1.agent.spent ≤ t.agent.spent := by
  have dl : ∀ ev : Event, (delegate t (agentStepH (fun _ => false) t.agent ev)).1.agent.spent ≤ t.agent.spent :=
    fun ev => stepH_spent_le _ _ _
  cases e with
  | deliver ch env => cases ch <;> simp only [turnStep] <;> first | exact dl _ | exact Nat.le_refl _
  | cancel => exact dl _
  | llmReply x u calls trunc =>
    simp only [turnStep]
    split
    · exact Nat.le_refl _
    · split
      · split
        · exact settleOr_spent p _
        · exact Nat.le_refl _
      · split
        · exact Nat.le_refl _
        · exact dl _
  | llmFailed f =>
    simp only [turnStep]
    split
    · exact Nat.le_refl _
    · exact dl _
  | toolDone r hd n =>
    simp only [turnStep]
    split
    · split
      · exact settleOr_spent p _
      · exact Nat.le_refl _
    · exact Nat.le_refl _
  | memoryReply _ hd n => simp [turnStep, remember_spent]
  | tick _ => simp [turnStep]
  | gateDone pass hd n =>
    simp only [turnStep]
    split
    · exact settleGate_spent _ _ _
    · exact Nat.le_refl _

/-! ## The turn machine is a `Core` -/

def turnCore : Core where
  State := Turn
  init p := { agent := agentInit p }
  step := turnStep
  policy := turnPolicy
  Inv := Turn.Inv
  left t := t.agent.spent
  inv_init := fun p hp =>
    ⟨(agentCore (fun _ => false)).inv_init p hp, fun _ => ⟨rfl, rfl⟩, fun h => by simp at h, fun h => by simp at h⟩
  left_init := fun p hp => (agentCore (fun _ => false)).left_init p hp
  inv_step := fun p t e h => turnStep_inv p t h e
  effects_permitted := fun p t e _ x hx => by
    rcases turnStep_effOk p t e x hx with ⟨a, b, rfl⟩ | ⟨r, rfl⟩ | ⟨b, rfl, hb, hc⟩ | ⟨r, rfl, hg⟩
    · simp [turnPolicy]
    · simp [turnPolicy]
    · exact ⟨hb, hc⟩
    · exact hg
  an_observer_cannot_prompt := fun p t env _ x hx => by simp [turnStep, SEffect.acts] at hx ⊢; subst hx; rfl
  left_step := fun p t e _ => turnStep_spent p t e
  commission_is_a_kid := fun p t e _ x hx q b hxb => by
    rcases turnStep_effOk p t e x hx with ⟨a, c, rfl⟩ | ⟨r, rfl⟩ | ⟨b', rfl, _, _⟩ | ⟨r, rfl, _⟩ <;> cases hxb
  cancel_starts_nothing := fun p t _ x hx => by
    have := (cancel_step (continues := fun _ => false) (s := t.agent)).1
    simp [turnStep, delegate, agentStepH, this] at hx
  memory_records_only := fun _ _ _ _ _ _ x hx => by simp [turnStep] at hx

/-! ## Pairing and order (the protocol's point) -/

/-- **Every call has exactly one answer slot, in call order**: once every call is answered, the payloads handed on are one per
call. -/
theorem orderedResults_length (batch : List ToolCall) (got : List (ToolResult × Payload))
    (h : batch.all (fun c => got.any (·.1.callId == c.id)) = true) :
    (orderedResults batch got).length = batch.length := by
  induction batch with
  | nil => simp [orderedResults]
  | cons c cs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    have hs : (got.find? (·.1.callId == c.id)).isSome = true := by
      rw [List.find?_isSome]; simpa using h.1
    obtain ⟨g, hg⟩ := Option.isSome_iff_exists.mp hs
    have := ih h.2
    simp only [orderedResults, List.filterMap_cons, hg, Option.map_some, List.length_cons] at this ⊢
    exact congrArg Nat.succ this

/-- A reply whose calls are all refused is settled at once: every call already has its answer. -/
theorem refused_all_complete (p : Profile) (hist : List (ToolName × Nat)) (ok : Bool) (calls : List ToolCall)
    (h : (calls.filter fun c => (refusal p hist ok c).isNone) = []) :
    calls.all (fun c => (calls.filterMap fun c => (refusal p hist ok c).map fun o => ((⟨c.id, o⟩ : ToolResult), refusalPayload o)).any
      (·.1.callId == c.id)) = true := by
  simp only [List.all_eq_true, List.any_eq_true, List.mem_filterMap, beq_iff_eq]
  intro c hc
  have : (refusal p hist ok c).isNone = false := by
    cases hr : (refusal p hist ok c).isNone
    · rfl
    · have : c ∈ calls.filter fun c => (refusal p hist ok c).isNone := List.mem_filter.mpr ⟨hc, by simpa using hr⟩
      simp [h] at this
  obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp (by simpa using this : (refusal p hist ok c).isSome = true)
  exact ⟨(⟨c.id, o⟩, refusalPayload o), ⟨c, hc, by simp [ho]⟩, rfl⟩

/-- An answer is taken once: after it, the same answer again changes nothing and runs nothing. -/
theorem toolDone_once (p : Profile) (t : Turn) (r : ToolResult) (h n : Nat) :
    turnStep p { t with got := t.got ++ [(r, resultPayload t.agent.admitCap h n)] } (.toolDone r h n) =
      ({ t with got := t.got ++ [(r, resultPayload t.agent.admitCap h n)] }, []) := by
  have : outstanding { t with got := t.got ++ [(r, resultPayload t.agent.admitCap h n)] } r.callId = false := by
    simp [outstanding]
  simp [turnStep, this]

/-- **Order.** Delivering the answers to a waiting agent buffers them, in order, as steers from its commissioner: the context
then reads assistant (the calls), result 1, ..., result n, and the cache stays append-only. -/
theorem injectAll_pending (ps : List Payload) : ∀ (a : Agent), a.phase = .awaitLlm → (∀ x ∈ ps, x.size ≤ a.admitCap) →
    (injectAll a ps).pending = a.pending ++ ps.map (fun x => Block.user a.parent x) ∧
    (injectAll a ps).phase = .awaitLlm ∧ (injectAll a ps).parent = a.parent ∧ (injectAll a ps).admitCap = a.admitCap := by
  induction ps with
  | nil => intro a hp _; simp [injectAll, hp]
  | cons x xs ih =>
    intro a hp hx
    have hx0 : x.size ≤ a.admitCap := hx x (by simp)
    have step : (agentStepH (fun _ => false) a (.deliver ⟨a.parent, x⟩)).1 =
        { a with pending := a.pending ++ [Block.user a.parent x] } := by
      simp [agentStepH, agentStep, hp, hx0]
    have ih' := ih { a with pending := a.pending ++ [Block.user a.parent x] } (by simpa using hp) (by simpa using fun y hy => hx y (by simp [hy]))
    simp only [injectAll, List.foldl_cons, step]
    simp only [injectAll] at ih'
    simp only [List.map_cons] at *
    refine ⟨?_, ih'.2.1, ih'.2.2.1, ih'.2.2.2⟩
    rw [ih'.1]; simp [List.append_assoc]

/-- The system theorem for the tool-carrying agent: its invariant holds in every execution, and it never overruns its cap. -/
theorem turn_inv_reach (p : Profile) (hp : p.Wf) {t : Turn} (h : Reach turnCore p t) : Turn.Inv p t :=
  reach_inv turnCore p hp h

theorem turn_left_within_cap (p : Profile) (hp : p.Wf) {t : Turn} (h : Reach turnCore p t) :
    t.agent.spent ≤ p.limits.spendCap :=
  reach_left_within_cap turnCore p hp h

/-! ## The statements are not vacuous

A theorem about every reachable state of a machine whose hypotheses nothing satisfies would be true and empty (check-failure-modes,
test 2). These witnesses show the hypotheses are met: a well-formed profile exists, and the machine's initial state satisfies its
invariant under it, so `Reach` is inhabited by a real state. -/

def witnessProfile : Profile where
  id := 0
  reg := { known := fun _ => true, valid := fun _ _ => true }
  rules := []
  route := 0
  limits := { window := 1000, reserve := 100, admitCap := 250, followCap := 8, budget := 1000, spendCap := 1001, turnsPerMin := 0, quotaPerHour := 0 }
  memoryScope := 0
  kids := []
  gateRounds := 0

theorem witnessProfile_wf : witnessProfile.Wf := by simp [Profile.Wf, witnessProfile]

/-- The invariant is inhabited: under a well-formed profile the initial state satisfies it and is reachable. -/
theorem turn_nonvacuous : Turn.Inv witnessProfile (turnCore.init witnessProfile) ∧ Reach turnCore witnessProfile (turnCore.init witnessProfile) :=
  ⟨turnCore.inv_init witnessProfile witnessProfile_wf, Reach.start⟩

/-- **A repeated call is refused when `isRepeated` holds on a well-formed batch.** -/
theorem refusal_repeated (p : Profile) (hist : List (ToolName × Nat)) (c : ToolCall)
    (h : isRepeated hist c = true) : refusal p hist true c = some .repeated := by
  simp [refusal, h]

/-- **A state-changing call in a batch resets `hist`**, so a previously seen read-only call is admitted again. -/
theorem turnStep_resets_hist_on_change (p : Profile) (t : Turn) (x : Payload) (u : Nat)
    (calls : List ToolCall) (trunc : Bool)
    (hnone : t.held.isSome = false) (htt : toolTurn p t calls = true)
    (hc : ∃ c ∈ calls.filter (fun c => (refusal p t.hist (batchOk calls trunc) c).isNone), p.reg.readOnly c.tool = false) :
    (turnStep p t (.llmReply x u calls trunc)).1.hist = [] := by
  have hchg : (calls.filter (fun c => (refusal p t.hist (batchOk calls trunc) c).isNone)).any (fun c => !p.reg.readOnly c.tool) = true := by
    rw [List.any_eq_true]
    obtain ⟨c, hm, hr⟩ := hc
    exact ⟨c, hm, by simp [hr]⟩
  have hne : (calls.filter (fun c => (refusal p t.hist (batchOk calls trunc) c).isNone)).isEmpty = false := by
    cases h : calls.filter (fun c => (refusal p t.hist (batchOk calls trunc) c).isNone) <;> simp_all
  simp [turnStep, hnone, htt, hchg, hne]

/-- Non-vacuity witness: a read-only call answered once is refused on repeat, and allowed again after a state-changing call. -/
example :
    let ro : Profile := { witnessProfile with reg := { known := fun _ => true, valid := fun _ _ => true, readOnly := fun t => t == 1 }, rules := [fun _ => some .allow] }
    let t0 : Turn := { agent := { agentInit ro with phase := .awaitLlm } }
    let t1 := (turnStep ro t0 (.llmReply (.failure .config) 0 [⟨1, 1, 5⟩] false)).1
    refusal ro t1.hist true ⟨2, 1, 5⟩ = some .repeated ∧
    let t1s := (turnStep ro t1 (.toolDone ⟨1, .ok 1⟩ 1 1)).1
    let t2 := (turnStep ro t1s (.llmReply (.failure .config) 0 [⟨3, 2, 6⟩] false)).1
    t2.hist = [] ∧ refusal ro t2.hist true ⟨4, 1, 5⟩ = none := by
  decide

end LungSpec.System
