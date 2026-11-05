import LungSpec.Asks
import LungSpec.ChiefEntry
import LungSpec.Heartbeat
import LungSpec.Ingress
import LungSpec.System
/-! # Wake: what starts an agent (decision 0016, slice W1)

STATUS: unwired (as of W1): no `impl/` module imports it. W2 (`lung-agent wake`) is the first user; `scripts/chief-run`'s bash and Python are what it replaces.

Everything that decides *whether an agent runs* is here, as total functions with theorems; a driver only reads files, calls `evaluate` and performs what comes back.

* **Verdicts** (`Table`): what an arrival does, a total function of its *kind* and *channel* only. Its type has no payload argument (`verdict_ignores_payload`): a stranger's text cannot change
  what it wakes. `ignore` (dropped), `record` (kept, starts nothing), `wake`, `check` (wake only if the role's standing wants hold). `LungSpec.Mode` is rebased onto it (`ofAdmission`).
* **The waker's order** (`evaluate`): the runner lock is held, so *busy*; the off switch, so *off*; the agent is dead, stalled or unknown and not retired, so *refused*; otherwise the arrivals'
  verdicts and the role's `wants` say whether there is something to do (else *idle*, which writes nothing but the status line); then the budget says *wake* or *throttled*.
  `wake_iff` is the whole contract: the outcome is *wake* exactly when every gate passes, the budget allows and an arrival's verdict or a true check says so.
* **The chief's wants** (`Facts.wantsChief`): open well-formed asks not in the record with room under the cap, items in flight, holds the principal has answered. `wants_new_iff_verb_takes` proves
  the first against `Chief.verb` itself (the pre-check woke the chief for asks the verb would refuse, twice: commits d6d4d37 and d2e4ee2), `wants_flight_iff_state` and `wants_resolved_iff_steps`
  the others against the chief's state and `ChiefEntry.resolutions`. The pre-check's one-line report is rendered here (`Facts.line`).

What is **not** proved: that a port's facts are what is on disk (the ledger read, the record's chain, the resolutions directory), the clock, the files' atomicity (`rename`, `flock`), and that the
rendered line is byte-equal to the old Python's (a differential test, slice W2). Kinds and verdict defaults are data to judge (decision 0016 section 7: "changeable data"). -/
namespace LungSpec.Wake
open LungSpec LungSpec.Records
open LungSpec.System (Channel)

/-! ## Kinds, verdicts and the table -/

/-- What arrives (0016 section 4): five events, four levels. Closed: adding one is a spec change. -/
inductive Kind | steer | stop | message | hook | report | tick | change | alarm | overflow
  deriving DecidableEq, Repr

/-- A level is a condition re-asserted while it holds: it has no payload and leaves no line, so it can never be *recorded*. -/
def Kind.isLevel : Kind → Bool
  | .tick | .change | .alarm | .overflow => true
  | _ => false

inductive Verdict | ignore | record | wake | check
  deriving DecidableEq, Repr

/-- What the waker sees of an arrival: the stamped kind and channel, and the payload (a stand-in for its hash and size). -/
structure Item where
  kind    : Kind
  channel : Channel
  payload : String

/-- A wake policy's verdicts: a total function of kind and channel. -/
abbrev Table := Kind → Channel → Verdict

def Item.verdict (t : Table) (i : Item) : Verdict := t i.kind i.channel

/-- **The verdict ignores the payload**: it is the same for every payload, by the type of `Table`. -/
theorem verdict_ignores_payload (t : Table) (i : Item) (p : String) : ({ i with payload := p } : Item).verdict t = i.verdict t := rfl

/-- The chief's defaults (0016 section 7). An observer's event is recorded and its level dropped, never obeyed; a tick or a change is only a check. -/
def chiefTable : Table
  | k, .observer => if k.isLevel then .ignore else .record
  | .tick, _ => .check
  | .change, _ => .check
  | .alarm, _ => .wake
  | .overflow, _ => .wake
  | .steer, .owner => .wake
  | .stop, .owner => .wake
  | .report, _ => .wake
  | _, _ => .record

/-- A steward's defaults: the owner's and a peer's events wake it, an observer's is recorded, a change is a check; a tick means nothing to a steward. -/
def stewardTable : Table
  | k, .observer => if k.isLevel then .ignore else .record
  | .tick, _ => .ignore
  | .change, _ => .check
  | .alarm, _ => .wake
  | .overflow, _ => .wake
  | _, _ => .wake

/-- **An observer never wakes anyone**: whatever it sends, neither table says wake or check. -/
theorem observer_never_wakes (k : Kind) :
    chiefTable k .observer ≠ .wake ∧ chiefTable k .observer ≠ .check ∧
    stewardTable k .observer ≠ .wake ∧ stewardTable k .observer ≠ .check := by
  cases k <;> simp [chiefTable, stewardTable, Kind.isLevel]

/-- **A level is never recorded** (it leaves no line). -/
theorem levels_not_recorded (k : Kind) (c : Channel) (h : k.isLevel = true) :
    chiefTable k c ≠ .record ∧ stewardTable k c ≠ .record := by
  cases k <;> cases c <;> simp_all [chiefTable, stewardTable, Kind.isLevel]

-- the defaults named in 0016 section 7, pinned (a change here is a change of the table the owner approved)
example : chiefTable .tick .peer = .check := rfl
example : chiefTable .steer .owner = .wake := rfl
example : chiefTable .steer .peer = .record := rfl
example : chiefTable .hook .observer = .record := rfl
example : stewardTable .hook .observer = .record := rfl
example : stewardTable .steer .owner = .wake := rfl
example : stewardTable .change .peer = .check := rfl

/-- `LungSpec.Mode` as a verdict: an event the policy drops or does not address is *ignored*; an admitted one is a *wake*. -/
def ofAdmission : LungSpec.Mode → Bool → Verdict
  | .ignore, _ => .ignore
  | .explicitOnly, e => if e then .wake else .ignore
  | .candidate, _ => .wake

/-- **`LungSpec.admitted` is exactly "not ignored"**, so `unadmitted_wakes_nobody` is `ignore_wakes_nobody` of the verdict table. -/
theorem admitted_iff_not_ignored (pol : LungSpec.Policy) (t : LungSpec.Trigger) :
    LungSpec.admitted pol t = true ↔ ofAdmission (pol t.source) t.explicit ≠ .ignore := by
  unfold LungSpec.admitted
  cases pol t.source <;> cases t.explicit <;> simp [ofAdmission]

/-! ## The budget -/

/-- A printed limit like every other: at most `maxWakes` starts in any `window` seconds, and `minGap` seconds between two. The defaults are the owner's (0016 question 3). -/
structure Budget where
  maxWakes : Nat
  window   : Nat
  minGap   : Nat

def chiefBudget : Budget := { maxWakes := 6, window := 3600, minGap := 600 }
def stewardBudget : Budget := { maxWakes := 12, window := 3600, minGap := 120 }

/-- Starts still inside the window ending at `now`. -/
def Budget.inWindow (b : Budget) (wakes : List Nat) (now : Nat) : Nat := wakes.countP fun s => decide (now < s + b.window)

/-- A start is allowed: room in the window, and the last start is `minGap` behind (a start dated in the future blocks: a skewed clock throttles, never stampedes). -/
def Budget.allows (b : Budget) (wakes : List Nat) (now : Nat) : Bool :=
  decide (b.inWindow wakes now < b.maxWakes) && wakes.all fun s => decide (s + b.minGap ≤ now)

/-- The histories the waker can produce: each start was allowed over the starts before it, at a time no earlier than they. -/
inductive Admitted (b : Budget) : List Nat → Prop
  | nil : Admitted b []
  | snoc (ws : List Nat) (now : Nat) : Admitted b ws → (∀ s ∈ ws, s ≤ now) → b.allows ws now = true → Admitted b (ws ++ [now])

/-- **Starts in any window are at most `maxWakes`**: for every `t`, the starts in `[t, t + window)` number at most `maxWakes`. -/
theorem wake_budget_bounded (b : Budget) (ws : List Nat) (h : Admitted b ws) (t : Nat) :
    (ws.countP fun s => decide (t ≤ s ∧ s < t + b.window)) ≤ b.maxWakes := by
  induction h with
  | nil => simp
  | snoc ws now _ hle hal ih =>
    rw [List.countP_append]
    by_cases hin : t ≤ now ∧ now < t + b.window
    · have hsub : (ws.countP fun s => decide (t ≤ s ∧ s < t + b.window)) ≤ b.inWindow ws now := by
        unfold Budget.inWindow
        apply List.countP_mono_left
        intro s hs hp
        have := hle s hs
        simp only [decide_eq_true_eq] at hp ⊢
        omega
      have hlt : b.inWindow ws now < b.maxWakes := by
        have := hal; unfold Budget.allows at this; simpa using (Bool.and_eq_true_iff.mp this).1
      have h1 : ([now].countP fun s => decide (t ≤ s ∧ s < t + b.window)) = 1 := by
        rw [List.countP_cons_of_pos (by simpa using hin)]; rfl
      rw [h1]; omega
    · have h0 : ([now].countP fun s => decide (t ≤ s ∧ s < t + b.window)) = 0 := by
        rw [List.countP_cons_of_neg (by simpa using hin)]; rfl
      rw [h0]; omega

/-! ## Facts and the chief's wants -/

/-- What the chief's standing wants read: the ledger's open asks, the chief's record (the last record per ask: `ChiefEntry.queueOf`), its item cap, and the issues whose awaited
resolution file exists. A port reads them; an unreadable one gives no facts, and the waker fails closed. -/
structure Facts where
  asks     : List Asks.Ask
  record   : List Records.Item
  maxItems : Nat
  answered : List Nat

/-- An ask the chief could take: an Intent and a Done when (`Chief.take_needs_complete_ask`). -/
def wellFormed (a : Asks.Ask) : Bool := !a.intent.isEmpty && !a.doneWhen.isEmpty

def Facts.recorded (f : Facts) (n : Nat) : Bool := (f.record.find? (·.issue == n)).isSome

/-- Open, well-formed asks the record does not have. -/
def Facts.fresh (f : Facts) : List Nat := (f.asks.filter fun a => a.open_ && wellFormed a && !f.recorded a.issue).map (·.issue)

/-- Items in flight: assigned, active or stalled (`Chief.inFlightStage`). -/
def Facts.flight (f : Facts) : List Nat := (f.record.filter fun i => Chief.inFlightStage i.stage).map (·.issue)

/-- Room under the cap counts items in flight, not the record (`Chief.verb`'s `refusedCap`). -/
def Facts.room (f : Facts) : Nat := f.maxItems - f.flight.length

/-- The asks a run could take now. -/
def Facts.newAsks (f : Facts) : List Nat := f.fresh.take f.room

/-- Holds the principal has answered: awaiting a decision, with its resolution file there. -/
def Facts.resolved (f : Facts) : List Nat :=
  (f.record.filter fun i => ChiefSettle.awaiting i.stage i.holdKey && f.answered.contains i.issue).map (·.issue)

/-- **The chief's standing wants**: any of the three. -/
def Facts.wantsChief (f : Facts) : Bool := !f.newAsks.isEmpty || !f.flight.isEmpty || !f.resolved.isEmpty

/-- The chief's state as the record gives it (the same projection the chief itself opens). -/
def Facts.state (f : Facts) : Chief.State := Projection.chiefState f.maxItems 1 f.record []

/-- **The chief's number in flight is the record's.** -/
theorem state_inFlight (f : Facts) : f.state.inFlight = f.flight.length := by
  simp only [Facts.state, Projection.chiefState, Chief.State.inFlight, Facts.flight, List.length_map,
    List.countP_eq_length_filter, List.filter_map]
  rfl

theorem state_find_isSome (f : Facts) (n : Nat) : (f.state.find n).isSome = f.recorded n := by
  simp [Facts.state, Projection.chiefState, Chief.State.find, Facts.recorded, List.find?_map, Function.comp_def]

/-- **Items in flight wake the chief exactly when the chief's state has some.** -/
theorem wants_flight_iff_state (f : Facts) : f.flight ≠ [] ↔ 0 < f.state.inFlight := by
  rw [state_inFlight]
  constructor
  · intro h; exact List.length_pos_iff.mpr h
  · intro h; exact List.length_pos_iff.mp h

/-- **A new ask wakes the chief exactly when `Chief.verb` would take one**: some open ask of the ledger is answered `taken` by the chief's own take verb, from the chief's own state.
The pre-check was wrong about this twice: it counted the record instead of what is in flight, and it ignored the cap. -/
theorem wants_new_iff_verb_takes (f : Facts) (hl : f.record.length < 2 ^ 64) :
    f.newAsks ≠ [] ↔ ∃ a ∈ f.asks, a.open_ = true ∧
      (Chief.verb f.state (.take a.issue true (!a.intent.isEmpty) (!a.doneWhen.isEmpty))).reply = .taken a.issue := by
  have hfc : (Chief.flightCount f.state.items).toNat = f.flight.length := by
    have := Chief.flightCount_toNat f.state.items (by simpa [Facts.state, Projection.chiefState] using hl)
    rw [this]; exact state_inFlight f
  -- what the take verb answers, by the three refusals in order
  have key : ∀ a : Asks.Ask, (Chief.verb f.state (.take a.issue true (!a.intent.isEmpty) (!a.doneWhen.isEmpty))).reply = .taken a.issue ↔
      (f.recorded a.issue = false ∧ 0 < f.room ∧ wellFormed a = true) := by
    intro a
    have hfind := state_find_isSome f a.issue
    have hmax : f.state.maxItems = f.maxItems := rfl
    unfold Chief.verb
    by_cases h1 : (f.state.find a.issue).isSome = true
    · simp [h1]
      intro hr _; rw [hfind] at h1; rw [h1] at hr; exact absurd hr (by simp)
    · have h1' : f.recorded a.issue = false := by rw [← hfind]; simpa using h1
      simp only [h1, Bool.false_eq_true, ite_false]
      by_cases h2 : f.state.maxItems ≤ (Chief.flightCount f.state.items).toNat
      · have : ¬ 0 < f.room := by unfold Facts.room; rw [hmax, hfc] at h2; omega
        simp [h2, this]
      · have : 0 < f.room := by unfold Facts.room; rw [hmax, hfc] at h2; omega
        simp only [h2, ite_false, Bool.not_true, Bool.false_eq_true]
        cases hi : a.intent.isEmpty <;> cases hd : a.doneWhen.isEmpty <;>
          simp [hi, hd, h1', this, wellFormed, Task.step, Brief.complete]
  constructor
  · intro h
    have hf : f.fresh ≠ [] := by
      intro e; apply h; simp [Facts.newAsks, e]
    have hr : 0 < f.room := by
      refine Nat.pos_of_ne_zero fun e => h ?_
      simp [Facts.newAsks, e]
    obtain ⟨n, hn⟩ := List.exists_mem_of_ne_nil _ hf
    simp only [Facts.fresh, List.mem_map, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hn
    obtain ⟨a, ⟨ha, ⟨hop, hwf⟩, hrec⟩, rfl⟩ := hn
    exact ⟨a, ha, hop, (key a).2 ⟨hrec, hr, hwf⟩⟩
  · rintro ⟨a, ha, hop, hv⟩ e
    obtain ⟨hrec, hr, hwf⟩ := (key a).1 hv
    have hmem : a.issue ∈ f.fresh := by
      simp only [Facts.fresh, List.mem_map, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true']
      exact ⟨a, ⟨ha, ⟨hop, hwf⟩, hrec⟩, rfl⟩
    have : f.fresh.take f.room ≠ [] := by
      intro e2
      have := List.take_eq_nil_iff.mp e2
      rcases this with h | h
      · omega
      · simp [h] at hmem
    exact this e

theorem lookup_map_isSome (l : List Nat) (n : Nat) : ((l.map fun m => (m, "")).lookup n).isSome = l.contains n := by
  induction l with
  | nil => simp
  | cons m r ih =>
    simp only [List.map_cons, List.lookup]
    by_cases h : n = m
    · subst h; simp
    · have e : (n == m) = false := by simpa using h
      rw [e]; simp [ih, h]

theorem steps_ne_nil (m : Nat) (run : List (Nat × String)) (as : List (Nat × String)) :
    ∀ (l its : List Records.Item) (nk : Nat), (∃ i ∈ l, ChiefSettle.awaiting i.stage i.holdKey = true ∧ (as.lookup i.issue).isSome = true) →
      ChiefEntry.steps m run as l its nk ≠ [] := by
  intro l
  induction l with
  | nil => rintro its nk ⟨i, hi, _⟩; simp at hi
  | cons i rest ih =>
    rintro its nk ⟨j, hj, ha, hl⟩
    unfold ChiefEntry.steps
    split
    · rename_i hn
      rcases List.mem_cons.mp hj with rfl | hj
      · obtain ⟨raw, hr⟩ := Option.isSome_iff_exists.mp hl
        simp only [ha, ↓reduceIte, hr] at hn; cases hn
      · exact ih _ _ ⟨j, hj, ha, hl⟩
    · simp

/-- **A resolved hold wakes the chief exactly when the chief's principal channel would act on one**: `ChiefEntry.resolutions` carries out a step. -/
theorem wants_resolved_iff_steps (f : Facts) :
    f.resolved ≠ [] ↔
      (ChiefEntry.resolutions f.maxItems 1 f.record [] false none (f.answered.map fun n => (n, ""))).steps ≠ [] := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := List.exists_mem_of_ne_nil _ h
    simp only [Facts.resolved, List.mem_map, List.mem_filter, Bool.and_eq_true] at hn
    obtain ⟨i, ⟨hi, ha, hc⟩, _⟩ := hn
    exact steps_ne_nil _ _ _ _ _ _ ⟨i, hi, ha, by rw [lookup_map_isSome]; exact hc⟩
  · intro h hres
    obtain ⟨st, hst⟩ := List.exists_mem_of_ne_nil _ h
    obtain ⟨i, hi, ha, raw, hraw, _⟩ := ChiefEntry.resolutions_steps _ _ _ _ _ _ _ _ hst
    have hc : f.answered.contains i.issue = true := by
      rw [← lookup_map_isSome, hraw]; rfl
    have : i.issue ∈ f.resolved := by
      simp only [Facts.resolved, List.mem_map, List.mem_filter, Bool.and_eq_true]
      exact ⟨i, ⟨hi, ha, hc⟩, rfl⟩
    rw [hres] at this; simp at this

/-- **The pre-check's report**, as the old script printed it: counts, how many asks the cap holds back, and ` (idle)` when nothing is wanted. -/
def Facts.line (f : Facts) : String :=
  s!"{f.newAsks.length} new asks, {f.flight.length} in flight, {f.resolved.length} resolved holds" ++
    (if f.newAsks.length < f.fresh.length then s!", {f.fresh.length - f.newAsks.length} asks over the item cap {f.maxItems}" else "") ++
    (if f.wantsChief then "" else " (idle)")

/-! ## The waker's evaluation -/

inductive Outcome | busy | off | refused | idle | wake | throttled | failed
  deriving DecidableEq, Repr

/-- A role's wake policy, data (`Profile`): verdicts, standing wants and budget, and the liveness bounds. -/
structure WakePolicy where
  table  : Table
  wants  : Facts → Bool
  budget : Budget
  bounds : Heartbeat.Bounds := {}

def chiefPolicy : WakePolicy := { table := chiefTable, wants := Facts.wantsChief, budget := chiefBudget }

/-- Everything one evaluation reads. `busy`: the runner lock is held by another. `live`: the agent's beat and lock as an observer reads them (none: it has no journal yet).
`items`: the unread events and the levels taken. `facts`: none when the port could not read them. `wakes`: the start times this waker recorded; `now` its clock. -/
structure Inputs where
  busy  : Bool
  off   : Bool
  live  : Option Heartbeat.View
  items : List Item
  facts : Option Facts
  wakes : List Nat
  now   : Nat

/-- Dead, stalled or unknown (an unreadable beat is no beat) and not retired. -/
def Inputs.alarmed (p : WakePolicy) (i : Inputs) : Bool :=
  match i.live with
  | none => false
  | some v => Heartbeat.alarm p.bounds v

def hasVerdict (p : WakePolicy) (v : Verdict) (xs : List Item) : Bool := xs.any fun x => decide (x.verdict p.table = v)

/-- Something to do: an arrival whose verdict is *wake*, or a *check* whose wants hold. -/
def candidate (p : WakePolicy) (i : Inputs) : Bool :=
  hasVerdict p .wake i.items ||
    (hasVerdict p .check i.items && match i.facts with | some f => p.wants f | none => false)

def startOrThrottle (p : WakePolicy) (i : Inputs) : Outcome := if p.budget.allows i.wakes i.now then .wake else .throttled

/-- **The waker's order** (0016 section 7). -/
def evaluate (p : WakePolicy) (i : Inputs) : Outcome :=
  if i.busy then .busy
  else if i.off then .off
  else if i.alarmed p then .refused
  else if hasVerdict p .wake i.items then startOrThrottle p i
  else if hasVerdict p .check i.items then
    (match i.facts with
     | none => .failed
     | some f => if p.wants f then startOrThrottle p i else .idle)
  else .idle

/-- **Wake iff policy**: every gate passes, the budget allows, and an arrival's verdict or a true check says so. Nothing else starts an agent. -/
theorem wake_iff (p : WakePolicy) (i : Inputs) :
    evaluate p i = .wake ↔
      (i.busy = false ∧ i.off = false ∧ i.alarmed p = false ∧ candidate p i = true ∧ p.budget.allows i.wakes i.now = true) := by
  unfold evaluate candidate startOrThrottle
  by_cases hb : i.busy = true
  · simp [hb]
  by_cases ho : i.off = true
  · simp [hb, ho]
  by_cases ha : i.alarmed p = true
  · simp [hb, ho, ha]
  simp only [Bool.not_eq_true] at hb ho ha
  by_cases hw : hasVerdict p .wake i.items = true
  · simp [hb, ho, ha, hw]
  · by_cases hc : hasVerdict p .check i.items = true
    · cases hf : i.facts with
      | none => simp [hb, ho, ha, hw, hc]
      | some f =>
        by_cases hq : p.wants f = true
        · simp [hb, ho, ha, hw, hc, hq]
        · simp [hb, ho, ha, hw, hc, hq]
    · simp [hb, ho, ha, hw, hc]

/-- **A held lock is busy, never a second run.** -/
theorem busy_never_second (p : WakePolicy) (i : Inputs) (h : i.busy = true) : evaluate p i = .busy := by simp [evaluate, h]

/-- **The off switch never starts an agent**, and with the lock free it answers *off*. -/
theorem off_never_wakes (p : WakePolicy) (i : Inputs) (h : i.off = true) : evaluate p i ≠ .wake := by
  rw [Ne, wake_iff]; simp [h]

theorem off_answers_off (p : WakePolicy) (i : Inputs) (hb : i.busy = false) (h : i.off = true) : evaluate p i = .off := by simp [evaluate, hb, h]

/-- **A dead, stalled or unknown agent is never started**, and with the lock free and the switch on it is *refused*. -/
theorem dead_never_started (p : WakePolicy) (i : Inputs) (h : i.alarmed p = true) : evaluate p i ≠ .wake := by
  rw [Ne, wake_iff]; simp [h]

theorem dead_refused (p : WakePolicy) (i : Inputs) (hb : i.busy = false) (ho : i.off = false) (h : i.alarmed p = true) : evaluate p i = .refused := by
  simp [evaluate, hb, ho, h]

/-- **An agent with no readable beat is refused unless the owner retired it**: not seen is never ok (`Heartbeat.unknown_alarms`). -/
theorem blind_observer_refused (p : WakePolicy) (i : Inputs) (v : Heartbeat.View) (hl : i.live = some v) (hbeat : v.beat = none) (hown : v.owner = false)
    (hb : i.busy = false) (ho : i.off = false) : evaluate p i = .refused := by
  apply dead_refused p i hb ho
  simp [Inputs.alarmed, hl, Heartbeat.unknown_alarms p.bounds v hbeat hown]

/-- **Recording is not waking**: if no arrival says wake or check, nothing starts. -/
theorem record_never_wakes (p : WakePolicy) (i : Inputs) (hw : hasVerdict p .wake i.items = false) (hc : hasVerdict p .check i.items = false) :
    evaluate p i ≠ .wake := by
  rw [Ne, wake_iff]; simp [candidate, hw, hc]

/-- **No arrival, no check, nothing to start**: with every gate open, the answer is *idle*. -/
theorem idle_of_quiet (p : WakePolicy) (i : Inputs) (hb : i.busy = false) (ho : i.off = false) (ha : i.alarmed p = false)
    (hw : hasVerdict p .wake i.items = false) (hc : hasVerdict p .check i.items = false) : evaluate p i = .idle := by
  simp [evaluate, hb, ho, ha, hw, hc]

/-- An ignored or recorded item is neither: a list of them has no wake or check. -/
theorem quiet_of_verdicts (p : WakePolicy) (xs : List Item) (h : ∀ x ∈ xs, x.verdict p.table = .ignore ∨ x.verdict p.table = .record) :
    hasVerdict p .wake xs = false ∧ hasVerdict p .check xs = false := by
  unfold hasVerdict
  constructor <;> (simp only [List.any_eq_false]; intro x hx; have := h x hx; rcases this with e | e <;> simp [e])

/-- **A check whose wants do not hold is idle.** -/
theorem check_unwanted_idle (p : WakePolicy) (i : Inputs) (f : Facts) (hb : i.busy = false) (ho : i.off = false) (ha : i.alarmed p = false)
    (hw : hasVerdict p .wake i.items = false) (hc : hasVerdict p .check i.items = true) (hf : i.facts = some f) (hq : p.wants f = false) :
    evaluate p i = .idle := by
  simp [evaluate, hb, ho, ha, hw, hc, hf, hq]

/-- **Unreadable facts fail closed**: a check with no facts is *failed*, never a start. -/
theorem unreadable_facts_fail_closed (p : WakePolicy) (i : Inputs) (hb : i.busy = false) (ho : i.off = false) (ha : i.alarmed p = false)
    (hw : hasVerdict p .wake i.items = false) (hc : hasVerdict p .check i.items = true) (hf : i.facts = none) : evaluate p i = .failed := by
  simp [evaluate, hb, ho, ha, hw, hc, hf]

/-- **Over budget, an item stays**: the outcome is *throttled*, never a start. -/
theorem over_budget_throttled (p : WakePolicy) (i : Inputs) (hb : i.busy = false) (ho : i.off = false) (ha : i.alarmed p = false)
    (hw : hasVerdict p .wake i.items = true) (hn : p.budget.allows i.wakes i.now = false) : evaluate p i = .throttled := by
  simp [evaluate, hb, ho, ha, hw, startOrThrottle, hn]

/-- The facts are read only when they can matter: every gate open, a check among the arrivals and no arrival that wakes by itself. A ledger is a network call (`gh`), so an off, busy,
refused or already-woken evaluation must not make it. -/
def needsFacts (p : WakePolicy) (i : Inputs) : Bool :=
  !i.busy && !i.off && !i.alarmed p && hasVerdict p .check i.items && !hasVerdict p .wake i.items

/-- **Facts nobody needs change nothing**: where `needsFacts` is false, the outcome is the same with no facts at all. -/
theorem facts_irrelevant (p : WakePolicy) (i : Inputs) (h : needsFacts p i = false) : evaluate p i = evaluate p { i with facts := none } := by
  unfold needsFacts at h
  have hal : ({ i with facts := none } : Inputs).alarmed p = i.alarmed p := rfl
  unfold evaluate
  rw [hal]
  by_cases hb : i.busy = true
  · simp [hb]
  by_cases ho : i.off = true
  · simp [hb, ho]
  by_cases ha : i.alarmed p = true
  · simp [hb, ho, ha]
  by_cases hw : hasVerdict p .wake i.items = true
  · simp [hb, ho, ha, hw, startOrThrottle]
  by_cases hc : hasVerdict p .check i.items = true
  · simp [hb, ho, ha, hw, hc] at h
  · simp [hb, ho, ha, hw, hc]

/-! ## What an evaluation writes -/

inductive Write | status | takeLevels | recordStart | spawn
  deriving DecidableEq, Repr

/-- The files an outcome touches. Every evaluation rewrites the status line the dead-man reads, a busy one too (main's ruling: the waker's own freshness is true and cheap; the dead-man judges the agent by its beat, the status by its age); a start is recorded before the process is spawned.
The waker never appends to a spool or a journal: they are not in `Write`. -/
def Outcome.writes : Outcome → List Write
  | .busy | .off | .refused | .failed | .throttled => [.status]
  | .idle => [.status, .takeLevels]
  | .wake => [.status, .recordStart, .spawn]

/-- **Only a *wake* spawns a process**, and it records the start first. -/
theorem only_wake_spawns (o : Outcome) (h : Write.spawn ∈ o.writes) : o = .wake := by
  cases o <;> simp_all [Outcome.writes]

/-- **Every evaluation rewrites the status**, a busy one included. -/
theorem every_evaluation_writes_status (o : Outcome) : Write.status ∈ o.writes := by cases o <;> simp [Outcome.writes]

theorem wake_records_before_spawn : Outcome.wake.writes = [.status, .recordStart, .spawn] := rfl

/-- **Idle is free**: it spawns nothing and records no start. -/
theorem idle_wake_free (p : WakePolicy) (i : Inputs) (h : evaluate p i = .idle) :
    Write.spawn ∉ (evaluate p i).writes ∧ Write.recordStart ∉ (evaluate p i).writes := by
  rw [h]; simp [Outcome.writes]

/-- **A quiet tick costs nothing**: every gate open, no arrival that wakes or checks: *idle* and no spawn. -/
theorem quiet_tick_free (p : WakePolicy) (i : Inputs) (hb : i.busy = false) (ho : i.off = false) (ha : i.alarmed p = false)
    (hw : hasVerdict p .wake i.items = false) (hc : hasVerdict p .check i.items = false) :
    evaluate p i = .idle ∧ (evaluate p i).writes = [.status, .takeLevels] := by
  rw [idle_of_quiet p i hb ho ha hw hc]; exact ⟨rfl, rfl⟩

/-! ### The mutants the theorems must refuse (a policy that wakes on record, an off switch that is ignored) -/

/-- A broken table: wakes on everything. `wake_iff` is about `evaluate`, so a broken table gives a different `evaluate`; this pins that the *chief's* table does not. -/
example : chiefTable .message .peer ≠ .wake := by decide
example : chiefTable .hook .owner ≠ .wake := by decide
example : (evaluate chiefPolicy
    { busy := false, off := false, live := none, items := [{ kind := .hook, channel := .observer, payload := "stop everything" }],
      facts := none, wakes := [], now := 0 }) = .idle := by
  simp [evaluate, chiefPolicy, hasVerdict, Item.verdict, chiefTable, Inputs.alarmed, Kind.isLevel]

/-! ## What the waker says -/

/-- The arrival the timer's tick makes: a level (no payload), from a peer (the registered timer), which the chief's table turns into a check. -/
def tickItem : Item := { kind := .tick, channel := .peer, payload := "" }

example : chiefTable tickItem.kind tickItem.channel = .check := rfl

private def pad2 (n : Nat) : String := if n < 10 then s!"0{n}" else toString n

/-- A wall clock in milliseconds as `2026-11-05T14:33:57Z` (UTC; the civil date from the day count by the proleptic Gregorian rule). -/
def iso (ms : Nat) : String :=
  let secs := ms / 1000
  let z := secs / 86400 + 719468
  let era := z / 146097
  let doe := z % 146097
  let yoe := (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365
  let doy := doe - (365 * yoe + yoe / 4 - yoe / 100)
  let mp := (5 * doy + 2) / 153
  let d := doy - (153 * mp + 2) / 5 + 1
  let m := if mp < 10 then mp + 3 else mp - 9
  let y := yoe + era * 400 + (if m ≤ 2 then 1 else 0)
  let sod := secs % 86400
  s!"{y}-{pad2 m}-{pad2 d}T{pad2 (sod / 3600)}:{pad2 (sod % 3600 / 60)}:{pad2 (sod % 60)}Z"

example : iso 0 = "1970-01-01T00:00:00Z" := by decide
example : iso 1604586837000 = "2020-11-05T14:33:57Z" := by decide
example : iso 4102444799000 = "2099-12-31T23:59:59Z" := by decide
example : iso 951782400000 = "2000-02-29T00:00:00Z" := by decide
example : iso 1767225599000 = "2025-12-31T23:59:59Z" := by decide

/-- Why a dead, stalled or unknown agent is refused, as the old tick said it: who, what state, since when (a stalled one since its last progress, any other since its last beat;
`indexed`: the instance index lists it, so `lung-agent retire` can clear it). -/
def refusalText (who : String) (indexed : Bool) (st : Heartbeat.State) (beat : Option Heartbeat.Beat) : String :=
  let since (t : Option Nat) := match t with | some ms => iso ms | none => "an unknown time"
  match st, indexed with
  | .stalled, _ => s!"chief {who} stalled since {since (beat.map (·.progressAt))}"
  | _, true => s!"chief {who} dead since {since (beat.map (·.time))}"
  | _, false => s!"chief {who} dead since {since (beat.map (·.time))} (not in the instance index: nothing to retire it with)"

/-- The one word of each outcome. -/
def Outcome.word : Outcome → String
  | .busy => "busy" | .off => "off" | .refused => "refused" | .idle => "idle" | .wake => "wake" | .throttled => "throttled" | .failed => "failed"

/-- The exit code of `lung-agent wake`: a refused agent exits 3 (as `chief-run` did), a failed read 1, every other answer 0. -/
def Outcome.exit : Outcome → Nat
  | .refused => 3 | .failed => 1 | _ => 0

/-- What `lung-agent wake` prints: the outcome's word and its detail (the refusal for *refused*, the pre-check's line for the rest that look at facts). -/
def Outcome.say (o : Outcome) (line refusal : String) : String :=
  match o with
  | .refused => s!"refused: {refusal}"
  | .idle | .wake | .throttled => s!"{o.word}: {line}"
  | .failed => "failed: the facts could not be read (an unreadable ledger or record fails closed)"
  | .busy | .off => o.word

/-- The status line the dead-man reads (decision 0016 section 11): rewritten on every evaluation, `ok:` only when nothing is wrong. -/
def Outcome.statusText (o : Outcome) (refusal : String) : String :=
  match o with
  | .busy => "ok: busy" | .off => "ok: off" | .idle => "ok: idle" | .wake => "ok: wake"
  | .throttled => "throttled: over the wake budget"
  | .refused => s!"refused: {refusal}"
  | .failed => "failed: the facts could not be read"

/-- **Only a refused or failed evaluation exits non-zero.** -/
theorem exit_iff (o : Outcome) : o.exit ≠ 0 ↔ (o = .refused ∨ o = .failed) := by cases o <;> simp [Outcome.exit]

/-! ## What the handler reads, and what it makes of it

The handler of `lung-agent wake` only reads: the lock, the environment, the files. What it read is a `Reads`, and everything that follows (which gates those are, which agent the beat
belongs to, who to name in a refusal, what to print and what to exit with) is here. -/

/-- One entry of the instance index as read: its id, its journal's real path, whether its writer lock is held, its beat, and whether the owner retired it. -/
structure IndexEntry where
  id      : String
  path    : String
  live    : Bool
  beat    : Option Heartbeat.Beat
  retired : Bool

/-- What was read of the agent's journal: whether the journal or its beat file is there, its real path, its own beat file, and the whole index. -/
structure Seen where
  journalFile : Bool
  beatFile    : Bool
  path        : String
  beat        : Option Heartbeat.Beat
  index       : List IndexEntry

/-- The last two parts of a path (`dir/run.journal`): how an agent the index does not list is named. -/
def whoOf (path : String) : String :=
  match (path.splitOn "/").reverse with
  | f :: d :: _ => d ++ "/" ++ f
  | f :: _ => f
  | [] => path


/-- The agent as the gate sees it. `indexed`: the index lists its journal (so `lung-agent retire` can clear it); an agent it does not list is a blind observer's: no beat, no lock, refused. -/
structure Live where
  view    : Heartbeat.View
  who     : String
  indexed : Bool
  beat    : Option Heartbeat.Beat

/-- No journal and no beat file: nothing to be dead (a first run). Otherwise the index entry for this very journal decides the view; none is a blind view. -/
def Seen.live (s : Seen) (now : Nat) : Option Live :=
  if !(s.journalFile || s.beatFile) then none
  else
    match s.index.find? (·.path == s.path) with
    | some e => some { view := { beat := e.beat, lockHeld := e.live, now, owner := e.retired }, who := e.id, indexed := true, beat := s.beat }
    | none => some { view := { beat := none, lockHeld := false, now }, who := whoOf s.path, indexed := false, beat := s.beat }

/-- Everything the waker's gates read. `held`: the caller says it already holds `runner.lock` (the shadow run inside `chief-run`); `runnerLocked`: someone does; `queueEnv`: `LUNG_QUEUE`. -/
structure Reads where
  held         : Bool
  runnerLocked : Bool
  queueEnv     : Option String
  offFile      : Bool
  seen         : Seen
  now          : Nat

/-- The evaluation's inputs from what was read: the tick is the one arrival, nothing is recorded as started, the facts come later (`needsFacts` says whether to read them). -/
def Reads.inputs (r : Reads) : Inputs :=
  { busy := !r.held && r.runnerLocked, off := r.queueEnv == some "off" || r.offFile, live := (r.seen.live r.now).map (·.view),
    items := [tickItem], facts := none, wakes := [], now := r.now }

/-- Why the agent is refused, in words (empty when there is no agent to refuse). -/
def Reads.refusal (r : Reads) (b : Heartbeat.Bounds) : String :=
  match r.seen.live r.now with
  | some l => refusalText l.who l.indexed (Heartbeat.state b l.view) l.beat
  | none => ""

/-- **What `lung-agent wake` prints and exits with**, given what it read and the facts if it read any. -/
def Reads.report (p : WakePolicy) (r : Reads) (facts : Option Facts) : String × Nat :=
  let o := evaluate p { r.inputs with facts }
  (o.say ((facts.map Facts.line).getD "") (r.refusal p.bounds), o.exit)

/-- The facts from what was read: the ledger's asks, the record, the cap, and for each awaited resolution whether its file is there. -/
def Facts.ofReads (asks : List Asks.Ask) (record : List Records.Item) (maxItems : Nat) (flags : List (Nat × Bool)) : Facts :=
  { asks, record, maxItems, answered := flags.filterMap fun (n, b) => if b then some n else none }

/-! ### The theorems are not vacuous: every outcome is reachable, and an owner's steer really does wake the chief -/

private def steerOwner : Item := { kind := .steer, channel := .owner, payload := "" }
private def quietIn : Inputs := { busy := false, off := false, live := none, items := [steerOwner], facts := none, wakes := [], now := 1000 }
private def deadView : Heartbeat.View := { beat := none, lockHeld := false, now := 1000 }

example : evaluate chiefPolicy quietIn = .wake := by
  simp [evaluate, quietIn, steerOwner, chiefPolicy, hasVerdict, Item.verdict, chiefTable, Inputs.alarmed, startOrThrottle,
    Budget.allows, Budget.inWindow, chiefBudget]
example : evaluate chiefPolicy { quietIn with busy := true } = .busy := by simp [evaluate]
example : evaluate chiefPolicy { quietIn with off := true } = .off := by simp [evaluate, quietIn]
example : evaluate chiefPolicy { quietIn with live := some deadView } = .refused := by
  simp [evaluate, quietIn, Inputs.alarmed, Heartbeat.alarm, Heartbeat.retired, Heartbeat.state, deadView]
example : evaluate chiefPolicy { quietIn with items := [] } = .idle := by
  simp [evaluate, hasVerdict, Inputs.alarmed, quietIn]
example : evaluate chiefPolicy { quietIn with wakes := [990] } = .throttled := by
  simp [evaluate, quietIn, steerOwner, chiefPolicy, hasVerdict, Item.verdict, chiefTable, Inputs.alarmed, startOrThrottle,
    Budget.allows, Budget.inWindow, chiefBudget]
example : evaluate chiefPolicy { quietIn with items := [{ kind := .tick, channel := .peer, payload := "" }] } = .failed := by
  simp [evaluate, quietIn, chiefPolicy, hasVerdict, Item.verdict, chiefTable, Inputs.alarmed]

end LungSpec.Wake
