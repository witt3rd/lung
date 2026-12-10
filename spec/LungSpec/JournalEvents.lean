import LungSpec.FlightRecord
import LungSpec.CallNumbers
import LungSpec.Outcome
import LungSpec.Session
import LungSpec.ProviderSwitch
import LungSpec.MemoryObs
/-! # LungSpec.JournalEvents: the journal projected into typed telemetry events (decision 0070 V1, V2, V9; 0054 principle 1)

The journal already records every model call, round end and outcome, but with no correlation field and no per-run sequence (`docs/studies/telemetry-audit`, rows 1 to 4). `project` is the PURE function from a run's context
(`Ctx`: tenant, run, item, instance, image digest, lung commit, the model's name, the start time: all INPUTS) and its journal entries to `TelemetryEvent.Event`s: **one event per entry**, `seq` 1-based and gapless in journal order,
`at` the entries' own time (a `usage` record's wall clock; an entry with no time of its own carries the last one, the first the `start`). No clock, no randomness, no text decides anything: an entry is read by its TYPE (`classify`).
**Nothing calls it** (the wiring is the next item, behind a flag that defaults off).

* A `usage` record is a `modelCall` (`cost` is `null` when the record has no price, NEVER zero: `unpriced_null`); a `gatetime` record is a `gateStep` with its wall ms; a `provider_switch` record (`ProviderSwitch.SwitchRecord`) is a `gateStep` (`"provider_switch"`, `0` ms, `exitCode` `0` when `cacheInvalidated` is false or `1` when true, summary `"from->to:reason"`); a `roundEnd` record is `roundEnded` (numbered by counting round ends); an `outcome` record is `blocked` (its closed kind) or a final `roundEnded` carrying its tag.
* Machine events: `gate_done` is a `gateStep` (`exitCode` `0` on pass, `1` on refusal), `tool_done` is a `toolCall` (carrying its `ToolOutcome` exit code and result size, `0` ms and `"tool"` name until the journal records them), and `llm_failed` is an `infraFailure` (`timedOut` for `.timeout`, `unknown` for other provider classes).
* Every other entry (a stored text, the header, other machine events, a record of another kind or one that does not read) is a COUNTED `loss 1 "journal:NAME"` (`step_other`): never dropped, never invented (`length_project`). A stored text is not copied (0054 principle 7).
* Proved: `seq_project` (exactly 1..n), `length_project`, `project_ok` and `project_roundtrip` (well formed, survives `decode (encode e)`), `project_append` and `project_prefix` (a prefix of a journal gives a prefix of the events: a live run is emitted incrementally),
  `at_from_entries`, `costs_project` (the costs the events carry are the journal's, in order), `reconstruct_project`, `reconstruct_costs` and `missingSeqs_project` (`FlightRecord` over the events gives back the events, the run and the costs, and finds no gap).
Not proved: that `Json.parse` reads what `compress` wrote (the toolchain, as `CallNumbers.ofEntry_toEntry`);
the unit of `tick.now` (not read). The model's name is not in the journal (audit N8): it is an input.

incubating: none (specific to lung's telemetry). -/

namespace LungSpec.JournalEvents

abbrev TEvent := TelemetryEvent.Event
abbrev TKind := TelemetryEvent.Kind

/-- The run's context: every field an input. `model` is the run's model (the journal does not carry it); `start` the time an entry with none carries until one has. -/
structure Ctx where
  tenant : String
  run : String
  item : String
  «instance» : String
  image : String
  commit : String
  model : String
  start : Nat

/-- What an entry is, by its type: the closed reading the projection decides on. -/
inductive Seen where
  | usage (c : CallNumbers.Call)
  | gate (ms : Nat)
  | providerSwitch (r : ProviderSwitch.SwitchRecord)
  | gateDone (pass : Bool) (size : Nat)
  | toolDone (r : ToolResult) (size : Nat)
  | llmFailed (f : ProviderFailure)
  | roundEnd (o : VbmWork.Outcome)
  | outcome (o : VbmWork.Outcome)
  | memory (obs : MemoryObs.Obs) (hwf : obs.wf)
  | other (name : String)

def evName : System.SEvent → String
  | .deliver .. => "deliver" | .llmReply .. => "llm_reply" | .llmFailed _ => "llm_failed" | .toolDone .. => "tool_done"
  | .memoryReply .. => "memory_reply" | .tick _ => "tick" | .gateDone .. => "gate_done" | .cancel => "cancel"

/-- Decode a `MemoryObs.Obs` from a journal `Entry` if its kind is `MemoryObs.kind` (`"memory.call"`). -/
def memoryOfEntry : Entry → Option MemoryObs.Obs
  | .record k j =>
    if k == MemoryObs.kind then
      match LeanJson.Compat.Json.parse j with
      | .ok v => (MemoryObs.Obs.ofJson v).toOption
      | .error _ => none
    else none
  | _ => none

private def classifyRecordMemory (k j : String) : Option Seen :=
  if k == MemoryObs.kind then
    match LeanJson.Compat.Json.parse j with
    | .ok v =>
      match h2 : MemoryObs.Obs.ofJson v with
      | .ok obs => some (.memory obs (MemoryObs.ofJson_wf v obs h2))
      | .error _ => none
    | .error _ => none
  else none

/-- **An entry read by its type** (a `usage` or `gatetime` number, a typed `provider_switch` record, a `memory.call` observation, a typed outcome under its record kind, `gate_done`/`tool_done`/`llm_failed` machine events, or the name of what it is). The text of a stored `put` is not read. -/
def classify : Entry → Seen
  | .record k j =>
    match CallNumbers.Rec.ofEntry (.record k j) with
    | some (.call c) => .usage c
    | some (.gate ms) => .gate ms
    | none =>
      match ProviderSwitch.SwitchRecord.ofEntry (.record k j) with
      | some r => .providerSwitch r
      | none =>
        match classifyRecordMemory k j with
        | some s => s
        | none =>
          match (LeanJson.Compat.Json.parse j).toOption.bind Outcome.decode with
          | some o => if k == Session.roundKind then .roundEnd o else if k == "outcome" then .outcome o else .other ("rec:" ++ k)
          | none => .other ("rec:" ++ k)
  | .put .. => .other "put"
  | .header _ => .other "meta"
  | .ev (.gateDone pass _ sz) _ => .gateDone pass sz
  | .ev (.toolDone r _ sz) _ => .toolDone r sz
  | .ev (.llmFailed f) _ => .llmFailed f
  | .ev e _ => .other ("ev:" ++ evName e)

/-- What the fold keeps: the round ends so far and the last time. -/
structure St where
  rounds : Nat
  clock : Nat

/-- Typed exit code for a tool outcome. -/
def toolOutcomeCode : ToolOutcome → Int
  | .ok _ => 0
  | .unknownTool => 1
  | .badArgs => 2
  | .denied => 3
  | .failed => 4
  | .repeated => 5

/-- Typed infrastructure reason for a provider failure. -/
def providerInfraReason : ProviderClass → TelemetryEvent.InfraReason
  | .timeout => .timedOut
  | _ => .unknown

def memOpOf : MemoryObs.Op → TelemetryEvent.MemOp
  | .recall => .recall
  | .search => .search
  | .retain => .retain

def memOutcomeOf : MemoryObs.Out → TelemetryEvent.MemOutcome
  | .found => .found
  | .empty => .empty
  | .unavailable => .unavailable
  | .retained => .retained

def memReasonOf : MemoryWire.Reason.Kind → TelemetryEvent.MemReason
  | .transport => .transport
  | .timeout => .timeout
  | .malformed => .malformed
  | .scope => .scope
  | .cost => .cost
  | .provider => .provider
  | .retention => .retention
  | .conflict => .conflict

def memRetentionOf : MemoryObs.Retention → TelemetryEvent.MemRetention
  | .attested => .attested
  | .unattested => .unattested
  | .none => .none

/-- Project a decoded `MemoryObs.Obs` to `TelemetryEvent.Kind.memoryCall`. -/
def memoryKind (obs : MemoryObs.Obs) : TKind :=
  .memoryCall (memOpOf obs.op) obs.bank (memOutcomeOf obs.outcome) (obs.reason.map memReasonOf)
    (memRetentionOf obs.retention) obs.records obs.bytes obs.ms obs.costPico

/-- One entry's event kind and the next state. A call with no price has cost `none`; an unknown entry is a counted loss. -/
def step (c : Ctx) (s : St) : Seen → TKind × St
  | .usage cl => (.modelCall c.model cl.prompt cl.cached cl.completion (cl.pico.map Nat.repr) cl.modelMs, { s with clock := cl.wall })
  | .gate ms => (.gateStep "gate" ms 0 "", s)
  | .providerSwitch r => (.gateStep ProviderSwitch.switchKind 0 (if r.cacheInvalidated then 1 else 0) (r.fromRef ++ "->" ++ r.toRef ++ ":" ++ r.reason.toString), s)
  | .gateDone pass _ => (.gateStep "gate" 0 (if pass then 0 else 1) "", s)
  | .toolDone r sz => (.toolCall "tool" 0 (toolOutcomeCode r.outcome) sz, s)
  | .llmFailed f => (.infraFailure (providerInfraReason f.cls), s)
  | .roundEnd o => (.roundEnded (s.rounds + 1) o.tag.name, { s with rounds := s.rounds + 1 })
  | .outcome o => match o with
    | .blocked k _ _ => (.blocked k.name, s)
    | _ => (.roundEnded (s.rounds + 1) o.tag.name, { s with rounds := s.rounds + 1 })
  | .memory obs _ => (memoryKind obs, s)
  | .other n => (.loss 1 ("journal:" ++ n), s)

/-- The event numbered `n`, at time `t`. -/
def mk (c : Ctx) (n t : Nat) (k : TKind) : TEvent := ⟨⟨1, c.tenant, c.run, c.item, c.«instance», c.image, c.commit, n, t⟩, k⟩

/-- The events of the readings, numbered from `n`, from state `s`. -/
def go (c : Ctx) : Nat → St → List Seen → List TEvent
  | _, _, [] => []
  | n, s, x :: xs => mk c n (step c s x).2.clock (step c s x).1 :: go c (n + 1) (step c s x).2 xs

/-- Folding a list is folding its parts: the state after a list. -/
def fin (c : Ctx) : St → List Seen → St
  | s, [] => s
  | s, x :: xs => fin c (step c s x).2 xs

/-- **The projection**: the journal's entries to the run's typed events. -/
def project (c : Ctx) (es : List Entry) : List TEvent := go c 1 ⟨0, c.start⟩ (es.map classify)

/-! ## Numbering, order, totality -/

theorem seq_go (c : Ctx) : ∀ (xs : List Seen) (n : Nat) (s : St), (go c n s xs).map (·.env.seq) = List.range' n xs.length
  | [], n, s => rfl
  | x :: xs, n, s => by simp [go, mk, seq_go c xs, List.range'_succ]

/-- **Gapless**: the `seq` of the projection are exactly 1..n. -/
theorem seq_project (c : Ctx) (es : List Entry) : (project c es).map (·.env.seq) = List.range' 1 es.length := by
  simp [project, seq_go]

/-- **Nothing dropped, nothing invented**: one event per entry. -/
theorem length_project (c : Ctx) (es : List Entry) : (project c es).length = es.length := by
  simpa using congrArg List.length (seq_project c es)

/-- **Order is preserved**: the events follow the entries, `seq` strictly increasing. -/
theorem pairwise_project (c : Ctx) (es : List Entry) : ((project c es).map (·.env.seq)).Pairwise (· < ·) := by
  rw [seq_project]; exact List.pairwise_lt_range'

/-- **Total**: an entry the projection does not know is a counted loss of one, never dropped and never another kind. -/
theorem step_other (c : Ctx) (s : St) (n : String) : step c s (.other n) = (.loss 1 ("journal:" ++ n), s) := rfl

theorem classify_put (h : Nat) (t : String) : classify (.put h t) = .other "put" := rfl
theorem classify_header (t : String) : classify (.header t) = .other "meta" := rfl

/-! ## Cost: unpriced is null, never zero -/

/-- **A call with no price is cost `null`.** -/
theorem unpriced_null (c : Ctx) (s : St) (cl : CallNumbers.Call) (h : cl.pico = none) :
    (step c s (.usage cl)).1 = .modelCall c.model cl.prompt cl.cached cl.completion none cl.modelMs := by simp [step, h]

/-- A priced call carries its price, as a decimal (a free call is `"0"`, not `null`). -/
theorem priced_decimal (c : Ctx) (s : St) (cl : CallNumbers.Call) (p : Nat) (h : cl.pico = some p) :
    (step c s (.usage cl)).1 = .modelCall c.model cl.prompt cl.cached cl.completion (some (Nat.repr p)) cl.modelMs := by simp [step, h]

/-! ## Cost: a decimal is always well formed -/

theorem isDecimal_repr (p : Nat) : TelemetryEvent.isDecimal (Nat.repr p) = true := by
  have hne : (Nat.toDigits 10 p) ≠ [] := Nat.toDigits_ne_nil
  have hd : ∀ ch ∈ Nat.toDigits 10 p, ch.isDigit = true := fun ch hm => Nat.isDigit_of_mem_toDigits (by decide) (by decide) hm
  simp only [TelemetryEvent.isDecimal, Nat.repr, String.toList_ofList]
  simp [hne]
  exact hd

private theorem memoryKind_costOk (obs : MemoryObs.Obs) (hwf : obs.wf) : (memoryKind obs).costOk = true := by
  obtain ⟨hrsn, _, hcost⟩ := hwf
  simp only [memoryKind, TelemetryEvent.Kind.costOk, Bool.and_eq_true]
  constructor
  · cases ho : obs.outcome <;> cases hr : obs.reason <;> simp [ho, hr] at hrsn ⊢ <;> rfl
  · cases hc : obs.costPico with
    | none => rfl
    | some s =>
      simp only [hc] at hcost
      simpa [TelemetryEvent.isDecimal, MemoryObs.isDecimal] using hcost

theorem costOk_step (c : Ctx) (s : St) (x : Seen) : (step c s x).1.costOk = true := by
  cases x with
  | usage cl => cases h : cl.pico <;> simp [step, h, TelemetryEvent.Kind.costOk, isDecimal_repr]
  | gate _ | providerSwitch _ | gateDone _ _ | toolDone _ _ | llmFailed _ => simp [step, TelemetryEvent.Kind.costOk]
  | roundEnd o => simp [step, TelemetryEvent.Kind.costOk]
  | outcome o => cases o <;> simp [step, TelemetryEvent.Kind.costOk]
  | memory obs hwf => exact memoryKind_costOk obs hwf
  | other n => simp [step, TelemetryEvent.Kind.costOk]

/-! ## Every produced event is well formed and survives the codec -/

/-- The context is usable: a non-empty tenant (the one thing `Event.ok` asks of an input). -/
def Ctx.ok (c : Ctx) : Bool := !c.tenant.isEmpty

theorem go_ok (c : Ctx) (hc : c.ok = true) : ∀ (xs : List Seen) (n : Nat) (s : St), 1 ≤ n → ∀ e ∈ go c n s xs, e.ok = true
  | [], n, s, _, e, he => by simp [go] at he
  | x :: xs, n, s, hn, e, he => by
    simp only [go, List.mem_cons] at he
    rcases he with rfl | he
    · simp only [Ctx.ok] at hc
      simp [mk, TelemetryEvent.Event.ok, TelemetryEvent.currentVersion, hc, costOk_step]; omega
    · exact go_ok c hc xs (n + 1) _ (by omega) e he

/-- **Every produced event is well formed** (`Event.ok`). -/
theorem project_ok (c : Ctx) (hc : c.ok = true) (es : List Entry) : ∀ e ∈ project c es, e.ok = true :=
  go_ok c hc _ 1 _ (Nat.le_refl 1)

/-- **Every produced event survives `decode (encode e)`.** -/
theorem project_roundtrip (c : Ctx) (hc : c.ok = true) (es : List Entry) : ∀ e ∈ project c es, TelemetryEvent.decode (TelemetryEvent.encode e) = .ok e :=
  fun e he => TelemetryEvent.decode_encode e (project_ok c hc es e he)

/-! ## Prefix closure: a live run is emitted incrementally -/

theorem go_append (c : Ctx) : ∀ (xs ys : List Seen) (n : Nat) (s : St), go c n s (xs ++ ys) = go c n s xs ++ go c (n + xs.length) (fin c s xs) ys
  | [], ys, n, s => by simp [go, fin]
  | x :: xs, ys, n, s => by
    simp only [List.cons_append, go, fin, List.length_cons, go_append c xs ys, List.cons_append]
    rw [show n + (xs.length + 1) = n + 1 + xs.length by omega]

theorem go_take (c : Ctx) : ∀ (xs : List Seen) (k n : Nat) (s : St), go c n s (xs.take k) = (go c n s xs).take k
  | [], k, n, s => by simp [go]
  | x :: xs, 0, n, s => by simp [go]
  | x :: xs, k + 1, n, s => by simp [go, go_take c xs k]

/-- **Appending entries only appends events**: the events of the longer journal are the events of the shorter one and the continuation, from the shorter one's count and state. -/
theorem project_append (c : Ctx) (es fs : List Entry) :
    project c (es ++ fs) = project c es ++ go c (es.length + 1) (fin c ⟨0, c.start⟩ (es.map classify)) (fs.map classify) := by
  simp [project, go_append, Nat.add_comm]

/-- **A prefix of a journal gives a prefix of the events.** -/
theorem project_prefix (c : Ctx) (es : List Entry) (k : Nat) : project c (es.take k) = (project c es).take k := by
  simp [project, List.map_take, go_take]

theorem project_isPrefix (c : Ctx) (es fs : List Entry) : project c es <+: project c (es ++ fs) := by
  rw [project_append]; exact List.prefix_append _ _

/-! ## Time comes from the entries -/

theorem clock_step (c : Ctx) (s : St) (x : Seen) : (step c s x).2.clock = s.clock ∨ ∃ cl, x = .usage cl ∧ (step c s x).2.clock = cl.wall := by
  cases x with
  | usage cl => exact Or.inr ⟨cl, rfl, rfl⟩
  | gate _ | providerSwitch _ | gateDone _ _ | toolDone _ _ | llmFailed _ => exact Or.inl rfl
  | roundEnd o => exact Or.inl rfl
  | outcome o => cases o <;> exact Or.inl rfl
  | memory _ _ => exact Or.inl rfl
  | other n => exact Or.inl rfl

theorem at_go (c : Ctx) : ∀ (xs : List Seen) (n : Nat) (s : St), ∀ e ∈ go c n s xs,
    e.env.«at» = s.clock ∨ ∃ cl, Seen.usage cl ∈ xs ∧ e.env.«at» = cl.wall
  | [], n, s, e, he => by simp [go] at he
  | x :: xs, n, s, e, he => by
    simp only [go, List.mem_cons] at he
    rcases he with rfl | he
    · rcases clock_step c s x with h | ⟨cl, hx, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨cl, by simp [hx], h⟩
    · rcases at_go c xs (n + 1) (step c s x).2 e he with h | ⟨cl, hm, h⟩
      · rcases clock_step c s x with h2 | ⟨cl, hx, h2⟩
        · exact Or.inl (h.trans h2)
        · exact Or.inr ⟨cl, by simp [hx], h.trans h2⟩
      · exact Or.inr ⟨cl, List.mem_cons_of_mem _ hm, h⟩

/-- **`at` is the entries' own time**: the run's start, or the wall clock of one of its `usage` records. -/
theorem at_from_entries (c : Ctx) (es : List Entry) : ∀ e ∈ project c es,
    e.env.«at» = c.start ∨ ∃ cl, Seen.usage cl ∈ es.map classify ∧ e.env.«at» = cl.wall := at_go c _ 1 ⟨0, c.start⟩

/-- A model call's event is stamped with its record's wall clock. -/
theorem usage_at (c : Ctx) (s : St) (cl : CallNumbers.Call) : (step c s (.usage cl)).2.clock = cl.wall := rfl

/-! ## FlightRecord over the events gives back what the journal says -/

theorem pairwise_seq_project (c : Ctx) (es : List Entry) : (project c es).Pairwise (fun a b => a.env.seq < b.env.seq) := by
  have h := pairwise_project c es
  rw [List.pairwise_map] at h; exact h

theorem dedupAdj_self : ∀ (l : List TEvent), l.Pairwise (fun a b => a.env.seq < b.env.seq) → FlightRecord.dedupAdj l = l
  | [], _ => rfl
  | [a], _ => rfl
  | a :: b :: t, h => by
    have h1 := List.pairwise_cons.1 h
    have hab : a ≠ b := fun e => by have := h1.1 b (by simp); rw [e] at this; omega
    simp only [FlightRecord.dedupAdj, hab, ite_false]
    rw [dedupAdj_self (b :: t) h1.2]

theorem run_go (c : Ctx) : ∀ (xs : List Seen) (n : Nat) (s : St), ∀ e ∈ go c n s xs, e.env.run = c.run
  | [], n, s, e, he => by simp [go] at he
  | x :: xs, n, s, e, he => by
    simp only [go, List.mem_cons] at he
    rcases he with rfl | he
    · rfl
    · exact run_go c xs _ _ e he

theorem seq_inj : ∀ (l : List TEvent), l.Pairwise (fun a b => a.env.seq < b.env.seq) → ∀ a ∈ l, ∀ b ∈ l, a.env.seq = b.env.seq → a = b
  | [], _, a, ha, _, _, _ => by simp at ha
  | x :: t, h, a, ha, b, hb, hs => by
    have h1 := List.pairwise_cons.1 h
    simp only [List.mem_cons] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · rfl
    · have := h1.1 b hb; omega
    · have := h1.1 a ha; omega
    · exact seq_inj t h1.2 a ha b hb hs

/-- **The record is the projection**: `reconstruct` of the events of a non-empty journal is the run, its events exactly those of the projection, in order, none merged and none refused. -/
theorem reconstruct_project (c : Ctx) (es : List Entry) (hne : es ≠ []) :
    FlightRecord.reconstruct (project c es) = .ok ⟨c.run, project c es⟩ := by
  have hp := pairwise_seq_project c es
  have h1 : ∀ x ∈ project c es, x.env.run = c.run := run_go c _ 1 _
  have hrun : ∀ a ∈ project c es, ∀ b ∈ project c es, a.env.run = b.env.run := fun a ha b hb => by rw [h1 a ha, h1 b hb]
  have hcf : ∀ a ∈ project c es, ∀ b ∈ project c es, a.env.seq = b.env.seq → a = b := seq_inj _ hp
  have hne' : project c es ≠ [] := fun h => hne (List.length_eq_zero_iff.1 (by rw [← length_project c es, h]; rfl))
  obtain ⟨r, hr⟩ := FlightRecord.reconstruct_of hne' hrun hcf
  obtain ⟨_, _, h3, _, h5⟩ := FlightRecord.reconstruct_ok hr
  have hs : FlightRecord.sortedEvents (project c es) = project c es :=
    SortCore.sortBy_of_sorted (List.Pairwise.imp (fun h => by simpa [FlightRecord.seqLe, SortCore.keyLe, Nat.ble_eq] using Nat.le_of_lt h) hp)
  rw [hs, dedupAdj_self _ hp] at h3
  obtain ⟨e, t, hl⟩ : ∃ e t, project c es = e :: t := by
    cases h : project c es with
    | nil => exact absurd h hne'
    | cons e t => exact ⟨e, t, rfl⟩
  have hrun' : r.run = c.run := by
    have := h5 e (by rw [h3, hl]; simp)
    rw [← this]; exact (h1 e (by rw [hl]; simp))
  rw [hr]
  cases r
  simp only at hrun' h3
  subst hrun'; subst h3; rfl

/-! ## What the journal says, read back through `FlightRecord` -/

/-- The cost field of each model call of a list of events, in order. -/
def costsOf (evs : List TEvent) : List (Option String) :=
  evs.filterMap fun e => match e.kind with | .modelCall _ _ _ _ c _ => some c | _ => none

/-- The cost of each `usage` record of the journal, in order: its price as a decimal, or `none` when it has none (never zero). -/
def journalCosts (es : List Entry) : List (Option String) :=
  (es.map classify).filterMap fun | .usage cl => some (cl.pico.map Nat.repr) | _ => none

theorem costs_go (c : Ctx) : ∀ (xs : List Seen) (n : Nat) (s : St),
    costsOf (go c n s xs) = xs.filterMap (fun | .usage cl => some (cl.pico.map Nat.repr) | _ => none)
  | [], n, s => rfl
  | x :: xs, n, s => by
    have ih := costs_go c xs (n + 1) (step c s x).2
    cases x with
    | usage cl => simp only [costsOf, go, mk, step, List.filterMap_cons] at ih ⊢; rw [ih]
    | gate _ | providerSwitch _ | gateDone _ _ | toolDone _ _ | llmFailed _ => simp only [costsOf, go, mk, step, List.filterMap_cons] at ih ⊢; rw [ih]
    | roundEnd o => simp only [costsOf, go, mk, step, List.filterMap_cons] at ih ⊢; rw [ih]
    | outcome o => cases o <;> simp only [costsOf, go, mk, step, List.filterMap_cons] at ih ⊢ <;> rw [ih]
    | memory obs _ => simp only [costsOf, go, mk, step, memoryKind, List.filterMap_cons] at ih ⊢; rw [ih]
    | other n' => simp only [costsOf, go, mk, step, List.filterMap_cons] at ih ⊢; rw [ih]

/-- **The costs the events carry are the journal's**: each model call's cost is its `usage` record's, in order; an unpriced call is `null` (`none`), and it stays so. -/
theorem costs_project (c : Ctx) (es : List Entry) : costsOf (project c es) = journalCosts es := costs_go c _ 1 _

/-- **`FlightRecord` over the events says what the journal says**: the run reconstructs to exactly the projected events (`reconstruct_project`), so the costs it holds are the journal's. -/
theorem reconstruct_costs (c : Ctx) (es : List Entry) (hne : es ≠ []) :
    ∃ r, FlightRecord.reconstruct (project c es) = .ok r ∧ r.run = c.run ∧ costsOf r.events = journalCosts es :=
  ⟨_, reconstruct_project c es hne, rfl, costs_project c es⟩

/-- **No gap**: the numbers are 1..n, so no `missingSeq` is ever reported of a projection. -/
theorem missingSeqs_project (c : Ctx) (es : List Entry) : FlightRecord.missingSeqs (project c es) = [] := by
  have h : ∀ n, n ∉ FlightRecord.missingSeqs (project c es) := by
    intro n hn
    obtain ⟨h1, ⟨e, he, hlt⟩, hne⟩ := (FlightRecord.mem_missingSeqs _ n).1 hn
    have hm : n ∈ (project c es).map (·.env.seq) := by
      rw [seq_project, List.mem_range']
      have hs : e.env.seq ∈ (project c es).map (·.env.seq) := List.mem_map_of_mem he
      rw [seq_project, List.mem_range'] at hs
      exact ⟨n - 1, by omega, by omega⟩
    obtain ⟨e', he', hs'⟩ := List.mem_map.1 hm
    exact hne e' he' hs'
  cases hl : FlightRecord.missingSeqs (project c es) with
  | nil => rfl
  | cons n t => exact absurd (by rw [hl]; simp) (h n)

/-! ## Witnesses (non-vacuity: the hypotheses hold, the cases occur) -/

def ctx0 : Ctx := ⟨"t0", "r0", "i0", "w0", "sha256:d0", "c0", "m0", 1000⟩

def call0 (pico : Option Nat) (wall : Nat) : CallNumbers.Call :=
  ⟨true, 100, 60, 8, none, 5, 90, 0, 0, 1, .none, wall, 0, none, pico⟩

/-- A journal: a header, a priced call, an unpriced call, a free call, a stored text, a round end, an unknown record. -/
def journal0 : List Entry :=
  [.header "limits", CallNumbers.Rec.toEntry (.call (call0 (some 7) 2000)), CallNumbers.Rec.toEntry (.call (call0 none 3000)),
   CallNumbers.Rec.toEntry (.call (call0 (some 0) 4000)), .put 1 "text", .record "reminder" "{}"]

theorem ctx0_ok : ctx0.ok = true := by decide

example : (project ctx0 journal0).map (·.env.seq) = [1, 2, 3, 4, 5, 6] := by
  rw [seq_project]; rfl

/-- The unknown entries are counted losses; the others are model calls with their costs: `7`, `null`, `0`. -/
example : costsOf (project ctx0 [.header "limits"]) = [] := by decide
example : (project ctx0 [.header "limits", .put 1 "t"]).map (·.kind) = [.loss 1 "journal:meta", .loss 1 "journal:put"] := by decide

/-- Non-vacuity of `unpriced_null` and `priced_decimal`: both cases occur, and a free call (`some 0`) is not `null`. -/
example : (step ctx0 ⟨0, 0⟩ (.usage (call0 none 1))).1 = .modelCall "m0" 100 60 8 none 90 := unpriced_null _ _ _ rfl
example : (step ctx0 ⟨0, 0⟩ (.usage (call0 (some 0) 1))).1 = .modelCall "m0" 100 60 8 (some "0") 90 := priced_decimal _ _ _ 0 rfl
example : (step ctx0 ⟨0, 0⟩ (.usage (call0 none 1))).1 ≠ (step ctx0 ⟨0, 0⟩ (.usage (call0 (some 0) 1))).1 := by decide

/-- A round end is numbered by counting, and an outcome that blocks is its closed kind. -/
example : (step ctx0 ⟨2, 0⟩ (.roundEnd (.done []))).1 = .roundEnded 3 "done" := rfl
example : (step ctx0 ⟨2, 0⟩ (.outcome (.blocked .budget "r" []))).1 = .blocked "budget" := rfl

/-- Non-vacuity of the prefix theorems: a prefix of the witness journal is a prefix of its events. -/
example : project ctx0 (journal0.take 3) = (project ctx0 journal0).take 3 := project_prefix _ _ _
example : (project ctx0 (journal0.take 3)).length = 3 := by rw [length_project]; rfl

/-- Non-vacuity of the round trip: the events of the witness journal are well formed and read back. -/
example : ∀ e ∈ project ctx0 journal0, TelemetryEvent.decode (TelemetryEvent.encode e) = .ok e := project_roundtrip _ ctx0_ok _

/-- Non-vacuity of `reconstruct_project`: the witness journal is non-empty. -/
example : ∃ r, FlightRecord.reconstruct (project ctx0 journal0) = .ok r := ⟨_, reconstruct_project _ _ (by decide)⟩

/-- `gatetime`, `gate_done`, `tool_done`, and `llm_failed` project to typed `TelemetryEvent.Kind`s and round-trip. -/
example : (project ctx0 [.ev (.toolDone ⟨1, .ok 23⟩ 4 23) none, .ev (.toolDone ⟨2, .failed⟩ 0 0) none,
    .ev (.gateDone true 0 0) none, .ev (.gateDone false 1 42) none,
    .ev (.llmFailed ⟨.timeout, none⟩) none, .ev (.llmFailed ⟨.rateLimit, some 1000⟩) none]).map (·.kind) =
    [.toolCall "tool" 0 0 23, .toolCall "tool" 0 4 0,
     .gateStep "gate" 0 0 "", .gateStep "gate" 0 1 "",
     .infraFailure .timedOut, .infraFailure .unknown] := by decide

example : (step ctx0 ⟨0, 0⟩ (.gate 5000)).1 = .gateStep "gate" 5000 0 "" := rfl

example : ∀ e ∈ project ctx0 [CallNumbers.Rec.toEntry (.gate 5000), .ev (.gateDone true 0 0) none,
    .ev (.toolDone ⟨1, .ok 23⟩ 4 23) none, .ev (.llmFailed ⟨.timeout, none⟩) none],
    TelemetryEvent.decode (TelemetryEvent.encode e) = .ok e := project_roundtrip _ ctx0_ok _

/-- `provider_switch` records project to typed `gateStep` events with cache-invalidation exit code and round-trip; malformed `provider_switch` records remain counted losses. -/
private def switchRec0 : ProviderSwitch.SwitchRecord :=
  { fromRef := "primary-sub", toRef := "fallback-api", reason := .persistentFailure .quota, cacheInvalidated := true }

private def switchRec1 : ProviderSwitch.SwitchRecord :=
  { fromRef := "primary-sub", toRef := "fallback-api", reason := .allowanceBelowFloor, cacheInvalidated := false }

example : (step ctx0 ⟨0, 0⟩ (.providerSwitch switchRec0)).1 =
    .gateStep "provider_switch" 0 1 "primary-sub->fallback-api:quota" := rfl

example : (step ctx0 ⟨0, 0⟩ (.providerSwitch switchRec1)).1 =
    .gateStep "provider_switch" 0 0 "primary-sub->fallback-api:allowance_below_floor" := rfl

example : (project ctx0 [.record "provider_switch" "not-json"]).map (·.kind) =
    [.loss 1 "journal:rec:provider_switch"] := by native_decide

example : ∀ e ∈ project ctx0 [ProviderSwitch.SwitchRecord.toEntry switchRec0, ProviderSwitch.SwitchRecord.toEntry switchRec1],
    TelemetryEvent.decode (TelemetryEvent.encode e) = .ok e := project_roundtrip _ ctx0_ok _

/-! ## `memory.call` records (S3) -/

private theorem ofEntry_other_memory (j : String) :
    CallNumbers.Rec.ofEntry (.record MemoryObs.kind j) = none :=
  CallNumbers.ofEntry_other MemoryObs.kind j (by decide) (by decide)

private theorem switch_other_memory (j : String) :
    ProviderSwitch.SwitchRecord.ofEntry (.record MemoryObs.kind j) = none := by
  simp [ProviderSwitch.SwitchRecord.ofEntry, MemoryObs.kind, ProviderSwitch.switchKind]

/-- **A decoded `memory.call` record projects to `TelemetryEvent.Kind.memoryCall` with the record's exact fields.** -/
theorem memory_event_is_record (c : Ctx) (s : St) (j : String) (v : LeanJson.Compat.Json) (obs : MemoryObs.Obs)
    (hp : LeanJson.Compat.Json.parse j = .ok v)
    (hd : MemoryObs.Obs.ofJson v = .ok obs) :
    (step c s (classify (.record MemoryObs.kind j))).1 = memoryKind obs := by
  have h1 := ofEntry_other_memory j
  have h2 := switch_other_memory j
  have hcm : classifyRecordMemory MemoryObs.kind j = some (.memory obs (MemoryObs.ofJson_wf v obs hd)) := by
    unfold classifyRecordMemory
    simp only [beq_self_eq_true, ite_true, hp]
    split
    · next obs' hd' =>
      have : obs' = obs := by
        rw [hd] at hd'
        injection hd' with h
        exact h.symm
      subst this
      rfl
    · next e he =>
      rw [hd] at he
      cases he
  simp [classify, h1, h2, hcm, step]

/-- **A `memory.call` record never enters `costsOf` / `journalCosts`**: memory spend is a separate account from model-call spend. -/
theorem memory_not_cost (c : Ctx) (obs : MemoryObs.Obs) (hwf : obs.wf) (s : St) :
    costsOf [mk c 1 (step c s (.memory obs hwf)).2.clock (step c s (.memory obs hwf)).1] = [] := by
  rfl

/-- **An undecodable `memory.call` record stays a counted loss** (`loss 1 "journal:rec:memory.call"`), never dropped and never defaulted. -/
theorem undecodable_is_loss (c : Ctx) (s : St) (j : String)
    (hfail : match LeanJson.Compat.Json.parse j with
      | .ok v => (MemoryObs.Obs.ofJson v).toOption = none
      | .error _ => True) :
    (step c s (classify (.record MemoryObs.kind j))).1 = .loss 1 ("journal:rec:" ++ MemoryObs.kind) := by
  have h1 := ofEntry_other_memory j
  have h2 := switch_other_memory j
  have hcm : classifyRecordMemory MemoryObs.kind j = none := by
    unfold classifyRecordMemory
    simp only [beq_self_eq_true, ite_true]
    cases hp : LeanJson.Compat.Json.parse j with
    | error e => rfl
    | ok v =>
      simp only [hp] at hfail ⊢
      split
      · next obs hd =>
        simp [hd, Except.toOption] at hfail
      · rfl
  have hnot : (LeanJson.Compat.Json.parse j).toOption.bind Outcome.decode = none ∨
      ∃ o, (LeanJson.Compat.Json.parse j).toOption.bind Outcome.decode = some o := by
    cases (LeanJson.Compat.Json.parse j).toOption.bind Outcome.decode with
    | none => exact Or.inl rfl
    | some o => exact Or.inr ⟨o, rfl⟩
  rcases hnot with ho | ⟨o, ho⟩
  · simp [classify, h1, h2, hcm, ho, step]; rfl
  · simp [classify, h1, h2, hcm, ho, step]; rfl

/-! ## `memory.call` non-vacuity witnesses -/

private def memObs0 : MemoryObs.Obs :=
  MemoryObs.obsOf .recall "b1" (.found [⟨"b1", "i1", "secret prose", "s1", "d1"⟩]) ⟨.found [], .attested⟩ 42 512 (some "15000")

private def memObs1 : MemoryObs.Obs :=
  MemoryObs.obsOf .recall "b1" (.unavailable ⟨.timeout, "slow"⟩) ⟨.unavailable ⟨.timeout, "slow"⟩, .attested⟩ 300 0 none

private def memEntry0 : Entry := .record MemoryObs.kind memObs0.toJson.compress
private def memEntry1 : Entry := .record MemoryObs.kind memObs1.toJson.compress

example : (project ctx0 [memEntry0, memEntry1]).map (·.kind) = [memoryKind memObs0, memoryKind memObs1] := by
  native_decide

example : costsOf (project ctx0 [memEntry0, memEntry1]) = [] := by native_decide

example : (project ctx0 [.record MemoryObs.kind "not-json"]).map (·.kind) =
    [.loss 1 "journal:rec:memory.call"] := by native_decide

example : (project ctx0 [.record MemoryObs.kind "{\"kind\":\"memory.call\",\"op\":\"bogus\"}"]).map (·.kind) =
    [.loss 1 "journal:rec:memory.call"] := by native_decide

private def memObsConflict : MemoryObs.Obs :=
  MemoryObs.obsOf .retain "b1" (.unavailable ⟨.conflict, "expected version 1"⟩) ⟨.unavailable ⟨.conflict, "expected version 1"⟩, .attested⟩ 15 0 none

private def memEntryConflict : Entry := .record MemoryObs.kind memObsConflict.toJson.compress

example : (project ctx0 [memEntry0, memEntry1, memEntryConflict]).map (·.kind) =
    [memoryKind memObs0, memoryKind memObs1, memoryKind memObsConflict] := by
  native_decide

example : ∀ e ∈ project ctx0 [memEntry0, memEntry1, memEntryConflict],
    TelemetryEvent.decode (TelemetryEvent.encode e) = .ok e := project_roundtrip _ ctx0_ok _

end LungSpec.JournalEvents
