import LungSpec.TelemetryEvent
import LungSpec.Flow
import LungSpec.HealthReport

/-! # LungSpec.MemoryHealth: memory health as proved functions over `TelemetryEvent`s (I-12 S5, **unwired**)

**Unwired**: nothing in `impl/` imports this module yet (`MemoryHealthRun` and alert ports follow in a later slice).
In the style of `LungSpec.HealthReport`: `report window events` takes a half-open millisecond `Window` (`start ≤ at < start + len`, time an input) and a list of `TelemetryEvent.Event`s, deduplicates by `(run, seq)` (`TelemetryEvent.dedupeKey` / `resolve`), and returns ONE typed `Report` using exact integer arithmetic (`HealthReport.share` in millionths, `Flow.quantile` order statistics, `Nat` picodollars). A figure whose denominator is zero is `none`.

* **Deduplication (`dedup`)**: events sharing `(run, seq)` are counted once (`dedup_nodupKeys`, `report_redelivery`).
* **Coverage**: distinct runs in the window (`runsInWindow`), distinct runs with at least one `memoryCall` (`runsWithMemory`).
* **Outcome partition (`report_partition`)**: `calls = found + empty + unavailable + retained`.
* **Reason breakdown (`reasonRows`)**: closed list of all 8 `MemReason`s (`reasonRows_nodup`, `reasonRows_complete`, `reasonRows_sum`), plus `scopeRefusals` and `retentionRefusals`.
* **Bank groups (`bankGroups`)**: one `BankGroup` per distinct bank (`bankGroups_nodup`, `bankGroups_cover`, `bankGroup_split`).
* **Shares & quantiles**: recall & search hit shares, records per found recall (median & millionths), availability & unattested shares, recall latency quantiles (`p50`, `p90`, `p99`, `max` via `Flow.quantile`, reusing `HealthReport.quantile?_mem` and `HealthReport.quantile_share`), and retained-per-run distribution.
* **Cost (`costPico`, `costUnreported`)**: sum of reported decimal `costPico` values only; unreported calls (`none`) are counted beside it and never folded into zero (`cost_partition`, `costSum_cons_none`, `costUnreported_cons_none`).
* **Empty / outside / zero-call witnesses**: `report_nil`, `report_outside`, and non-vacuity witnesses for every conditional theorem.

incubating: none (specific to lung's `TelemetryEvent.Kind.memoryCall`). -/

namespace LungSpec.MemoryHealth
open LungSpec.TelemetryEvent LungSpec.HealthReport LungSpec.FleetProject

abbrev TEvent := TelemetryEvent.Event

/-- Half-open time window in epoch milliseconds: `start ≤ at < start + len`. -/
structure Window where
  start : Nat
  len : Nat
  deriving DecidableEq, Repr

/-- Whether an event falls inside the half-open window. -/
def inWin (w : Window) (e : TEvent) : Bool :=
  decide (w.start ≤ e.env.«at» ∧ e.env.«at» < w.start + w.len)

/-- Deduplicate events by `(run, seq)` (`TelemetryEvent.dedupeKey`), keeping the first occurrence from the tail. -/
def dedup : List TEvent → List TEvent
  | [] => []
  | e :: es =>
    let rest := dedup es
    if rest.any (fun r => dedupeKey r == dedupeKey e) then rest else e :: rest

/-- Projected `memoryCall` event fields. -/
structure Call where
  run : String
  seq : Nat
  «at» : Nat
  op : MemOp
  bank : String
  outcome : MemOutcome
  reason : Option MemReason
  retention : MemRetention
  records : Nat
  bytes : Nat
  millis : Nat
  costPico : Option String
  deriving DecidableEq, Repr

/-- Extract a `Call` from a `TelemetryEvent.Event` when its kind is `.memoryCall`. -/
def Call.ofEvent? (e : TEvent) : Option Call :=
  match e.kind with
  | .memoryCall op bank out rsn ret recs bytes ms cost =>
    some { run := e.env.run, seq := e.env.seq, «at» := e.env.«at»,
           op := op, bank := bank, outcome := out, reason := rsn,
           retention := ret, records := recs, bytes := bytes,
           millis := ms, costPico := cost }
  | _ => none

def isFound (c : Call) : Bool := c.outcome == .found
def isEmpty (c : Call) : Bool := c.outcome == .empty
def isUnavailable (c : Call) : Bool := c.outcome == .unavailable
def isRetained (c : Call) : Bool := c.outcome == .retained

/-- Every `Call` has exactly one of the four `MemOutcome`s. -/
theorem calls_partition (cs : List Call) :
    cs.length = cs.countP isFound + cs.countP isEmpty + cs.countP isUnavailable + cs.countP isRetained := by
  induction cs with
  | nil => simp
  | cons c t ih =>
    simp only [List.length_cons, List.countP_cons, ih]
    cases h : c.outcome <;> simp [isFound, isEmpty, isUnavailable, isRetained, h] <;> omega

/-! ## Deduplication -/

private theorem any_dedupeKey_iff (es : List TEvent) (k : String × Nat) :
    es.any (fun r => dedupeKey r == k) = true ↔ k ∈ es.map dedupeKey := by
  induction es with
  | nil => simp
  | cons x t ih =>
    simp only [List.any_cons, Bool.or_eq_true, beq_iff_eq, List.map_cons, List.mem_cons, ih]
    constructor
    · rintro (h | h)
      · exact Or.inl h.symm
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl h.symm
      · exact Or.inr h

/-- `dedup` preserves distinct `(run, seq)` keys. -/
theorem dedup_nodupKeys (es : List TEvent) : ((dedup es).map dedupeKey).Nodup := by
  induction es with
  | nil => simp [dedup]
  | cons e t ih =>
    simp only [dedup]
    split
    · exact ih
    · rename_i h
      simp only [List.map_cons, List.nodup_cons]
      refine ⟨fun hmem => h ((any_dedupeKey_iff (dedup t) (dedupeKey e)).2 hmem), ih⟩

/-- Every event's key in `es` is present in `dedup es`. -/
theorem mem_dedup_keys (e : TEvent) (es : List TEvent) (h : e ∈ es) :
    dedupeKey e ∈ (dedup es).map dedupeKey := by
  induction es with
  | nil => simp at h
  | cons x t ih =>
    simp only [dedup]
    rcases List.mem_cons.1 h with rfl | ht
    · split
      · rename_i hany
        exact (any_dedupeKey_iff (dedup t) (dedupeKey e)).1 hany
      · simp
    · split
      · exact ih ht
      · simp [ih ht]

/-- Redelivering an already-present event (`TelemetryEvent.resolve` = `.same`) leaves `dedup` unchanged. -/
theorem dedup_redelivery (a b : TEvent) (es : List TEvent) (hres : resolve a b = .same) (hb : b ∈ es) :
    dedup (a :: es) = dedup es := by
  have hab : a = b := by
    unfold resolve at hres
    split at hres
    · split at hres
      · assumption
      · cases hres
    · cases hres
  subst hab
  have hk : dedupeKey a ∈ (dedup es).map dedupeKey := mem_dedup_keys a es hb
  simp only [dedup, (any_dedupeKey_iff (dedup es) (dedupeKey a)).2 hk, ite_true]

/-! ## Unavailable reason breakdown -/

/-- Closed list of all 8 `MemReason` values. -/
def allReasons : List MemReason :=
  [.transport, .timeout, .malformed, .scope, .cost, .provider, .retention, .conflict]

structure ReasonRow where
  reason : MemReason
  count : Nat
  deriving DecidableEq, Repr

/-- One row per `MemReason`, even at zero. -/
def reasonRows (cs : List Call) : List ReasonRow :=
  allReasons.map fun r => ⟨r, cs.countP (fun c => c.outcome == .unavailable && c.reason == some r)⟩

theorem reasonRows_nodup (cs : List Call) : ((reasonRows cs).map (·.reason)).Nodup := by
  simp only [reasonRows, List.map_map, Function.comp_def]
  decide

theorem reasonRows_complete (cs : List Call) (r : MemReason) :
    ∃ row ∈ reasonRows cs, row.reason = r := by
  refine ⟨⟨r, cs.countP (fun c => c.outcome == .unavailable && c.reason == some r)⟩,
    List.mem_map.2 ⟨r, ?_, rfl⟩, rfl⟩
  cases r <;> simp [allReasons]

/-- Well-formed `TelemetryEvent.Event` produces a `Call` whose `unavailable` status always carries a `reason`. -/
theorem ofEvent?_wf (e : TEvent) (c : Call) (hok : e.ok = true) (hc : Call.ofEvent? e = some c) :
    c.outcome = .unavailable → c.reason.isSome = true := by
  intro hu
  cases hk : e.kind with
  | memoryCall op bank out rsn ret recs bytes ms cost =>
    simp only [Call.ofEvent?, hk, Option.some.injEq] at hc
    subst hc
    simp only [TelemetryEvent.Event.ok, Kind.costOk, hk, Bool.and_eq_true] at hok
    have hr := hok.2.1
    simp only at hu
    subst hu
    cases rsn <;> simp_all
  | enqueued | claimed _ | prepared _ | roundStarted _ | roundEnded _ _ | toolCall _ _ _ _
  | modelCall _ _ _ _ _ _ | gateStep _ _ _ _ | leaseBeat | leaseLapsed | reaped _
  | resourceSample _ _ _ _ | infraFailure _ | landed _ | blocked _ | log _ _ _ | loss _ _ =>
    simp [Call.ofEvent?, hk] at hc

private theorem reasonRows_sum_cons_non_unavailable (c : Call) (t : List Call) (h : c.outcome ≠ .unavailable) :
    ((reasonRows (c :: t)).map (·.count)).sum = ((reasonRows t).map (·.count)).sum := by
  simp only [reasonRows, allReasons, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, List.countP_cons]
  have hne : (c.outcome == .unavailable) = false := beq_false_of_ne h
  simp [hne]

private theorem reasonRows_sum_cons_unavailable (c : Call) (t : List Call)
    (ho : c.outcome = .unavailable) (r : MemReason) (hr : c.reason = some r) :
    ((reasonRows (c :: t)).map (·.count)).sum = ((reasonRows t).map (·.count)).sum + 1 := by
  cases r <;>
    (simp only [reasonRows, allReasons, List.map_cons,
       List.map_nil, List.sum_cons, List.sum_nil, List.countP_cons, ho, hr];
     simp; omega)

/-- When every `unavailable` call carries a `reason`, the 8 reason rows sum to `unavailable`. -/
theorem reasonRows_sum (cs : List Call) (hwf : ∀ c ∈ cs, c.outcome = .unavailable → c.reason.isSome = true) :
    ((reasonRows cs).map (·.count)).sum = cs.countP isUnavailable := by
  induction cs with
  | nil => simp [reasonRows, allReasons]
  | cons c t ih =>
    have iht := ih (fun x hx => hwf x (List.mem_cons_of_mem _ hx))
    have hc := hwf c (List.mem_cons_self ..)
    cases ho : c.outcome
    · rw [reasonRows_sum_cons_non_unavailable c t (by simp [ho]), List.countP_cons]
      simp [isUnavailable, ho, iht]
    · rw [reasonRows_sum_cons_non_unavailable c t (by simp [ho]), List.countP_cons]
      simp [isUnavailable, ho, iht]
    · have hrs : c.reason.isSome = true := hc ho
      cases hr : c.reason with
      | none => simp [hr] at hrs
      | some r =>
        rw [reasonRows_sum_cons_unavailable c t ho r hr, List.countP_cons]
        simp [isUnavailable, ho, iht]
    · rw [reasonRows_sum_cons_non_unavailable c t (by simp [ho]), List.countP_cons]
      simp [isUnavailable, ho, iht]

/-! ## Cost sum and unreported count -/

/-- Parse a decimal `costPico` string; `none` when unreported or non-decimal. -/
private def decimalNatAux : List Char → Nat → Option Nat
  | [], acc => some acc
  | c :: cs, acc =>
    if c.isDigit then decimalNatAux cs (acc * 10 + (c.toNat - '0'.toNat)) else none

def parseCost : Option String → Option Nat
  | some s => if s.isEmpty then none else decimalNatAux s.toList 0
  | none => none

/-- Sum of reported `costPico` values. Unreported calls are never folded into zero. -/
def costSum (cs : List Call) : Nat := (cs.filterMap (fun c => parseCost c.costPico)).sum

/-- Count of calls with unreported (or unparseable) cost. -/
def costUnreported (cs : List Call) : Nat := cs.countP (fun c => (parseCost c.costPico).isNone)

/-- Count of calls with reported cost. -/
def costReported (cs : List Call) : Nat := cs.countP (fun c => (parseCost c.costPico).isSome)

theorem cost_partition (cs : List Call) : cs.length = costReported cs + costUnreported cs := by
  induction cs with
  | nil => simp [costReported, costUnreported]
  | cons c t ih =>
    simp only [List.length_cons, costReported, costUnreported, List.countP_cons] at ih ⊢
    cases parseCost c.costPico <;> simp <;> omega

theorem costSum_cons_none (c : Call) (cs : List Call) (h : c.costPico = none) :
    costSum (c :: cs) = costSum cs := by
  simp [costSum, parseCost, h]

theorem costUnreported_cons_none (c : Call) (cs : List Call) (h : c.costPico = none) :
    costUnreported (c :: cs) = costUnreported cs + 1 := by
  simp [costUnreported, parseCost, h]

theorem costSum_cons_some (c : Call) (cs : List Call) (s : String) (n : Nat)
    (hc : c.costPico = some s) (hp : parseCost (some s) = some n) :
    costSum (c :: cs) = n + costSum cs := by
  simp [costSum, hc, hp]

theorem costUnreported_cons_some (c : Call) (cs : List Call) (s : String) (n : Nat)
    (hc : c.costPico = some s) (hp : parseCost (some s) = some n) :
    costUnreported (c :: cs) = costUnreported cs := by
  simp [costUnreported, hc, hp]

/-! ## Latency, hit share, attestation, and bank groups -/

def recallMillis (cs : List Call) : List Nat := (cs.filter (·.op == .recall)).map (·.millis)

def recallHitShare (cs : List Call) : Option Nat :=
  let rs := cs.filter (·.op == .recall)
  share (rs.countP isFound) (rs.countP isFound + rs.countP isEmpty)

def searchHitShare (cs : List Call) : Option Nat :=
  let ss := cs.filter (·.op == .search)
  share (ss.countP isFound) (ss.countP isFound + ss.countP isEmpty)

def foundRecallRecords (cs : List Call) : List Nat :=
  (cs.filter fun c => c.op == .recall && c.outcome == .found).map (·.records)

def unattestedShare (cs : List Call) : Option Nat :=
  let unatt := cs.countP (fun c => c.retention == .unattested)
  let replied := cs.countP (fun c => c.retention == .attested || c.retention == .unattested)
  share unatt replied

structure BankGroup where
  bank : String
  calls : Nat
  found : Nat
  empty : Nat
  unavailable : Nat
  retained : Nat
  recallHitShare : Option Nat
  recallP50 : Option Nat
  recallP90 : Option Nat
  recallP99 : Option Nat
  recallMax : Option Nat
  costPico : Nat
  costUnreported : Nat
  deriving DecidableEq, Repr

def bankGroupOf (cs : List Call) (b : String) : BankGroup :=
  let g := cs.filter fun c => c.bank == b
  let rm := recallMillis g
  { bank := b, calls := g.length, found := g.countP isFound, empty := g.countP isEmpty,
    unavailable := g.countP isUnavailable, retained := g.countP isRetained,
    recallHitShare := recallHitShare g,
    recallP50 := quantile? rm 500, recallP90 := quantile? rm 900,
    recallP99 := quantile? rm 990, recallMax := quantile? rm 1000,
    costPico := costSum g, costUnreported := costUnreported g }

def bankKeys (cs : List Call) : List String :=
  (uniq (cs.map (·.bank))).mergeSort fun a b => decide (a ≤ b)

def bankGroups (cs : List Call) : List BankGroup :=
  (bankKeys cs).map (bankGroupOf cs)

theorem bankKeys_perm (cs : List Call) : (bankKeys cs).Perm (uniq (cs.map (·.bank))) :=
  List.mergeSort_perm _ _

theorem bankGroups_keys (cs : List Call) : (bankGroups cs).map (·.bank) = bankKeys cs := by
  simp [bankGroups, bankGroupOf, Function.comp_def]

theorem bankGroups_nodup (cs : List Call) : ((bankGroups cs).map (·.bank)).Nodup := by
  rw [bankGroups_keys]; exact (bankKeys_perm cs).nodup_iff.2 (uniq_nodup _)

theorem bankGroups_cover (cs : List Call) (c : Call) (h : c ∈ cs) :
    ∃ g ∈ bankGroups cs, g.bank = c.bank := by
  refine ⟨bankGroupOf cs c.bank, List.mem_map.2 ⟨c.bank, ?_, rfl⟩, rfl⟩
  exact (bankKeys_perm cs).mem_iff.2 ((mem_uniq _ _).2 (List.mem_map.2 ⟨c, h, rfl⟩))

theorem bankGroup_split (cs : List Call) (b : String) :
    (bankGroupOf cs b).calls = (bankGroupOf cs b).found + (bankGroupOf cs b).empty +
      (bankGroupOf cs b).unavailable + (bankGroupOf cs b).retained :=
  calls_partition _

/-! ## The report -/

structure Report where
  window : Window
  runsInWindow : Nat
  runsWithMemory : Nat
  calls : Nat
  found : Nat
  empty : Nat
  unavailable : Nat
  retained : Nat
  recallHitShare : Option Nat
  searchHitShare : Option Nat
  recallRecordsP50 : Option Nat
  recallRecordsMicro : Option Nat
  unavailableShare : Option Nat
  unattestedShare : Option Nat
  scopeRefusals : Nat
  retentionRefusals : Nat
  recallP50 : Option Nat
  recallP90 : Option Nat
  recallP99 : Option Nat
  recallMax : Option Nat
  retainedPerRunP50 : Option Nat
  retainedPerRunP90 : Option Nat
  retainedPerRunMax : Option Nat
  costPico : Nat
  costUnreported : Nat
  reasons : List ReasonRow
  banks : List BankGroup
  deriving DecidableEq, Repr

/-- Compute the memory health report over events in `w` after `(run, seq)` deduplication. -/
def report (w : Window) (all : List TEvent) : Report :=
  let evs := dedup (all.filter (inWin w))
  let runs := uniq (evs.map (·.env.run))
  let cs := evs.filterMap Call.ofEvent?
  let memRuns := uniq (cs.map (·.run))
  let rm := recallMillis cs
  let recs := foundRecallRecords cs
  let retRuns := runs.map fun r => cs.countP (fun c => c.run == r && c.outcome == .retained)
  { window := w,
    runsInWindow := runs.length,
    runsWithMemory := memRuns.length,
    calls := cs.length,
    found := cs.countP isFound,
    empty := cs.countP isEmpty,
    unavailable := cs.countP isUnavailable,
    retained := cs.countP isRetained,
    recallHitShare := recallHitShare cs,
    searchHitShare := searchHitShare cs,
    recallRecordsP50 := quantile? recs 500,
    recallRecordsMicro := share recs.sum recs.length,
    unavailableShare := share (cs.countP isUnavailable) cs.length,
    unattestedShare := unattestedShare cs,
    scopeRefusals := cs.countP (fun c => c.outcome == .unavailable && c.reason == some .scope),
    retentionRefusals := cs.countP (fun c => c.outcome == .unavailable && c.reason == some .retention),
    recallP50 := quantile? rm 500,
    recallP90 := quantile? rm 900,
    recallP99 := quantile? rm 990,
    recallMax := quantile? rm 1000,
    retainedPerRunP50 := quantile? retRuns 500,
    retainedPerRunP90 := quantile? retRuns 900,
    retainedPerRunMax := quantile? retRuns 1000,
    costPico := costSum cs,
    costUnreported := costUnreported cs,
    reasons := reasonRows cs,
    banks := bankGroups cs }

/-- **Outcome counts partition the calls**: `calls = found + empty + unavailable + retained`. -/
theorem report_partition (w : Window) (es : List TEvent) :
    let r := report w es; r.calls = r.found + r.empty + r.unavailable + r.retained :=
  calls_partition _

/-- **Redelivery idempotence**: redelivering an event already in the window does not change the report. -/
theorem report_redelivery (w : Window) (a : TEvent) (es : List TEvent) (ha : a ∈ es) :
    report w (a :: es) = report w es := by
  simp only [report, List.filter_cons]
  split
  · rename_i hin
    have hmem : a ∈ es.filter (inWin w) := List.mem_filter.2 ⟨ha, hin⟩
    rw [dedup_redelivery a a (es.filter (inWin w)) (resolve_same rfl) hmem]
  · rfl

/-- The stated empty report of a window. -/
def empty (w : Window) : Report :=
  { window := w, runsInWindow := 0, runsWithMemory := 0,
    calls := 0, found := 0, empty := 0, unavailable := 0, retained := 0,
    recallHitShare := none, searchHitShare := none,
    recallRecordsP50 := none, recallRecordsMicro := none,
    unavailableShare := none, unattestedShare := none,
    scopeRefusals := 0, retentionRefusals := 0,
    recallP50 := none, recallP90 := none, recallP99 := none, recallMax := none,
    retainedPerRunP50 := none, retainedPerRunP90 := none, retainedPerRunMax := none,
    costPico := 0, costUnreported := 0,
    reasons := reasonRows [], banks := [] }

/-- **An empty event list gives the stated empty report**: counts 0, every share and quantile `none`. -/
theorem report_nil (w : Window) : report w [] = empty w := by
  simp [report, empty, dedup, uniq, recallMillis, foundRecallRecords,
    recallHitShare, searchHitShare, unattestedShare, costSum, costUnreported,
    bankGroups, bankKeys, quantile?, share]

/-- **A half-open window**: events outside `[start, start + len)` are counted nowhere. -/
theorem report_outside (w : Window) (es : List TEvent) (h : ∀ e ∈ es, inWin w e = false) :
    report w es = empty w := by
  have hf : es.filter (inWin w) = [] := List.filter_eq_nil_iff.2 (fun e he => by simp [h e he])
  have e := report_nil w
  simp only [report] at e ⊢
  rw [hf]; simpa using e

/-- Reused `Flow.quantile` theorems on recall latency: any `some v` is an observed `millis` value. -/
theorem recallP90_mem (w : Window) (es : List TEvent) (v : Nat) (h : (report w es).recallP90 = some v) :
    v ∈ recallMillis ((dedup (es.filter (inWin w))).filterMap Call.ofEvent?) :=
  quantile?_mem _ 900 v h

/-- Reused `HealthReport.quantile_share` on recall latency: at least 90% of recall calls lie at or below `p90`. -/
theorem recallP90_share (w : Window) (es : List TEvent)
    (hne : recallMillis ((dedup (es.filter (inWin w))).filterMap Call.ofEvent?) ≠ []) :
    let rm := recallMillis ((dedup (es.filter (inWin w))).filterMap Call.ofEvent?)
    900 * rm.length ≤ 1000 * rm.countP (fun x => decide (x ≤ Flow.quantile rm 900)) :=
  quantile_share _ 900 (by decide) hne

/-! ## Non-vacuity witnesses -/

private def mkMem (seq atMs : Nat) (op : MemOp) (bank : String) (out : MemOutcome)
    (rsn : Option MemReason) (ret : MemRetention) (recs ms : Nat) (cost : Option String) : TEvent :=
  ⟨{ env0 with seq := seq, «at» := atMs }, .memoryCall op bank out rsn ret recs 64 ms cost⟩

private def sampleHead : TEvent :=
  mkMem 1 1000 .recall "b0" .found none .attested 3 40 (some "50000")

private def sampleEvents : List TEvent :=
  [ sampleHead
  , mkMem 2 1500 .recall "b0" .empty none .attested 0 20 none
  , mkMem 3 2000 .search "b1" .unavailable (some .scope) .none 0 10 none
  , mkMem 4 2500 .retain "b0" .retained none .unattested 0 30 (some "10000")
  , mkMem 5 2600 .retain "b0" .unavailable (some .conflict) .attested 0 12 none ]

private def sampleWin : Window := ⟨1000, 2000⟩

/-- Witness: empty window / outside window gives `empty`. -/
example : report ⟨10000, 1000⟩ sampleEvents = empty ⟨10000, 1000⟩ := by
  apply report_outside
  decide

/-- Witness: one run with zero memory calls (`enqueued` only) has `runsInWindow = 1`, `runsWithMemory = 0`, `calls = 0`. -/
example :
    let r := report ⟨0, 5000⟩ [⟨{ env0 with seq := 1, «at» := 100 }, .enqueued⟩]
    r.runsInWindow = 1 ∧ r.runsWithMemory = 0 ∧ r.calls = 0 ∧ r.retainedPerRunP50 = some 0 := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  simp [report, dedup, inWin, env0, uniq, Call.ofEvent?, quantile?, Flow.quantile, Flow.sortNat, SortCore.sortBy]

/-- Witness: outcome partition, reason breakdown, scope refusal, and redelivery idempotence on `sampleEvents`. -/
example :
    let r := report sampleWin sampleEvents
    r.calls = 5 ∧ r.found = 1 ∧ r.empty = 1 ∧ r.unavailable = 2 ∧ r.retained = 1 ∧
    r.scopeRefusals = 1 ∧ r.recallHitShare = some 500000 ∧
    r.unattestedShare = some 250000 ∧
    r.costPico = 60000 ∧ r.costUnreported = 3 ∧
    report sampleWin (sampleHead :: sampleEvents) = r := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, ?_⟩
  exact report_redelivery sampleWin sampleHead sampleEvents (by simp [sampleEvents])

/-- Witness: unreported cost leaves `costSum` unchanged and increments `costUnreported` by 1. -/
example :
    let cs := sampleEvents.filterMap Call.ofEvent?
    let unrep : Call := { run := "r0", seq := 5, «at» := 1200, op := .recall, bank := "b0",
                          outcome := .empty, reason := none, retention := .attested,
                          records := 0, bytes := 0, millis := 15, costPico := none }
    costSum (unrep :: cs) = costSum cs ∧ costUnreported (unrep :: cs) = costUnreported cs + 1 :=
  ⟨costSum_cons_none _ _ rfl, costUnreported_cons_none _ _ rfl⟩

/-- Witness: `reasonRows_sum` non-vacuity on well-formed `sampleEvents`. -/
example :
    let cs := sampleEvents.filterMap Call.ofEvent?
    ((reasonRows cs).map (·.count)).sum = cs.countP isUnavailable :=
  reasonRows_sum _ (by decide)

/-- Witness: `recallP90_share` non-vacuity on `sampleEvents`. -/
example :
    let rm := recallMillis ((dedup (sampleEvents.filter (inWin sampleWin))).filterMap Call.ofEvent?)
    900 * rm.length ≤ 1000 * rm.countP (fun x => decide (x ≤ Flow.quantile rm 900)) :=
  recallP90_share sampleWin sampleEvents (by decide)

end LungSpec.MemoryHealth
