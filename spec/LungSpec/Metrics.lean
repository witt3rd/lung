import LungSpec.PoolRowsRead
/-! # Metrics: the queue's and the fleet's numbers, as proved functions over typed rows (decision 0054 principle 2; telemetry audit item 4)

UNWIRED: nothing in `impl/` imports this module. A dashboard, an alert (`LungSpec.Alerts`, a later item) and a pace rule read these functions instead of each writing its own arithmetic.

The rows are typed. A SNAPSHOT row is `PoolRowsRead.Snap` (a live message; its clocks are the database's, whole seconds). An OUTCOME row is `OutRow` below: the typed ending (`PoolRowsRead.Ending`), the block kind word, and the numbers the outcome body carries. A number the worker did not report is `none`, never a zero that looks like a measurement.

**Parameters, not wiring.** Four fields of `OutRow` are not in the outcome rows the harness reads TODAY: `enqAtS` and `claimedAtS` (both whole seconds of the DATABASE's clock; audit gap G1, plan item 2 puts them in the outcome's `base`), and `wallS`, `promptTokens`, `cachedTokens` (the outcome body writes them, `PoolEvent.event`, but `PoolRowsRead.Out` does not read them). Each is a field of the row the caller supplies; no reader is added here, and nothing is guessed when a field is absent.

* **Block rate by typed kind.** `blockRate` is the blocked count over the row count (`Ratio`); `kindCount` counts the blocked rows of one kind. `blockRate_nil`: no rows, zero over zero, and `Ratio.permille` of it is 0. `blockRate_le`: the blocked count never exceeds the rows. `blockCount_append`, `blockRate_den_append`: counts are additive, so a rate over more rows has a larger denominator and no smaller numerator. `kindCount_le`: one kind never exceeds all blocks. `kindCounts_sum`: over distinct kinds that cover every kind a block has, the per-kind counts add up to the blocked count.
* **Enqueue-to-claim latency.** `latencyOf enq claim` is the claim time minus the enqueue time, and `refused` with both times (typed) when the claim precedes the enqueue (`latencyOf_ok_iff`, `latencyOf_refused_iff`). `latencyOf_add`: latencies over consecutive instants add. `rowLatency` is `missing` when a time is absent, and `waitedOf` is the same for a live snapshot row (`Snap.now` minus `Snap.enq`). `latencyReport` keeps the measured latencies and counts the refused: `latencyReport_total` (they add up to the rows) and `latencyReport_append`. A redelivered item's latency is to its LAST claim: that is what the parameter carries.
* **Cost and wall per landing.** `perLanding f rows` sums `f` over the LANDED rows only, with the number of landings and the number that did not report: `none` when nothing landed (`perLanding_none_iff`). `landedSum_cons_other`: a row that did not land changes nothing. `landedSum_append`: additive. `landings_le`: landings never exceed the rows. `PerLanding.mean` is the total over the landings that reported, none when none did.
* **Cache hit.** `cacheHit` is cached over prompt tokens, summed over the rows that reported both with cached at most prompt (a row that says otherwise is not a measurement and is left out). `cacheHit_le`: cached never exceeds prompt, so the permille is at most 1000 (`Ratio.permille_le`). `cacheHit_nil`, `cacheHit_append`: additive.
* **Exhausted items (audit N2).** `exhaustedItems` is exactly the snapshot rows marked exhausted (`mem_exhaustedItems`): an item that ran out of retries leaves no outcome, so no outcome count has it. `exhaustedItems_append`, `exhaustedIds`.

Each theorem has a witness (`example`) with a concrete hypothesis that holds. Not proved: that the caller's rows are the store's rows (the reading is `PoolRowsRead`'s). -/
namespace LungSpec.Metrics
open LungSpec.PoolRowsRead

/-! ## Rows and ratios -/

/-- A finished item's outcome row: its typed ending, the block kind word (the empty word when none), and the numbers its body carries, each `none` when the worker did not report it. `enqAtS` and `claimedAtS` are PARAMETERS the caller supplies (not yet in the outcome; audit G1): whole seconds of the database's clock. -/
structure OutRow where
  outcome : Ending
  kind : String := ""
  spentPico : Option Nat := none
  wallS : Option Nat := none
  promptTokens : Option Nat := none
  cachedTokens : Option Nat := none
  enqAtS : Option Nat := none
  claimedAtS : Option Nat := none
  deriving Repr, DecidableEq

/-- A part over a whole, both kept: the reader sees the denominator, so zero over zero is "no rows", not "no blocks". -/
structure Ratio where
  num : Nat
  den : Nat
  deriving Repr, DecidableEq

/-- The ratio in thousandths (rounded down); 0 when the denominator is 0. -/
def Ratio.permille (r : Ratio) : Nat := r.num * 1000 / r.den

theorem Ratio.permille_zero_den (r : Ratio) (h : r.den = 0) : r.permille = 0 := by
  simp [Ratio.permille, h]

theorem Ratio.permille_le (r : Ratio) (h : r.num ≤ r.den) : r.permille ≤ 1000 := by
  unfold Ratio.permille
  by_cases h0 : r.den = 0
  · simp [h0]
  · apply Nat.div_le_of_le_mul
    have := Nat.mul_le_mul_right 1000 h
    omega

example : (Ratio.mk 1 4).permille = 250 := by decide
example : (Ratio.mk 3 3).permille ≤ 1000 := Ratio.permille_le _ (by decide)
example : (Ratio.mk 0 0).permille = 0 := Ratio.permille_zero_den _ rfl

/-! ## Block rate by typed kind -/

def isBlocked (r : OutRow) : Bool := r.outcome == .blocked

def isLanded (r : OutRow) : Bool := r.outcome == .landed

/-- How many rows ended blocked. -/
def blockCount (rows : List OutRow) : Nat := rows.countP isBlocked

/-- How many rows ended blocked with this kind. -/
def kindCount (k : String) (rows : List OutRow) : Nat := rows.countP fun r => isBlocked r && r.kind == k

/-- **The block rate**: blocked over all rows. -/
def blockRate (rows : List OutRow) : Ratio := ⟨blockCount rows, rows.length⟩

theorem blockRate_nil : blockRate [] = ⟨0, 0⟩ := rfl

theorem blockRate_le (rows : List OutRow) : (blockRate rows).num ≤ (blockRate rows).den :=
  List.countP_le_length

theorem blockCount_append (a b : List OutRow) : blockCount (a ++ b) = blockCount a + blockCount b :=
  List.countP_append ..

theorem blockRate_den_append (a b : List OutRow) :
    (blockRate (a ++ b)).den = (blockRate a).den + (blockRate b).den := by
  simp [blockRate]

theorem kindCount_le (k : String) (rows : List OutRow) : kindCount k rows ≤ blockCount rows := by
  unfold kindCount blockCount
  apply List.countP_mono_left
  intro x _ hx
  simp at hx
  exact hx.1

theorem kindCount_append (k : String) (a b : List OutRow) : kindCount k (a ++ b) = kindCount k a + kindCount k b :=
  List.countP_append ..

theorem countP_add_disjoint {α : Type} (p q r : α → Bool) (l : List α)
    (h : ∀ x ∈ l, (p x && q x) = false ∧ r x = (p x || q x)) :
    l.countP p + l.countP q = l.countP r := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have ih' := ih (fun y hy => h y (by simp [hy]))
    obtain ⟨h1, h2⟩ := hx
    simp only [List.countP_cons]
    rw [h2]
    cases hp : p x <;> cases hq : q x <;> simp_all <;> omega

/-- **Per-kind counts add up**: over distinct kinds that include the kind of every blocked row, the counts of the kinds sum to the blocked count. -/
theorem kindCounts_sum (ks : List String) (hn : ks.Nodup) (rows : List OutRow)
    (hc : ∀ r ∈ rows, isBlocked r = true → r.kind ∈ ks) :
    (ks.map fun k => kindCount k rows).sum = blockCount rows := by
  have key : ∀ (ks : List String), ks.Nodup →
      (ks.map fun k => kindCount k rows).sum = rows.countP fun r => isBlocked r && decide (r.kind ∈ ks) := by
    intro ks
    induction ks with
    | nil => intro _; simp
    | cons k ks ih =>
      intro hn
      have hk : k ∉ ks := (List.nodup_cons.mp hn).1
      have ih' := ih (List.nodup_cons.mp hn).2
      simp only [List.map_cons, List.sum_cons, ih']
      unfold kindCount
      apply countP_add_disjoint
      intro r _
      by_cases hb : isBlocked r = true
      · by_cases hkr : r.kind = k
        · subst hkr
          simp [hb, hk]
        · simp [hb, hkr]
      · simp at hb
        simp [hb]
  rw [key ks hn]
  unfold blockCount
  apply List.countP_congr
  intro r hr
  cases hb : isBlocked r
  · simp
  · simp [hc r hr hb]

example : blockRate [⟨.landed, "", none, none, none, none, none, none⟩, { outcome := .blocked, kind := "redBase" }] = ⟨1, 2⟩ := by decide
example : blockCount [{ outcome := .blocked, kind := "redBase" }, { outcome := .blocked, kind := "budget" }] = 2 := by decide
example : (blockRate []).permille = 0 := by decide
example : kindCount "redBase" [{ outcome := .blocked, kind := "redBase" }, { outcome := .blocked, kind := "budget" }, { outcome := .landed, kind := "redBase" }] = 1 := by decide
example : (["redBase", "budget"].map fun k => kindCount k [{ outcome := .blocked, kind := "redBase" }, { outcome := .blocked, kind := "budget" }]).sum
    = blockCount [{ outcome := .blocked, kind := "redBase" }, { outcome := .blocked, kind := "budget" }] :=
  kindCounts_sum _ (by decide) _ (by decide)

/-! ## Enqueue-to-claim latency -/

/-- Why a latency is not a number. -/
inductive LatencyError where
  | missing
  | claimBeforeEnqueue (enq claim : Nat)
  deriving Repr, DecidableEq

/-- A latency, in whole seconds, or the typed reason there is none. -/
inductive Latency where
  | seconds (s : Nat)
  | refused (e : LatencyError)
  deriving Repr, DecidableEq

/-- **Latency**: claim time minus enqueue time, refused (typed, with both times) when the claim precedes the enqueue. -/
def latencyOf (enq claim : Nat) : Latency :=
  if enq ≤ claim then .seconds (claim - enq) else .refused (.claimBeforeEnqueue enq claim)

theorem latencyOf_ok_iff (enq claim s : Nat) : latencyOf enq claim = .seconds s ↔ enq ≤ claim ∧ s = claim - enq := by
  unfold latencyOf
  by_cases h : enq ≤ claim <;> simp [h, eq_comm]

theorem latencyOf_refused_iff (enq claim : Nat) :
    latencyOf enq claim = .refused (.claimBeforeEnqueue enq claim) ↔ claim < enq := by
  unfold latencyOf
  by_cases h : enq ≤ claim
  · simp [h]
  · simp [h]; omega

/-- Latencies over consecutive instants add. -/
theorem latencyOf_add (a b c : Nat) (h1 : a ≤ b) (h2 : b ≤ c) :
    latencyOf a b = .seconds (b - a) ∧ latencyOf b c = .seconds (c - b) ∧ latencyOf a c = .seconds ((b - a) + (c - b)) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [latencyOf, h1, h2, Nat.le_trans h1 h2] <;> omega

example : latencyOf 100 112 = .seconds 12 := by decide
example : latencyOf 100 112 = .seconds (112 - 100) := (latencyOf_ok_iff _ _ _).2 ⟨by decide, rfl⟩
example : latencyOf 112 100 = .refused (.claimBeforeEnqueue 112 100) := by decide
example : latencyOf 112 100 = .refused (.claimBeforeEnqueue 112 100) := (latencyOf_refused_iff _ _).2 (by decide)

/-- An outcome row's latency, from its two PARAMETER times; `missing` when either was not supplied. -/
def rowLatency (r : OutRow) : Latency :=
  match r.enqAtS, r.claimedAtS with
  | some e, some c => latencyOf e c
  | _, _ => .refused .missing

theorem rowLatency_missing (r : OutRow) (h : r.enqAtS = none ∨ r.claimedAtS = none) : rowLatency r = .refused .missing := by
  unfold rowLatency
  rcases h with h | h <;> simp [h] <;> split <;> simp_all

/-- How long a LIVE item has waited: the database's `now` minus its enqueue time, by the same rule. -/
def waitedOf (s : Snap) : Latency := latencyOf s.enq s.now

/-- The measured latencies of finished rows and how many rows had none. -/
structure LatencyReport where
  measured : List Nat
  refused : Nat
  deriving Repr, DecidableEq

def Latency.toSeconds? : Latency → Option Nat
  | .seconds s => some s
  | .refused _ => none

def latencyReport (rows : List OutRow) : LatencyReport :=
  let ms := rows.filterMap fun r => (rowLatency r).toSeconds?
  ⟨ms, rows.length - ms.length⟩

/-- The measured and the refused add up to the rows: nothing is dropped silently. -/
theorem latencyReport_total (rows : List OutRow) :
    (latencyReport rows).measured.length + (latencyReport rows).refused = rows.length := by
  have := List.length_filterMap_le (fun r : OutRow => (rowLatency r).toSeconds?) rows
  simp only [latencyReport]
  omega

theorem latencyReport_append (a b : List OutRow) :
    (latencyReport (a ++ b)).measured = (latencyReport a).measured ++ (latencyReport b).measured ∧
    (latencyReport (a ++ b)).refused = (latencyReport a).refused + (latencyReport b).refused := by
  have h1 := List.length_filterMap_le (fun r : OutRow => (rowLatency r).toSeconds?) a
  have h2 := List.length_filterMap_le (fun r : OutRow => (rowLatency r).toSeconds?) b
  refine ⟨by simp [latencyReport, List.filterMap_append], ?_⟩
  simp only [latencyReport, List.filterMap_append, List.length_append]
  omega

example : latencyReport [{ outcome := .landed, enqAtS := some 10, claimedAtS := some 25 },
    { outcome := .landed, enqAtS := some 30, claimedAtS := some 20 }, { outcome := .blocked }] = ⟨[15], 2⟩ := by decide
example : rowLatency { outcome := .landed, claimedAtS := some 20 } = .refused .missing := rowLatency_missing _ (Or.inl rfl)
example : (latencyReport [{ outcome := .landed, enqAtS := some 10, claimedAtS := some 25 }]).measured.length
    + (latencyReport [{ outcome := .landed, enqAtS := some 10, claimedAtS := some 25 }]).refused = 1 := latencyReport_total _

/-! ## Cost and wall per landing -/

/-- The sum of a reported number over the LANDED rows; a row that did not report adds nothing here (and is counted in `PerLanding.unreported`). -/
def landedSum (f : OutRow → Option Nat) (rows : List OutRow) : Nat := ((rows.filter isLanded).filterMap f).sum

theorem landedSum_nil (f : OutRow → Option Nat) : landedSum f [] = 0 := rfl

theorem landedSum_append (f : OutRow → Option Nat) (a b : List OutRow) :
    landedSum f (a ++ b) = landedSum f a + landedSum f b := by
  simp [landedSum, List.filter_append, List.filterMap_append, List.sum_append]

/-- A row that did not land changes nothing. -/
theorem landedSum_cons_other (f : OutRow → Option Nat) (r : OutRow) (rows : List OutRow) (h : isLanded r = false) :
    landedSum f (r :: rows) = landedSum f rows := by
  simp [landedSum, h]

/-- The landings, the total of the numbers they reported, and how many did not report. -/
structure PerLanding where
  landings : Nat
  total : Nat
  unreported : Nat
  deriving Repr, DecidableEq

/-- **Per landing**: none when nothing landed; otherwise the count of landings, the sum of `f` over exactly the landed rows, and how many of them reported no number. -/
def perLanding (f : OutRow → Option Nat) (rows : List OutRow) : Option PerLanding :=
  if (rows.filter isLanded).isEmpty then none
  else some ⟨(rows.filter isLanded).length, landedSum f rows, (rows.filter isLanded).length - ((rows.filter isLanded).filterMap f).length⟩

/-- Cost per landing: `f` is `spentPico`. -/
def costPerLanding (rows : List OutRow) : Option PerLanding := perLanding (·.spentPico) rows

/-- Wall per landing: `f` is `wallS`. -/
def wallPerLanding (rows : List OutRow) : Option PerLanding := perLanding (·.wallS) rows

/-- The mean of the reporting landings, rounded down; none when none reported. -/
def PerLanding.mean (p : PerLanding) : Option Nat :=
  if p.landings - p.unreported = 0 then none else some (p.total / (p.landings - p.unreported))

theorem perLanding_none_iff (f : OutRow → Option Nat) (rows : List OutRow) :
    perLanding f rows = none ↔ ∀ r ∈ rows, isLanded r = false := by
  unfold perLanding
  by_cases h : (rows.filter isLanded).isEmpty = true
  · simp only [h, ite_true, true_iff]
    intro r hr
    have he := List.isEmpty_iff.mp h
    cases hl : isLanded r
    · rfl
    · have hm : r ∈ rows.filter isLanded := List.mem_filter.mpr ⟨hr, hl⟩
      rw [he] at hm
      simp at hm
  · simp only [h]
    constructor
    · intro hh; simp at hh
    · intro hall
      exfalso
      apply h
      rw [List.isEmpty_iff, List.filter_eq_nil_iff]
      intro r hr
      simp [hall r hr]

theorem landings_le (f : OutRow → Option Nat) (rows : List OutRow) (p : PerLanding) (h : perLanding f rows = some p) :
    p.landings ≤ rows.length := by
  unfold perLanding at h
  split at h
  · simp at h
  · simp at h
    subst h
    exact List.length_filter_le _ _

/-- The total of a landing summary is the landed sum, and the landings are exactly the landed rows. -/
theorem perLanding_total (f : OutRow → Option Nat) (rows : List OutRow) (p : PerLanding) (h : perLanding f rows = some p) :
    p.total = landedSum f rows ∧ p.landings = rows.countP isLanded := by
  unfold perLanding at h
  split at h
  · simp at h
  · simp at h
    subst h
    exact ⟨rfl, by simp [List.countP_eq_length_filter]⟩

example : costPerLanding [{ outcome := .blocked, spentPico := some 5 }] = none := by decide
example : costPerLanding [{ outcome := .landed, spentPico := some 7 }, { outcome := .blocked, spentPico := some 5 },
    { outcome := .landed }] = some ⟨2, 7, 1⟩ := by decide
example : wallPerLanding [{ outcome := .landed, wallS := some 30 }, { outcome := .landed, wallS := some 50 }]
    = some ⟨2, 80, 0⟩ := by decide
example : (PerLanding.mk 2 80 0).mean = some 40 := by decide
example : (PerLanding.mk 1 0 1).mean = none := by decide
example : perLanding (·.spentPico) [{ outcome := .blocked }] = none :=
  (perLanding_none_iff _ _).2 (by decide)
example : landedSum (·.spentPico) [{ outcome := .blocked, spentPico := some 9 }, { outcome := .landed, spentPico := some 4 }] = 4 := by decide
example : landedSum (·.spentPico) ({ outcome := .blocked, spentPico := some 9 } :: [{ outcome := .landed, spentPico := some 4 }])
    = landedSum (·.spentPico) [{ outcome := .landed, spentPico := some 4 }] := landedSum_cons_other _ _ _ rfl

/-! ## Cache hit -/

/-- The prompt and cached tokens of a row, when both were reported and cached does not exceed prompt (anything else is not a measurement). -/
def cachePair (r : OutRow) : Option (Nat × Nat) :=
  match r.cachedTokens, r.promptTokens with
  | some c, some p => if c ≤ p then some (c, p) else none
  | _, _ => none

/-- **Cache hit**: cached tokens over prompt tokens, summed over the rows with a measurement. -/
def cacheHit (rows : List OutRow) : Ratio :=
  let ps := rows.filterMap cachePair
  ⟨(ps.map (·.1)).sum, (ps.map (·.2)).sum⟩

theorem cacheHit_nil : cacheHit [] = ⟨0, 0⟩ := rfl

theorem cachePair_le (r : OutRow) (c p : Nat) (h : cachePair r = some (c, p)) : c ≤ p := by
  unfold cachePair at h
  split at h
  · rename_i c' p' _ _
    by_cases hc : c' ≤ p'
    · simp [hc] at h; omega
    · simp [hc] at h
  · simp at h

theorem cacheHit_le (rows : List OutRow) : (cacheHit rows).num ≤ (cacheHit rows).den := by
  unfold cacheHit
  simp only
  induction rows with
  | nil => simp
  | cons r rs ih =>
    cases hcp : cachePair r with
    | none => simpa [List.filterMap_cons, hcp] using ih
    | some q =>
      have := cachePair_le r q.1 q.2 hcp
      simp only [List.filterMap_cons, hcp, List.map_cons, List.sum_cons]
      omega

theorem cacheHit_append (a b : List OutRow) :
    (cacheHit (a ++ b)).num = (cacheHit a).num + (cacheHit b).num ∧ (cacheHit (a ++ b)).den = (cacheHit a).den + (cacheHit b).den := by
  simp [cacheHit, List.filterMap_append, List.map_append, List.sum_append]

example : cacheHit [{ outcome := .landed, promptTokens := some 1000, cachedTokens := some 900 },
    { outcome := .blocked, promptTokens := some 1000, cachedTokens := some 100 }, { outcome := .landed }] = ⟨1000, 2000⟩ := by decide
example : (cacheHit [{ outcome := .landed, promptTokens := some 10, cachedTokens := some 20 }]) = ⟨0, 0⟩ := by decide
example : (cacheHit [{ outcome := .landed, promptTokens := some 1000, cachedTokens := some 900 }]).permille = 900 := by decide
example : (cacheHit []).permille ≤ 1000 := Ratio.permille_le _ (cacheHit_le _)

/-! ## The exhausted items (audit N2) -/

/-- **The exhausted items**: exactly the snapshot rows marked exhausted. Such an item leaves no outcome (its lease lapsed after `retries + 1` deliveries), so no count of outcomes has it. -/
def exhaustedItems (snaps : List Snap) : List Snap := snaps.filter (·.exhausted)

/-- The item ids of the exhausted rows, in the snapshot's order. -/
def exhaustedIds (snaps : List Snap) : List String := (exhaustedItems snaps).map (·.body.id)

theorem mem_exhaustedItems (snaps : List Snap) (s : Snap) : s ∈ exhaustedItems snaps ↔ s ∈ snaps ∧ s.exhausted = true := by
  simp [exhaustedItems]

theorem exhaustedItems_nil : exhaustedItems [] = [] := rfl

theorem exhaustedItems_append (a b : List Snap) : exhaustedItems (a ++ b) = exhaustedItems a ++ exhaustedItems b :=
  List.filter_append ..

theorem exhaustedItems_length_le (snaps : List Snap) : (exhaustedItems snaps).length ≤ snaps.length :=
  List.length_filter_le _ _

/-- A snapshot with no exhausted row lists none. -/
theorem exhaustedItems_eq_nil (snaps : List Snap) (h : ∀ s ∈ snaps, s.exhausted = false) : exhaustedItems snaps = [] := by
  unfold exhaustedItems
  rw [List.filter_eq_nil_iff]
  intro s hs
  simp [h s hs]

private def witBody (n : String) : Body :=
  { id := n, deps := [], keys := [], cls := .impl, needs := [], retries := 2, priority := 0 }

private def witSnap (m : Nat) (n : String) (x : Bool) : Snap :=
  { msg := m, gen := 3, visible := true, exhausted := x, host := none, enq := 100, vt := 150, now := 200, body := witBody n }

example : exhaustedIds [witSnap 1 "a" false, witSnap 2 "b" true, witSnap 3 "c" true] = ["b", "c"] := by decide
example : witSnap 2 "b" true ∈ exhaustedItems [witSnap 1 "a" false, witSnap 2 "b" true] :=
  (mem_exhaustedItems _ _).2 ⟨by decide, rfl⟩
example : exhaustedItems [witSnap 1 "a" false] = [] := exhaustedItems_eq_nil _ (by decide)
example : waitedOf (witSnap 1 "a" false) = .seconds 100 := by decide

/-! ## Witnesses for the additive and bounding theorems -/

private def wl (n : Nat) : OutRow := { outcome := .landed, spentPico := some n }
private def wb (k : String) : OutRow := { outcome := .blocked, kind := k }

example : blockCount ([wb "a"] ++ [wl 1, wb "b"]) = blockCount [wb "a"] + blockCount [wl 1, wb "b"] := blockCount_append _ _
example : (blockRate ([wb "a"] ++ [wl 1])).den = (blockRate [wb "a"]).den + (blockRate [wl 1]).den := blockRate_den_append _ _
example : (blockRate [wb "a", wl 1]).num ≤ (blockRate [wb "a", wl 1]).den := blockRate_le _
example : kindCount "a" [wb "a", wb "b"] ≤ blockCount [wb "a", wb "b"] := kindCount_le _ _
example : kindCount "a" ([wb "a"] ++ [wb "a", wb "b"]) = kindCount "a" [wb "a"] + kindCount "a" [wb "a", wb "b"] := kindCount_append _ _ _
example : landedSum (·.spentPico) ([wl 3] ++ [wl 4, wb "a"]) = 7 := by
  rw [landedSum_append]; decide
example : perLanding (·.spentPico) [wl 3, wb "a"] = some ⟨1, 3, 0⟩ ∧ 1 ≤ ([wl 3, wb "a"] : List OutRow).length :=
  ⟨by decide, by decide⟩
example : latencyOf 1 5 = .seconds 4 ∧ latencyOf 5 9 = .seconds 4 ∧ latencyOf 1 9 = .seconds (4 + 4) :=
  latencyOf_add 1 5 9 (by decide) (by decide)
example : (latencyReport ([] ++ [{ outcome := .landed, enqAtS := some 1, claimedAtS := some 2 }])).refused
    = (latencyReport []).refused + (latencyReport [{ outcome := .landed, enqAtS := some 1, claimedAtS := some 2 }]).refused :=
  (latencyReport_append _ _).2
example : cacheHit ([] ++ []) = ⟨0, 0⟩ ∧ (cacheHit ([] ++ [])).num = (cacheHit []).num + (cacheHit []).num :=
  ⟨by decide, (cacheHit_append _ _).1⟩
example : exhaustedItems ([witSnap 1 "a" true] ++ [witSnap 2 "b" true]) = exhaustedItems [witSnap 1 "a" true] ++ exhaustedItems [witSnap 2 "b" true] :=
  exhaustedItems_append _ _
example : (exhaustedItems [witSnap 1 "a" true, witSnap 2 "b" false]).length ≤ 2 := exhaustedItems_length_le _

end LungSpec.Metrics
