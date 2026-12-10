import LungSpec.SortCore
/-! # LungSpec.Health: a project's health and the order of its goals, from its scorecard (decisions 0058, 0053), **unwired**

The owner's principle (2026-11-18): a project's scorecard is how well it is doing against its own goals, which evolve; its steward uses it to judge health, measure progress and set priorities. This module is the typed part
of that: what is CODE (is the project healthy, how far along is each goal, which goal is next), never what to build (that is judgment, the steward's model). Nothing imports it; no `impl/` uses it. Generic: no project,
language or vendor is named; a goal's weight is the owner's data (`Goal.priority`, lower first); the stall window is data too (the charter's), never a default here.

**Types.** `LungSpec.Scoreboard` (decision 0058, order of work 1) has not landed, and `LungSpec.Charter.Goal` has no metric or target, so this module takes `Direction`, `Reading`, `Floor`, `Verdict`, `Entry` and `Goal`
as minimal local copies with the names the library will use: when `Scoreboard` lands, the change is a rename (delete the copy, `open` the original). A `Floor` here carries its metric's direction. Lookups take the first reading,
floor or progress entry of a metric; goals that share a metric share that entry.

* **Health** (`status`): the verdicts of the floors, as one typed status. A regression dominates (`regressed` names the metrics), else a metric nobody measured is `unmeasured`, else `healthy`. `verdictOf` reads a floor against
  the readings: a metric with no reading is `unmeasured`, never held.
* **Progress** (`progressOf`): one `Progress` per goal that has a target: permille of the way from the floor to the target (1000 once the target is reached, 0 when unmeasured or not past the floor), whether the target is reached, and whether the
  metric has `stalled` (`stalled window h m`: the last `window` history entries of the metric all have the same `after`; fewer than `window` entries, or a window of 0, is not stalled).
* **Order** (`order`): the metrics of the goals not yet reached, by (priority ascending, remaining distance `1000 - permille` descending, metric name): the steward's list of what to work on. A goal with no progress entry counts as
  unreached with the whole distance left. The shared sort over core (`isort` is `SortCore.sortBy` by `rowLe`), proved sorted and a permutation of its input; the order is a total order on its keys, so the result does not depend on the order of the goals.

Proved, each beside a non-vacuity witness: `status_regressed_dominates`, `status_healthy_iff`, `status_unmeasured_fails_closed`, `order_permutation`, `order_respects_priority`, `order_deterministic`, `order_total`, `stalled_needs_window`,
`stalled_constant`, `reached_target_removes`, `progress_bounds`. Also `verdictOf_unmeasured` and `progress_reached_iff` (the links from readings to the verdicts and the progress), `isort_perm` and `isort_sorted`.

Not proved: that a provider's reading is true; which goal is worth building (a model's judgment); the choice of window or priorities (the owner's data). -/
namespace LungSpec.Health

/-! ## The scorecard's types (local copies; see the header) -/

/-- Which way is better for a metric. -/
inductive Direction where
  | higher
  | lower
  deriving DecidableEq, Repr

/-- A measured value of a metric. -/
structure Reading where
  /-- The metric's name. -/
  metric : String
  /-- Its measured value. -/
  value : Nat
  deriving DecidableEq, Repr

/-- A metric's floor: the worst value ever allowed again, and which way is better. -/
structure Floor where
  /-- The metric's name. -/
  metric : String
  /-- Which way is better. -/
  direction : Direction
  /-- The floor's value. -/
  value : Nat
  deriving DecidableEq, Repr

/-- What one floor says of the readings: held, regressed past it, or not measured at all. -/
inductive Verdict where
  | held (metric : String)
  | regressed (metric : String)
  | unmeasured (metric : String)
  deriving DecidableEq, Repr

/-- One recorded change of a metric's floor, oldest first in a history. -/
structure Entry where
  /-- The metric's name. -/
  metric : String
  /-- When, in seconds. -/
  «at» : Nat
  /-- The floor before. -/
  before : Nat
  /-- The floor after. -/
  after : Nat
  deriving DecidableEq, Repr

/-- One goal of a project: a metric, its weight (the owner's data, lower first) and its target, if it has one. -/
structure Goal where
  /-- Its id. -/
  id : String
  /-- The metric it is about. -/
  metric : String
  /-- Its priority: lower is worked on first. -/
  priority : Nat
  /-- Where the project wants the metric to be. -/
  target : Option Nat
  deriving DecidableEq, Repr

/-- Whether `now` has reached `target` (or holds a floor at `target`): at least it when higher is better, at most it when lower is. -/
def reached (d : Direction) (now target : Nat) : Bool :=
  match d with
  | .higher => decide (target ≤ now)
  | .lower => decide (now ≤ target)

/-- How far `x` is better than `y` in direction `d` (0 when it is not). -/
def ahead (d : Direction) (x y : Nat) : Nat :=
  match d with
  | .higher => x - y
  | .lower => y - x

/-! ## Health -/

/-- A floor read against the readings: the first reading of its metric, or `unmeasured` when there is none. -/
def verdictOf (rs : List Reading) (f : Floor) : Verdict :=
  match rs.find? (·.metric == f.metric) with
  | none => .unmeasured f.metric
  | some r => if reached f.direction r.value f.value then .held f.metric else .regressed f.metric

/-- Every floor's verdict. -/
def verdicts (fs : List Floor) (rs : List Reading) : List Verdict := fs.map (verdictOf rs)

/-- The metrics that regressed. -/
def regressedOf (vs : List Verdict) : List String :=
  vs.filterMap fun v => match v with | .regressed m => some m | _ => none

/-- The metrics nobody measured. -/
def unmeasuredOf (vs : List Verdict) : List String :=
  vs.filterMap fun v => match v with | .unmeasured m => some m | _ => none

/-- A project's health. -/
inductive Status where
  | regressed (metrics : List String)
  | unmeasured (metrics : List String)
  | healthy
  deriving DecidableEq, Repr

/-- The status of a list of verdicts: a regression dominates, then an unmeasured metric, else healthy. -/
def status (vs : List Verdict) : Status :=
  match regressedOf vs with
  | [] => match unmeasuredOf vs with
    | [] => .healthy
    | us => .unmeasured us
  | rs => .regressed rs

/-- **A regression dominates.** One regressed floor makes the status `regressed` (naming that metric), whatever else holds. -/
theorem status_regressed_dominates (vs : List Verdict) (m : String) (h : Verdict.regressed m ∈ vs) :
    ∃ ms, status vs = .regressed ms ∧ m ∈ ms := by
  have hm : m ∈ regressedOf vs := by
    unfold regressedOf
    exact List.mem_filterMap.mpr ⟨_, h, rfl⟩
  unfold status
  cases hr : regressedOf vs with
  | nil => rw [hr] at hm; cases hm
  | cons x xs => exact ⟨_, rfl, by rw [hr] at hm; exact hm⟩

/-- **Healthy exactly when every verdict is held.** -/
theorem status_healthy_iff (vs : List Verdict) : status vs = .healthy ↔ ∀ v ∈ vs, ∃ m, v = .held m := by
  have h1 : regressedOf vs = [] ↔ ∀ v ∈ vs, ∀ m, v ≠ .regressed m := by
    unfold regressedOf
    rw [List.filterMap_eq_nil_iff]
    constructor
    · intro h v hv m hvm
      have := h v hv
      subst hvm
      simp at this
    · intro h v hv
      cases v with
      | held m => rfl
      | regressed m => exact absurd rfl (h _ hv m)
      | unmeasured m => rfl
  have h2 : unmeasuredOf vs = [] ↔ ∀ v ∈ vs, ∀ m, v ≠ .unmeasured m := by
    unfold unmeasuredOf
    rw [List.filterMap_eq_nil_iff]
    constructor
    · intro h v hv m hvm
      have := h v hv
      subst hvm
      simp at this
    · intro h v hv
      cases v with
      | held m => rfl
      | regressed m => rfl
      | unmeasured m => exact absurd rfl (h _ hv m)
  have h3 : status vs = .healthy ↔ regressedOf vs = [] ∧ unmeasuredOf vs = [] := by
    unfold status
    cases hr : regressedOf vs with
    | nil =>
      cases hu : unmeasuredOf vs with
      | nil => simp
      | cons u us => simp
    | cons r rs => simp
  rw [h3, h1, h2]
  constructor
  · rintro ⟨a, b⟩ v hv
    cases v with
    | held m => exact ⟨m, rfl⟩
    | regressed m => exact absurd rfl (a _ hv m)
    | unmeasured m => exact absurd rfl (b _ hv m)
  · intro h
    refine ⟨fun v hv m hvm => ?_, fun v hv m hvm => ?_⟩
    · obtain ⟨k, hk⟩ := h v hv
      rw [hk] at hvm; cases hvm
    · obtain ⟨k, hk⟩ := h v hv
      rw [hk] at hvm; cases hvm

/-- A metric with no reading reads as `unmeasured`. -/
theorem verdictOf_unmeasured (rs : List Reading) (f : Floor) (h : ∀ r ∈ rs, r.metric ≠ f.metric) :
    verdictOf rs f = .unmeasured f.metric := by
  have : rs.find? (·.metric == f.metric) = none := by
    rw [List.find?_eq_none]
    intro r hr
    simpa using h r hr
  simp [verdictOf, this]

/-- **A metric with no reading is never healthy.** If a floor's metric has no reading, the project's status is not `healthy` (it is `regressed` if something else regressed, else `unmeasured`). -/
theorem status_unmeasured_fails_closed (fs : List Floor) (rs : List Reading) (f : Floor) (hf : f ∈ fs)
    (h : ∀ r ∈ rs, r.metric ≠ f.metric) : status (verdicts fs rs) ≠ .healthy := by
  intro hh
  have hmem : Verdict.unmeasured f.metric ∈ verdicts fs rs := by
    unfold verdicts
    exact List.mem_map.mpr ⟨f, hf, verdictOf_unmeasured rs f h⟩
  obtain ⟨m, hm⟩ := (status_healthy_iff _).mp hh _ hmem
  cases hm

/-- A scorecard for witnesses: `cover` (higher is better, floor 80), `warn` (lower is better, floor 5), `lat` (lower is better, floor 100). -/
def floors : List Floor := [⟨"cover", .higher, 80⟩, ⟨"warn", .lower, 5⟩, ⟨"lat", .lower, 100⟩]

example : status (verdicts floors [⟨"cover", 90⟩, ⟨"warn", 5⟩, ⟨"lat", 100⟩]) = .healthy := by decide +kernel
example : status (verdicts floors [⟨"cover", 79⟩, ⟨"warn", 5⟩, ⟨"lat", 100⟩]) = .regressed ["cover"] := by decide +kernel
example : status (verdicts floors [⟨"cover", 90⟩, ⟨"warn", 6⟩, ⟨"lat", 101⟩]) = .regressed ["warn", "lat"] := by decide +kernel
example : status (verdicts floors [⟨"cover", 90⟩, ⟨"warn", 5⟩]) = .unmeasured ["lat"] := by decide +kernel
/-- A regression dominates an unmeasured metric too. -/
example : status (verdicts floors [⟨"cover", 70⟩]) = .regressed ["cover"] := by decide +kernel
example : status [] = .healthy := by decide +kernel
/-- The hypotheses of the three theorems can hold. -/
example : Verdict.regressed "cover" ∈ verdicts floors [⟨"cover", 70⟩, ⟨"warn", 1⟩, ⟨"lat", 1⟩] := by decide +kernel
example : ∃ ms, status (verdicts floors [⟨"cover", 70⟩]) = .regressed ms ∧ "cover" ∈ ms :=
  status_regressed_dominates _ "cover" (by decide +kernel)
example : ∀ v ∈ verdicts floors [⟨"cover", 90⟩, ⟨"warn", 5⟩, ⟨"lat", 100⟩], ∃ m, v = .held m :=
  (status_healthy_iff _).mp (by decide +kernel)
example : status (verdicts floors [⟨"cover", 90⟩, ⟨"warn", 5⟩]) ≠ .healthy :=
  status_unmeasured_fails_closed floors _ ⟨"lat", .lower, 100⟩ (by decide +kernel) (by decide +kernel)

/-! ## Stalled -/

/-- The `after` values of a metric's history entries, oldest first. -/
def values (h : List Entry) (metric : String) : List Nat :=
  (h.filter (·.metric == metric)).map (·.after)

/-- The last `window` values of a metric's history. -/
def lastValues (window : Nat) (h : List Entry) (metric : String) : List Nat :=
  let xs := values h metric
  xs.drop (xs.length - window)

/-- Whether all the values of a list are equal. -/
def constant : List Nat → Bool
  | [] => true
  | x :: r => r.all (· == x)

/-- **Stalled**: the metric's last `window` history entries all have the same `after`. The window is the charter's data. Fewer entries than the window is not stalled, and neither is a window of 0 (it observes nothing). -/
def stalled (window : Nat) (h : List Entry) (metric : String) : Bool :=
  decide (0 < window) && decide (window ≤ (values h metric).length) && constant (lastValues window h metric)

/-- **Fewer entries than the window is never stalled.** -/
theorem stalled_needs_window (window : Nat) (h : List Entry) (metric : String)
    (hl : (values h metric).length < window) : stalled window h metric = false := by
  have : ¬ window ≤ (values h metric).length := by omega
  simp [stalled, this]

theorem constant_eq (xs : List Nat) (h : constant xs = true) : ∃ v, xs = List.replicate xs.length v ∨ xs = [] := by
  cases xs with
  | nil => exact ⟨0, Or.inr rfl⟩
  | cons x r =>
    refine ⟨x, Or.inl ?_⟩
    simp only [constant, List.all_eq_true, beq_iff_eq] at h
    simp only [List.length_cons, List.replicate_succ, List.cons.injEq, true_and]
    apply List.eq_replicate_iff.mpr
    exact ⟨rfl, fun b hb => h b hb⟩

/-- **A stall is a constant run.** If the metric is stalled, the window is positive and its last `window` values are one value repeated. -/
theorem stalled_constant (window : Nat) (h : List Entry) (metric : String) (hs : stalled window h metric = true) :
    0 < window ∧ ∃ v, lastValues window h metric = List.replicate window v := by
  simp only [stalled, Bool.and_eq_true, decide_eq_true_eq] at hs
  obtain ⟨⟨hw, hle⟩, hc⟩ := hs
  refine ⟨hw, ?_⟩
  obtain ⟨v, hv⟩ := constant_eq _ hc
  have hlen : (lastValues window h metric).length = window := by
    simp only [lastValues, List.length_drop]
    omega
  rcases hv with hv | hv
  · exact ⟨v, by rw [hlen] at hv; exact hv⟩
  · rw [hv] at hlen; simp at hlen; omega

/-- A history for witnesses: `cover` banked 3 times to the same floor, `warn` changing. -/
def hist : List Entry :=
  [⟨"cover", 1, 70, 80⟩, ⟨"warn", 2, 9, 7⟩, ⟨"cover", 3, 80, 80⟩, ⟨"warn", 4, 7, 5⟩, ⟨"cover", 5, 80, 80⟩]

example : stalled 3 hist "cover" = true := by decide +kernel
example : stalled 2 hist "cover" = true := by decide +kernel
example : stalled 2 hist "warn" = false := by decide +kernel
example : stalled 4 hist "cover" = false := by decide +kernel
example : stalled 0 hist "cover" = false := by decide +kernel
example : stalled 1 hist "none" = false := by decide +kernel
/-- The hypothesis of `stalled_needs_window` can hold, and `stalled_constant`'s conclusion on the witness. -/
example : (values hist "cover").length < 4 := by decide +kernel
example : stalled 4 hist "cover" = false := stalled_needs_window 4 hist "cover" (by decide +kernel)
example : 0 < 3 ∧ ∃ v, lastValues 3 hist "cover" = List.replicate 3 v := stalled_constant 3 hist "cover" (by decide +kernel)

/-! ## Progress -/

/-- How far a goal is. -/
structure Progress where
  /-- The goal's metric. -/
  metric : String
  /-- The way from the floor to the target, in thousandths (1000 once the target is reached, 0 when unmeasured or not past the floor). -/
  permille : Nat
  /-- Whether the target is reached. -/
  reached : Bool
  /-- Whether the metric's floor has stopped moving (`stalled`). -/
  stalled : Bool
  deriving DecidableEq, Repr

/-- The progress of one goal toward its target `t`. A metric with no reading, or with no floor (so no direction), is not reached and at 0. -/
def progressFor (window : Nat) (rs : List Reading) (fs : List Floor) (h : List Entry) (g : Goal) (t : Nat) : Progress :=
  let st := stalled window h g.metric
  match rs.find? (·.metric == g.metric), fs.find? (·.metric == g.metric) with
  | some r, some f =>
    if reached f.direction r.value t then ⟨g.metric, 1000, true, st⟩
    else ⟨g.metric, min 1000 (ahead f.direction r.value f.value * 1000 / ahead f.direction t f.value), false, st⟩
  | _, _ => ⟨g.metric, 0, false, st⟩

/-- One `Progress` per goal that has a target, in the goals' order. -/
def progressOf (window : Nat) (gs : List Goal) (rs : List Reading) (fs : List Floor) (h : List Entry) : List Progress :=
  gs.filterMap fun g => g.target.map (progressFor window rs fs h g)

/-- **Progress is in thousandths.** -/
theorem progress_bounds (window : Nat) (gs : List Goal) (rs : List Reading) (fs : List Floor) (h : List Entry)
    (p : Progress) (hp : p ∈ progressOf window gs rs fs h) : 0 ≤ p.permille ∧ p.permille ≤ 1000 := by
  refine ⟨Nat.zero_le _, ?_⟩
  unfold progressOf at hp
  obtain ⟨g, _, hg⟩ := List.mem_filterMap.mp hp
  obtain ⟨t, _, ht⟩ := Option.map_eq_some_iff.mp hg
  subst ht
  unfold progressFor
  dsimp only
  split
  · split
    · simp
    · exact Nat.min_le_left _ _
  · simp

/-- The target is reached exactly when the metric has a reading and a floor and the reading has reached it. -/
theorem progress_reached_iff (window : Nat) (rs : List Reading) (fs : List Floor) (h : List Entry) (g : Goal) (t : Nat) :
    (progressFor window rs fs h g t).reached = true ↔
      ∃ r f, rs.find? (·.metric == g.metric) = some r ∧ fs.find? (·.metric == g.metric) = some f ∧
        reached f.direction r.value t = true := by
  unfold progressFor
  dsimp only
  cases hr : rs.find? (·.metric == g.metric) with
  | none => simp
  | some r =>
    cases hf : fs.find? (·.metric == g.metric) with
    | none => simp
    | some f =>
      by_cases hx : reached f.direction r.value t = true <;> simp [hx]

/-- Goals for witnesses: `cover` to 95 (priority 2), `warn` to 0 (priority 1), `lat` to 50 (priority 1), `docs` with no target (priority 0). -/
def goals : List Goal :=
  [⟨"g1", "cover", 2, some 95⟩, ⟨"g2", "warn", 1, some 0⟩, ⟨"g3", "lat", 1, some 50⟩, ⟨"g4", "docs", 0, none⟩]

/-- The readings of the witness: coverage 90 of 95 (floor 80), warnings 0 (target reached), latency 80 of 50 (floor 100). -/
def readings : List Reading := [⟨"cover", 90⟩, ⟨"warn", 0⟩, ⟨"lat", 80⟩]

example : progressOf 2 goals readings floors hist =
    [⟨"cover", 666, false, true⟩, ⟨"warn", 1000, true, false⟩, ⟨"lat", 400, false, false⟩] := by decide +kernel
example : progressOf 2 goals [] floors hist =
    [⟨"cover", 0, false, true⟩, ⟨"warn", 0, false, false⟩, ⟨"lat", 0, false, false⟩] := by decide +kernel
example : ∀ p ∈ progressOf 2 goals readings floors hist, 0 ≤ p.permille ∧ p.permille ≤ 1000 :=
  fun p hp => progress_bounds 2 goals readings floors hist p hp
example : (progressFor 2 readings floors hist ⟨"g2", "warn", 1, some 0⟩ 0).reached = true :=
  (progress_reached_iff _ _ _ _ _ _).mpr ⟨⟨"warn", 0⟩, ⟨"warn", .lower, 5⟩, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-! ## Order -/

/-- The key a goal is ordered by: its priority, the distance still to go, and its metric name. -/
structure Row where
  /-- The goal's priority. -/
  prio : Nat
  /-- The distance still to go, in thousandths (`1000 - permille`). -/
  rem : Nat
  /-- The goal's metric. -/
  name : String
  deriving DecidableEq, Repr

/-- `a` comes no later than `b`: lower priority number first, then more distance left, then the name. A total order on rows (`rowLe_total`, `rowLe_trans`, `rowLe_antisymm`). -/
def rowLe (a b : Row) : Prop :=
  a.prio < b.prio ∨ (a.prio = b.prio ∧ (b.rem < a.rem ∨ (a.rem = b.rem ∧ a.name ≤ b.name)))

instance (a b : Row) : Decidable (rowLe a b) := by unfold rowLe; infer_instance

/-- **The order is total**: of any two keys, one comes no later than the other. -/
theorem order_total (a b : Row) : rowLe a b ∨ rowLe b a := by
  unfold rowLe
  rcases Nat.lt_trichotomy a.prio b.prio with h | h | h
  · exact Or.inl (Or.inl h)
  · rcases Nat.lt_trichotomy a.rem b.rem with h2 | h2 | h2
    · exact Or.inr (Or.inr ⟨h.symm, Or.inl h2⟩)
    · rcases Std.le_total (a := a.name) (b := b.name) with h3 | h3
      · exact Or.inl (Or.inr ⟨h, Or.inr ⟨h2, h3⟩⟩)
      · exact Or.inr (Or.inr ⟨h.symm, Or.inr ⟨h2.symm, h3⟩⟩)
    · exact Or.inl (Or.inr ⟨h, Or.inl h2⟩)
  · exact Or.inr (Or.inl h)

theorem rowLe_trans (a b c : Row) (h1 : rowLe a b) (h2 : rowLe b c) : rowLe a c := by
  unfold rowLe at *
  rcases h1 with h1 | ⟨e1, h1⟩ <;> rcases h2 with h2 | ⟨e2, h2⟩
  · exact Or.inl (by omega)
  · exact Or.inl (by omega)
  · exact Or.inl (by omega)
  · refine Or.inr ⟨by omega, ?_⟩
    rcases h1 with h1 | ⟨f1, n1⟩ <;> rcases h2 with h2 | ⟨f2, n2⟩
    · exact Or.inl (by omega)
    · exact Or.inl (by omega)
    · exact Or.inl (by omega)
    · exact Or.inr ⟨by omega, Std.le_trans n1 n2⟩

theorem rowLe_antisymm (a b : Row) (h1 : rowLe a b) (h2 : rowLe b a) : a = b := by
  unfold rowLe at *
  rcases h1 with h1 | ⟨e1, h1⟩
  · rcases h2 with h2 | ⟨e2, _⟩ <;> omega
  · rcases h1 with h1 | ⟨f1, n1⟩
    · rcases h2 with h2 | ⟨e2, h2 | ⟨f2, _⟩⟩ <;> omega
    · rcases h2 with h2 | ⟨e2, h2 | ⟨f2, n2⟩⟩
      · omega
      · omega
      · cases a; cases b
        simp only at *
        have := Std.le_antisymm n1 n2
        subst this; subst e1; subst f1; rfl

/-- `rowLe` as a Boolean order, the shape the shared sort takes. -/
def rowLeB (a b : Row) : Bool := decide (rowLe a b)

theorem rowLeB_totalPre : SortCore.TotalPre rowLeB where
  trans a b c h1 h2 := by
    simp only [rowLeB, decide_eq_true_eq] at *
    exact rowLe_trans a b c h1 h2
  total a b := by
    simp only [rowLeB, Bool.or_eq_true, decide_eq_true_eq]
    exact order_total a b

/-- The sort of rows: the shared sort over core (`SortCore.sortBy`, `List.mergeSort`) by `rowLe`. -/
def isort : List Row → List Row := SortCore.sortBy rowLeB

/-- **The sort returns a permutation of its input.** -/
theorem isort_perm (l : List Row) : (isort l).Perm l := SortCore.sortBy_perm _ _

/-- **The sort returns a sorted list.** -/
theorem isort_sorted (l : List Row) : (isort l).Pairwise rowLe := by
  have h := SortCore.sortBy_sorted rowLeB_totalPre l
  refine List.Pairwise.imp ?_ h
  intro a b hab
  simpa [rowLeB] using hab

/-- The progress entry of a metric (the first one). -/
def lookup (ps : List Progress) (m : String) : Option Progress := ps.find? (·.metric == m)

/-- Whether a metric's goal is reached: its progress entry says so. No entry: not reached. -/
def isReached (ps : List Progress) (m : String) : Bool :=
  match lookup ps m with
  | some p => p.reached
  | none => false

/-- The distance still to go for a metric, in thousandths: `1000 - permille`, the whole 1000 when there is no entry. -/
def remaining (ps : List Progress) (m : String) : Nat :=
  match lookup ps m with
  | some p => 1000 - p.permille
  | none => 1000

/-- The key of a goal. -/
def rowOf (ps : List Progress) (g : Goal) : Row := ⟨g.priority, remaining ps g.metric, g.metric⟩

/-- The goals not yet reached. -/
def unreached (gs : List Goal) (ps : List Progress) : List Goal := gs.filter fun g => !isReached ps g.metric

/-- The unreached goals' keys, sorted: first to work on first. -/
def orderRows (gs : List Goal) (ps : List Progress) : List Row := isort ((unreached gs ps).map (rowOf ps))

/-- **The order**: the metrics of the goals not yet reached, by priority ascending, then distance still to go descending, then metric name. The steward's list of what to work on. -/
def order (gs : List Goal) (ps : List Progress) : List String := (orderRows gs ps).map (·.name)

/-- **The order is exactly the unreached goals, each once.** It is a permutation of the unreached goals' metrics. -/
theorem order_permutation (gs : List Goal) (ps : List Progress) :
    (order gs ps).Perm ((unreached gs ps).map (·.metric)) := by
  unfold order orderRows
  have h := ((isort_perm ((unreached gs ps).map (rowOf ps))).map (·.name))
  simpa [List.map_map, Function.comp_def, rowOf] using h

/-- **Lower priority number first.** Along the order, priorities never decrease: a goal of lower priority number is never after one of higher (among those not reached, which are the only ones listed). -/
theorem order_respects_priority (gs : List Goal) (ps : List Progress) :
    (orderRows gs ps).Pairwise (fun a b => a.prio ≤ b.prio) := by
  have h := isort_sorted ((unreached gs ps).map (rowOf ps))
  refine List.Pairwise.imp ?_ h
  intro a b hab
  unfold rowLe at hab
  omega

/-- **The order does not depend on the order the goals are given in.** -/
theorem order_deterministic (gs gs' : List Goal) (ps : List Progress) (hp : gs.Perm gs') : order gs ps = order gs' ps := by
  unfold order orderRows
  congr 1
  refine List.Perm.eq_of_pairwise (le := rowLe) (fun a b _ _ h1 h2 => rowLe_antisymm a b h1 h2)
    (isort_sorted _) (isort_sorted _) ?_
  refine (isort_perm _).trans (List.Perm.trans ?_ (isort_perm _).symm)
  unfold unreached
  exact (hp.filter _).map _

/-- **A goal whose target is reached is not in the order.** If a metric's progress entry says reached, the metric is absent from the order, whatever the goals. -/
theorem reached_target_removes (gs : List Goal) (ps : List Progress) (m : String) (p : Progress)
    (hl : lookup ps m = some p) (hr : p.reached = true) : m ∉ order gs ps := by
  intro hm
  have h1 := (order_permutation gs ps).mem_iff.mp hm
  obtain ⟨g, hg, hgm⟩ := List.mem_map.mp h1
  have hg' := (List.mem_filter.mp hg).2
  simp only [isReached, hgm, hl, hr] at hg'
  cases hg'

/-! ### Witnesses -/

/-- The witness's progress: `warn` reached, `cover` and `lat` open; `docs` has no target, so no entry. -/
def prog : List Progress := progressOf 2 goals readings floors hist

/-- The order of concrete goals, from their keys (`decide` cannot unfold the shared sort, which is well-founded; `simp` runs it). -/
theorem order_of_rows (gs : List Goal) (ps : List Progress) (rows : List Row) (h : (unreached gs ps).map (rowOf ps) = rows) :
    order gs ps = (isort rows).map (·.name) := by
  unfold order orderRows; rw [h]

example : order goals prog = ["docs", "lat", "cover"] := by
  rw [order_of_rows _ _ [⟨2, 1000 - 666, "cover"⟩, ⟨1, 600, "lat"⟩, ⟨0, 1000, "docs"⟩] (by decide +kernel)]
  simp [isort, SortCore.sortBy, List.mergeSort, rowLeB, rowLe]
example : order goals [] = ["docs", "lat", "warn", "cover"] := by
  rw [order_of_rows _ _ [⟨2, 1000, "cover"⟩, ⟨1, 1000, "warn"⟩, ⟨1, 1000, "lat"⟩, ⟨0, 1000, "docs"⟩] (by decide +kernel)]
  simp [isort, SortCore.sortBy, List.mergeSort, rowLeB, rowLe]
example : order [] prog = [] := by decide +kernel
example : order (goals.reverse) prog = order goals prog := by
  rw [order_of_rows _ _ [⟨0, 1000, "docs"⟩, ⟨1, 600, "lat"⟩, ⟨2, 1000 - 666, "cover"⟩] (by decide +kernel),
    order_of_rows _ _ [⟨2, 1000 - 666, "cover"⟩, ⟨1, 600, "lat"⟩, ⟨0, 1000, "docs"⟩] (by decide +kernel)]
  simp [isort, SortCore.sortBy, List.mergeSort, rowLeB, rowLe]
/-- Non-vacuity of `order_deterministic`: a permutation exists. -/
example : order (goals.reverse) prog = order goals prog := order_deterministic _ _ _ (List.reverse_perm _)
/-- Ties: same priority, the larger distance first, then the name. -/
example : order [⟨"a", "x", 1, some 1⟩, ⟨"b", "y", 1, some 1⟩, ⟨"c", "z", 1, some 1⟩]
    [⟨"x", 500, false, false⟩, ⟨"y", 100, false, false⟩, ⟨"z", 100, false, false⟩] = ["y", "z", "x"] := by
  rw [order_of_rows _ _ [⟨1, 500, "x"⟩, ⟨1, 900, "y"⟩, ⟨1, 900, "z"⟩] (by decide +kernel)]
  simp [isort, SortCore.sortBy, List.mergeSort, rowLeB, rowLe]
/-- `order_permutation` on the witness: the unreached goals' metrics. -/
example : (unreached goals prog).map (·.metric) = ["cover", "lat", "docs"] := by decide +kernel
example : (order goals prog).Perm ((unreached goals prog).map (·.metric)) := order_permutation _ _
/-- `order_respects_priority`: priorities 0, 1, 2 in order. -/
example : (orderRows goals prog).map (·.prio) = [0, 1, 2] := by
  unfold orderRows
  rw [show (unreached goals prog).map (rowOf prog) = [⟨2, 1000 - 666, "cover"⟩, ⟨1, 600, "lat"⟩, ⟨0, 1000, "docs"⟩] by decide +kernel]
  simp [isort, SortCore.sortBy, List.mergeSort, rowLeB, rowLe]
example : (orderRows goals prog).Pairwise (fun a b => a.prio ≤ b.prio) := order_respects_priority _ _
/-- `reached_target_removes`: `warn` is reached (`lookup` finds its entry) and is absent. -/
example : lookup prog "warn" = some ⟨"warn", 1000, true, false⟩ := by decide +kernel
example : "warn" ∉ order goals prog :=
  reached_target_removes _ _ "warn" ⟨"warn", 1000, true, false⟩ (by decide +kernel) rfl
/-- `order_total`, on two keys. -/
example : rowLe ⟨1, 5, "a"⟩ ⟨1, 5, "b"⟩ ∨ rowLe ⟨1, 5, "b"⟩ ⟨1, 5, "a"⟩ := order_total _ _
example : isort [⟨2, 0, "a"⟩, ⟨1, 0, "b"⟩, ⟨1, 9, "c"⟩] = [⟨1, 9, "c"⟩, ⟨1, 0, "b"⟩, ⟨2, 0, "a"⟩] := by
  simp [isort, SortCore.sortBy, List.mergeSort, rowLeB, rowLe]

end LungSpec.Health
