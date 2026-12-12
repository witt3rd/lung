import LungSpec.Pace
import LungSpec.SortCore
/-! # Flow: Little's law on a finite trace, saturating throughput, and a forecast as an interval from history

Decision 0059, principles 5 and 8 (a theory of stewardship). A steward, a dashboard and the scorecard read these functions instead of each writing its own arithmetic. Nothing here names a project, a host or a person.

**Part 1, Little's law as an identity.** A `Visit` is one item's stay in the system (`arrive ≤ depart`, whole ticks). `inSystem vs t` counts the visits with `arrive ≤ t < depart`; `totalTime vs` adds up the stays; `area vs horizon` adds `inSystem` over the ticks `t < horizon`. The discrete form of L = λW is an identity, not an estimate: when every visit has left by the horizon, the time all visits spent equals the area under the number in the system (`little_identity`). `avg_in_system_mul` states it without division: if the total time is `w` times the count (`w` is the average cycle time) the area is `w` times the count, and an average `l` in the system over the horizon (`l * horizon = area`) satisfies `l * horizon = w * count` (L times the horizon equals the count times W: L = λW with λ = count over horizon).

**Part 2, why a queue deeper than the capacity adds latency and no output.** `served queued capacity = min queued capacity` per tick. `served_saturates`: at or above the capacity it serves the capacity, and `served_flat`: two queues both at or above the capacity serve the same, so the depth beyond the capacity buys no output. `servedAfter` runs the queue for `t` ticks, first come first served: `servedAfter_eq` says it served `min queued (capacity * t)`, the first that many positions. `extra_queue_adds_wait`: the item at position `k` is still waiting after `t` ticks whenever `capacity * t ≤ k`, so it waits at least `k / capacity` ticks (stated without division); `served_by_tick`: it is served by tick `t` as soon as `k < capacity * t`, so the bound is tight. The link to `LungSpec.Pace`: `pace_feed_le_room` (the feed count never exceeds `freeSlots - queued`) and `pace_feed_fills_capacity` (a queue at or below the capacity stays at or below it after feeding): feeding to capacity, never beyond.

**Part 3, the forecast.** `quantile h q` is the q-permille order statistic of a history by the nearest-rank rule over `sortNat h`, `SortCore.sortBy` under `Nat.ble`, proved sorted (`sortNat_sorted`) and a permutation (`sortNat_perm`); the empty history gives 0 (`quantile_nil`), and a non-empty history gives one of its own values (`quantile_mem`). `forecast remaining capacity h qlo qhi` is `rounds = ceil (remaining / capacity)` times the quantiles: the interval `(rounds * quantile qlo, rounds * quantile qhi)` in the history's unit (`rounds_covers`: the rounds hold the remaining work). **The typed answer, chosen:** `Forecast` has `interval lo hi`, `noCapacity` (work remains and the capacity is 0) and `noHistory` (work remains, capacity is positive, and there is no history). A pair of numbers would have to make up a number for those two cases (0 would say "now", a big one would say "late") and a reader could not tell it from a measurement; a refusal says what is missing. With nothing remaining the answer is `interval 0 0` whatever the capacity and the history (`forecast_zero_remaining`).

The function BOUNDS what is computed from the history it is given. That the future resembles the history is an assumption, not a theorem: nothing here proves or checks it.

Theorems:
* Part 1: `little_identity`, `avg_in_system_mul`, `visitArea_eq`.
* Part 2: `served_saturates`, `served_flat`, `servedAfter_eq`, `extra_queue_adds_wait`, `served_by_tick`, `pace_feed_le_room`, `pace_feed_fills_capacity`.
* Part 3: `sortNat_perm`, `sortNat_sorted`, `quantile_nil`, `quantile_mem`, `quantile_mono`, `quantile_scales`, `forecast_zero_remaining`, `forecast_no_capacity`, `forecast_empty_history`, `forecast_interval_of`, `forecast_lo_le_hi`, `forecast_monotone_in_remaining`, `forecast_monotone_in_capacity`, `forecast_scales`.
Each has a witness (`witness_*`) over small literals. -/
namespace LungSpec.Flow

/-! ## Part 1: Little's law as an identity over a finite trace -/

/-- One item's stay in the system, in whole ticks: it is in the system at the ticks `t` with `arrive ≤ t < depart`. -/
structure Visit where
  arrive : Nat
  depart : Nat
  le : arrive ≤ depart

/-- How many visits are in the system at tick `t`. -/
def inSystem (vs : List Visit) (t : Nat) : Nat :=
  vs.countP (fun v => decide (v.arrive ≤ t ∧ t < v.depart))

/-- The time all visits spent: the sum of depart minus arrive. -/
def totalTime (vs : List Visit) : Nat :=
  (vs.map (fun v => v.depart - v.arrive)).sum

/-- The area under the number in the system over the ticks `t < horizon`. -/
def area (vs : List Visit) : Nat → Nat
  | 0 => 0
  | n + 1 => area vs n + inSystem vs n

/-- The area one visit alone adds over the ticks `t < horizon`. -/
def visitArea (v : Visit) : Nat → Nat
  | 0 => 0
  | n + 1 => visitArea v n + (if v.arrive ≤ n ∧ n < v.depart then 1 else 0)

theorem visitArea_min (v : Visit) (n : Nat) : visitArea v n = min v.depart n - min v.arrive n := by
  have hv := v.le
  induction n with
  | zero => simp [visitArea]
  | succ n ih =>
    simp only [visitArea, ih]
    split <;> omega

/-- A visit that has left by the horizon adds exactly its stay. -/
theorem visitArea_eq (v : Visit) (horizon : Nat) (h : v.depart ≤ horizon) :
    visitArea v horizon = v.depart - v.arrive := by
  have hv := v.le
  rw [visitArea_min]
  omega

theorem inSystem_cons (v : Visit) (vs : List Visit) (t : Nat) :
    inSystem (v :: vs) t = (if v.arrive ≤ t ∧ t < v.depart then 1 else 0) + inSystem vs t := by
  unfold inSystem
  rw [List.countP_cons]
  by_cases h : v.arrive ≤ t ∧ t < v.depart <;> simp [h] <;> omega

theorem area_nil (n : Nat) : area [] n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [area, ih, inSystem]

theorem area_cons (v : Visit) (vs : List Visit) (n : Nat) :
    area (v :: vs) n = visitArea v n + area vs n := by
  induction n with
  | zero => simp [area, visitArea]
  | succ n ih =>
    simp only [area, visitArea, inSystem_cons, ih]
    omega

/-- Little's law, discrete form (L = λW as an identity): when every visit has left by the horizon, the time all visits spent equals the area under the number in the system. -/
theorem little_identity (vs : List Visit) (horizon : Nat) (h : ∀ v ∈ vs, v.depart ≤ horizon) :
    totalTime vs = area vs horizon := by
  induction vs with
  | nil => simp [totalTime, area_nil]
  | cons v vs ih =>
    have hv : v.depart ≤ horizon := h v (List.mem_cons_self ..)
    have hvs : ∀ w ∈ vs, w.depart ≤ horizon := fun w hw => h w (List.mem_cons_of_mem _ hw)
    have := ih hvs
    rw [area_cons, visitArea_eq v horizon hv, ← this]
    simp [totalTime]

/-- The integer corollary, without division: if the average cycle time is `w` (the total time is `w` times the count), the area is `w` times the count. -/
theorem avg_in_system_mul (vs : List Visit) (horizon w : Nat) (h : ∀ v ∈ vs, v.depart ≤ horizon)
    (hw : totalTime vs = w * vs.length) : area vs horizon = w * vs.length := by
  rw [← little_identity vs horizon h]
  exact hw

/-! ## Part 2: a queue deeper than the capacity adds latency and no output -/

/-- What one tick serves: the queue, up to the capacity. -/
def served (queued capacity : Nat) : Nat := min queued capacity

/-- At or above the capacity, a tick serves the capacity. -/
theorem served_saturates (queued capacity : Nat) (h : capacity ≤ queued) : served queued capacity = capacity := by
  unfold served
  omega

/-- Two queues both at or above the capacity serve the same: the depth beyond the capacity buys no output. -/
theorem served_flat (q q' capacity : Nat) (h : capacity ≤ q) (h' : capacity ≤ q') : served q capacity = served q' capacity := by
  rw [served_saturates q capacity h, served_saturates q' capacity h']

/-- How many items (the first positions, first come first served) have been served after `t` ticks, with `capacity` served per tick. -/
def servedAfter (queued capacity : Nat) : Nat → Nat
  | 0 => 0
  | t + 1 => servedAfter queued capacity t + served (queued - servedAfter queued capacity t) capacity

theorem servedAfter_eq (queued capacity t : Nat) : servedAfter queued capacity t = min queued (capacity * t) := by
  induction t with
  | zero => simp [servedAfter]
  | succ t ih =>
    simp only [servedAfter, ih, served]
    rw [Nat.mul_succ]
    omega

/-- The output after `t` ticks does not depend on the queue's depth once it is at least `capacity * t`. -/
theorem servedAfter_flat (q q' capacity t : Nat) (h : capacity * t ≤ q) (h' : capacity * t ≤ q') :
    servedAfter q capacity t = servedAfter q' capacity t := by
  rw [servedAfter_eq, servedAfter_eq]
  omega

/-- First come first served, `capacity` per tick: the item at position `k` (the first is 0) is still waiting after `t` ticks whenever `capacity * t ≤ k`. So it waits at least the largest such `t`, which is `k / capacity`: stated without division. Every item put ahead of it pushes `k` up and the wait with it. -/
theorem extra_queue_adds_wait (queued capacity k t : Nat) (h : capacity * t ≤ k) :
    ¬ k < servedAfter queued capacity t := by
  rw [servedAfter_eq]
  omega

/-- The bound is tight: the item at position `k` in the queue is served by tick `t` as soon as `k < capacity * t`. -/
theorem served_by_tick (queued capacity k t : Nat) (hk : k < queued) (h : k < capacity * t) :
    k < servedAfter queued capacity t := by
  rw [servedAfter_eq]
  omega

/-- The link to `LungSpec.Pace`: the feed count never exceeds the room (`freeSlots - queued`). -/
theorem pace_feed_le_room (f : Pace.Facts) : (Pace.decide f).fed ≤ f.freeSlots - f.queued := by
  cases hd : Pace.decide f with
  | feed n => exact (Pace.decide_feed_bounded f n hd).2.2
  | plan => simp [Pace.Decision.fed]
  | quiet => simp [Pace.Decision.fed]

/-- Feeding fills the capacity and goes no further: a queue at or below the capacity stays at or below it after the feed. -/
theorem pace_feed_fills_capacity (f : Pace.Facts) (h : f.queued ≤ f.freeSlots) :
    f.queued + (Pace.decide f).fed ≤ f.freeSlots := by
  have := pace_feed_le_room f
  omega

/-! ## Part 3: the forecast, an interval from history -/

/-- Ascending sort: `SortCore.sortBy` (core's merge sort) under `Nat.ble`. -/
def sortNat (l : List Nat) : List Nat := SortCore.sortBy Nat.ble l

/-- The sort returns a permutation of its input. -/
theorem sortNat_perm (l : List Nat) : (sortNat l).Perm l := SortCore.sortBy_perm _ l

/-- The sort returns an ascending list. -/
theorem sortNat_sorted (l : List Nat) : (sortNat l).Pairwise (· ≤ ·) :=
  (SortCore.sortBy_sorted SortCore.ble_totalPre l).imp (fun h => Nat.ble_eq.mp h)

/-- The q-permille order statistic of a history: the element of the ascending sort at index `min (n - 1) (q * n / 1000)` (so 0 is the least, 1000 the greatest, 500 an upper median). The empty history gives 0: the total function says nothing there, and `forecast` refuses before it uses it. -/
def quantile (h : List Nat) (q : Nat) : Nat :=
  (sortNat h).getD (min ((sortNat h).length - 1) (q * (sortNat h).length / 1000)) 0

theorem quantile_nil (q : Nat) : quantile [] q = 0 := by
  simp [quantile, sortNat, SortCore.sortBy]

theorem getD_lt (s : List Nat) (i : Nat) (hi : i < s.length) : s.getD i 0 = s[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  rfl

theorem sortNat_length (h : List Nat) : (sortNat h).length = h.length := (sortNat_perm h).length_eq

/-- A quantile of a non-empty history is one of its own values. -/
theorem quantile_mem (h : List Nat) (q : Nat) (hne : h ≠ []) : quantile h q ∈ h := by
  have hl : 0 < (sortNat h).length := by
    rw [sortNat_length]
    exact List.length_pos_iff.mpr hne
  unfold quantile
  have hi : min ((sortNat h).length - 1) (q * (sortNat h).length / 1000) < (sortNat h).length := by omega
  rw [getD_lt _ _ hi]
  exact (sortNat_perm h).mem_iff.mp (List.getElem_mem hi)

theorem getD_mono (s : List Nat) (hs : s.Pairwise (· ≤ ·)) (i j : Nat) (hij : i ≤ j) (hj : j < s.length) :
    s.getD i 0 ≤ s.getD j 0 := by
  rcases Nat.eq_or_lt_of_le hij with rfl | hlt
  · exact Nat.le_refl _
  · have hi : i < s.length := Nat.lt_trans hlt hj
    rw [getD_lt _ _ hi, getD_lt _ _ hj]
    exact List.pairwise_iff_getElem.mp hs i j hi hj hlt

/-- A higher quantile is never smaller. -/
theorem quantile_mono (h : List Nat) (qlo qhi : Nat) (hq : qlo ≤ qhi) : quantile h qlo ≤ quantile h qhi := by
  unfold quantile
  by_cases hl : (sortNat h).length = 0
  · simp [List.length_eq_zero_iff.mp hl]
  · apply getD_mono _ (sortNat_sorted h)
    · have : qlo * (sortNat h).length / 1000 ≤ qhi * (sortNat h).length / 1000 :=
        Nat.div_le_div_right (Nat.mul_le_mul_right _ hq)
      omega
    · omega

theorem map_mul_sorted (k : Nat) (s : List Nat) (hs : s.Pairwise (· ≤ ·)) :
    (s.map (fun x => k * x)).Pairwise (· ≤ ·) := by
  rw [List.pairwise_map]
  exact hs.imp (fun hab => Nat.mul_le_mul_left k hab)

theorem sortNat_map_mul (k : Nat) (h : List Nat) : sortNat (h.map (fun x => k * x)) = (sortNat h).map (fun x => k * x) := by
  apply List.Perm.eq_of_pairwise (fun _ _ _ _ hab hba => Nat.le_antisymm hab hba)
  · exact sortNat_sorted _
  · exact map_mul_sorted k _ (sortNat_sorted h)
  · exact (sortNat_perm _).trans (List.Perm.map _ (sortNat_perm h)).symm

/-- Multiplying every observed value by `k` multiplies every quantile by `k` (a change of unit). -/
theorem quantile_scales (k : Nat) (h : List Nat) (q : Nat) : quantile (h.map (fun x => k * x)) q = k * quantile h q := by
  unfold quantile
  rw [sortNat_map_mul, List.length_map]
  generalize (sortNat h) = s
  generalize min (s.length - 1) (q * s.length / 1000) = i
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases s[i]? <;> simp

/-- What a forecast answers. A refusal says what is missing; it is never a made-up number. -/
inductive Forecast where
  /-- The forecast, in the history's unit: not earlier than `lo`, not later than `hi`, if the future resembles the history. -/
  | interval (lo hi : Nat)
  /-- Work remains and the capacity is 0: no forecast exists. -/
  | noCapacity
  /-- Work remains, the capacity is positive and there is no history: no forecast exists. -/
  | noHistory
  deriving Repr, DecidableEq

/-- Multiply an answer's numbers by `k` (a change of unit); a refusal stays a refusal. -/
def Forecast.scale (k : Nat) : Forecast → Forecast
  | .interval lo hi => .interval (k * lo) (k * hi)
  | .noCapacity => .noCapacity
  | .noHistory => .noHistory

/-- The rounds of `capacity` items each that the remaining work takes: `ceil (remaining / capacity)` (meaningful for a positive capacity). -/
def rounds (remaining capacity : Nat) : Nat := (remaining + capacity - 1) / capacity

theorem rounds_zero (capacity : Nat) (hc : 0 < capacity) : rounds 0 capacity = 0 := by
  unfold rounds
  exact Nat.div_eq_of_lt (by omega)

/-- The rounds hold the remaining work, and one round fewer would not. -/
theorem rounds_covers (remaining capacity : Nat) (hc : 0 < capacity) :
    remaining ≤ capacity * rounds remaining capacity ∧ capacity * rounds remaining capacity < remaining + capacity := by
  unfold rounds
  have h1 := Nat.div_add_mod (remaining + capacity - 1) capacity
  have h2 := Nat.mod_lt (remaining + capacity - 1) hc
  constructor <;> omega

theorem rounds_mono_remaining (r r' capacity : Nat) (h : r ≤ r') : rounds r capacity ≤ rounds r' capacity := by
  unfold rounds
  exact Nat.div_le_div_right (by omega)

theorem rounds_anti_capacity (r c c' : Nat) (hc : 0 < c) (hcc : c ≤ c') : rounds r c' ≤ rounds r c := by
  have hc' : 0 < c' := Nat.lt_of_lt_of_le hc hcc
  have h1 := (rounds_covers r c hc).1
  have h2 : r ≤ c' * rounds r c := Nat.le_trans h1 (Nat.mul_le_mul_right _ hcc)
  unfold rounds at *
  apply Nat.lt_succ_iff.mp
  apply (Nat.div_lt_iff_lt_mul hc').mpr
  rw [Nat.succ_mul]
  rw [Nat.mul_comm] at h2
  omega

/-- The forecast of the time to finish `remaining` items at `capacity` per round, from a history `h` of observed cycle times (one round's time): `rounds` times the `qlo` and `qhi` permille quantiles, in the history's unit. Nothing remaining is `interval 0 0` (it is now). Otherwise a capacity of 0 is `noCapacity` and an empty history is `noHistory`: a typed refusal, because any number would have to be invented and could not be told from a measurement.

It BOUNDS what is computed from the history it is given. That the future resembles the history is an assumption, not a theorem. -/
def forecast (remaining capacity : Nat) (h : List Nat) (qlo qhi : Nat) : Forecast :=
  if remaining = 0 then .interval 0 0
  else if capacity = 0 then .noCapacity
  else match h with
    | [] => .noHistory
    | _ :: _ => .interval (rounds remaining capacity * quantile h qlo) (rounds remaining capacity * quantile h qhi)

theorem forecast_zero_remaining (capacity : Nat) (h : List Nat) (qlo qhi : Nat) :
    forecast 0 capacity h qlo qhi = .interval 0 0 := by
  simp [forecast]

theorem forecast_no_capacity (remaining : Nat) (h : List Nat) (qlo qhi : Nat) (hr : 0 < remaining) :
    forecast remaining 0 h qlo qhi = .noCapacity := by
  simp [forecast, Nat.pos_iff_ne_zero.mp hr]

/-- No history, no forecast: the typed answer. -/
theorem forecast_empty_history (remaining capacity : Nat) (qlo qhi : Nat) (hr : 0 < remaining) (hc : 0 < capacity) :
    forecast remaining capacity [] qlo qhi = .noHistory := by
  simp [forecast, Nat.pos_iff_ne_zero.mp hr, Nat.pos_iff_ne_zero.mp hc]

/-- With a positive capacity and a non-empty history the answer is always the interval. -/
theorem forecast_interval_of (remaining capacity : Nat) (h : List Nat) (qlo qhi : Nat) (hc : 0 < capacity) (hh : h ≠ []) :
    forecast remaining capacity h qlo qhi
      = .interval (rounds remaining capacity * quantile h qlo) (rounds remaining capacity * quantile h qhi) := by
  unfold forecast
  by_cases hr : remaining = 0
  · subst hr
    simp [rounds_zero capacity hc]
  · have hc0 : capacity ≠ 0 := Nat.pos_iff_ne_zero.mp hc
    cases h with
    | nil => exact absurd rfl hh
    | cons a t => simp [hr, hc0]

/-- The interval is ordered: the low end is never above the high end. -/
theorem forecast_lo_le_hi (remaining capacity : Nat) (h : List Nat) (qlo qhi : Nat) (hq : qlo ≤ qhi)
    (lo hi : Nat) (hf : forecast remaining capacity h qlo qhi = .interval lo hi) : lo ≤ hi := by
  unfold forecast at hf
  split at hf
  · cases hf; exact Nat.le_refl _
  · split at hf
    · cases hf
    · split at hf
      · cases hf
      · cases hf
        exact Nat.mul_le_mul_left _ (quantile_mono _ _ _ hq)

/-- More work is never earlier. -/
theorem forecast_monotone_in_remaining (r r' capacity : Nat) (h : List Nat) (qlo qhi : Nat)
    (hc : 0 < capacity) (hh : h ≠ []) (hr : r ≤ r') (lo hi lo' hi' : Nat)
    (hf : forecast r capacity h qlo qhi = .interval lo hi)
    (hf' : forecast r' capacity h qlo qhi = .interval lo' hi') : lo ≤ lo' ∧ hi ≤ hi' := by
  rw [forecast_interval_of r capacity h qlo qhi hc hh] at hf
  rw [forecast_interval_of r' capacity h qlo qhi hc hh] at hf'
  cases hf
  cases hf'
  have := rounds_mono_remaining r r' capacity hr
  exact ⟨Nat.mul_le_mul_right _ this, Nat.mul_le_mul_right _ this⟩

/-- More capacity is never later. -/
theorem forecast_monotone_in_capacity (r c c' : Nat) (h : List Nat) (qlo qhi : Nat)
    (hc : 0 < c) (hcc : c ≤ c') (hh : h ≠ []) (lo hi lo' hi' : Nat)
    (hf : forecast r c h qlo qhi = .interval lo hi)
    (hf' : forecast r c' h qlo qhi = .interval lo' hi') : lo' ≤ lo ∧ hi' ≤ hi := by
  have hc' : 0 < c' := Nat.lt_of_lt_of_le hc hcc
  rw [forecast_interval_of r c h qlo qhi hc hh] at hf
  rw [forecast_interval_of r c' h qlo qhi hc' hh] at hf'
  cases hf
  cases hf'
  have := rounds_anti_capacity r c c' hc hcc
  exact ⟨Nat.mul_le_mul_right _ this, Nat.mul_le_mul_right _ this⟩

/-- Multiplying every observed cycle time by `k` multiplies the interval by `k` (a refusal stays a refusal). -/
theorem forecast_scales (k remaining capacity : Nat) (h : List Nat) (qlo qhi : Nat) :
    forecast remaining capacity (h.map (fun x => k * x)) qlo qhi = (forecast remaining capacity h qlo qhi).scale k := by
  unfold forecast
  by_cases hr : remaining = 0
  · simp [hr, Forecast.scale]
  · by_cases hc : capacity = 0
    · simp [hr, hc, Forecast.scale]
    · cases h with
      | nil => simp [hr, hc, Forecast.scale]
      | cons a t =>
        have e1 := quantile_scales k (a :: t) qlo
        have e2 := quantile_scales k (a :: t) qhi
        simp only [List.map_cons] at e1 e2
        simp only [hr, hc, ite_false, List.map_cons, Forecast.scale]
        rw [e1, e2]
        simp only [Forecast.interval.injEq]
        constructor <;> (rw [← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_comm (rounds _ _) k])

/-! ## Witnesses -/

/-- Three visits: ticks [0,3), [1,2), [2,5). -/
def vsEx : List Visit := [⟨0, 3, by decide⟩, ⟨1, 2, by decide⟩, ⟨2, 5, by decide⟩]

theorem witness_little_identity :
    (∀ v ∈ vsEx, v.depart ≤ 5) ∧ totalTime vsEx = 7 ∧ area vsEx 5 = 7 ∧ area vsEx 4 = 6 := by decide +kernel

theorem witness_avg_in_system_mul :
    (∀ v ∈ vsEx, v.depart ≤ 7) ∧ totalTime vsEx = 7 ∧ vsEx.length = 3 ∧ area vsEx 7 = 7 := by decide +kernel

theorem witness_served_saturates : served 9 4 = 4 ∧ served 4 4 = 4 ∧ served 2 4 = 2 := by decide +kernel

theorem witness_served_flat : served 5 4 = served 50 4 ∧ servedAfter 5 4 1 = servedAfter 50 4 1 := by decide +kernel

theorem witness_servedAfter : servedAfter 10 3 2 = 6 ∧ servedAfter 10 3 5 = 10 ∧ servedAfter 10 3 0 = 0 := by decide +kernel

/-- Position 7 with 3 per tick: still waiting after 2 ticks (3 * 2 ≤ 7), served by tick 3 (7 < 3 * 3). -/
theorem witness_extra_queue_adds_wait :
    3 * 2 ≤ 7 ∧ ¬ 7 < servedAfter 10 3 2 ∧ 7 < servedAfter 10 3 3 ∧ 7 < 3 * 3 ∧ 7 < 10 := by decide +kernel

theorem witness_pace_feed :
    (Pace.decide ⟨4, 1, 5⟩).fed = 3 ∧ 1 + (Pace.decide ⟨4, 1, 5⟩).fed ≤ 4 ∧ 1 ≤ 4 ∧
    (Pace.decide ⟨2, 2, 5⟩).fed = 0 := by decide +kernel

theorem witness_sort : sortNat [3, 1, 2, 1] = [1, 1, 2, 3] := by
  simp [sortNat, SortCore.sortBy, List.mergeSort]

theorem sort_ex : sortNat [5, 1, 9, 3] = [1, 3, 5, 9] := by simp [sortNat, SortCore.sortBy, List.mergeSort]

theorem sort_ex10 : sortNat [50, 10, 90, 30] = [10, 30, 50, 90] := by
  simp [sortNat, SortCore.sortBy, List.mergeSort]

theorem quantile_ex (q : Nat) : quantile [5, 1, 9, 3] q = [1, 3, 5, 9].getD (min 3 (q * 4 / 1000)) 0 := by
  simp [quantile, sort_ex]

theorem quantile_ex10 (q : Nat) : quantile [50, 10, 90, 30] q = [10, 30, 50, 90].getD (min 3 (q * 4 / 1000)) 0 := by
  simp [quantile, sort_ex10]

theorem witness_quantile :
    quantile [] 500 = 0 ∧ quantile [5, 1, 9, 3] 0 = 1 ∧ quantile [5, 1, 9, 3] 500 = 5 ∧ quantile [5, 1, 9, 3] 1000 = 9 := by
  simp [quantile_nil, quantile_ex]

theorem witness_quantile_mem : quantile [5, 1, 9, 3] 500 ∈ [5, 1, 9, 3] := quantile_mem _ _ (by simp)

theorem witness_quantile_mono : (0 : Nat) ≤ 500 ∧ quantile [5, 1, 9, 3] 0 ≤ quantile [5, 1, 9, 3] 500 :=
  ⟨by decide, quantile_mono _ _ _ (by decide)⟩

theorem witness_quantile_scales : quantile ([5, 1, 9, 3].map (fun x => 10 * x)) 500 = 10 * quantile [5, 1, 9, 3] 500 :=
  quantile_scales _ _ _

theorem witness_rounds : rounds 7 3 = 3 ∧ rounds 6 3 = 2 ∧ rounds 0 3 = 0 ∧ 7 ≤ 3 * rounds 7 3 ∧ 3 * rounds 7 3 < 7 + 3 := by
  simp [rounds]

theorem witness_forecast : forecast 7 3 [5, 1, 9, 3] 100 900 = .interval 3 27 := by simp [forecast, rounds, quantile_ex]

theorem witness_forecast_zero_remaining : forecast 0 0 [] 100 900 = .interval 0 0 ∧ forecast 0 3 [4] 100 900 = .interval 0 0 := by
  simp [forecast]

theorem witness_forecast_no_capacity : forecast 5 0 [4] 100 900 = .noCapacity := by simp [forecast]

theorem witness_forecast_empty_history : forecast 5 2 [] 100 900 = .noHistory := by simp [forecast]

theorem witness_forecast_lo_le_hi :
    (100 : Nat) ≤ 900 ∧ forecast 7 3 [5, 1, 9, 3] 100 900 = .interval 3 27 ∧ (3 : Nat) ≤ 27 := by simp [forecast, rounds, quantile_ex]

theorem witness_forecast_monotone_in_remaining :
    forecast 4 3 [5, 1, 9, 3] 100 900 = .interval 2 18 ∧ forecast 7 3 [5, 1, 9, 3] 100 900 = .interval 3 27 ∧
    (2 : Nat) ≤ 3 ∧ (18 : Nat) ≤ 27 ∧ (4 : Nat) ≤ 7 := by simp [forecast, rounds, quantile_ex]

theorem witness_forecast_monotone_in_capacity :
    forecast 7 3 [5, 1, 9, 3] 100 900 = .interval 3 27 ∧ forecast 7 4 [5, 1, 9, 3] 100 900 = .interval 2 18 ∧
    (2 : Nat) ≤ 3 ∧ (18 : Nat) ≤ 27 ∧ (3 : Nat) ≤ 4 := by simp [forecast, rounds, quantile_ex]

theorem witness_forecast_scales :
    forecast 7 3 ([5, 1, 9, 3].map (fun x => 10 * x)) 100 900 = .interval 30 270 := by simp [forecast, rounds, quantile_ex10]

/-- Concrete non-vacuity: `visitArea_eq` on a visit that leaves by horizon 5. -/
theorem witness_visitArea_eq :
    (⟨0, 3, by decide⟩ : Visit).depart ≤ 5 ∧ visitArea ⟨0, 3, by decide⟩ 5 = 3 - 0 := by decide +kernel

/-- Concrete non-vacuity: `avg_in_system_mul` with `totalTime vs = w * vs.length` (`4 = 2 * 2`). -/
theorem witness_avg_in_system_mul_exact :
    let vs : List Visit := [⟨0, 2, by decide⟩, ⟨1, 3, by decide⟩]
    (∀ v ∈ vs, v.depart ≤ 5) ∧ totalTime vs = 2 * vs.length ∧ area vs 5 = 2 * vs.length := by decide +kernel

/-- Concrete non-vacuity: `getD_lt` at index 1 of `[1, 3, 5, 9]`. -/
theorem witness_getD_lt :
    (1 : Nat) < [1, 3, 5, 9].length ∧ [1, 3, 5, 9].getD 1 0 = [1, 3, 5, 9][1] := ⟨by decide, rfl⟩

/-- Concrete non-vacuity: `getD_mono` on sorted `[1, 3, 5, 9]` at indices 0 ≤ 2. -/
theorem witness_getD_mono :
    [1, 3, 5, 9].Pairwise (· ≤ ·) ∧ (0 : Nat) ≤ 2 ∧ 2 < [1, 3, 5, 9].length ∧
      [1, 3, 5, 9].getD 0 0 ≤ [1, 3, 5, 9].getD 2 0 := ⟨by decide, by decide, by decide, by decide⟩

/-- Concrete non-vacuity: `map_mul_sorted` scaling `[1, 3, 5, 9]` by 10. -/
theorem witness_map_mul_sorted :
    [1, 3, 5, 9].Pairwise (· ≤ ·) ∧ ([1, 3, 5, 9].map (fun x => 10 * x)).Pairwise (· ≤ ·) :=
  ⟨by decide, by decide⟩

/-- Concrete non-vacuity: `rounds_mono_remaining` for `4 ≤ 7` at capacity 3. -/
theorem witness_rounds_mono_remaining : (4 : Nat) ≤ 7 ∧ rounds 4 3 ≤ rounds 7 3 :=
  ⟨by decide, by decide⟩

/-- Concrete non-vacuity: `rounds_anti_capacity` for `0 < 3 ≤ 4` with 7 remaining. -/
theorem witness_rounds_anti_capacity : (0 : Nat) < 3 ∧ 3 ≤ 4 ∧ rounds 7 4 ≤ rounds 7 3 :=
  ⟨by decide, by decide, by decide⟩

/-- Concrete non-vacuity: `servedAfter_flat` when `4 * 1 ≤ 5` and `4 * 1 ≤ 50`. -/
theorem witness_servedAfter_flat :
    4 * 1 ≤ 5 ∧ 4 * 1 ≤ 50 ∧ servedAfter 5 4 1 = servedAfter 50 4 1 := by decide +kernel

/-- Concrete non-vacuity: `forecast_interval_of` with `0 < 3` and non-empty `[5, 1, 9, 3]`. -/
theorem witness_forecast_interval_of :
    (0 : Nat) < 3 ∧ ([5, 1, 9, 3] : List Nat) ≠ [] ∧
    forecast 7 3 [5, 1, 9, 3] 100 900 = .interval (rounds 7 3 * quantile [5, 1, 9, 3] 100) (rounds 7 3 * quantile [5, 1, 9, 3] 900) := by
  simp [forecast, rounds, quantile_ex]

end LungSpec.Flow
