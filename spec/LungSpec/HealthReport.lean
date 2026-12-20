import LungSpec.Flow
import LungSpec.FleetProject
/-! # LungSpec.HealthReport: the fleet's health as proved functions over outcome rows (decisions 0070 V1-V9, 0054; `lung-queue health`)

The report the owner computed by hand over the outcome table, as a specification. `report w rows` takes the pool's finished rows and a WINDOW (a start and a length in seconds: time is an input, never read here) and returns ONE typed record. Exact integer
arithmetic: shares in integer MILLIONTHS (`share n d`), money in pico-dollars, time in whole seconds. A figure that needs a denominator that is zero is `none` (never a division by zero, never a made-up 0).

* THE ROWS in the window (`inWin`: `start ≤ tick < start + len`, the half-open window) are partitioned by how they ended: `landed`, `blocked`, `cancelled`, `findings` (`report_partition`; `FleetProject.Fate`). Nothing else is counted.
* LANDED PER DAY: one count per whole or partial day of the window (`buckets`), the day of a row being `(tick - start) / 86400`; the days add up to the landed count (`landedPerDay_sum`).
* WALL TIME: the median and the p90 of the wall seconds of the LANDED rows that reported one, by `Flow.quantile` (an order statistic of the ascending sort at index `min (n-1) (⌊q·n/1000⌋)`: the nearest-rank rule in its upper form, 0-based). Proved: it is one of the values (`quantile_mem`, from `Flow`),
  and at least the stated share of the values is at or below it (`quantile_share`: `q·n ≤ 1000·#{x ≤ quantile}` for `q ≤ 1000`). No value, no quantile (`none`).
* FIRST-TRY SHARE: landed rows whose `rounds` is 1 over landed rows that reported `rounds`. CALLS and COST: the sums of what rows reported. CACHE SHARE: the cached tokens over the prompt tokens, over the rows that reported both.
* BY HOST, BY PROJECT: one `Group` per distinct key, in key order, each with its counts (`groups_cover`, `groups_keys_nodup`, `groupOf_split`: a row is in the group of its key, once, and a group's three counts add up to its rows).
* THE NOT-LANDED KINDS (`kinds`): the blocked rows grouped by their kind, with their count and their cost (`spentPico`). Cancelled rows are counted in `cancelled` and are not a kind of failure.
* BUSY WORKERS: the sum of the wall seconds of the window's rows over the window's length, in millionths of a worker (`busyMicro`). Against `Flow` (Little's law, `little_identity`): a row is a visit `[tick - wall, tick)`, and when every wall fits before its tick the area under the number in the system IS the wall sum (`busy_area`); the figure is its floor division (`busy_bounds`).
* FAILURE SHARE: blocked over landed plus blocked, cancelled excluded (`failure_eq`, `failure_ignores_cancelled`).
* AN EMPTY WINDOW (`report_nil`): the stated empty report, every count 0, every share and quantile `none`.

Proved each beside a witness; `incubating`: none. `LungSpec.HealthRun` is the program. -/
namespace LungSpec.HealthReport
open LungSpec.FleetProject

/-- Seconds in a day: the unit of the report's day buckets and of "busy workers". -/
def daySeconds : Nat := 86400

/-- A finished row, typed: when it finished (seconds), the host, the project (empty when the row names none), how it ended and the numbers its body reported (`none`: not reported, never 0). -/
structure Row where
  tick : Nat
  host : String
  project : String
  fate : Fate
  spentPico : Option Nat := none
  wallS : Option Nat := none
  rounds : Option Nat := none
  calls : Option Nat := none
  promptTokens : Option Nat := none
  cachedTokens : Option Nat := none
  deriving DecidableEq, Repr

/-- The window: from `start` for `len` seconds, half open. -/
structure Window where
  start : Nat
  len : Nat
  deriving DecidableEq, Repr

def inWin (w : Window) (r : Row) : Bool := decide (w.start ≤ r.tick ∧ r.tick < w.start + w.len)
def landed (r : Row) : Bool := match r.fate with | .landed _ => true | _ => false
def blocked (r : Row) : Bool := match r.fate with | .blocked _ => true | _ => false
def finding (r : Row) : Bool := match r.fate with | .finding => true | _ => false
def cancelled (r : Row) : Bool := match r.fate with | .cancelled => true | _ => false
/-- The kind of a blocked row (empty for any other: only used on blocked rows). -/
def kindOf (r : Row) : String := match r.fate with | .blocked k => k | _ => ""

/-- A share in integer millionths; no denominator, no share. -/
def share (n d : Nat) : Option Nat := if d = 0 then none else some (n * 1000000 / d)
/-- The sum of what rows reported. -/
def sumOf (f : Row → Option Nat) (rs : List Row) : Nat := (rs.filterMap f).sum
/-- A quantile of the values, or none when there is none. -/
def quantile? (h : List Nat) (q : Nat) : Option Nat := if h = [] then none else some (Flow.quantile h q)

theorem share_zero (n : Nat) : share n 0 = none := by simp [share]
theorem share_pos (n d : Nat) (h : d ≠ 0) : share n d = some (n * 1000000 / d) := by simp [share, h]
example : share 1 4 = some 250000 ∧ share 3 0 = none := by decide

theorem length_split (rs : List Row) : rs.length = rs.countP landed + rs.countP blocked + rs.countP cancelled + rs.countP finding := by
  induction rs with
  | nil => simp
  | cons r t ih =>
    simp only [List.length_cons, List.countP_cons, ih]
    cases h : r.fate <;> simp [landed, blocked, cancelled, finding, h] <;> omega

/-! ## The order statistic -/

theorem count_ge (s : List Nat) (hs : s.Pairwise (· ≤ ·)) : ∀ i (hi : i < s.length), i + 1 ≤ s.countP (fun x => decide (x ≤ s[i])) := by
  induction s with
  | nil => intro i hi; simp at hi
  | cons a t ih =>
    intro i hi
    rw [List.pairwise_cons] at hs
    cases i with
    | zero => simp
    | succ k =>
      have hk : k < t.length := by simpa using hi
      have h1 := ih hs.2 k hk
      have ha : a ≤ t[k] := hs.1 _ (List.getElem_mem hk)
      simp only [List.getElem_cons_succ, List.countP_cons, ha, decide_true, ite_true]
      omega

/-- **At least the stated share of the values is at or below the quantile**: `q/1000` of the `n` values (`q ≤ 1000`). The rule is `Flow.quantile`'s: the element at index `min (n-1) ⌊q·n/1000⌋` of the ascending sort. -/
theorem quantile_share (h : List Nat) (q : Nat) (hq : q ≤ 1000) (hne : h ≠ []) :
    q * h.length ≤ 1000 * h.countP (fun x => decide (x ≤ Flow.quantile h q)) := by
  have hl : 0 < (Flow.sortNat h).length := by rw [Flow.sortNat_length]; exact List.length_pos_iff.mpr hne
  have hn : (Flow.sortNat h).length = h.length := Flow.sortNat_length h
  obtain ⟨i, hi⟩ : ∃ i, i = min ((Flow.sortNat h).length - 1) (q * (Flow.sortNat h).length / 1000) := ⟨_, rfl⟩
  have hlt : i < (Flow.sortNat h).length := by omega
  have hqv : Flow.quantile h q = (Flow.sortNat h)[i] := by unfold Flow.quantile; rw [← hi, Flow.getD_lt _ _ hlt]
  have hc := count_ge _ (Flow.sortNat_sorted h) i hlt
  rw [hqv]
  rw [((Flow.sortNat_perm h).countP_eq _)] at hc
  rw [hn] at hi
  have hm : q * h.length ≤ 1000 * h.length := Nat.mul_le_mul_right h.length hq
  omega

/-- Non-vacuity: the hypotheses hold (a non-empty history, `q = 900`), and the p90 of four values leaves at least 90 % at or below it. -/
example : 900 * [50, 10, 90, 30].length ≤ 1000 * [50, 10, 90, 30].countP (fun x => decide (x ≤ Flow.quantile [50, 10, 90, 30] 900)) :=
  quantile_share _ 900 (by decide) (by simp)

theorem quantile?_mem (h : List Nat) (q v : Nat) (hv : quantile? h q = some v) : v ∈ h := by
  unfold quantile? at hv
  split at hv
  · simp at hv
  · simp at hv; subst hv; exact Flow.quantile_mem h q ‹_›
theorem quantile?_nil (q : Nat) : quantile? [] q = none := by simp [quantile?]
example : quantile? [50, 10, 90, 30] 900 = some 90 := by simp [quantile?, Flow.quantile_ex10]
example : quantile? [50, 10, 90, 30] 500 = some 50 := by simp [quantile?, Flow.quantile_ex10]

/-! ## Spend coverage (mission reconciliation 2.4.1)
The sum is a known subtotal. Missing spend is not a reported zero.
Coverage counts readable outcomes in the same window or group as the sum. -/

def priced (rs : List Row) : Nat := (rs.filterMap Row.spentPico).length

theorem unpriced_exact (rs : List Row) :
    rs.length - priced rs = rs.countP (fun r => r.spentPico.isNone) := by
  have h : rs.length = priced rs + rs.countP (fun r => r.spentPico.isNone) := by
    induction rs with
    | nil => rfl
    | cons r rs ih =>
      cases e : r.spentPico <;> simp [priced, e] at * <;> omega
  omega

theorem priced_le_rows (rs : List Row) : priced rs ≤ rs.length :=
  List.length_filterMap_le _ _

example : priced [{ tick := 0, host := "h", project := "p", fate := .finding, spentPico := some 0 },
    { tick := 0, host := "h", project := "p", fate := .finding }] = 1 := rfl

/-! ## Groups: by host, by project, by kind -/

/-- The figures of the rows of one key. -/
structure Group where
  key : String
  rows : Nat
  landed : Nat
  blocked : Nat
  cancelled : Nat
  findings : Nat
  spentPico : Nat
  pricedRows : Nat
  calls : Nat
  deriving DecidableEq, Repr

def groupOf (key : Row → String) (rs : List Row) (k : String) : Group :=
  let g := rs.filter fun r => key r == k
  { key := k, rows := g.length, landed := g.countP landed, blocked := g.countP blocked, cancelled := g.countP cancelled, findings := g.countP finding,
    spentPico := sumOf (·.spentPico) g, pricedRows := priced g, calls := sumOf (·.calls) g }

/-- The keys, each once, in key order. -/
def keysOf (key : Row → String) (rs : List Row) : List String := ((uniq (rs.map key)).mergeSort fun a b => decide (a ≤ b))

def groups (key : Row → String) (rs : List Row) : List Group := (keysOf key rs).map (groupOf key rs)

theorem keysOf_perm (key : Row → String) (rs : List Row) : (keysOf key rs).Perm (uniq (rs.map key)) := List.mergeSort_perm _ _

theorem groups_keys (key : Row → String) (rs : List Row) : (groups key rs).map (·.key) = keysOf key rs := by
  simp [groups, groupOf, Function.comp_def]

/-- A group per key, each key once. -/
theorem groups_keys_nodup (key : Row → String) (rs : List Row) : ((groups key rs).map (·.key)).Nodup := by
  rw [groups_keys]; exact (keysOf_perm key rs).nodup_iff.2 (uniq_nodup _)

/-- Every row is in the group of its key. -/
theorem groups_cover (key : Row → String) (rs : List Row) (r : Row) (h : r ∈ rs) : ∃ g ∈ groups key rs, g.key = key r := by
  refine ⟨groupOf key rs (key r), List.mem_map.2 ⟨key r, ?_, rfl⟩, rfl⟩
  exact (keysOf_perm key rs).mem_iff.2 ((mem_uniq _ _).2 (List.mem_map.2 ⟨r, h, rfl⟩))

/-- A group's three counts add up to its rows. -/
theorem groupOf_split (key : Row → String) (rs : List Row) (k : String) :
    (groupOf key rs k).rows = (groupOf key rs k).landed + (groupOf key rs k).blocked + (groupOf key rs k).cancelled + (groupOf key rs k).findings := length_split _

theorem groupOf_rows (key : Row → String) (rs : List Row) (k : String) : (groupOf key rs k).rows = rs.countP fun r => key r == k := by
  simp [groupOf, List.countP_eq_length_filter]

example : (groups Row.host []) = [] := by simp [groups, keysOf, uniq]

/-! ## Busy workers, against Flow -/

/-- A row as a visit of the system: it was in it for its wall seconds, up to its finish. -/
def visit (r : Row) (w : Nat) : Flow.Visit := ⟨r.tick - w, r.tick, Nat.sub_le _ _⟩
def visits (rs : List Row) : List Flow.Visit := rs.filterMap fun r => r.wallS.map (visit r)
def wallSum (rs : List Row) : Nat := sumOf (·.wallS) rs

/-- The average number of busy workers over the window, in millionths: wall seconds over the window's length (none for an empty window). -/
def busyMicro (w : Window) (rs : List Row) : Option Nat := if w.len = 0 then none else some (wallSum rs * 1000000 / w.len)

/-- When every wall fits before its row's finish, the time the visits spent is the wall sum. -/
theorem totalTime_visits (rs : List Row) (h : ∀ r ∈ rs, ∀ v, r.wallS = some v → v ≤ r.tick) : Flow.totalTime (visits rs) = wallSum rs := by
  induction rs with
  | nil => simp [visits, Flow.totalTime, wallSum, sumOf]
  | cons r t ih =>
    have iht := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    unfold visits wallSum sumOf at *
    cases hw : r.wallS with
    | none => simpa [List.filterMap_cons, hw] using iht
    | some v =>
      have hv := h r (List.mem_cons_self ..) v hw
      simp only [List.filterMap_cons, hw, Option.map_some, Flow.totalTime, List.map_cons, List.sum_cons] at *
      simp only [visit, Nat.sub_sub_self hv]
      omega

/-- **Little's law on the window**: the rows of the window are visits that have left by its end, and the area under the number of busy workers over the ticks before the window's end is exactly the wall sum. -/
theorem busy_area (w : Window) (rs : List Row) (hin : ∀ r ∈ rs, inWin w r = true) (h : ∀ r ∈ rs, ∀ v, r.wallS = some v → v ≤ r.tick) :
    Flow.area (visits rs) (w.start + w.len) = wallSum rs := by
  rw [← totalTime_visits rs h, ← Flow.little_identity]
  intro v hv
  obtain ⟨r, hr, hvr⟩ := List.mem_filterMap.1 hv
  obtain ⟨x, _, rfl⟩ := Option.map_eq_some_iff.1 hvr
  have := hin r hr
  simp [inWin, visit] at this ⊢
  omega

/-- The busy figure is the wall sum over the length, floored: `b · len ≤ wall · 10⁶ < (b + 1) · len`. -/
theorem busy_bounds (w : Window) (rs : List Row) (b : Nat) (h : busyMicro w rs = some b) :
    b * w.len ≤ wallSum rs * 1000000 ∧ wallSum rs * 1000000 < w.len * (b + 1) := by
  unfold busyMicro at h
  split at h
  · simp at h
  · simp at h; subst h
    exact ⟨Nat.div_mul_le_self _ _, Nat.lt_mul_div_succ _ (by omega)⟩

example : busyMicro ⟨0, 86400⟩ [{ tick := 100, host := "h", project := "p", fate := .cancelled, wallS := some 43200 }] = some 500000 := by decide
example : busyMicro ⟨0, 0⟩ [] = none := rfl

/-! ## The report -/

/-- Whole or partial days of the window. -/
def buckets (w : Window) : Nat := (w.len + daySeconds - 1) / daySeconds
def dayOf (w : Window) (r : Row) : Nat := (r.tick - w.start) / daySeconds
/-- Landed rows per day of the window, the first day first. -/
def perDay (w : Window) (rs : List Row) : List Nat := (List.range (buckets w)).map fun i => (rs.filter landed).countP fun r => dayOf w r == i

structure Report where
  window : Window
  rows : Nat
  landed : Nat
  blocked : Nat
  cancelled : Nat
  findings : Nat
  landedPerDay : List Nat
  wallP50 : Option Nat
  wallP90 : Option Nat
  firstTry : Option Nat
  calls : Nat
  spentPico : Nat
  pricedRows : Nat
  cacheShare : Option Nat
  busyMicro : Option Nat
  failure : Option Nat
  hosts : List Group
  projects : List Group
  notLanded : List Group
  deriving DecidableEq, Repr

def walls (rs : List Row) : List Nat := (rs.filter landed).filterMap (·.wallS)

/-- The health report of the rows that finished in the window. -/
def report (w : Window) (all : List Row) : Report :=
  let rs := all.filter (inWin w)
  let ls := rs.filter landed
  let tok := rs.filterMap fun r => match r.promptTokens, r.cachedTokens with | some p, some c => some (p, c) | _, _ => none
  let tried := ls.filterMap (·.rounds)
  { window := w, rows := rs.length, landed := rs.countP landed, blocked := rs.countP blocked, cancelled := rs.countP cancelled, findings := rs.countP finding,
    landedPerDay := perDay w rs, wallP50 := quantile? (walls rs) 500, wallP90 := quantile? (walls rs) 900,
    firstTry := share (tried.countP (· == 1)) tried.length, calls := sumOf (·.calls) rs, spentPico := sumOf (·.spentPico) rs, pricedRows := priced rs,
    cacheShare := share (tok.map (·.2)).sum (tok.map (·.1)).sum, busyMicro := busyMicro w rs,
    failure := share (rs.countP blocked) (rs.countP landed + rs.countP blocked),
    hosts := groups Row.host rs, projects := groups Row.project rs, notLanded := groups kindOf (rs.filter blocked) }

/-- Coverage and amount use exactly the same window, including findings and blocked work. -/
theorem report_spend (w : Window) (rs : List Row) :
    let r := report w rs
    let selected := rs.filter (inWin w)
    r.spentPico = (selected.filterMap Row.spentPico).sum ∧
      r.rows - r.pricedRows = selected.countP (fun row => row.spentPico.isNone) :=
  ⟨rfl, unpriced_exact _⟩

/-- **The counts partition the rows**: landed, blocked, cancelled and findings add up to the rows of the window. -/
theorem report_partition (w : Window) (rs : List Row) : let r := report w rs; r.rows = r.landed + r.blocked + r.cancelled + r.findings := length_split _

/-- The empty report of a window. -/
def empty (w : Window) : Report :=
  { window := w, rows := 0, landed := 0, blocked := 0, cancelled := 0, findings := 0, landedPerDay := (List.range (buckets w)).map fun _ => 0, wallP50 := none, wallP90 := none,
    firstTry := none, calls := 0, spentPico := 0, pricedRows := 0, cacheShare := none, busyMicro := busyMicro w [], failure := none, hosts := [], projects := [], notLanded := [] }

/-- **An empty window gives the stated empty report**: counts 0, every share and quantile `none`; no division by zero. -/
theorem report_nil (w : Window) : report w [] = empty w := by
  simp [report, empty, perDay, walls, quantile?, share, groups, keysOf, uniq, sumOf, priced]

/-- The same for rows that all fall outside the window. -/
theorem report_outside (w : Window) (rs : List Row) (h : ∀ r ∈ rs, inWin w r = false) : report w rs = empty w := by
  have : rs.filter (inWin w) = [] := List.filter_eq_nil_iff.2 (fun r hr => by simp [h r hr])
  have e := report_nil w
  simp only [report] at e ⊢
  rw [this]; simpa using e

/-- **The failure share's numerator and denominator are the stated sets**: blocked rows over landed plus blocked rows of the window. -/
theorem failure_eq (w : Window) (rs : List Row) :
    (report w rs).failure = share ((rs.filter (inWin w)).countP blocked) ((rs.filter (inWin w)).countP landed + (rs.filter (inWin w)).countP blocked) := rfl

/-- Cancelled rows are excluded: a cancelled row changes neither the numerator nor the denominator. -/
theorem failure_ignores_cancelled (w : Window) (rs : List Row) (c : Row) (hc : cancelled c = true) :
    (report w (c :: rs)).failure = (report w rs).failure := by
  simp only [report, List.filter_cons]
  split <;> simp [List.countP_cons]
  all_goals (cases h : c.fate <;> simp_all [landed, blocked, cancelled])

theorem countP_lt_succ {α : Type} (f : α → Nat) (n : Nat) (xs : List α) :
    xs.countP (fun x => decide (f x < n + 1)) = xs.countP (fun x => decide (f x < n)) + xs.countP (fun x => f x == n) := by
  induction xs with
  | nil => simp
  | cons x t ih =>
    simp only [List.countP_cons, ih]
    by_cases h1 : f x < n
    · have : f x ≠ n := by omega
      simp [h1, this, show f x < n + 1 by omega]; omega
    · by_cases h2 : f x = n
      · simp [h2]; omega
      · have : ¬ f x < n + 1 := by omega
        simp [h1, h2, this]

theorem sum_days {α : Type} (f : α → Nat) (xs : List α) (n : Nat) :
    ((List.range n).map fun i => xs.countP fun x => f x == i).sum = xs.countP fun x => decide (f x < n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, countP_lt_succ]; simp

/-- The days add up to the landed rows: a row in the window is in a day the window has. -/
theorem landedPerDay_sum (w : Window) (rs : List Row) : (report w rs).landedPerDay.sum = (report w rs).landed := by
  simp only [report, perDay]
  rw [sum_days (dayOf w), List.countP_eq_length_filter, List.countP_eq_length_filter]
  simp only [List.filter_filter]
  congr 1
  apply List.filter_congr
  intro r hr
  by_cases hi : inWin w r = true
  · simp only [inWin, decide_eq_true_eq] at hi
    have : dayOf w r < buckets w := by
      simp only [dayOf, buckets, daySeconds]
      rw [Nat.div_lt_iff_lt_mul (by omega)]
      omega
    simp [this, hi, inWin, Bool.and_comm]
  · simp [hi, Bool.and_comm]

/-- Non-vacuity: one landed row at the 100th second of a one-day window is one landed row on day 0. -/
example : (report ⟨0, 86400⟩ [{ tick := 100, host := "h", project := "p", fate := .landed none }]).landedPerDay = [1] := by decide

end LungSpec.HealthReport
