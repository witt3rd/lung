import LeanJson.Compat
import LungSpec.SortCore
import LungSpec.PlanState
/-! # LungSpec.GoalsProjection: formal model of goal priorities, steering transitions, and allocation rollups

Pure specification of the "Why" projection:
* `GoalEntry`, `GoalAllocation`, `GoalActivity`, `GoalCommand`, `GoalRefusal`
* `orderGoals`: deterministic ordering by `(priority, slug)` via `SortCore.sortBy`
* `applyCommand`: total steering transition for `upsert`, `reorder`, and `delete`
* `rollupAllocation`: exact `Nat` aggregation of active workers, queued items, and pico-dollar spend per goal

Proved theorems (each with a non-vacuity witness):
* `delete_refused_with_active_initiatives`
* `reorder_preserves_goal_set`
* `rollup_spend_exact`
* `upsert_rejects_empty_slug_or_title`

Nothing here names a project, host, person, or vendor; everything is data. -/
namespace LungSpec.GoalsProjection

open LeanJson.Compat
open LungSpec.SortCore
open LungSpec.PlanState

/-- A goal entry in the "Why" projection. -/
structure GoalEntry where
  id : String
  project : String
  slug : String
  title : String
  metric : String
  horizon : String
  priority : Nat
  deriving DecidableEq, Repr

/-- Exact-integer resource and spend allocation rolled up to a goal (pico-dollars, never floats). -/
structure GoalAllocation where
  activeWorkers : Nat
  queuedItems : Nat
  spend24hPico : Nat
  spend7dPico : Nat
  deriving DecidableEq, Repr

/-- Per-initiative/item activity row attributed to a goal for allocation rollup. -/
structure GoalActivity where
  goalId : String
  activeWorkers : Nat
  queuedItems : Nat
  spend24hPico : Nat
  spend7dPico : Nat
  deriving DecidableEq, Repr

/-- Steering commands on goals. -/
inductive GoalCommand where
  | upsert (entry : GoalEntry)
  | reorder (goalId : String) (priority : Nat)
  | delete (goalId : String)
  deriving DecidableEq, Repr

/-- Typed refusals for illegal goal steering commands. -/
inductive GoalRefusal where
  | emptySlug
  | emptyTitle
  | hasActiveInitiatives
  | notFound
  deriving DecidableEq, Repr

/-! ## JSON encoding (`LeanJson.Compat`) -/

def GoalEntry.toJson (g : GoalEntry) : Json :=
  Json.mkObj
    [ ("id", .str g.id)
    , ("project", .str g.project)
    , ("slug", .str g.slug)
    , ("title", .str g.title)
    , ("metric", .str g.metric)
    , ("horizon", .str g.horizon)
    , ("priority", LeanJson.Compat.toJson g.priority) ]

def GoalAllocation.toJson (a : GoalAllocation) : Json :=
  Json.mkObj
    [ ("active_workers", LeanJson.Compat.toJson a.activeWorkers)
    , ("queued_items", LeanJson.Compat.toJson a.queuedItems)
    , ("spend_24h_pico", LeanJson.Compat.toJson a.spend24hPico)
    , ("spend_7d_pico", LeanJson.Compat.toJson a.spend7dPico) ]

def GoalRefusal.code : GoalRefusal → String
  | .emptySlug => "empty_slug"
  | .emptyTitle => "empty_title"
  | .hasActiveInitiatives => "has_active_initiatives"
  | .notFound => "not_found"

/-! ## Deterministic ordering, steering transitions, and exact rollup -/

def goalBefore (a b : GoalEntry) : Bool :=
  decide (a.priority < b.priority ∨ (a.priority = b.priority ∧ a.slug ≤ b.slug))

/-- Deterministic ordering of goals by `(priority, slug)`. -/
def orderGoals (gs : List GoalEntry) : List GoalEntry :=
  sortBy goalBefore gs

/-- Total steering transition for `upsert`, `reorder` (promote/demote), and `delete`. -/
def applyCommand (goals : List GoalEntry) (initiatives : List Initiative) :
    GoalCommand → Except GoalRefusal (List GoalEntry)
  | .upsert entry =>
    if (entry.slug.toList.dropWhile Char.isWhitespace).isEmpty then .error .emptySlug
    else if (entry.title.toList.dropWhile Char.isWhitespace).isEmpty then .error .emptyTitle
    else if goals.any (·.id == entry.id) then
      .ok (goals.map fun g => if g.id == entry.id then entry else g)
    else
      .ok (goals ++ [entry])
  | .reorder gid newPrio =>
    if goals.any (·.id == gid) then
      .ok (goals.map fun g => if g.id == gid then { g with priority := newPrio } else g)
    else
      .error .notFound
  | .delete gid =>
    if !(goals.any (·.id == gid)) then .error .notFound
    else if initiatives.any fun i => i.goalId == gid && !i.status.isTerminal then
      .error .hasActiveInitiatives
    else
      .ok (goals.filter (·.id != gid))

/-- Aggregate active workers, queued items, and exact pico-dollar spend for a single goal. -/
def rollupForGoal (gid : String) (rows : List GoalActivity) : GoalAllocation :=
  (rows.filter (·.goalId == gid)).foldl
    (fun acc r =>
      { activeWorkers := acc.activeWorkers + r.activeWorkers
      , queuedItems := acc.queuedItems + r.queuedItems
      , spend24hPico := acc.spend24hPico + r.spend24hPico
      , spend7dPico := acc.spend7dPico + r.spend7dPico })
    ⟨0, 0, 0, 0⟩

/-- Aggregate allocations across ordered goals. -/
def rollupAllocation (goals : List GoalEntry) (rows : List GoalActivity) :
    List (GoalEntry × GoalAllocation) :=
  (orderGoals goals).map fun g => (g, rollupForGoal g.id rows)

/-! ## Theorems -/

/-- Deleting a goal that still has any non-terminal initiative is always refused with `.hasActiveInitiatives`. -/
theorem delete_refused_with_active_initiatives
    (goals : List GoalEntry) (initiatives : List Initiative) (gid : String)
    (hgoal : ∃ g ∈ goals, g.id = gid)
    (hact : ∃ i ∈ initiatives, i.goalId = gid ∧ i.status.isTerminal = false) :
    applyCommand goals initiatives (.delete gid) = .error .hasActiveInitiatives := by
  obtain ⟨g, hg, hgid⟩ := hgoal
  obtain ⟨i, hi, hig, hit⟩ := hact
  have h1 : goals.any (·.id == gid) = true := List.any_eq_true.2 ⟨g, hg, by simp [hgid]⟩
  have h2 : initiatives.any (fun x => x.goalId == gid && !x.status.isTerminal) = true :=
    List.any_eq_true.2 ⟨i, hi, by simp [hig, hit]⟩
  simp [applyCommand, h1, h2]

/-- Reordering (promote/demote) changes only the target goal's priority and preserves all other goals. -/
theorem reorder_preserves_goal_set
    (goals goals' : List GoalEntry) (initiatives : List Initiative) (gid : String) (p : Nat)
    (h : applyCommand goals initiatives (.reorder gid p) = .ok goals') :
    goals'.map (·.id) = goals.map (·.id) ∧
    (∀ g ∈ goals, g.id ≠ gid → g ∈ goals') ∧
    (∀ g' ∈ goals', g'.id ≠ gid → g' ∈ goals) ∧
    (∀ g' ∈ goals', g'.id = gid → g'.priority = p) := by
  simp only [applyCommand] at h
  split at h
  · cases h
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [List.map_map]
      apply List.map_congr_left
      intro g _
      by_cases he : g.id = gid <;> simp [he]
    · intro g hg hne
      exact List.mem_map.2 ⟨g, hg, by simp [hne]⟩
    · intro g' hg' hne
      obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hg'
      by_cases he : g.id = gid
      · simp [he] at hne
      · simp [he] at hg ⊢; exact hg
    · intro g' hg' heq
      obtain ⟨g, _, rfl⟩ := List.mem_map.1 hg'
      by_cases he : g.id = gid
      · simp [he]
      · simp [he] at heq
  · cases h

private theorem foldl_add_shift {α : Type} (f : α → Nat) :
    ∀ (xs : List α) (init : Nat),
      xs.foldl (fun acc x => acc + f x) init = init + xs.foldl (fun acc x => acc + f x) 0
  | [], init => by simp
  | x :: xs, init => by
    simp only [List.foldl_cons, Nat.zero_add]
    rw [foldl_add_shift f xs (init + f x), foldl_add_shift f xs (f x), Nat.add_assoc]

private theorem rollup24_eq_sum (gid : String) (rows : List GoalActivity) :
    (rollupForGoal gid rows).spend24hPico =
      (rows.filter (·.goalId == gid)).foldl (fun acc r => acc + r.spend24hPico) 0 := by
  unfold rollupForGoal
  generalize rows.filter (·.goalId == gid) = xs
  have hgen : ∀ (xs : List GoalActivity) (a b c d : Nat),
      (xs.foldl (fun (acc : GoalAllocation) r =>
        { activeWorkers := acc.activeWorkers + r.activeWorkers
        , queuedItems := acc.queuedItems + r.queuedItems
        , spend24hPico := acc.spend24hPico + r.spend24hPico
        , spend7dPico := acc.spend7dPico + r.spend7dPico }) ⟨a, b, c, d⟩).spend24hPico =
      xs.foldl (fun acc r => acc + r.spend24hPico) c := by
    intro xs
    induction xs with
    | nil => intro a b c d; rfl
    | cons x xs ih => intro a b c d; exact ih _ _ _ _
  exact hgen xs 0 0 0 0

private theorem rollup7d_eq_sum (gid : String) (rows : List GoalActivity) :
    (rollupForGoal gid rows).spend7dPico =
      (rows.filter (·.goalId == gid)).foldl (fun acc r => acc + r.spend7dPico) 0 := by
  unfold rollupForGoal
  generalize rows.filter (·.goalId == gid) = xs
  have hgen : ∀ (xs : List GoalActivity) (a b c d : Nat),
      (xs.foldl (fun (acc : GoalAllocation) r =>
        { activeWorkers := acc.activeWorkers + r.activeWorkers
        , queuedItems := acc.queuedItems + r.queuedItems
        , spend24hPico := acc.spend24hPico + r.spend24hPico
        , spend7dPico := acc.spend7dPico + r.spend7dPico }) ⟨a, b, c, d⟩).spend7dPico =
      xs.foldl (fun acc r => acc + r.spend7dPico) d := by
    intro xs
    induction xs with
    | nil => intro a b c d; rfl
    | cons x xs ih => intro a b c d; exact ih _ _ _ _
  exact hgen xs 0 0 0 0

private theorem sum_by_goal_exact (f : GoalActivity → Nat) :
    ∀ (gs : List GoalEntry) (rows : List GoalActivity),
      (gs.map (·.id)).Nodup →
      (∀ r ∈ rows, ∃ g ∈ gs, g.id = r.goalId) →
      gs.foldl (fun acc g => acc + (rows.filter (·.goalId == g.id)).foldl (fun s r => s + f r) 0) 0 =
        rows.foldl (fun acc r => acc + f r) 0
  | [], rows, _, hcov => by
    have hnil : rows = [] := by
      cases rows with
      | nil => rfl
      | cons r _ => obtain ⟨g, hg, _⟩ := hcov r (by simp); cases hg
    subst hnil; rfl
  | g :: gs, rows, hnd, hcov => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    have hsplit : ∀ (rs : List GoalActivity),
        (rs.filter (·.goalId == g.id)).foldl (fun s r => s + f r) 0 +
          (rs.filter (fun r => !(r.goalId == g.id))).foldl (fun s r => s + f r) 0 =
        rs.foldl (fun s r => s + f r) 0 := by
      intro rs
      induction rs with
      | nil => rfl
      | cons r rs ih =>
        simp only [List.filter_cons]
        by_cases he : (r.goalId == g.id) = true
        · simp only [he, ↓reduceIte, Bool.not_true, Bool.false_eq_true, List.foldl_cons, Nat.zero_add]
          rw [foldl_add_shift f _ (f r), foldl_add_shift f rs (f r), Nat.add_assoc, ih]
        · have he' : (r.goalId == g.id) = false := Bool.eq_false_iff.2 he
          simp only [he', Bool.false_eq_true, ↓reduceIte, Bool.not_false, List.foldl_cons, Nat.zero_add]
          rw [foldl_add_shift f _ (f r), foldl_add_shift f rs (f r), ← Nat.add_assoc,
            Nat.add_comm _ (f r), Nat.add_assoc, ih]
    have hrest_eq : ∀ g' ∈ gs,
        ((rows.filter (fun r => !(r.goalId == g.id))).filter (·.goalId == g'.id)) =
        rows.filter (·.goalId == g'.id) := by
      intro g' hg'
      rw [List.filter_filter]
      apply List.filter_congr
      intro r _
      by_cases he' : (r.goalId == g'.id) = true
      · have hne : g'.id ≠ g.id := fun h => hnd.1 (h ▸ List.mem_map_of_mem hg')
        have h1 : (r.goalId == g.id) = false :=
          beq_false_of_ne (fun h => hne ((beq_iff_eq.1 he').symm.trans h))
        simp [he', h1]
      · simp [he']
    have ih := sum_by_goal_exact f gs (rows.filter (fun r => !(r.goalId == g.id))) hnd.2 (by
      intro r hr
      obtain ⟨hm, hne⟩ := List.mem_filter.1 hr
      obtain ⟨g', hg', hgid⟩ := hcov r hm
      rcases List.mem_cons.1 hg' with rfl | hg'
      · simp [hgid] at hne
      · exact ⟨g', hg', hgid⟩)
    simp only [List.foldl_cons, Nat.zero_add]
    rw [foldl_add_shift _ gs _]
    have hfold_congr :
        gs.foldl (fun acc g' => acc + (rows.filter (·.goalId == g'.id)).foldl (fun s r => s + f r) 0) 0 =
        gs.foldl (fun acc g' => acc + ((rows.filter (fun r => !(r.goalId == g.id))).filter (·.goalId == g'.id)).foldl (fun s r => s + f r) 0) 0 := by
      clear ih hsplit
      have hgen : ∀ (l : List GoalEntry) (init : Nat),
          (∀ g' ∈ l, (rows.filter (·.goalId == g'.id)) =
            ((rows.filter (fun r => !(r.goalId == g.id))).filter (·.goalId == g'.id))) →
          l.foldl (fun acc g' => acc + (rows.filter (·.goalId == g'.id)).foldl (fun s r => s + f r) 0) init =
          l.foldl (fun acc g' => acc + ((rows.filter (fun r => !(r.goalId == g.id))).filter (·.goalId == g'.id)).foldl (fun s r => s + f r) 0) init := by
        intro l
        induction l with
        | nil => intro _ _; rfl
        | cons x xs ihl =>
          intro init hx
          simp only [List.foldl_cons]
          rw [hx x (by simp)]
          exact ihl _ (fun g' hg' => hx g' (by simp [hg']))
      exact hgen gs 0 (fun g' hg' => (hrest_eq g' hg').symm)
    rw [hfold_congr, ih, hsplit]

private theorem foldl_perm_add {α : Type} (f : α → Nat) {l₁ l₂ : List α} (hp : l₁.Perm l₂) :
    l₁.foldl (fun acc x => acc + f x) 0 = l₂.foldl (fun acc x => acc + f x) 0 := by
  induction hp with
  | nil => rfl
  | cons x _ ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [foldl_add_shift f _ (f x), foldl_add_shift f _ (f x), ih]
  | swap x y l =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [foldl_add_shift f l (f y + f x), foldl_add_shift f l (f x + f y), Nat.add_comm (f y) (f x)]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- Exact conservation of pico-dollar spend across goal rollups (no rounding loss). -/
theorem rollup_spend_exact (goals : List GoalEntry) (rows : List GoalActivity)
    (hnd : (goals.map (·.id)).Nodup)
    (hcov : ∀ r ∈ rows, ∃ g ∈ goals, g.id = r.goalId) :
    (rollupAllocation goals rows).foldl (fun acc (_, a) => acc + a.spend24hPico) 0 =
      rows.foldl (fun acc r => acc + r.spend24hPico) 0 ∧
    (rollupAllocation goals rows).foldl (fun acc (_, a) => acc + a.spend7dPico) 0 =
      rows.foldl (fun acc r => acc + r.spend7dPico) 0 := by
  have hp : (orderGoals goals).Perm goals := sortBy_perm goalBefore goals
  have hmap24 : ∀ (gs : List GoalEntry) (init : Nat),
      (gs.map fun g => (g, rollupForGoal g.id rows)).foldl (fun acc (_, a) => acc + a.spend24hPico) init =
      gs.foldl (fun acc g => acc + (rollupForGoal g.id rows).spend24hPico) init := by
    intro gs
    induction gs with
    | nil => intro _; rfl
    | cons g gs ih => intro init; exact ih _
  have hmap7d : ∀ (gs : List GoalEntry) (init : Nat),
      (gs.map fun g => (g, rollupForGoal g.id rows)).foldl (fun acc (_, a) => acc + a.spend7dPico) init =
      gs.foldl (fun acc g => acc + (rollupForGoal g.id rows).spend7dPico) init := by
    intro gs
    induction gs with
    | nil => intro _; rfl
    | cons g gs ih => intro init; exact ih _
  constructor
  · unfold rollupAllocation
    rw [hmap24, foldl_perm_add (fun g => (rollupForGoal g.id rows).spend24hPico) hp]
    simp only [rollup24_eq_sum]
    exact sum_by_goal_exact (·.spend24hPico) goals rows hnd hcov
  · unfold rollupAllocation
    rw [hmap7d, foldl_perm_add (fun g => (rollupForGoal g.id rows).spend7dPico) hp]
    simp only [rollup7d_eq_sum]
    exact sum_by_goal_exact (·.spend7dPico) goals rows hnd hcov

/-- Fail-closed validation: `upsert` rejects empty/whitespace-only slug or title. -/
theorem upsert_rejects_empty_slug_or_title
    (goals : List GoalEntry) (initiatives : List Initiative) (entry : GoalEntry) :
    ((entry.slug.toList.dropWhile Char.isWhitespace).isEmpty = true →
      applyCommand goals initiatives (.upsert entry) = .error .emptySlug) ∧
    ((entry.slug.toList.dropWhile Char.isWhitespace).isEmpty = false →
     (entry.title.toList.dropWhile Char.isWhitespace).isEmpty = true →
      applyCommand goals initiatives (.upsert entry) = .error .emptyTitle) := by
  constructor
  · intro hs
    simp [applyCommand, hs]
  · intro hs ht
    simp [applyCommand, hs, ht]

/-! ## Non-vacuity witnesses -/

def wGoal1 : GoalEntry := ⟨"g1", "proj-a", "reliability", "Reliability", "uptime", "q1", 1⟩
def wGoal2 : GoalEntry := ⟨"g2", "proj-a", "latency", "Latency", "p99_ms", "q2", 2⟩
def wInitActive : Initiative :=
  ⟨"i1", "proj-a", "g1", "init-1", "Init 1", .active, .planItems, .none, "", none, [], 1, 1⟩
def wAct1 : GoalActivity := ⟨"g1", 2, 3, 1_500_000_000_000, 9_000_000_000_000⟩
def wAct2 : GoalActivity := ⟨"g2", 1, 1, 500_000_000_000, 2_000_000_000_000⟩

theorem witness_delete_refused_with_active_initiatives :
    applyCommand [wGoal1, wGoal2] [wInitActive] (.delete "g1") = .error .hasActiveInitiatives :=
  delete_refused_with_active_initiatives [wGoal1, wGoal2] [wInitActive] "g1"
    ⟨wGoal1, by simp, rfl⟩ ⟨wInitActive, by simp, rfl, rfl⟩

theorem witness_reorder_preserves_goal_set :
    ∃ goals', applyCommand [wGoal1, wGoal2] [] (.reorder "g2" 0) = .ok goals' ∧
      goals'.map (·.id) = ["g1", "g2"] ∧
      wGoal1 ∈ goals' ∧
      (orderGoals goals').map (·.id) = ["g2", "g1"] := by
  refine ⟨[wGoal1, { wGoal2 with priority := 0 }], rfl, rfl, by simp, ?_⟩
  simp [orderGoals, sortBy, goalBefore, wGoal1, wGoal2]

theorem witness_rollup_spend_exact :
    (rollupAllocation [wGoal2, wGoal1] [wAct1, wAct2]).foldl (fun acc (_, a) => acc + a.spend24hPico) 0 =
      2_000_000_000_000 ∧
    (rollupAllocation [wGoal2, wGoal1] [wAct1, wAct2]).foldl (fun acc (_, a) => acc + a.spend7dPico) 0 =
      11_000_000_000_000 :=
  rollup_spend_exact [wGoal2, wGoal1] [wAct1, wAct2] (by decide) (by
    intro r hr
    rcases List.mem_cons.1 hr with rfl | hr
    · exact ⟨wGoal1, by simp, rfl⟩
    · rcases List.mem_cons.1 hr with rfl | hr
      · exact ⟨wGoal2, by simp, rfl⟩
      · cases hr)

theorem witness_upsert_rejects_empty_slug_or_title :
    applyCommand [wGoal1] [] (.upsert { wGoal2 with slug := "" }) = .error .emptySlug ∧
    applyCommand [wGoal1] [] (.upsert { wGoal2 with title := "" }) = .error .emptyTitle :=
  ⟨(upsert_rejects_empty_slug_or_title [wGoal1] [] { wGoal2 with slug := "" }).1 (by decide),
   (upsert_rejects_empty_slug_or_title [wGoal1] [] { wGoal2 with title := "" }).2 (by decide) (by decide)⟩

end LungSpec.GoalsProjection
