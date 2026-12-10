module

/-! # LungSpec.FeatureDagPlan: Feature-First Parallel DAG Planning

Pure, self-contained specification of Feature-First Parallel DAG Planning:
1. **Deliverable selection** (`selectDeliverable`): deterministically picks the single
   highest-impact unshipped, non-externally-blocked deliverable from an initiative
   (tie-broken by smaller `id`), or `none` when all deliverables are closed/blocked
   (in which case an idle wave `items = []` is valid).
2. **Acyclic DAG** (`Acyclic`, `checkAcyclic`): structural fuel-bounded topological
   peeling (`resolveLoop`) with a proved soundness theorem (`checkAcyclic_sound`).
3. **Disjoint parallel files** (`Concurrent`, `disjointFiles`, `checkParallelDisjoint`):
   computable reachability (`canReach`) proved complete with respect to `DepPath`,
   guaranteeing that any two concurrent items in a validated DAG (and any two distinct
   ready items in a downward-closed wave) touch strictly disjoint file sets.
4. **Surface closure** (`SurfaceClosed`, `checkSurfaceClosed`): every item in a non-empty
   wave advances the single selected deliverable, and every non-wiring slice
   (`.contract`, `.core`, `.surface`) is transitively depended on by a `.wiring` item
   in the wave — preventing scattered micro-tasks and unwired spec/core-only waves.

Generic: no project, host, person, or vendor is named; everything is data. -/

@[expose] public section

namespace LungSpec.FeatureDagPlan

/-! ## Closed Enums & Core Structures -/

/-- Lifecycle status of an initiative deliverable. -/
inductive DeliverableStatus where
  | open
  | inProgress
  | landed
  | waived
  deriving DecidableEq, Repr

/-- Whether a deliverable status is closed (`.landed` or `.waived`). -/
def DeliverableStatus.isClosed : DeliverableStatus → Bool
  | .landed | .waived => true
  | _ => false

/-- A candidate deliverable on an initiative. -/
structure Deliverable where
  id : String
  title : String
  status : DeliverableStatus
  impact : Nat
  externallyBlocked : Bool := false
  deriving DecidableEq, Repr

/-- Vertical-slice role of a planned work item within a feature wave. -/
inductive SliceRole where
  | contract
  | core
  | surface
  | wiring
  deriving DecidableEq, Repr

/-- A single-outcome work item in a feature-first parallel DAG wave. -/
structure PlanItem where
  slug : String
  deliverableId : String
  role : SliceRole
  files : List String
  deps : List String
  priority : Nat
  deriving DecidableEq, Repr

/-- A feature-first parallel DAG plan for one wave of an initiative. -/
structure FeatureDagPlan where
  initiativeId : String
  targetDeliverable : Option String
  items : List PlanItem
  deriving DecidableEq, Repr

/-- Typed refusals for `validateFeatureDagPlan`. -/
inductive PlanRefusal where
  | emptyInitiativeId
  | selectableDeliverableIgnored
  | unknownDeliverable (id : String)
  | nonOptimalDeliverable (chosen best : String)
  | unexpectedItemsWhenIdle
  | emptyItemsForDeliverable (did : String)
  | offTargetDeliverable (slug expected actual : String)
  | duplicateSlug (slug : String)
  | unknownDep (slug dep : String)
  | selfDep (slug : String)
  | cyclicDag
  | overlappingParallelFiles (slugA slugB : String)
  | unclosedSurface (slug : String)
  deriving DecidableEq, Repr

/-- Witness-carrying validated plan returned by `validateFeatureDagPlan`. -/
structure ValidatedPlan where
  plan : FeatureDagPlan
  deriving DecidableEq, Repr

/-! ## 1. Deliverable Selection -/

/-- A deliverable is selectable iff it is open/in-progress and not externally blocked. -/
def isSelectable (d : Deliverable) : Bool :=
  !d.status.isClosed && !d.externallyBlocked

/-- Strict preference order on deliverables: higher `impact` wins, ties break by smaller `id`. -/
def betterDeliverable (a b : Deliverable) : Bool :=
  a.impact > b.impact || (a.impact == b.impact && a.id < b.id)

def pickBestAux (best : Deliverable) : List Deliverable → Deliverable
  | [] => best
  | d :: ds =>
    if isSelectable d && betterDeliverable d best then
      pickBestAux d ds
    else
      pickBestAux best ds

/-- Deterministically select the single highest-impact selectable deliverable, or `none`. -/
def selectDeliverable : List Deliverable → Option Deliverable
  | [] => none
  | d :: ds =>
    if isSelectable d then
      some (pickBestAux d ds)
    else
      selectDeliverable ds

/-! ## 2. Dependency Graph & Acyclicity -/

/-- Direct dependency edge: item `u` depends on item `v`. -/
def HasDep (items : List PlanItem) (u v : String) : Prop :=
  ∃ it ∈ items, it.slug = u ∧ v ∈ it.deps

/-- Non-empty directed dependency path from `u` to `v`. -/
inductive DepPath (items : List PlanItem) : String → String → Prop where
  | single {u v : String} (h : HasDep items u v) : DepPath items u v
  | step {u w v : String} (h : HasDep items u w) (rest : DepPath items w v) : DepPath items u v

/-- A DAG is acyclic iff no item has a non-empty dependency path to itself. -/
def Acyclic (items : List PlanItem) : Prop :=
  ∀ x, ¬ DepPath items x x

/-- Two items are concurrent (parallelizable) iff they are distinct and neither transitively depends on the other. -/
def Concurrent (items : List PlanItem) (a b : PlanItem) : Prop :=
  a.slug ≠ b.slug ∧ ¬ DepPath items a.slug b.slug ∧ ¬ DepPath items b.slug a.slug

/-- Find the first duplicate slug if any. -/
def findDuplicateSlug : List PlanItem → Option String
  | [] => none
  | it :: rest => if rest.any (fun r => r.slug == it.slug) then some it.slug else findDuplicateSlug rest

/-- Find the first `(slug, dep)` where `dep` is not a slug in `items`. -/
def findUnknownDep (items : List PlanItem) : List PlanItem → Option (String × String)
  | [] => none
  | it :: rest =>
    match it.deps.find? (fun d => !(items.any (fun r => r.slug == d))) with
    | some d => some (it.slug, d)
    | none => findUnknownDep items rest

/-- Find the first item with a self-dependency `it.slug ∈ it.deps`. -/
def findSelfDep : List PlanItem → Option String
  | [] => none
  | it :: rest => if it.deps.contains it.slug then some it.slug else findSelfDep rest

/-- One topological peeling round: add every item whose dependencies are all in `resolved`. -/
def resolveStep (items : List PlanItem) (resolved : List String) : List String :=
  resolved ++ (items.filter (fun it => !(resolved.contains it.slug) && it.deps.all (fun d => resolved.contains d))).map (·.slug)

/-- Run `k` rounds of topological peeling. -/
def resolveLoop : Nat → List PlanItem → List String → List String
  | 0, _, resolved => resolved
  | k + 1, items, resolved => resolveLoop k items (resolveStep items resolved)

/-- Computable acyclicity check: every item is peeled within `items.length` rounds. -/
def checkAcyclic (items : List PlanItem) : Bool :=
  let resolved := resolveLoop items.length items []
  items.all (fun it => resolved.contains it.slug)

/-! ## 3. Reachability & Disjoint Parallel Files -/

/-- One BFS expansion step along `deps`. -/
def reachStep (items : List PlanItem) (reached : List String) : List String :=
  let next := items.foldl (fun acc it =>
    if reached.contains it.slug then
      acc ++ it.deps.filter (fun d => !(reached.contains d) && !(acc.contains d))
    else
      acc) []
  reached ++ next

/-- Run `k` rounds of reachability expansion. -/
def reachLoop : Nat → List PlanItem → List String → List String
  | 0, _, reached => reached
  | k + 1, items, reached => reachLoop k items (reachStep items reached)

/-- Computable transitive dependency reachability: `true` iff `b` is reachable from `a` in ≥ 1 step. -/
def canReach (items : List PlanItem) (a b : String) : Bool :=
  let init := items.foldl (fun acc it => if it.slug == a then acc ++ it.deps else acc) []
  (reachLoop items.length items init).contains b

/-- Two items have disjoint file sets iff they share no file path. -/
def disjointFiles (a b : PlanItem) : Bool :=
  a.files.all (fun f => !(b.files.contains f))

/-- Prop-level disjointness of two items' file lists. -/
def DisjointFiles (a b : PlanItem) : Prop :=
  ∀ f, f ∈ a.files → f ∉ b.files

/-- Find a pair of distinct concurrent items with overlapping files, if any. -/
def findOverlappingParallel (items : List PlanItem) : Option (String × String) :=
  items.findSome? fun a =>
    items.findSome? fun b =>
      if a.slug != b.slug && !(canReach items a.slug b.slug) && !(canReach items b.slug a.slug) && !(disjointFiles a b) then
        some (a.slug, b.slug)
      else
        none

/-- Computable check that all concurrent item pairs have disjoint files. -/
def checkParallelDisjoint (items : List PlanItem) : Bool :=
  (findOverlappingParallel items).isNone

/-- Items in `items` that are not yet landed and have all dependencies landed. -/
def waveReady (items : List PlanItem) (landed : List String) : List PlanItem :=
  items.filter fun it => !(landed.contains it.slug) && it.deps.all (fun d => landed.contains d)

/-- Predicate: `landed` is downward-closed with respect to `items` dependencies. -/
def LandedDownwardClosed (items : List PlanItem) (landed : List String) : Prop :=
  ∀ u v, u ∈ landed → HasDep items u v → v ∈ landed

/-! ## 4. Surface Closure & Plan Validation -/

/-- Every item in `items` either is a `.wiring` item or is transitively depended on by a `.wiring` item. -/
def itemSurfaceClosed (items : List PlanItem) (it : PlanItem) : Bool :=
  items.any fun w =>
    w.role == .wiring && (w.slug == it.slug || canReach items w.slug it.slug)

/-- Find the first item not covered by a `.wiring` item in `items`. -/
def findUnclosedSurface (items : List PlanItem) : Option String :=
  (items.find? fun it => !(itemSurfaceClosed items it)).map (·.slug)

/-- Computable surface closure check: every item in a non-empty wave is covered by a `.wiring` item. -/
def checkSurfaceClosed (items : List PlanItem) : Bool :=
  items.isEmpty || (findUnclosedSurface items).isNone

/-- Prop-level surface closure invariant. -/
def SurfaceClosed (items : List PlanItem) : Prop :=
  ∀ it ∈ items, ∃ w ∈ items, w.role = .wiring ∧ (w.slug = it.slug ∨ DepPath items w.slug it.slug)

/-- Total, fail-closed validator for a `FeatureDagPlan`. -/
def validateFeatureDagPlan (deliverables : List Deliverable) (plan : FeatureDagPlan) :
    Except PlanRefusal ValidatedPlan :=
  if plan.initiativeId.isEmpty then
    .error .emptyInitiativeId
  else
    match selectDeliverable deliverables with
    | none =>
      match plan.targetDeliverable with
      | some did => .error (.unknownDeliverable did)
      | none =>
        if plan.items.isEmpty then
          .ok { plan := plan }
        else
          .error .unexpectedItemsWhenIdle
    | some best =>
      match plan.targetDeliverable with
      | none => .error .selectableDeliverableIgnored
      | some did =>
        if did != best.id then
          let known := deliverables.any (fun d => d.id == did && isSelectable d)
          if known then .error (.nonOptimalDeliverable did best.id)
          else .error (.unknownDeliverable did)
        else if plan.items.isEmpty then
          .error (.emptyItemsForDeliverable did)
        else
          match plan.items.find? (fun it => it.deliverableId != did) with
          | some bad => .error (.offTargetDeliverable bad.slug did bad.deliverableId)
          | none =>
            match findDuplicateSlug plan.items with
            | some dup => .error (.duplicateSlug dup)
            | none =>
              match findUnknownDep plan.items plan.items with
              | some (s, dep) => .error (.unknownDep s dep)
              | none =>
                match findSelfDep plan.items with
                | some s => .error (.selfDep s)
                | none =>
                  if !(checkAcyclic plan.items) then
                    .error .cyclicDag
                  else
                    match findOverlappingParallel plan.items with
                    | some (a, b) => .error (.overlappingParallelFiles a b)
                    | none =>
                      match findUnclosedSurface plan.items with
                      | some s => .error (.unclosedSurface s)
                      | none => .ok { plan := plan }

/-! ## Proved Theorems: Deliverable Selection -/

private theorem pickBestAux_mem (best : Deliverable) (ds : List Deliverable) :
    pickBestAux best ds = best ∨ pickBestAux best ds ∈ ds := by
  induction ds generalizing best with
  | nil => exact Or.inl rfl
  | cons d rest ih =>
    simp only [pickBestAux]
    split
    · rcases ih d with h | h
      · exact Or.inr (by rw [h]; exact List.mem_cons_self)
      · exact Or.inr (List.mem_cons_of_mem d h)
    · rcases ih best with h | h
      · exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem d h)

private theorem pickBestAux_selectable (best : Deliverable) (ds : List Deliverable)
    (hbest : isSelectable best = true) :
    isSelectable (pickBestAux best ds) = true := by
  induction ds generalizing best with
  | nil => exact hbest
  | cons d rest ih =>
    simp only [pickBestAux]
    split
    · next h =>
      simp only [Bool.and_eq_true] at h
      exact ih d h.1
    · exact ih best hbest

/-- `selectDeliverable ds = none` iff no deliverable in `ds` is selectable. -/
theorem selectDeliverable_none_iff (ds : List Deliverable) :
    selectDeliverable ds = none ↔ ∀ d ∈ ds, isSelectable d = false := by
  induction ds with
  | nil => simp [selectDeliverable]
  | cons d rest ih =>
    simp only [selectDeliverable]
    by_cases hs : isSelectable d = true
    · simp only [hs, ↓reduceIte]
      constructor
      · intro h; simp at h
      · intro hall
        have := hall d List.mem_cons_self
        rw [hs] at this
        contradiction
    · have hf : isSelectable d = false := Bool.eq_false_iff.mpr hs
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
      rw [ih]
      constructor
      · intro h x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hf
        · exact h x hx
      · intro h x hx
        exact h x (List.mem_cons_of_mem d hx)

/-- Any deliverable returned by `selectDeliverable` is a member of `ds`. -/
theorem selectDeliverable_mem {ds : List Deliverable} {d : Deliverable}
    (h : selectDeliverable ds = some d) : d ∈ ds := by
  induction ds with
  | nil => simp [selectDeliverable] at h
  | cons x rest ih =>
    simp only [selectDeliverable] at h
    split at h
    · simp only [Option.some.injEq] at h
      rcases pickBestAux_mem x rest with hp | hp
      · rw [← h, hp]; exact List.mem_cons_self
      · rw [← h]; exact List.mem_cons_of_mem x hp
    · exact List.mem_cons_of_mem x (ih h)

/-- Any deliverable returned by `selectDeliverable` is selectable. -/
theorem selectDeliverable_selectable {ds : List Deliverable} {d : Deliverable}
    (h : selectDeliverable ds = some d) : isSelectable d = true := by
  induction ds with
  | nil => simp [selectDeliverable] at h
  | cons x rest ih =>
    simp only [selectDeliverable] at h
    split at h
    · next hs =>
      simp only [Option.some.injEq] at h
      rw [← h]
      exact pickBestAux_selectable x rest hs
    · exact ih h

private theorem betterDeliverable_asymm (a b : Deliverable)
    (h : betterDeliverable a b = true) : betterDeliverable b a = false := by
  unfold betterDeliverable at h ⊢
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff,
    beq_eq_false_iff_ne, decide_eq_false_iff_not, Nat.not_lt]
  rcases h with hgt | ⟨heq, hlt⟩
  · refine ⟨Nat.le_of_lt hgt, Or.inl (Nat.ne_of_gt hgt).symm⟩
  · refine ⟨Nat.le_of_eq heq.symm, Or.inr (String.lt_asymm hlt)⟩

private theorem betterDeliverable_trans {a b c : Deliverable}
    (hab : betterDeliverable a b = true) (hbc : betterDeliverable b c = true) :
    betterDeliverable a c = true := by
  unfold betterDeliverable at hab hbc ⊢
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hab hbc ⊢
  rcases hab with h1 | ⟨e1, l1⟩ <;> rcases hbc with h2 | ⟨e2, l2⟩
  · exact Or.inl (Nat.lt_trans h2 h1)
  · rw [← e2]; exact Or.inl h1
  · rw [e1]; exact Or.inl h2
  · exact Or.inr ⟨e1.trans e2, String.lt_trans l1 l2⟩

private theorem pickBestAux_better_or_eq (best : Deliverable) (ds : List Deliverable) :
    pickBestAux best ds = best ∨ betterDeliverable (pickBestAux best ds) best = true := by
  induction ds generalizing best with
  | nil => exact Or.inl rfl
  | cons d rest ih =>
    simp only [pickBestAux]
    split
    · next h =>
      simp only [Bool.and_eq_true] at h
      rcases ih d with hr | hr
      · rw [hr]; exact Or.inr h.2
      · exact Or.inr (betterDeliverable_trans hr h.2)
    · exact ih best

private theorem pickBestAux_optimal (best : Deliverable) (ds : List Deliverable) :
    ∀ d' ∈ ds, isSelectable d' = true → betterDeliverable d' (pickBestAux best ds) = false := by
  induction ds generalizing best with
  | nil => intro d' hd'; cases hd'
  | cons d rest ih =>
    intro d' hd' hsel
    simp only [pickBestAux]
    rcases List.mem_cons.mp hd' with rfl | hd'
    · split
      · next h =>
        rcases pickBestAux_better_or_eq d' rest with hr | hr
        · rw [hr]; unfold betterDeliverable; simp [Nat.lt_irrefl, String.lt_irrefl]
        · exact betterDeliverable_asymm _ _ hr
      · next h =>
        simp only [Bool.and_eq_true, hsel, true_and, Bool.not_eq_true] at h
        rcases pickBestAux_better_or_eq best rest with hr | hr
        · rw [hr]; exact h
        · by_cases heq : betterDeliverable d' (pickBestAux best rest) = true
          · have hdb : betterDeliverable d' best = true := betterDeliverable_trans heq hr
            rw [h] at hdb; contradiction
          · exact Bool.eq_false_iff.mpr heq
    · split
      · exact ih d d' hd' hsel
      · exact ih best d' hd' hsel

/-- No selectable deliverable in `ds` strictly beats the deliverable chosen by `selectDeliverable`. -/
theorem selectDeliverable_optimal {ds : List Deliverable} {d : Deliverable}
    (h : selectDeliverable ds = some d) :
    ∀ d' ∈ ds, isSelectable d' = true → betterDeliverable d' d = false := by
  induction ds with
  | nil => simp [selectDeliverable] at h
  | cons x rest ih =>
    simp only [selectDeliverable] at h
    split at h
    · next hs =>
      simp only [Option.some.injEq] at h
      subst h
      intro d' hd' hsel
      rcases List.mem_cons.mp hd' with rfl | hd'
      · rcases pickBestAux_better_or_eq d' rest with hr | hr
        · rw [hr]
          unfold betterDeliverable
          simp [Nat.lt_irrefl, String.lt_irrefl]
        · exact betterDeliverable_asymm _ _ hr
      · exact pickBestAux_optimal x rest d' hd' hsel
    · next hns =>
      intro d' hd' hsel
      rcases List.mem_cons.mp hd' with rfl | hd'
      · rw [hsel] at hns; contradiction
      · exact ih h d' hd' hsel

/-! ## Proved Theorems: Acyclic DAG -/

private theorem findDuplicateSlug_none_nodup {items : List PlanItem}
    (h : findDuplicateSlug items = none) :
    ∀ a ∈ items, ∀ b ∈ items, a.slug = b.slug → a = b := by
  induction items with
  | nil => intro a ha; cases ha
  | cons x rest ih =>
    simp only [findDuplicateSlug] at h
    split at h
    · simp at h
    · next hno =>
      have hne : ∀ r ∈ rest, r.slug ≠ x.slug := by
        intro r hr heq
        have hany : rest.any (fun r => r.slug == x.slug) = true :=
          List.any_eq_true.mpr ⟨r, hr, beq_iff_eq.mpr heq⟩
        exact hno hany
      intro a ha b hb heq
      rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
      · rfl
      · exact absurd heq.symm (hne b hb')
      · exact absurd heq (hne a ha')
      · exact ih h a ha' b hb' heq

private def ResolvedInv (items : List PlanItem) (S : List String) : Prop :=
  (∀ x ∈ S, ¬ DepPath items x x) ∧ (∀ u v, u ∈ S → HasDep items u v → v ∈ S)

private theorem resolvedInv_dep_in_S {items : List PlanItem} {S : List String}
    (hinv : ResolvedInv items S) {u v : String} (hu : u ∈ S) (hp : DepPath items u v) :
    v ∈ S := by
  induction hp with
  | single hd => exact hinv.2 _ _ hu hd
  | step hd _ ih => exact ih (hinv.2 _ _ hu hd)

private theorem resolvedInv_step (items : List PlanItem)
    (hnodup : ∀ a ∈ items, ∀ b ∈ items, a.slug = b.slug → a = b)
    (S : List String) (hinv : ResolvedInv items S) :
    ResolvedInv items (resolveStep items S) := by
  have hdown : ∀ u v, u ∈ resolveStep items S → HasDep items u v → v ∈ resolveStep items S := by
    intro u v hu hd
    simp only [resolveStep, List.mem_append, List.mem_map, List.mem_filter,
      Bool.and_eq_true, List.all_eq_true] at hu ⊢
    rcases hu with huS | ⟨it, ⟨hit, _, hdeps⟩, rfl⟩
    · exact Or.inl (hinv.2 u v huS hd)
    · rcases hd with ⟨it', hit', heq, hv⟩
      have hsame := hnodup it' hit' it hit heq
      subst hsame
      have hvS : v ∈ S := by simpa using hdeps v hv
      exact Or.inl hvS
  refine ⟨?_, hdown⟩
  intro x hx hp
  simp only [resolveStep, List.mem_append, List.mem_map, List.mem_filter,
    Bool.and_eq_true, List.all_eq_true] at hx
  rcases hx with hxS | ⟨it, ⟨hit, hnotS, hdeps⟩, rfl⟩
  · exact hinv.1 x hxS hp
  · cases hp with
    | single hd =>
      rcases hd with ⟨it', hit', heq, hv⟩
      have hsame := hnodup it' hit' it hit heq
      subst hsame
      have hmem : S.contains it'.slug = true := hdeps it'.slug hv
      rw [hmem] at hnotS; contradiction
    | step hd rest =>
      rcases hd with ⟨it', hit', heq, hw⟩
      have hsame := hnodup it' hit' it hit heq
      subst hsame
      have hwS : S.contains _ = true := hdeps _ hw
      have hwS' : _ ∈ S := List.mem_of_elem_eq_true hwS
      have hitS : S.contains it'.slug = true := by simpa using resolvedInv_dep_in_S hinv hwS' rest
      rw [hitS] at hnotS; contradiction

private theorem resolvedInv_loop (items : List PlanItem)
    (hnodup : ∀ a ∈ items, ∀ b ∈ items, a.slug = b.slug → a = b) :
    ∀ k S, ResolvedInv items S → ResolvedInv items (resolveLoop k items S) := by
  intro k
  induction k with
  | zero => intro S h; exact h
  | succ k ih =>
    intro S h
    exact ih (resolveStep items S) (resolvedInv_step items hnodup S h)

/-- Soundness of `checkAcyclic`: if no duplicate slugs exist and `checkAcyclic items = true`,
    then `items` has no dependency cycles (`Acyclic items`). -/
theorem checkAcyclic_sound (items : List PlanItem)
    (hdup : findDuplicateSlug items = none)
    (hacyc : checkAcyclic items = true) :
    Acyclic items := by
  have hnodup := findDuplicateSlug_none_nodup hdup
  have hnil : ResolvedInv items [] := And.intro (fun _ h => nomatch h) (fun _ _ h _ => nomatch h)
  have hloop := resolvedInv_loop items hnodup items.length [] hnil
  intro x hp
  cases hp with
  | single hd =>
    rcases hd with ⟨it, hit, heq, hm⟩
    simp only [checkAcyclic, List.all_eq_true] at hacyc
    have hmem : it.slug ∈ resolveLoop items.length items [] := by
      simpa using hacyc it hit
    rw [heq] at hmem
    exact hloop.1 x hmem (DepPath.single ⟨it, hit, heq, hm⟩)
  | step hd rest =>
    rcases hd with ⟨it, hit, heq, hm⟩
    simp only [checkAcyclic, List.all_eq_true] at hacyc
    have hmem : it.slug ∈ resolveLoop items.length items [] := by
      simpa using hacyc it hit
    rw [heq] at hmem
    exact hloop.1 x hmem (DepPath.step ⟨it, hit, heq, hm⟩ rest)



/-! ## Proved Theorems: Reachability, Disjoint Parallel Files & Surface Closure -/

private theorem mem_reachStep_of_mem {items : List PlanItem} {reached : List String} {x : String}
    (hx : x ∈ reached) : x ∈ reachStep items reached := by
  simp only [reachStep, List.mem_append]
  exact Or.inl hx

private theorem reachStep_expands_dep (items : List PlanItem) (reached : List String)
    {u v : String} (hu : u ∈ reached) (hd : HasDep items u v) :
    v ∈ reachStep items reached := by
  rcases hd with ⟨it, hit, heq, hv⟩
  by_cases hvr : v ∈ reached
  · exact mem_reachStep_of_mem hvr
  · simp only [reachStep, List.mem_append]
    right
    have hfold : ∀ (ls : List PlanItem) (acc : List String),
        (v ∈ acc ∨ (∃ it ∈ ls, it.slug ∈ reached ∧ v ∈ it.deps)) →
        v ∈ ls.foldl (fun acc it =>
          if reached.contains it.slug then
            acc ++ it.deps.filter (fun d => !(reached.contains d) && !(acc.contains d))
          else
            acc) acc := by
      intro ls
      induction ls with
      | nil =>
        intro acc h
        rcases h with h | ⟨it', hit', _⟩
        · exact h
        · cases hit'
      | cons x xs ih =>
        intro acc h
        simp only [List.foldl_cons]
        apply ih
        rcases h with hacc | ⟨it', hit', hx, hxv⟩
        · left
          split
          · exact List.mem_append.mpr (Or.inl hacc)
          · exact hacc
        · rcases List.mem_cons.mp hit' with rfl | hit'
          · have hcon : reached.contains it'.slug = true := List.elem_eq_true_of_mem hx
            simp only [hcon, ↓reduceIte]
            by_cases hva : v ∈ acc
            · left; exact List.mem_append.mpr (Or.inl hva)
            · left; apply List.mem_append.mpr; right
              simp only [List.mem_filter, Bool.and_eq_true]
              refine ⟨hxv, ?_, ?_⟩
              · simp [hvr]
              · simp [hva]
          · right; exact ⟨it', hit', hx, hxv⟩
    exact hfold items [] (Or.inr ⟨it, hit, heq ▸ hu, hv⟩)

private inductive DepPathLe (items : List PlanItem) : Nat → String → String → Prop where
  | zero {u : String} : DepPathLe items 0 u u
  | succ {n : Nat} {u w v : String} (hd : HasDep items u w) (rest : DepPathLe items n w v) : DepPathLe items (n + 1) u v

private theorem reachLoop_contains_le (items : List PlanItem) :
    ∀ (k : Nat) (reached : List String) (u v : String),
      u ∈ reached → DepPathLe items k u v → v ∈ reachLoop k items reached := by
  intro k
  induction k with
  | zero =>
    intro reached u v hu hp
    cases hp
    exact hu
  | succ k ih =>
    intro reached u v hu hp
    cases hp with
    | @succ _ _ w _ hd rest =>
      exact ih (reachStep items reached) w v (reachStep_expands_dep items reached hu hd) rest

private theorem depPath_to_le {items : List PlanItem} {a b : String} (hp : DepPath items a b) :
    ∃ n w, HasDep items a w ∧ DepPathLe items n w b := by
  induction hp with
  | single hd => exact ⟨0, _, hd, DepPathLe.zero⟩
  | step hd _ ih =>
    rcases ih with ⟨n, w', hw', hle⟩
    exact ⟨n + 1, _, hd, DepPathLe.succ hw' hle⟩

private theorem reachLoop_succ_eq_step (k : Nat) (items : List PlanItem) (reached : List String) :
    reachLoop (k + 1) items reached = reachStep items (reachLoop k items reached) := by
  induction k generalizing reached with
  | zero => rfl
  | succ k ih =>
    simp only [reachLoop]
    exact ih (reachStep items reached)

private theorem mem_reachLoop_of_le (items : List PlanItem) {k m : Nat} (hkm : m ≤ k)
    (reached : List String) {x : String} (hx : x ∈ reachLoop m items reached) :
    x ∈ reachLoop k items reached := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
  induction d with
  | zero => exact hx
  | succ d ih =>
    rw [← Nat.add_assoc, reachLoop_succ_eq_step]
    exact mem_reachStep_of_mem (ih (Nat.le_add_right m d))

private inductive DepPathVertices (items : List PlanItem) : Nat → String → String → List String → Prop where
  | zero {u : String} : DepPathVertices items 0 u u []
  | succ {n : Nat} {u w v : String} {vs : List String}
      (hd : HasDep items u w) (rest : DepPathVertices items n w v vs) :
      DepPathVertices items (n + 1) u v (u :: vs)

private theorem depPathLe_vertices {items : List PlanItem} {n : Nat} {u v : String}
    (hp : DepPathLe items n u v) :
    ∃ vs, vs.length = n ∧ (∀ x ∈ vs, x ∈ items.map (·.slug)) ∧ DepPathVertices items n u v vs := by
  induction hp with
  | zero => exact ⟨[], rfl, And.intro (fun _ h => nomatch h) DepPathVertices.zero⟩
  | @succ n u w v hd rest ih =>
    rcases ih with ⟨vs, hlen, hsub, hv⟩
    rcases hd with ⟨it, hit, heq, hmem⟩
    refine ⟨u :: vs, by simp [hlen], ?_, DepPathVertices.succ ⟨it, hit, heq, hmem⟩ hv⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact List.mem_map.mpr ⟨it, hit, heq⟩
    · exact hsub x hx

private theorem depPathVertices_to_le {items : List PlanItem} {n : Nat} {u v : String} {vs : List String}
    (hp : DepPathVertices items n u v vs) : DepPathLe items n u v := by
  induction hp with
  | zero => exact DepPathLe.zero
  | succ hd _ ih => exact DepPathLe.succ hd ih

private theorem depPathVertices_suffix {items : List PlanItem} {n : Nat} {u v : String} {vs : List String}
    (hp : DepPathVertices items n u v vs) (x : String) (hx : x ∈ vs) :
    ∃ m, m ≤ n ∧ DepPathLe items m x v := by
  induction hp with
  | zero => cases hx
  | @succ n u w v vs hd rest ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨n + 1, Nat.le_refl _, DepPathLe.succ hd (depPathVertices_to_le rest)⟩
    · rcases ih hx with ⟨m, hmle, hle⟩
      exact ⟨m, Nat.le_succ_of_le hmle, hle⟩

private theorem depPathVertices_shortcut {items : List PlanItem} {n : Nat} {u v : String} {vs : List String}
    (hp : DepPathVertices items n u v vs) (hnodup : ¬ vs.Nodup) :
    ∃ m, m < n ∧ DepPathLe items m u v := by
  induction hp with
  | zero => exact absurd List.nodup_nil hnodup
  | @succ n u w v vs hd rest ih =>
    rw [List.nodup_cons] at hnodup
    by_cases hmem : u ∈ vs
    · rcases depPathVertices_suffix rest u hmem with ⟨m, hmle, hle⟩
      exact ⟨m, Nat.lt_succ_of_le hmle, hle⟩
    · have hnd : ¬ vs.Nodup := fun h => hnodup ⟨hmem, h⟩
      rcases ih hnd with ⟨m, hmlt, hle⟩
      exact ⟨m + 1, Nat.succ_lt_succ hmlt, DepPathLe.succ hd hle⟩

private theorem list_not_nodup_of_length_gt {α : Type} [DecidableEq α] {l m : List α}
    (hsub : ∀ x ∈ l, x ∈ m) (hlen : m.length < l.length) : ¬ l.Nodup := by
  intro hnd
  have hle : ∀ (l' m' : List α), l'.Nodup → (∀ x ∈ l', x ∈ m') → l'.length ≤ m'.length := by
    intro l'
    induction l' with
    | nil => intro _ _ _; simp
    | cons a as ih =>
      intro m' hnd_l hsub_l
      rw [List.nodup_cons] at hnd_l
      have ha : a ∈ m' := hsub_l a List.mem_cons_self
      have hsub' : ∀ x ∈ as, x ∈ m'.erase a := by
        intro x hx
        have hne : x ≠ a := fun h => hnd_l.1 (h ▸ hx)
        exact (List.mem_erase_of_ne hne).mpr (hsub_l x (List.mem_cons_of_mem a hx))
      have hle' := ih (m'.erase a) hnd_l.2 hsub'
      have her : (m'.erase a).length + 1 = m'.length := by
        rw [List.length_erase_of_mem ha]
        exact Nat.sub_add_cancel (List.length_pos_of_mem ha)
      simp only [List.length_cons]
      omega
  have := hle l m hnd hsub
  omega

private theorem depPathLe_bounded (items : List PlanItem) :
    ∀ n u v, DepPathLe items n u v → ∃ m, m ≤ items.length ∧ DepPathLe items m u v := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro u v hp
    by_cases hle : n ≤ items.length
    · exact ⟨n, hle, hp⟩
    · have hgt : (items.map (·.slug)).length < n := by
        simp only [List.length_map]
        exact Nat.lt_of_not_ge hle
      rcases depPathLe_vertices hp with ⟨vs, rfl, hsub, hv⟩
      have hnotnd : ¬ vs.Nodup := list_not_nodup_of_length_gt hsub hgt
      rcases depPathVertices_shortcut hv hnotnd with ⟨m, hmlt, hpm⟩
      exact ih m hmlt u v hpm

private theorem canReach_init_mem (items : List PlanItem) {a w : String} (hd : HasDep items a w) :
    w ∈ items.foldl (fun acc it => if it.slug == a then acc ++ it.deps else acc) [] := by
  rcases hd with ⟨it, hit, heq, hw⟩
  have hfold : ∀ (ls : List PlanItem) (acc : List String),
      (w ∈ acc ∨ (∃ it ∈ ls, it.slug = a ∧ w ∈ it.deps)) →
      w ∈ ls.foldl (fun acc it => if it.slug == a then acc ++ it.deps else acc) acc := by
    intro ls
    induction ls with
    | nil =>
      intro acc h
      rcases h with h | ⟨it', hit', _⟩
      · exact h
      · cases hit'
    | cons x xs ih =>
      intro acc h
      simp only [List.foldl_cons]
      apply ih
      rcases h with hacc | ⟨it', hit', hx, hxw⟩
      · left; split
        · exact List.mem_append.mpr (Or.inl hacc)
        · exact hacc
      · rcases List.mem_cons.mp hit' with rfl | hit'
        · have hcon : (it'.slug == a) = true := beq_iff_eq.mpr hx
          simp only [hcon, ↓reduceIte]
          left; exact List.mem_append.mpr (Or.inr hxw)
        · right; exact ⟨it', hit', hx, hxw⟩
  exact hfold items [] (Or.inr ⟨it, hit, heq, hw⟩)

/-- Completeness of `canReach`: every non-empty `DepPath items a b` is detected by `canReach items a b = true`. -/
theorem canReach_of_depPath {items : List PlanItem} {a b : String} (hp : DepPath items a b) :
    canReach items a b = true := by
  rcases depPath_to_le hp with ⟨n, w, hdw, hle⟩
  rcases depPathLe_bounded items n w b hle with ⟨m, hm, hlem⟩
  have hinit := canReach_init_mem items hdw
  have hm_reach := reachLoop_contains_le items m _ w b hinit hlem
  have hk_reach := mem_reachLoop_of_le items hm _ hm_reach
  exact List.elem_eq_true_of_mem hk_reach

private theorem depPath_append_edge {items : List PlanItem} {a u v : String}
    (hp : DepPath items a u) (hd : HasDep items u v) : DepPath items a v := by
  induction hp with
  | single hd0 => exact DepPath.step hd0 (DepPath.single hd)
  | step hd0 _ ih => exact DepPath.step hd0 (ih hd)

private theorem reachStep_sound {items : List PlanItem} {a : String} {reached : List String}
    (hinv : ∀ x ∈ reached, DepPath items a x) :
    ∀ x ∈ reachStep items reached, DepPath items a x := by
  intro x hx
  simp only [reachStep, List.mem_append] at hx
  rcases hx with hx | hx
  · exact hinv x hx
  · have hfold : ∀ (ls : List PlanItem), (∀ z ∈ ls, z ∈ items) →
        ∀ (acc : List String), (∀ y ∈ acc, DepPath items a y) →
        ∀ y ∈ ls.foldl (fun acc it =>
          if reached.contains it.slug then
            acc ++ it.deps.filter (fun d => !(reached.contains d) && !(acc.contains d))
          else
            acc) acc, DepPath items a y := by
      intro ls
      induction ls with
      | nil => intro _ acc hacc y hy; exact hacc y hy
      | cons z zs ih =>
        intro hsub acc hacc y hy
        simp only [List.foldl_cons] at hy
        apply ih (fun w hw => hsub w (List.mem_cons_of_mem z hw)) _ _ y hy
        intro w hw
        split at hw
        · next hcon =>
          simp only [List.mem_append, List.mem_filter, Bool.and_eq_true] at hw
          rcases hw with hw | ⟨hwdep, _⟩
          · exact hacc w hw
          · have hz_reach : z.slug ∈ reached := List.mem_of_elem_eq_true hcon
            have hz_mem : z ∈ items := hsub z List.mem_cons_self
            exact depPath_append_edge (hinv z.slug hz_reach) ⟨z, hz_mem, rfl, hwdep⟩
        · exact hacc w hw
    exact hfold items (fun z hz => hz) [] (fun _ h => nomatch h) x hx

private theorem reachLoop_sound {items : List PlanItem} {a : String} :
    ∀ (k : Nat) (reached : List String),
      (∀ x ∈ reached, DepPath items a x) →
      ∀ x ∈ reachLoop k items reached, DepPath items a x := by
  intro k
  induction k with
  | zero => intro reached hinv x hx; exact hinv x hx
  | succ k ih =>
    intro reached hinv x hx
    exact ih (reachStep items reached) (reachStep_sound hinv) x hx

/-- Soundness of `canReach`: if `canReach items a b = true`, then `DepPath items a b`. -/
theorem canReach_sound {items : List PlanItem} {a b : String} (h : canReach items a b = true) :
    DepPath items a b := by
  unfold canReach at h
  have hmem := List.mem_of_elem_eq_true h
  have hinit : ∀ x ∈ items.foldl (fun acc it => if it.slug == a then acc ++ it.deps else acc) [],
      DepPath items a x := by
    have hfold : ∀ (ls : List PlanItem), (∀ z ∈ ls, z ∈ items) →
        ∀ (acc : List String), (∀ y ∈ acc, DepPath items a y) →
        ∀ y ∈ ls.foldl (fun acc it => if it.slug == a then acc ++ it.deps else acc) acc,
          DepPath items a y := by
      intro ls
      induction ls with
      | nil => intro _ acc hacc y hy; exact hacc y hy
      | cons z zs ih =>
        intro hsub acc hacc y hy
        simp only [List.foldl_cons] at hy
        apply ih (fun w hw => hsub w (List.mem_cons_of_mem z hw)) _ _ y hy
        intro w hw
        split at hw
        · next heq =>
          simp only [List.mem_append] at hw
          rcases hw with hw | hw
          · exact hacc w hw
          · have hza : z.slug = a := beq_iff_eq.mp heq
            exact DepPath.single ⟨z, hsub z List.mem_cons_self, hza, hw⟩
        · exact hacc w hw
    exact hfold items (fun z hz => hz) [] (fun _ h => nomatch h)
  exact reachLoop_sound items.length _ hinit b hmem

/-- Soundness of `disjointFiles`: `disjointFiles a b = true` implies `DisjointFiles a b`. -/
theorem disjointFiles_sound {a b : PlanItem} (h : disjointFiles a b = true) : DisjointFiles a b := by
  intro f hf hfb
  simp only [disjointFiles, List.all_eq_true] at h
  have hcon : b.files.contains f = true := List.elem_eq_true_of_mem hfb
  have hres := h f hf
  rw [hcon] at hres
  contradiction

/-- Any two concurrent items in a plan accepted by `findOverlappingParallel items = none` have disjoint files. -/
theorem parallel_disjoint_of_none {items : List PlanItem}
    (hnone : findOverlappingParallel items = none)
    {a b : PlanItem} (ha : a ∈ items) (hb : b ∈ items)
    (hconc : Concurrent items a b) :
    DisjointFiles a b := by
  rcases hconc with ⟨hne, hnab, hnba⟩
  have hnot_ab : canReach items a.slug b.slug = false :=
    Bool.eq_false_iff.mpr (fun ht => hnab (canReach_sound ht))
  have hnot_ba : canReach items b.slug a.slug = false :=
    Bool.eq_false_iff.mpr (fun ht => hnba (canReach_sound ht))
  have hne_bool : (a.slug != b.slug) = true := by simp [hne]
  have hdisj : disjointFiles a b = true := by
    by_cases hfalse : disjointFiles a b = true
    · exact hfalse
    · exfalso
      have hnd : disjointFiles a b = false := Bool.eq_false_iff.mpr hfalse
      have hinner : (items.findSome? fun b' =>
        if a.slug != b'.slug && !(canReach items a.slug b'.slug) && !(canReach items b'.slug a.slug) && !(disjointFiles a b') then
          some (a.slug, b'.slug)
        else
          none) ≠ none := by
        intro hin
        have hres := List.findSome?_eq_none_iff.mp hin b hb
        simp only [hne_bool, hnot_ab, hnot_ba, hnd, Bool.not_false, Bool.and_self, ↓reduceIte] at hres
        contradiction
      have houter := List.findSome?_eq_none_iff.mp hnone a ha
      exact hinner houter
  exact disjointFiles_sound hdisj

private theorem waveReady_no_dep_to_unlanded {items : List PlanItem} {landed : List String}
    (hnodup : findDuplicateSlug items = none)
    (hdc : LandedDownwardClosed items landed)
    {x y : PlanItem} (_hx : x ∈ items) (hxnot : x.slug ∉ landed)
    (hy : y ∈ items) (hydeps : ∀ d ∈ y.deps, d ∈ landed) :
    ¬ DepPath items y.slug x.slug := by
  intro hp
  have hnodup' := findDuplicateSlug_none_nodup hnodup
  have hdown_path : ∀ u v, u ∈ landed → DepPath items u v → v ∈ landed := by
    intro u v hu huv
    induction huv with
    | single hd => exact hdc _ _ hu hd
    | step hd _ ih => exact ih (hdc _ _ hu hd)
  have hmem_landed : ∀ v, DepPath items y.slug v → v ∈ landed := by
    intro v hv
    cases hv with
    | single hd =>
      rcases hd with ⟨it, hit, heq, hw⟩
      have hsame := hnodup' it hit y hy heq
      subst hsame
      exact hydeps v hw
    | @step _ w _ hd rest =>
      rcases hd with ⟨it, hit, heq, hw⟩
      have hsame := hnodup' it hit y hy heq
      subst hsame
      exact hdown_path w v (hydeps w hw) rest
  exact hxnot (hmem_landed x.slug hp)

/-- In a duplicate-free DAG with `findOverlappingParallel items = none`, any two distinct `waveReady`
    items in a downward-closed `landed` set are concurrent and have disjoint files. -/
theorem waveReady_disjoint {items : List PlanItem} {landed : List String}
    (hnodup : findDuplicateSlug items = none)
    (hnone : findOverlappingParallel items = none)
    (hdc : LandedDownwardClosed items landed)
    {a b : PlanItem} (ha : a ∈ waveReady items landed) (hb : b ∈ waveReady items landed)
    (hne : a.slug ≠ b.slug) :
    DisjointFiles a b := by
  simp only [waveReady, List.mem_filter, Bool.and_eq_true, List.all_eq_true] at ha hb
  have ha_not : a.slug ∉ landed := fun h => by
    have hc : landed.contains a.slug = true := List.elem_eq_true_of_mem h
    have h1 := ha.2.1; rw [hc] at h1; simp at h1
  have hb_not : b.slug ∉ landed := fun h => by
    have hc : landed.contains b.slug = true := List.elem_eq_true_of_mem h
    have h1 := hb.2.1; rw [hc] at h1; simp at h1
  have ha_deps : ∀ d ∈ a.deps, d ∈ landed := fun d hd => List.mem_of_elem_eq_true (ha.2.2 d hd)
  have hb_deps : ∀ d ∈ b.deps, d ∈ landed := fun d hd => List.mem_of_elem_eq_true (hb.2.2 d hd)
  have hnab := waveReady_no_dep_to_unlanded hnodup hdc hb.1 hb_not ha.1 ha_deps
  have hnba := waveReady_no_dep_to_unlanded hnodup hdc ha.1 ha_not hb.1 hb_deps
  exact parallel_disjoint_of_none hnone ha.1 hb.1 ⟨hne, hnab, hnba⟩

/-- Soundness of `findUnclosedSurface`: if `findUnclosedSurface items = none`, then `SurfaceClosed items`. -/
theorem surfaceClosed_of_none {items : List PlanItem}
    (hnone : findUnclosedSurface items = none) : SurfaceClosed items := by
  intro it hit
  unfold findUnclosedSurface at hnone
  have hfind : items.find? (fun it => !(itemSurfaceClosed items it)) = none := by
    cases hf : items.find? (fun it => !(itemSurfaceClosed items it)) with
    | none => rfl
    | some _ => simp [hf] at hnone
  have hclosed : itemSurfaceClosed items it = true := by
    by_cases hfalse : itemSurfaceClosed items it = true
    · exact hfalse
    · exfalso
      have hnot : (!(itemSurfaceClosed items it)) = true := by simp [Bool.eq_false_iff.mpr hfalse]
      have hres := List.find?_eq_none.mp hfind it hit
      rw [hnot] at hres
      contradiction
  simp only [itemSurfaceClosed, List.any_eq_true, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hclosed
  rcases hclosed with ⟨w, hw, hwrole, hreach⟩
  refine ⟨w, hw, hwrole, ?_⟩
  rcases hreach with heq | hr
  · exact Or.inl heq
  · exact Or.inr (canReach_sound hr)

/-- Master soundness theorem for `validateFeatureDagPlan`:
    1. If `plan.items = []`, then no deliverable in `deliverables` is selectable.
    2. If `plan.items ≠ []`, then `plan.targetDeliverable = some did` where `did` is the optimal
       selectable deliverable, every item targets `did`, the DAG is acyclic, all concurrent items
       have disjoint files, and `SurfaceClosed plan.items` holds. -/
theorem validateFeatureDagPlan_sound {deliverables : List Deliverable} {plan : FeatureDagPlan} {vp : ValidatedPlan}
    (hok : validateFeatureDagPlan deliverables plan = .ok vp) :
    vp.plan = plan ∧
    ((plan.items = [] ∧ plan.targetDeliverable = none ∧ ∀ d ∈ deliverables, isSelectable d = false) ∨
     (∃ best, selectDeliverable deliverables = some best ∧
        plan.targetDeliverable = some best.id ∧
        isSelectable best = true ∧
        (∀ it ∈ plan.items, it.deliverableId = best.id) ∧
        findDuplicateSlug plan.items = none ∧
        Acyclic plan.items ∧
        (∀ a ∈ plan.items, ∀ b ∈ plan.items, Concurrent plan.items a b → DisjointFiles a b) ∧
        SurfaceClosed plan.items)) := by
  unfold validateFeatureDagPlan at hok
  split at hok
  · simp at hok
  · cases hsel : selectDeliverable deliverables with
    | none =>
      simp only [hsel] at hok
      cases htd : plan.targetDeliverable with
      | some did => simp [htd] at hok
      | none =>
        simp only [htd] at hok
        split at hok
        · next hempty =>
          simp only [Except.ok.injEq] at hok
          subst hok
          exact ⟨rfl, Or.inl ⟨List.isEmpty_iff.mp hempty, rfl, (selectDeliverable_none_iff deliverables).mp hsel⟩⟩
        · simp at hok
    | some best =>
      simp only [hsel] at hok
      cases htd : plan.targetDeliverable with
      | none => simp [htd] at hok
      | some did =>
        simp only [htd] at hok
        split at hok
        · split at hok <;> simp at hok
        · next hne =>
          have hdid : did = best.id := by
            by_cases hcon : did = best.id
            · exact hcon
            · exfalso; exact hne (by simp [hcon])
          subst hdid
          split at hok
          · simp at hok
          · cases htarget : plan.items.find? (fun it => it.deliverableId != best.id) with
            | some _ => simp [htarget] at hok
            | none =>
              simp only [htarget] at hok
              cases hdup : findDuplicateSlug plan.items with
              | some _ => simp [hdup] at hok
              | none =>
                simp only [hdup] at hok
                cases hunk : findUnknownDep plan.items plan.items with
                | some _ => simp [hunk] at hok
                | none =>
                  simp only [hunk] at hok
                  cases hself : findSelfDep plan.items with
                  | some _ => simp [hself] at hok
                  | none =>
                    simp only [hself] at hok
                    split at hok
                    · simp at hok
                    · next hnotacyc =>
                      have hacyc : checkAcyclic plan.items = true := by
                        by_cases hc : checkAcyclic plan.items = true
                        · exact hc
                        · exfalso; exact hnotacyc (by simp [hc])
                      cases hover : findOverlappingParallel plan.items with
                      | some _ => simp [hover] at hok
                      | none =>
                        simp only [hover] at hok
                        cases hsurf : findUnclosedSurface plan.items with
                        | some _ => simp [hsurf] at hok
                        | none =>
                          simp only [hsurf, Except.ok.injEq] at hok
                          subst hok
                          refine ⟨rfl, Or.inr ⟨best, rfl, rfl, selectDeliverable_selectable hsel, ?_, rfl,
                            checkAcyclic_sound plan.items hdup hacyc, ?_, surfaceClosed_of_none hsurf⟩⟩
                          · intro it hit
                            have hres := List.find?_eq_none.mp htarget it hit
                            by_cases hne_id : it.deliverableId = best.id
                            · exact hne_id
                            · exfalso; exact hres (by simp [hne_id])
                          · intro a ha b hb hconc
                            exact parallel_disjoint_of_none hover ha hb hconc

/-! ## Non-Vacuity Witnesses -/

def wDeliverables : List Deliverable :=
  [ { id := "del-low", title := "Low impact", status := .open, impact := 10 }
  , { id := "del-blocked", title := "Blocked high", status := .open, impact := 99, externallyBlocked := true }
  , { id := "del-shipped", title := "Already shipped", status := .landed, impact := 100 }
  , { id := "del-high", title := "High impact", status := .open, impact := 50 }
  ]

def wValidPlan : FeatureDagPlan :=
  { initiativeId := "init-1"
    targetDeliverable := some "del-high"
    items :=
      [ { slug := "slice-contract", deliverableId := "del-high", role := .contract,
          files := ["spec/Contract.lean"], deps := [], priority := 0 }
      , { slug := "slice-core", deliverableId := "del-high", role := .core,
          files := ["impl/Core.lean"], deps := ["slice-contract"], priority := 1 }
      , { slug := "slice-ui", deliverableId := "del-high", role := .surface,
          files := ["ui/Page.svelte"], deps := ["slice-contract"], priority := 1 }
      , { slug := "slice-wire", deliverableId := "del-high", role := .wiring,
          files := ["impl/Route.lean"], deps := ["slice-core", "slice-ui"], priority := 2 }
      ] }

def wOverlapPlan : FeatureDagPlan :=
  { initiativeId := "init-1"
    targetDeliverable := some "del-high"
    items :=
      [ { slug := "slice-contract", deliverableId := "del-high", role := .contract,
          files := ["spec/Contract.lean"], deps := [], priority := 0 }
      , { slug := "slice-core", deliverableId := "del-high", role := .core,
          files := ["impl/Shared.lean"], deps := ["slice-contract"], priority := 1 }
      , { slug := "slice-ui", deliverableId := "del-high", role := .surface,
          files := ["impl/Shared.lean"], deps := ["slice-contract"], priority := 1 }
      , { slug := "slice-wire", deliverableId := "del-high", role := .wiring,
          files := ["impl/Route.lean"], deps := ["slice-core", "slice-ui"], priority := 2 }
      ] }

def wUnclosedPlan : FeatureDagPlan :=
  { initiativeId := "init-1"
    targetDeliverable := some "del-high"
    items :=
      [ { slug := "slice-contract", deliverableId := "del-high", role := .contract,
          files := ["spec/Contract.lean"], deps := [], priority := 0 }
      , { slug := "slice-core", deliverableId := "del-high", role := .core,
          files := ["impl/Core.lean"], deps := ["slice-contract"], priority := 1 }
      ] }

/-- Non-vacuity witness:
    1. `selectDeliverable` skips landed and externally-blocked deliverables and picks `del-high`.
    2. `validateFeatureDagPlan` accepts `wValidPlan` (parallel `slice-core` and `slice-ui` have disjoint files
       and `slice-wire` closes the surface).
    3. `validateFeatureDagPlan` refuses overlapping parallel files (`wOverlapPlan`) and unclosed surfaces (`wUnclosedPlan`). -/
theorem witness_feature_dag_plan :
    (selectDeliverable wDeliverables).map (·.id) = some "del-high" ∧
    validateFeatureDagPlan wDeliverables wValidPlan = .ok { plan := wValidPlan } ∧
    validateFeatureDagPlan wDeliverables wOverlapPlan = .error (.overlappingParallelFiles "slice-core" "slice-ui") ∧
    validateFeatureDagPlan wDeliverables wUnclosedPlan = .error (.unclosedSurface "slice-contract") := by
  refine ⟨rfl, rfl, rfl, rfl⟩

end LungSpec.FeatureDagPlan
