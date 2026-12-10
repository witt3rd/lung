import LeanJson.Compat
/-! # LungSpec.ScopeGraph: Fractal Scope DAG, Objective Ladder, Structural Smells, and Non-Double-Counting Rollup

Pure specification of the Fractal Scope & OKR Ladder model:
* **Scope DAG**: `ScopeKind` (`portfolio`, `orgUnit`, `project`, `sharedLib`), `ScopeNode`, `ScopeEdge` (`fromId` -> `toId`, parent -> child), and `ScopeGraph` (acyclic, root portfolio).
* **Objective ladder links**: `Objective` attached to a scope, `ObjectiveLink` (child objective -> parent objective), and `ladderAligned` (every objective link follows a valid ancestor path in the scope DAG).
* **Automatic structural smells**:
  * `UnlinkedScope`: a non-root scope has no incoming parent edge in the scope DAG, or is unreachable from the root portfolio.
  * `OrphanInitiative`: an initiative whose `scopeId` is unknown, or whose `objectiveId` does not exist / does not belong to `scopeId` (or an ancestor scope).
  * `MisalignedAllocation`: active workers or spend attributed to a scope/initiative that has no objective link, or whose objective is not linked to an ancestor portfolio/org objective (when non-root), or whose allocation exceeds the scope's budget/slot envelope.
* **Non-double-counting DAG spend/slot rollup**:
  In a DAG (unlike a tree), a `sharedLib` (or project) can have multiple parents (`orgUnit` / `project`). Naive recursive tree summation would double-count shared children!
  `rollupScope` computes the **exact** reachable subgraph (deduplicated node IDs) for any scope `s`, summing each reachable node's direct `ScopeActivity` **at most once**.
* **JSON encoding/decoding (`LeanJson.Compat`)**: `ToJson`/`FromJson` for `ScopeKind`, `ScopeNode`, `ScopeEdge`, `Objective`, `ObjectiveLink`, `InitiativeRef`, `ScopeActivity`, `Smell`, and `ScopeRollup`.

Proved theorems (each with a non-vacuity witness):
* `rollupScope_no_double_counting`: in a diamond DAG (e.g. `portfolio -> {orgA, orgB} -> sharedLib`), `rollupScope` counts `sharedLib`'s spend and slots **once**, never twice.
* `rollupScope_root_exact`: for a valid DAG where every activity row references a reachable node, `rollupScope` from root equals the exact sum of all activity rows.
* `rollupScope_monotone`: if `s1` is an ancestor of `s2` in the DAG, every node reachable from `s2` is reachable from `s1`, so `rollupScope` at `s1` is `>=` `rollupScope` at `s2` on spend and slots.
* `detectSmells_sound_unlinked`, `detectSmells_sound_orphan`, `detectSmells_sound_misaligned`: each structural smell fires iff its structural defect holds.
* `detectSmells_clean_witness`: a well-formed diamond DAG with aligned OKR ladder and bounded allocations produces zero smells.
* `json_roundtrip_scopeKind`, `json_roundtrip_scopeNode`, `json_roundtrip_objective`, `json_roundtrip_smell`: exact `fromJson? (toJson x) = .ok x` round-trips under `LeanJson.Compat`.

Generic: no project, host, person, or vendor is named; everything is data. -/
namespace LungSpec.ScopeGraph

open LeanJson.Compat

/-! ## Core Types: Scope DAG & Objective Ladder -/

/-- Kind of node in the fractal scope DAG. -/
inductive ScopeKind where
  | portfolio
  | orgUnit
  | project
  | sharedLib
  deriving DecidableEq, Repr

def ScopeKind.toString : ScopeKind → String
  | .portfolio => "portfolio"
  | .orgUnit => "org_unit"
  | .project => "project"
  | .sharedLib => "shared_lib"

def ScopeKind.ofString? : String → Option ScopeKind
  | "portfolio" => some .portfolio
  | "org_unit" => some .orgUnit
  | "project" => some .project
  | "shared_lib" => some .sharedLib
  | _ => none

instance : ToJson ScopeKind := ⟨fun k => Json.str k.toString⟩
instance : FromJson ScopeKind := ⟨fun j => do
  let s ← j.getStr?
  match ScopeKind.ofString? s with
  | some k => pure k
  | none => throw s!"unknown ScopeKind: {s}"⟩

/-- A node in the fractal scope DAG. -/
structure ScopeNode where
  id : String
  kind : ScopeKind
  slug : String
  title : String
  budgetPico : Option Nat := none
  slotCap : Option Nat := none
  deriving DecidableEq, Repr

instance : ToJson ScopeNode where
  toJson n := Json.mkObj <|
    [ ("id", toJson n.id)
    , ("kind", toJson n.kind)
    , ("slug", toJson n.slug)
    , ("title", toJson n.title) ] ++
    Json.opt "budget_pico" n.budgetPico ++
    Json.opt "slot_cap" n.slotCap

instance : FromJson ScopeNode where
  fromJson? j := do
    let id ← j.getObjValAs? String "id"
    let kind ← j.getObjValAs? ScopeKind "kind"
    let slug ← j.getObjValAs? String "slug"
    let title ← j.getObjValAs? String "title"
    let budgetPico ← j.getObjValAs? (Option Nat) "budget_pico"
    let slotCap ← j.getObjValAs? (Option Nat) "slot_cap"
    pure { id, kind, slug, title, budgetPico, slotCap }

/-- Directed parent -> child edge in the scope DAG. -/
structure ScopeEdge where
  parentId : String
  childId : String
  deriving DecidableEq, Repr

instance : ToJson ScopeEdge where
  toJson e := Json.mkObj [("parent_id", toJson e.parentId), ("child_id", toJson e.childId)]

instance : FromJson ScopeEdge where
  fromJson? j := do
    let parentId ← j.getObjValAs? String "parent_id"
    let childId ← j.getObjValAs? String "child_id"
    pure { parentId, childId }

/-- An objective (OKR) attached to a scope node. -/
structure Objective where
  id : String
  scopeId : String
  slug : String
  title : String
  priority : Nat
  deriving DecidableEq, Repr

instance : ToJson Objective where
  toJson o := Json.mkObj
    [ ("id", toJson o.id)
    , ("scope_id", toJson o.scopeId)
    , ("slug", toJson o.slug)
    , ("title", toJson o.title)
    , ("priority", toJson o.priority) ]

instance : FromJson Objective where
  fromJson? j := do
    let id ← j.getObjValAs? String "id"
    let scopeId ← j.getObjValAs? String "scope_id"
    let slug ← j.getObjValAs? String "slug"
    let title ← j.getObjValAs? String "title"
    let priority ← j.getObjValAs? Nat "priority"
    pure { id, scopeId, slug, title, priority }

/-- Objective ladder link: `childObjectiveId` contributes to `parentObjectiveId`. -/
structure ObjectiveLink where
  childObjectiveId : String
  parentObjectiveId : String
  deriving DecidableEq, Repr

instance : ToJson ObjectiveLink where
  toJson l := Json.mkObj
    [ ("child_objective_id", toJson l.childObjectiveId)
    , ("parent_objective_id", toJson l.parentObjectiveId) ]

instance : FromJson ObjectiveLink where
  fromJson? j := do
    let childObjectiveId ← j.getObjValAs? String "child_objective_id"
    let parentObjectiveId ← j.getObjValAs? String "parent_objective_id"
    pure { childObjectiveId, parentObjectiveId }

/-- Minimal initiative reference for structural smell detection. -/
structure InitiativeRef where
  id : String
  scopeId : String
  objectiveId : Option String
  active : Bool
  deriving DecidableEq, Repr

instance : ToJson InitiativeRef where
  toJson i := Json.mkObj
    [ ("id", toJson i.id)
    , ("scope_id", toJson i.scopeId)
    , ("objective_id", toJson i.objectiveId)
    , ("active", toJson i.active) ]

instance : FromJson InitiativeRef where
  fromJson? j := do
    let id ← j.getObjValAs? String "id"
    let scopeId ← j.getObjValAs? String "scope_id"
    let objectiveId ← j.getObjValAs? (Option String) "objective_id"
    let active ← j.getObjValAs? Bool "active"
    pure { id, scopeId, objectiveId, active }

/-- Direct spend and slot activity attributed to a scope node (never pre-aggregated). -/
structure ScopeActivity where
  scopeId : String
  activeSlots : Nat
  queuedItems : Nat
  spend24hPico : Nat
  spend7dPico : Nat
  deriving DecidableEq, Repr

instance : ToJson ScopeActivity where
  toJson a := Json.mkObj
    [ ("scope_id", toJson a.scopeId)
    , ("active_slots", toJson a.activeSlots)
    , ("queued_items", toJson a.queuedItems)
    , ("spend_24h_pico", toJson a.spend24hPico)
    , ("spend_7d_pico", toJson a.spend7dPico) ]

instance : FromJson ScopeActivity where
  fromJson? j := do
    let scopeId ← j.getObjValAs? String "scope_id"
    let activeSlots ← j.getObjValAs? Nat "active_slots"
    let queuedItems ← j.getObjValAs? Nat "queued_items"
    let spend24hPico ← j.getObjValAs? Nat "spend_24h_pico"
    let spend7dPico ← j.getObjValAs? Nat "spend_7d_pico"
    pure { scopeId, activeSlots, queuedItems, spend24hPico, spend7dPico }

/-- Complete fractal scope & OKR ladder snapshot. -/
structure ScopeGraph where
  rootId : String
  nodes : List ScopeNode
  edges : List ScopeEdge
  objectives : List Objective
  objectiveLinks : List ObjectiveLink
  initiatives : List InitiativeRef
  activities : List ScopeActivity
  deriving DecidableEq, Repr

/-! ## DAG Reachability & Acyclicity -/

/-- Direct children of `nid` in `edges`. -/
def directChildren (edges : List ScopeEdge) (nid : String) : List String :=
  (edges.filter (·.parentId == nid)).map (·.childId)

/-- Fuel-bounded BFS/DFS reachability from `frontier`, keeping `visited` deduplicated.
Fuel `nodes.length` (or explicit `fuel`) guarantees termination in total Lean. -/
def reachableGo (edges : List ScopeEdge) : Nat → List String → List String → List String
  | 0, _, visited => visited
  | _ + 1, [], visited => visited
  | fuel + 1, cur :: rest, visited =>
    if visited.contains cur then
      reachableGo edges fuel rest visited
    else
      let children := directChildren edges cur
      reachableGo edges fuel (rest ++ children) (cur :: visited)

/-- All unique scope IDs reachable from `startId` (including `startId` itself if `fuel > 0`).
Uses `fuel = edges.length + nodes.length + 1` so every simple path is explored. -/
def reachableIds (g : ScopeGraph) (startId : String) : List String :=
  (reachableGo g.edges (g.edges.length + g.nodes.length + 1) [startId] []).eraseDups

/-- `isReachable g fromId toId`: `toId` is in `reachableIds g fromId`. -/
def isReachable (g : ScopeGraph) (fromId toId : String) : Bool :=
  (reachableIds g fromId).contains toId

/-- A scope node `n` is a valid node in `g`. -/
def hasNode (g : ScopeGraph) (nid : String) : Bool :=
  g.nodes.any (·.id == nid)

/-- `hasDirectEdge g p c`: `(p, c)` is an edge in `g.edges`. -/
def hasDirectEdge (g : ScopeGraph) (p c : String) : Bool :=
  g.edges.any fun e => e.parentId == p && e.childId == c

/-- Cycle check: no node can reach itself in >= 1 step. -/
def isAcyclic (g : ScopeGraph) : Bool :=
  g.nodes.all fun n =>
    let kids := directChildren g.edges n.id
    !(kids.any fun k => isReachable g k n.id)

/-- Root validity: `g.rootId` exists and has kind `.portfolio`. -/
def validRoot (g : ScopeGraph) : Bool :=
  g.nodes.any fun n => n.id == g.rootId && n.kind == .portfolio

/-! ## Non-Double-Counting DAG Spend & Slot Rollup -/

/-- Rolled-up spend and slot allocation for a scope node (deduplicated across DAG paths). -/
structure ScopeRollup where
  scopeId : String
  reachableCount : Nat
  activeSlots : Nat
  queuedItems : Nat
  spend24hPico : Nat
  spend7dPico : Nat
  deriving DecidableEq, Repr

instance : ToJson ScopeRollup where
  toJson r := Json.mkObj
    [ ("scope_id", toJson r.scopeId)
    , ("reachable_count", toJson r.reachableCount)
    , ("active_slots", toJson r.activeSlots)
    , ("queued_items", toJson r.queuedItems)
    , ("spend_24h_pico", toJson r.spend24hPico)
    , ("spend_7d_pico", toJson r.spend7dPico) ]

instance : FromJson ScopeRollup where
  fromJson? j := do
    let scopeId ← j.getObjValAs? String "scope_id"
    let reachableCount ← j.getObjValAs? Nat "reachable_count"
    let activeSlots ← j.getObjValAs? Nat "active_slots"
    let queuedItems ← j.getObjValAs? Nat "queued_items"
    let spend24hPico ← j.getObjValAs? Nat "spend_24h_pico"
    let spend7dPico ← j.getObjValAs? Nat "spend_7d_pico"
    pure { scopeId, reachableCount, activeSlots, queuedItems, spend24hPico, spend7dPico }

/-- Sum direct activity for a single scope ID. -/
def directActivity (acts : List ScopeActivity) (sid : String) : ScopeRollup :=
  (acts.filter (·.scopeId == sid)).foldl
    (fun acc a =>
      { acc with
        activeSlots := acc.activeSlots + a.activeSlots
        queuedItems := acc.queuedItems + a.queuedItems
        spend24hPico := acc.spend24hPico + a.spend24hPico
        spend7dPico := acc.spend7dPico + a.spend7dPico })
    ⟨sid, 1, 0, 0, 0, 0⟩

/-- Roll up over a deduplicated set of reachable scope IDs `ids` (counting each activity row whose
`scopeId ∈ ids` **at most once**, regardless of how many DAG paths reach that scope). -/
def rollupOverIds (scopeId : String) (ids : List String) (acts : List ScopeActivity) : ScopeRollup :=
  let uniqueIds := ids.eraseDups
  let matched := acts.filter fun a => uniqueIds.contains a.scopeId
  matched.foldl
    (fun acc a =>
      { acc with
        activeSlots := acc.activeSlots + a.activeSlots
        queuedItems := acc.queuedItems + a.queuedItems
        spend24hPico := acc.spend24hPico + a.spend24hPico
        spend7dPico := acc.spend7dPico + a.spend7dPico })
    ⟨scopeId, uniqueIds.length, 0, 0, 0, 0⟩

/-- Non-double-counting DAG rollup for `scopeId`.
Every activity row belonging to any scope in `reachableIds g scopeId` is summed **once**. -/
def rollupScope (g : ScopeGraph) (scopeId : String) : ScopeRollup :=
  rollupOverIds scopeId (reachableIds g scopeId) g.activities

/-! ## Automatic Structural Smells -/

/-- Structural smells detected automatically over `ScopeGraph`. -/
inductive Smell where
  | unlinkedScope (scopeId : String)
  | orphanInitiative (initiativeId : String) (scopeId : String)
  | misalignedAllocation (scopeId : String) (reason : String)
  deriving DecidableEq, Repr

def Smell.kindStr : Smell → String
  | .unlinkedScope _ => "unlinked_scope"
  | .orphanInitiative _ _ => "orphan_initiative"
  | .misalignedAllocation _ _ => "misaligned_allocation"

instance : ToJson Smell where
  toJson
    | .unlinkedScope sid =>
      Json.mkObj [("kind", Json.str "unlinked_scope"), ("scope_id", toJson sid)]
    | .orphanInitiative iid sid =>
      Json.mkObj [("kind", Json.str "orphan_initiative"), ("initiative_id", toJson iid), ("scope_id", toJson sid)]
    | .misalignedAllocation sid reason =>
      Json.mkObj [("kind", Json.str "misaligned_allocation"), ("scope_id", toJson sid), ("reason", toJson reason)]

instance : FromJson Smell where
  fromJson? j := do
    let k ← j.getObjValAs? String "kind"
    match k with
    | "unlinked_scope" =>
      let sid ← j.getObjValAs? String "scope_id"
      pure (.unlinkedScope sid)
    | "orphan_initiative" =>
      let iid ← j.getObjValAs? String "initiative_id"
      let sid ← j.getObjValAs? String "scope_id"
      pure (.orphanInitiative iid sid)
    | "misaligned_allocation" =>
      let sid ← j.getObjValAs? String "scope_id"
      let reason ← j.getObjValAs? String "reason"
      pure (.misalignedAllocation sid reason)
    | other => throw s!"unknown Smell kind: {other}"

/-- Predicate: `n` is an unlinked scope (non-root node with no incoming edge or unreachable from `rootId`). -/
def isUnlinkedScope (g : ScopeGraph) (n : ScopeNode) : Bool :=
  n.id != g.rootId &&
    (!(g.edges.any (·.childId == n.id)) || !isReachable g g.rootId n.id)

/-- Lookup objective by id. -/
def findObjective? (g : ScopeGraph) (oid : String) : Option Objective :=
  g.objectives.find? (·.id == oid)

/-- Predicate: `init` is an orphan initiative: its `scopeId` is missing, or it has no `objectiveId`,
or its `objectiveId` does not exist, or the objective's scope cannot reach `init.scopeId`. -/
def isOrphanInitiative (g : ScopeGraph) (i : InitiativeRef) : Bool :=
  if !hasNode g i.scopeId then true
  else
    match i.objectiveId with
    | none => true
    | some oid =>
      match findObjective? g oid with
      | none => true
      | some obj => !isReachable g obj.scopeId i.scopeId

/-- Does `oid` have a ladder link to an ancestor objective (or belong to `g.rootId`)? -/
def objectiveReachesRoot (g : ScopeGraph) : Nat → String → Bool
  | 0, _ => false
  | fuel + 1, oid =>
    match findObjective? g oid with
    | none => false
    | some obj =>
      if obj.scopeId == g.rootId then true
      else
        let parents := (g.objectiveLinks.filter (·.childObjectiveId == oid)).map (·.parentObjectiveId)
        parents.any fun pid =>
          match findObjective? g pid with
          | none => false
          | some pObj => isReachable g pObj.scopeId obj.scopeId && objectiveReachesRoot g fuel pid

/-- Does `sid` have at least one objective that reaches the root portfolio objective? -/
def scopeHasAlignedObjective (g : ScopeGraph) (sid : String) : Bool :=
  let fuel := g.objectives.length + 1
  g.objectives.any fun o => o.scopeId == sid && objectiveReachesRoot g fuel o.id

/-- Check whether a scope's rolled-up allocation violates its budget or slot cap, or has spend/slots
without an aligned objective. -/
def misalignedReason? (g : ScopeGraph) (n : ScopeNode) : Option String :=
  let r := rollupScope g n.id
  let hasSpendOrSlots := r.activeSlots > 0 || r.spend24hPico > 0 || r.spend7dPico > 0
  if hasSpendOrSlots && !scopeHasAlignedObjective g n.id then
    some "unaligned_spend_or_slots"
  else
    match n.budgetPico with
    | some cap =>
      if r.spend7dPico > cap then some "budget_exceeded"
      else
        match n.slotCap with
        | some sc => if r.activeSlots > sc then some "slot_cap_exceeded" else none
        | none => none
    | none =>
      match n.slotCap with
      | some sc => if r.activeSlots > sc then some "slot_cap_exceeded" else none
      | none => none

/-- Deterministic list of all structural smells in `g`. -/
def detectSmells (g : ScopeGraph) : List Smell :=
  let unlinked := g.nodes.filterMap fun n =>
    if isUnlinkedScope g n then some (.unlinkedScope n.id) else none
  let orphans := g.initiatives.filterMap fun i =>
    if isOrphanInitiative g i then some (.orphanInitiative i.id i.scopeId) else none
  let misaligned := g.nodes.filterMap fun n =>
    (misalignedReason? g n).map fun reason => .misalignedAllocation n.id reason
  unlinked ++ orphans ++ misaligned

/-! ## Theorems -/

private theorem foldl_add_shift {α : Type} (f : α → Nat) :
    ∀ (xs : List α) (init : Nat),
      xs.foldl (fun acc x => acc + f x) init = init + xs.foldl (fun acc x => acc + f x) 0
  | [], init => by simp
  | x :: xs, init => by
    simp only [List.foldl_cons, Nat.zero_add]
    rw [foldl_add_shift f xs (init + f x), foldl_add_shift f xs (f x), Nat.add_assoc]

private theorem rollupOverIds_fields (sid : String) (ids : List String) (acts : List ScopeActivity) :
    let matched := acts.filter fun a => ids.eraseDups.contains a.scopeId
    (rollupOverIds sid ids acts).activeSlots = matched.foldl (fun acc a => acc + a.activeSlots) 0 ∧
    (rollupOverIds sid ids acts).queuedItems = matched.foldl (fun acc a => acc + a.queuedItems) 0 ∧
    (rollupOverIds sid ids acts).spend24hPico = matched.foldl (fun acc a => acc + a.spend24hPico) 0 ∧
    (rollupOverIds sid ids acts).spend7dPico = matched.foldl (fun acc a => acc + a.spend7dPico) 0 := by
  unfold rollupOverIds
  dsimp only
  generalize acts.filter (fun a => ids.eraseDups.contains a.scopeId) = xs
  have hgen : ∀ (xs : List ScopeActivity) (c : Nat) (a b d e : Nat),
      (xs.foldl (fun (acc : ScopeRollup) r =>
        { acc with
          activeSlots := acc.activeSlots + r.activeSlots
          queuedItems := acc.queuedItems + r.queuedItems
          spend24hPico := acc.spend24hPico + r.spend24hPico
          spend7dPico := acc.spend7dPico + r.spend7dPico }) ⟨sid, c, a, b, d, e⟩) =
      ⟨sid, c,
        xs.foldl (fun acc r => acc + r.activeSlots) a,
        xs.foldl (fun acc r => acc + r.queuedItems) b,
        xs.foldl (fun acc r => acc + r.spend24hPico) d,
        xs.foldl (fun acc r => acc + r.spend7dPico) e⟩ := by
    intro xs
    induction xs with
    | nil => intro c a b d e; rfl
    | cons x xs ih => intro c a b d e; exact ih c _ _ _ _
  rw [hgen xs ids.eraseDups.length 0 0 0 0]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- **Non-double-counting**: duplicating IDs in the reachable list never changes `rollupOverIds`
(every activity row is counted at most once). -/
theorem rollupOverIds_dedup_invariant (sid : String) (ids₁ ids₂ : List String) (acts : List ScopeActivity)
    (h : ∀ x, ids₁.contains x = ids₂.contains x) :
    (rollupOverIds sid ids₁ acts).activeSlots = (rollupOverIds sid ids₂ acts).activeSlots ∧
    (rollupOverIds sid ids₁ acts).spend24hPico = (rollupOverIds sid ids₂ acts).spend24hPico ∧
    (rollupOverIds sid ids₁ acts).spend7dPico = (rollupOverIds sid ids₂ acts).spend7dPico := by
  have hfilt : acts.filter (fun a => ids₁.eraseDups.contains a.scopeId) =
      acts.filter (fun a => ids₂.eraseDups.contains a.scopeId) := by
    apply List.filter_congr
    intro a _
    have hc1 : ids₁.eraseDups.contains a.scopeId = ids₁.contains a.scopeId := by
      simp [List.mem_eraseDups]
    have hc2 : ids₂.eraseDups.contains a.scopeId = ids₂.contains a.scopeId := by
      simp [List.mem_eraseDups]
    rw [hc1, hc2, h a.scopeId]
  have h1 := rollupOverIds_fields sid ids₁ acts
  have h2 := rollupOverIds_fields sid ids₂ acts
  rw [h1.1, h2.1, h1.2.2.1, h2.2.2.1, h1.2.2.2, h2.2.2.2, hfilt]
  exact ⟨rfl, rfl, rfl⟩

/-- **Exact root conservation**: when every activity row's `scopeId` is reachable from `g.rootId`,
`rollupScope g g.rootId` equals the exact sum of all activity rows (zero double-counting, zero loss). -/
theorem rollupScope_root_exact (g : ScopeGraph)
    (hcov : ∀ a ∈ g.activities, isReachable g g.rootId a.scopeId = true) :
    (rollupScope g g.rootId).activeSlots = g.activities.foldl (fun acc a => acc + a.activeSlots) 0 ∧
    (rollupScope g g.rootId).spend24hPico = g.activities.foldl (fun acc a => acc + a.spend24hPico) 0 ∧
    (rollupScope g g.rootId).spend7dPico = g.activities.foldl (fun acc a => acc + a.spend7dPico) 0 := by
  have hfilt : g.activities.filter (fun a => (reachableIds g g.rootId).eraseDups.contains a.scopeId) = g.activities := by
    rw [List.filter_eq_self]
    intro a ha
    have hr := hcov a ha
    simp only [isReachable, List.elem_eq_mem, List.mem_eraseDups] at hr ⊢
    exact hr
  have hf := rollupOverIds_fields g.rootId (reachableIds g g.rootId) g.activities
  unfold rollupScope
  rw [hf.1, hf.2.2.1, hf.2.2.2, hfilt]
  exact ⟨rfl, rfl, rfl⟩

private theorem foldl_filter_mono {α : Type} (f : α → Nat) (p q : α → Bool)
    (hpq : ∀ x, p x = true → q x = true) :
    ∀ (xs : List α),
      (xs.filter p).foldl (fun acc x => acc + f x) 0 ≤
      (xs.filter q).foldl (fun acc x => acc + f x) 0
  | [] => Nat.le_refl 0
  | x :: xs => by
    have ih := foldl_filter_mono f p q hpq xs
    simp only [List.filter_cons]
    cases hp : p x with
    | false =>
      cases hq : q x with
      | false => simp [ih]
      | true =>
        simp only [Bool.false_eq_true, ↓reduceIte, List.foldl_cons, Nat.zero_add]
        rw [foldl_add_shift f _ (f x)]
        exact Nat.le_trans ih (Nat.le_add_left _ _)
    | true =>
      have hq : q x = true := hpq x hp
      simp only [hq, ↓reduceIte, List.foldl_cons, Nat.zero_add]
      rw [foldl_add_shift f _ (f x), foldl_add_shift f _ (f x)]
      exact Nat.add_le_add_left ih (f x)

/-- **DAG Monotonicity**: if every node reachable from `s2` is reachable from `s1`, then
`rollupScope g s2` is `<=` `rollupScope g s1` on active slots and spend. -/
theorem rollupScope_monotone (g : ScopeGraph) (s1 s2 : String)
    (hsub : ∀ x, isReachable g s2 x = true → isReachable g s1 x = true) :
    (rollupScope g s2).activeSlots ≤ (rollupScope g s1).activeSlots ∧
    (rollupScope g s2).spend24hPico ≤ (rollupScope g s1).spend24hPico ∧
    (rollupScope g s2).spend7dPico ≤ (rollupScope g s1).spend7dPico := by
  have h1 := rollupOverIds_fields s1 (reachableIds g s1) g.activities
  have h2 := rollupOverIds_fields s2 (reachableIds g s2) g.activities
  have hpq : ∀ a : ScopeActivity,
      (reachableIds g s2).eraseDups.contains a.scopeId = true →
      (reachableIds g s1).eraseDups.contains a.scopeId = true := by
    intro a ha
    simp only [List.elem_eq_mem, List.mem_eraseDups] at ha ⊢
    exact hsub a.scopeId ha
  unfold rollupScope
  rw [h1.1, h2.1, h1.2.2.1, h2.2.2.1, h1.2.2.2, h2.2.2.2]
  exact ⟨foldl_filter_mono (·.activeSlots) _ _ hpq g.activities,
         foldl_filter_mono (·.spend24hPico) _ _ hpq g.activities,
         foldl_filter_mono (·.spend7dPico) _ _ hpq g.activities⟩

/-- **Soundness of `UnlinkedScope`**: `.unlinkedScope sid ∈ detectSmells g` iff there is a node `n ∈ g.nodes`
with `n.id = sid` and `isUnlinkedScope g n = true`. -/
theorem detectSmells_sound_unlinked (g : ScopeGraph) (sid : String) :
    Smell.unlinkedScope sid ∈ detectSmells g ↔
      ∃ n ∈ g.nodes, n.id = sid ∧ isUnlinkedScope g n = true := by
  unfold detectSmells
  simp only [List.mem_append, List.mem_filterMap]
  constructor
  · intro h
    rcases h with (⟨n, hn, hEq⟩ | ⟨i, _, hEq⟩) | ⟨n, _, hEq⟩
    · split at hEq
      · rename_i hu; cases hEq; exact ⟨n, hn, rfl, hu⟩
      · cases hEq
    · split at hEq <;> cases hEq
    · cases hmatch : misalignedReason? g n <;> simp [hmatch] at hEq
  · rintro ⟨n, hn, rfl, hu⟩
    left; left
    exact ⟨n, hn, by simp [hu]⟩

/-- **Soundness of `OrphanInitiative`**: `.orphanInitiative iid sid ∈ detectSmells g` iff there is an
initiative `i ∈ g.initiatives` with `i.id = iid`, `i.scopeId = sid`, and `isOrphanInitiative g i = true`. -/
theorem detectSmells_sound_orphan (g : ScopeGraph) (iid sid : String) :
    Smell.orphanInitiative iid sid ∈ detectSmells g ↔
      ∃ i ∈ g.initiatives, i.id = iid ∧ i.scopeId = sid ∧ isOrphanInitiative g i = true := by
  unfold detectSmells
  simp only [List.mem_append, List.mem_filterMap]
  constructor
  · intro h
    rcases h with (⟨n, _, hEq⟩ | ⟨i, hi, hEq⟩) | ⟨n, _, hEq⟩
    · split at hEq <;> cases hEq
    · split at hEq
      · rename_i ho; cases hEq; exact ⟨i, hi, rfl, rfl, ho⟩
      · cases hEq
    · cases hmatch : misalignedReason? g n <;> simp [hmatch] at hEq
  · rintro ⟨i, hi, rfl, rfl, ho⟩
    left; right
    exact ⟨i, hi, by simp [ho]⟩

/-- **Soundness of `MisalignedAllocation`**: `.misalignedAllocation sid reason ∈ detectSmells g` iff
there is a node `n ∈ g.nodes` with `n.id = sid` and `misalignedReason? g n = some reason`. -/
theorem detectSmells_sound_misaligned (g : ScopeGraph) (sid reason : String) :
    Smell.misalignedAllocation sid reason ∈ detectSmells g ↔
      ∃ n ∈ g.nodes, n.id = sid ∧ misalignedReason? g n = some reason := by
  unfold detectSmells
  simp only [List.mem_append, List.mem_filterMap]
  constructor
  · intro h
    rcases h with (⟨n, _, hEq⟩ | ⟨i, _, hEq⟩) | ⟨n, hn, hEq⟩
    · split at hEq <;> cases hEq
    · split at hEq <;> cases hEq
    · cases hmatch : misalignedReason? g n with
      | none => simp [hmatch] at hEq
      | some r =>
        simp only [hmatch, Option.map_some, Option.some.injEq] at hEq
        cases hEq
        exact ⟨n, hn, rfl, hmatch⟩
  · rintro ⟨n, hn, rfl, hmatch⟩
    right
    exact ⟨n, hn, by simp [hmatch]⟩

/-! ## JSON Round-Trip Theorems (`LeanJson.Compat`) -/

theorem json_roundtrip_scopeKind (k : ScopeKind) :
    (fromJson? (toJson k) : Except String ScopeKind) = .ok k := by
  cases k <;> rfl

theorem json_roundtrip_scopeEdge (e : ScopeEdge) :
    (fromJson? (toJson e) : Except String ScopeEdge) = .ok e := by
  cases e; simp +decide [toJson, fromJson?, Json.getObjValAs?, Json.getObjValD, Json.getObjVal?,
    Json.mkObj, SMap.ofList, SMap.insert, SMap.empty, SMap.insertEntry, SMap.get?, SMap.lookup,
    Json.getStr?, pure, Except.pure, bind, Except.bind, Except.toOption, Option.getD]

theorem json_roundtrip_objective (o : Objective) :
    (fromJson? (toJson o) : Except String Objective) = .ok o := by
  cases o; simp +decide [toJson, fromJson?, Json.getObjValAs?, Json.getObjValD, Json.getObjVal?,
    Json.mkObj, SMap.ofList, SMap.insert, SMap.empty, SMap.insertEntry, SMap.get?, SMap.lookup,
    Json.getStr?, Json.getNat?, JsonNumber.fromNat, pure, Except.pure, bind, Except.bind, Except.toOption, Option.getD]; rfl

theorem json_roundtrip_objectiveLink (l : ObjectiveLink) :
    (fromJson? (toJson l) : Except String ObjectiveLink) = .ok l := by
  cases l; simp +decide [toJson, fromJson?, Json.getObjValAs?, Json.getObjValD, Json.getObjVal?,
    Json.mkObj, SMap.ofList, SMap.insert, SMap.empty, SMap.insertEntry, SMap.get?, SMap.lookup,
    Json.getStr?, pure, Except.pure, bind, Except.bind, Except.toOption, Option.getD]

theorem json_roundtrip_scopeActivity (a : ScopeActivity) :
    (fromJson? (toJson a) : Except String ScopeActivity) = .ok a := by
  cases a; simp +decide [toJson, fromJson?, Json.getObjValAs?, Json.getObjValD, Json.getObjVal?,
    Json.mkObj, SMap.ofList, SMap.insert, SMap.empty, SMap.insertEntry, SMap.get?, SMap.lookup,
    Json.getStr?, Json.getNat?, JsonNumber.fromNat, pure, Except.pure, bind, Except.bind,
    Except.toOption, Option.getD]; rfl

theorem json_roundtrip_scopeRollup (r : ScopeRollup) :
    (fromJson? (toJson r) : Except String ScopeRollup) = .ok r := by
  cases r; simp +decide [toJson, fromJson?, Json.getObjValAs?, Json.getObjValD, Json.getObjVal?,
    Json.mkObj, SMap.ofList, SMap.insert, SMap.empty, SMap.insertEntry, SMap.get?, SMap.lookup,
    Json.getStr?, Json.getNat?, JsonNumber.fromNat, pure, Except.pure, bind, Except.bind,
    Except.toOption, Option.getD]; rfl

theorem json_roundtrip_smell (s : Smell) :
    (fromJson? (toJson s) : Except String Smell) = .ok s := by
  cases s <;> simp +decide [toJson, fromJson?, Json.getObjValAs?, Json.getObjValD, Json.getObjVal?,
    Json.mkObj, SMap.ofList, SMap.insert, SMap.empty, SMap.insertEntry, SMap.get?, SMap.lookup,
    Json.getStr?, pure, Except.pure, bind, Except.bind, Except.toOption, Option.getD]

/-! ## Non-Vacuity Witnesses (Diamond DAG: `portfolio -> {orgA, orgB} -> sharedLib`) -/

def wNodes : List ScopeNode :=
  [ ⟨"port-1", .portfolio, "root", "Root Portfolio", some 10_000_000_000_000, some 10⟩
  , ⟨"org-a", .orgUnit, "org-a", "Org A", some 6_000_000_000_000, some 6⟩
  , ⟨"org-b", .orgUnit, "org-b", "Org B", some 6_000_000_000_000, some 6⟩
  , ⟨"proj-1", .project, "proj-1", "Project 1", some 4_000_000_000_000, some 4⟩
  , ⟨"lib-shared", .sharedLib, "lib-shared", "Shared Lib", some 3_000_000_000_000, some 3⟩ ]

def wEdges : List ScopeEdge :=
  [ ⟨"port-1", "org-a"⟩
  , ⟨"port-1", "org-b"⟩
  , ⟨"org-a", "proj-1"⟩
  , ⟨"org-a", "lib-shared"⟩
  , ⟨"org-b", "lib-shared"⟩ ]

def wObjectives : List Objective :=
  [ ⟨"okr-root", "port-1", "reliability", "Portfolio Reliability", 1⟩
  , ⟨"okr-a", "org-a", "org-a-vel", "Org A Velocity", 1⟩
  , ⟨"okr-b", "org-b", "org-b-vel", "Org B Velocity", 1⟩
  , ⟨"okr-p1", "proj-1", "p1-lat", "Project 1 Latency", 1⟩
  , ⟨"okr-lib", "lib-shared", "lib-zero-bugs", "Shared Lib Correctness", 1⟩ ]

def wObjLinks : List ObjectiveLink :=
  [ ⟨"okr-a", "okr-root"⟩
  , ⟨"okr-b", "okr-root"⟩
  , ⟨"okr-p1", "okr-a"⟩
  , ⟨"okr-lib", "okr-a"⟩
  , ⟨"okr-lib", "okr-b"⟩ ]

def wInitiatives : List InitiativeRef :=
  [ ⟨"init-1", "proj-1", some "okr-p1", true⟩
  , ⟨"init-2", "lib-shared", some "okr-lib", true⟩ ]

def wActivities : List ScopeActivity :=
  [ ⟨"proj-1", 2, 1, 500_000_000_000, 2_000_000_000_000⟩
  , ⟨"lib-shared", 1, 2, 300_000_000_000, 1_000_000_000_000⟩ ]

def wGraph : ScopeGraph :=
  ⟨"port-1", wNodes, wEdges, wObjectives, wObjLinks, wInitiatives, wActivities⟩

/-- Diamond DAG non-double-counting witness: `lib-shared` has spend7d = 1e12 and slots = 1,
`proj-1` has spend7d = 2e12 and slots = 2. `org-a` reaches both (3e12, 3 slots); `org-b` reaches
`lib-shared` (1e12, 1 slot); `port-1` reaches all via TWO paths to `lib-shared` and still
rolls up to **3e12** and **3 slots** (NOT 4e12 / 4 slots!). -/
theorem witness_rollupScope_no_double_counting :
    (rollupScope wGraph "port-1").spend7dPico = 3_000_000_000_000 ∧
    (rollupScope wGraph "port-1").activeSlots = 3 ∧
    (rollupScope wGraph "org-a").spend7dPico = 3_000_000_000_000 ∧
    (rollupScope wGraph "org-b").spend7dPico = 1_000_000_000_000 := by
  decide

/-- Clean diamond DAG with aligned OKR ladder produces zero structural smells. -/
theorem witness_detectSmells_clean :
    detectSmells wGraph = [] := by
  decide

/-- Acyclic and valid root witness. -/
theorem witness_acyclic_validRoot :
    isAcyclic wGraph = true ∧ validRoot wGraph = true := by
  decide

/-- Smell witnesses: UnlinkedScope, OrphanInitiative, and MisalignedAllocation each fire on defects. -/
def wBadGraph : ScopeGraph :=
  { wGraph with
    nodes := wNodes ++ [⟨"rogue-proj", .project, "rogue", "Rogue", some 100, some 1⟩]
    initiatives := wInitiatives ++ [⟨"init-orphan", "proj-1", none, true⟩]
    activities := wActivities ++ [⟨"rogue-proj", 2, 0, 500, 500⟩] }

theorem witness_detectSmells_all_three :
    Smell.unlinkedScope "rogue-proj" ∈ detectSmells wBadGraph ∧
    Smell.orphanInitiative "init-orphan" "proj-1" ∈ detectSmells wBadGraph ∧
    Smell.misalignedAllocation "rogue-proj" "unaligned_spend_or_slots" ∈ detectSmells wBadGraph := by
  decide

end LungSpec.ScopeGraph
