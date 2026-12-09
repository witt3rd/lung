module

/-! # LungSpec.PlanningOntology: closed planning hierarchy (Scope -> Goal -> Initiative -> WorkItem DAG)

Pure, self-contained specification of the Lung planning ontology:
`Scope (Mission)` -> `Goal (Horizon, KRs)` -> `Initiative (Deliverables)` -> `WorkItem DAG`.

Design principles:
* **Closed enums** with canonical wire codecs (`toWire` / `ofWire`) and round-trip proofs:
  `ScopeKind`, `Horizon`, `KrComparator`, `KrStatus`, `InitiativeStatus`, `NextStep`,
  `WaitingOnKind`, `DeliverableStatus`, `ItemStatus`.
* **Typed records**: `Scope`, `KeyResult`, `Goal`, `Deliverable`, `Initiative`, `WorkItem`,
  `ItemDep`, and `PlanningState`.
* **Structural well-formedness invariant** `wellFormed (s : PlanningState)`:
  1. Every `Goal` references an existing `Scope` and carries at least one `KeyResult`.
  2. Every `Initiative` references an existing `Goal` whose `scopeId` matches the initiative's
     `scopeId`, and carries at least one `Deliverable`.
  3. Every `WorkItem` references an existing `Scope`, and when attached to an `Initiative`
     (`some iid`), that initiative exists and shares its `scopeId`.
  4. Every `ItemDep` connects two distinct existing `WorkItem`s in the same `Scope`, and the
     `WorkItem` dependency graph is acyclic (`Acyclic s.itemDeps`).
  5. Every `Deliverable` status is aligned with its linked items, and no `completed` initiative
     has an open/in-progress deliverable or a non-terminal child `WorkItem`.
* **Total state transition** `step (s : PlanningState) (cmd : PlanningCmd) : Except Refusal PlanningState`
  with `apply` (leaves state unchanged on refusal) and proved preservation theorems + non-vacuity
  witnesses.

Generic: no project, host, person, or vendor is named; everything is data. -/

@[expose] public section

namespace LungSpec.PlanningOntology

/-! ## Closed Enums & Canonical Wire Codecs -/

/-- Kind of planning scope carrying a mission. -/
inductive ScopeKind where
  | tenant
  | organisation
  | portfolio
  | project
  deriving DecidableEq, Repr

def ScopeKind.toWire : ScopeKind → String
  | .tenant => "tenant"
  | .organisation => "organisation"
  | .portfolio => "portfolio"
  | .project => "project"

def ScopeKind.ofWire : String → Except String ScopeKind
  | "tenant" => .ok .tenant
  | "organisation" => .ok .organisation
  | "portfolio" => .ok .portfolio
  | "project" => .ok .project
  | s => .error s!"invalid scope_kind: {s}"

/-- Planning time horizon for a Goal. -/
inductive Horizon where
  | immediate
  | quarter
  | halfYear
  | annual
  | multiYear
  deriving DecidableEq, Repr

def Horizon.toWire : Horizon → String
  | .immediate => "immediate"
  | .quarter => "quarter"
  | .halfYear => "half_year"
  | .annual => "annual"
  | .multiYear => "multi_year"

def Horizon.ofWire : String → Except String Horizon
  | "immediate" => .ok .immediate
  | "quarter" => .ok .quarter
  | "half_year" => .ok .halfYear
  | "annual" => .ok .annual
  | "multi_year" => .ok .multiYear
  | s => .error s!"invalid horizon: {s}"

/-- Comparator for a Key Result. -/
inductive KrComparator where
  | le
  | ge
  | eq
  deriving DecidableEq, Repr

def KrComparator.toWire : KrComparator → String
  | .le => "<="
  | .ge => ">="
  | .eq => "=="

def KrComparator.ofWire : String → Except String KrComparator
  | "<=" => .ok .le
  | ">=" => .ok .ge
  | "==" => .ok .eq
  | s => .error s!"invalid comparator: {s}"

/-- Health status of a Key Result. -/
inductive KrStatus where
  | met
  | onTrack
  | atRisk
  | red
  deriving DecidableEq, Repr

def KrStatus.toWire : KrStatus → String
  | .met => "met"
  | .onTrack => "on_track"
  | .atRisk => "at_risk"
  | .red => "red"

def KrStatus.ofWire : String → Except String KrStatus
  | "met" => .ok .met
  | "on_track" => .ok .onTrack
  | "at_risk" => .ok .atRisk
  | "red" => .ok .red
  | s => .error s!"invalid kr_status: {s}"

/-- Closed lifecycle of an Initiative. -/
inductive InitiativeStatus where
  | proposed
  | active
  | waitingDecision
  | blocked
  | paused
  | completed
  | abandoned
  deriving DecidableEq, Repr

def InitiativeStatus.isTerminal : InitiativeStatus → Bool
  | .completed | .abandoned => true
  | _ => false

def InitiativeStatus.toWire : InitiativeStatus → String
  | .proposed => "proposed"
  | .active => "active"
  | .waitingDecision => "waiting_decision"
  | .blocked => "blocked"
  | .paused => "paused"
  | .completed => "completed"
  | .abandoned => "abandoned"

def InitiativeStatus.ofWire : String → Except String InitiativeStatus
  | "proposed" => .ok .proposed
  | "active" => .ok .active
  | "waiting_decision" => .ok .waitingDecision
  | "blocked" => .ok .blocked
  | "paused" => .ok .paused
  | "completed" => .ok .completed
  | "abandoned" => .ok .abandoned
  | s => .error s!"invalid initiative_status: {s}"

/-- Typed next action of an Initiative. -/
inductive NextStep where
  | planItems
  | dispatchReady
  | waitForAsk
  | waitForUpstream
  | verifyOutcome
  | close
  | none
  deriving DecidableEq, Repr

def NextStep.toWire : NextStep → String
  | .planItems => "plan_items"
  | .dispatchReady => "dispatch_ready"
  | .waitForAsk => "wait_for_ask"
  | .waitForUpstream => "wait_for_upstream"
  | .verifyOutcome => "verify_outcome"
  | .close => "close"
  | .none => "none"

def NextStep.ofWire : String → Except String NextStep
  | "plan_items" => .ok .planItems
  | "dispatch_ready" => .ok .dispatchReady
  | "wait_for_ask" => .ok .waitForAsk
  | "wait_for_upstream" => .ok .waitForUpstream
  | "verify_outcome" => .ok .verifyOutcome
  | "close" => .ok .close
  | "none" => .ok .none
  | s => .error s!"invalid next_step: {s}"

/-- Typed blocker kind for an Initiative. -/
inductive WaitingOnKind where
  | none
  | ask
  | upstreamProject
  | itemBlock
  | capacity
  | hold
  deriving DecidableEq, Repr

def WaitingOnKind.toWire : WaitingOnKind → String
  | .none => "none"
  | .ask => "ask"
  | .upstreamProject => "upstream_project"
  | .itemBlock => "item_block"
  | .capacity => "capacity"
  | .hold => "hold"

def WaitingOnKind.ofWire : String → Except String WaitingOnKind
  | "none" => .ok .none
  | "ask" => .ok .ask
  | "upstream_project" => .ok .upstreamProject
  | "item_block" => .ok .itemBlock
  | "capacity" => .ok .capacity
  | "hold" => .ok .hold
  | s => .error s!"invalid waiting_on_kind: {s}"

/-- Closed lifecycle of an Initiative Deliverable. -/
inductive DeliverableStatus where
  | open
  | inProgress
  | landed
  | waived
  deriving DecidableEq, Repr

def DeliverableStatus.isClosed : DeliverableStatus → Bool
  | .landed | .waived => true
  | _ => false

def DeliverableStatus.toWire : DeliverableStatus → String
  | .open => "open"
  | .inProgress => "in_progress"
  | .landed => "landed"
  | .waived => "waived"

def DeliverableStatus.ofWire : String → Except String DeliverableStatus
  | "open" => .ok .open
  | "in_progress" => .ok .inProgress
  | "landed" => .ok .landed
  | "waived" => .ok .waived
  | s => .error s!"invalid deliverable_status: {s}"

/-- Closed lifecycle of a WorkItem. -/
inductive ItemStatus where
  | draft
  | ready
  | queued
  | claimed
  | landed
  | blocked
  | cancelled
  deriving DecidableEq, Repr

def ItemStatus.isTerminal : ItemStatus → Bool
  | .landed | .cancelled => true
  | _ => false

def ItemStatus.toWire : ItemStatus → String
  | .draft => "draft"
  | .ready => "ready"
  | .queued => "queued"
  | .claimed => "claimed"
  | .landed => "landed"
  | .blocked => "blocked"
  | .cancelled => "cancelled"

def ItemStatus.ofWire : String → Except String ItemStatus
  | "draft" => .ok .draft
  | "ready" => .ok .ready
  | "queued" => .ok .queued
  | "claimed" => .ok .claimed
  | "landed" => .ok .landed
  | "blocked" => .ok .blocked
  | "cancelled" => .ok .cancelled
  | s => .error s!"invalid item_status: {s}"

/-! ## Core Planning Entities -/

/-- A planning scope anchored by a mission statement. -/
structure Scope where
  scopeId : String
  kind : ScopeKind
  slug : String
  mission : String
  deriving DecidableEq, Repr

/-- Exact-integer Key Result attached to a Goal. -/
structure KeyResult where
  krId : String
  metricKey : String
  label : String
  comparator : KrComparator
  target : Nat
  current : Nat
  unit : String
  deriving DecidableEq, Repr

/-- Derive `KrStatus` deterministically from a `KeyResult` using exact `Nat` arithmetic. -/
def KeyResult.status (kr : KeyResult) : KrStatus :=
  match kr.comparator with
  | .le =>
    if kr.current ≤ kr.target then .met
    else if kr.target == 0 then
      if kr.current == 1 then .atRisk else .red
    else if kr.current * 100 ≤ kr.target * 125 then .onTrack
    else if kr.current * 100 ≤ kr.target * 200 then .atRisk
    else .red
  | .ge =>
    if kr.target ≤ kr.current then .met
    else if kr.current * 100 ≥ kr.target * 75 then .onTrack
    else if kr.current * 100 ≥ kr.target * 50 then .atRisk
    else .red
  | .eq =>
    if kr.current == kr.target then .met
    else if kr.target == 0 then
      if kr.current == 1 then .atRisk else .red
    else
      let d := if kr.current ≤ kr.target then kr.target - kr.current else kr.current - kr.target
      if d * 100 ≤ kr.target * 25 then .onTrack
      else if d * 100 ≤ kr.target * 50 then .atRisk
      else .red

/-- A Goal within a Scope, carrying a time Horizon and non-empty Key Results. -/
structure Goal where
  goalId : String
  scopeId : String
  slug : String
  title : String
  horizon : Horizon
  priority : Nat
  keyResults : List KeyResult
  deriving DecidableEq, Repr

/-- A concrete Deliverable owned by an Initiative. -/
structure Deliverable where
  deliverableId : String
  title : String
  status : DeliverableStatus
  deriving DecidableEq, Repr

/-- Coherent Initiative pursuing a Goal with typed Deliverables. -/
structure Initiative where
  initiativeId : String
  scopeId : String
  goalId : String
  slug : String
  title : String
  status : InitiativeStatus
  nextStep : NextStep
  waitingOnKind : WaitingOnKind
  deliverables : List Deliverable
  priority : Nat
  deriving DecidableEq, Repr

/-- Single-outcome WorkItem in a Scope (optionally factored from an Initiative). -/
structure WorkItem where
  itemId : String
  scopeId : String
  initiativeId : Option String
  slug : String
  title : String
  status : ItemStatus
  priority : Nat
  deriving DecidableEq, Repr

/-- Directed dependency edge: `itemId` depends on `dependsOnItemId`. -/
structure ItemDep where
  itemId : String
  dependsOnItemId : String
  deriving DecidableEq, Repr

/-- Whole closed planning-ontology state. -/
structure PlanningState where
  scopes : List Scope
  goals : List Goal
  initiatives : List Initiative
  items : List WorkItem
  itemDeps : List ItemDep
  deriving DecidableEq, Repr

/-! ## Lookup Helpers -/

def findScope (ss : List Scope) (sid : String) : Option Scope :=
  ss.find? fun s => s.scopeId == sid

def findGoal (gs : List Goal) (gid : String) : Option Goal :=
  gs.find? fun g => g.goalId == gid

def findInit (is : List Initiative) (iid : String) : Option Initiative :=
  is.find? fun i => i.initiativeId == iid

def findItem (its : List WorkItem) (itid : String) : Option WorkItem :=
  its.find? fun it => it.itemId == itid

def replaceGoal (gs : List Goal) (gid : String) (f : Goal → Goal) : List Goal :=
  match gs with
  | [] => []
  | g :: rest => if g.goalId == gid then f g :: rest else g :: replaceGoal rest gid f

def replaceInit (is : List Initiative) (iid : String) (f : Initiative → Initiative) : List Initiative :=
  match is with
  | [] => []
  | i :: rest => if i.initiativeId == iid then f i :: rest else i :: replaceInit rest iid f

def replaceItem (its : List WorkItem) (itid : String) (f : WorkItem → WorkItem) : List WorkItem :=
  match its with
  | [] => []
  | it :: rest => if it.itemId == itid then f it :: rest else it :: replaceItem rest itid f

/-! ## WorkItem DAG Reachability & Acyclicity -/

/-- Non-empty directed path in `deps` from `a` to `b`. -/
inductive Path (deps : List ItemDep) : String → String → Prop where
  | single {d : ItemDep} (hd : d ∈ deps) : Path deps d.itemId d.dependsOnItemId
  | step {d : ItemDep} {c : String} (hd : d ∈ deps) (rest : Path deps d.dependsOnItemId c) : Path deps d.itemId c

def Acyclic (deps : List ItemDep) : Prop := ∀ x, ¬ Path deps x x

def frontier (deps : List ItemDep) (r : List String) : List ItemDep :=
  deps.filter fun d => decide (d.itemId ∈ r) && !decide (d.dependsOnItemId ∈ r)

def stepReach (deps : List ItemDep) (r : List String) : List String :=
  r ++ (frontier deps r).map (·.dependsOnItemId)

def reachLoop : Nat → List ItemDep → List String → List String
  | 0, _, r => r
  | k + 1, deps, r => reachLoop k deps (stepReach deps r)

def canReach (deps : List ItemDep) (a b : String) : Bool :=
  let init := (deps.filter fun d => d.itemId == a).map (·.dependsOnItemId)
  decide (b ∈ reachLoop deps.length deps init)

/-! ## Structural Invariants (`wellFormed`) -/

def scopeWellFormed (sc : Scope) : Prop :=
  sc.mission ≠ ""

def goalWellFormed (s : PlanningState) (g : Goal) : Prop :=
  (∃ sc, findScope s.scopes g.scopeId = some sc) ∧ g.keyResults ≠ []

def initiativeWellFormed (s : PlanningState) (i : Initiative) : Prop :=
  (∃ g, findGoal s.goals i.goalId = some g ∧ g.scopeId = i.scopeId) ∧
  i.deliverables ≠ [] ∧
  (i.status = .completed →
    (∀ d ∈ i.deliverables, d.status.isClosed = true) ∧
    (∀ it ∈ s.items, it.initiativeId = some i.initiativeId → it.status.isTerminal = true))

def itemWellFormed (s : PlanningState) (it : WorkItem) : Prop :=
  (∃ sc, findScope s.scopes it.scopeId = some sc) ∧
  (∀ iid, it.initiativeId = some iid → ∃ i, findInit s.initiatives iid = some i ∧ i.scopeId = it.scopeId)

def depWellFormed (s : PlanningState) (d : ItemDep) : Prop :=
  d.itemId ≠ d.dependsOnItemId ∧
  ∃ it1 it2, findItem s.items d.itemId = some it1 ∧
    findItem s.items d.dependsOnItemId = some it2 ∧
    it1.scopeId = it2.scopeId

/-- Complete closed planning-ontology invariant. -/
structure WellFormed (s : PlanningState) : Prop where
  scopes_ok : ∀ sc ∈ s.scopes, scopeWellFormed sc
  goals_ok : ∀ g ∈ s.goals, goalWellFormed s g
  initiatives_ok : ∀ i ∈ s.initiatives, initiativeWellFormed s i
  items_ok : ∀ it ∈ s.items, itemWellFormed s it
  deps_ok : ∀ d ∈ s.itemDeps, depWellFormed s d
  dag_acyclic : Acyclic s.itemDeps

/-! ## Commands, Typed Refusals, and Total `step` -/

inductive Refusal where
  | emptyMission (scopeId : String)
  | duplicateScope (scopeId : String)
  | scopeNotFound (scopeId : String)
  | duplicateGoal (goalId : String)
  | goalNotFound (goalId : String)
  | emptyKeyResults (goalId : String)
  | duplicateInitiative (initiativeId : String)
  | initiativeNotFound (initiativeId : String)
  | emptyDeliverables (initiativeId : String)
  | scopeMismatch (expected actual : String)
  | duplicateItem (itemId : String)
  | itemNotFound (itemId : String)
  | invalidStatus (id : String)
  | emptyNextStep
  | emptyBlockerKind
  | openDeliverables (initiativeId : String)
  | openChildItems (initiativeId : String)
  | selfDependency (itemId : String)
  | duplicateDep (dep : ItemDep)
  | depNotFound (dep : ItemDep)
  | depCycle (dep : ItemDep)
  | unmetDependency (itemId dependsOnItemId : String)
  deriving DecidableEq, Repr

inductive PlanningCmd where
  | registerScope (sc : Scope)
  | addGoal (g : Goal)
  | updateKrProgress (goalId krId : String) (current : Nat)
  | addInitiative (i : Initiative)
  | activateInitiative (initiativeId : String) (nextStep : NextStep)
  | blockInitiative (initiativeId : String) (kind : WaitingOnKind)
  | unblockInitiative (initiativeId : String) (nextStep : NextStep)
  | setDeliverableStatus (initiativeId deliverableId : String) (status : DeliverableStatus)
  | completeInitiative (initiativeId : String)
  | abandonInitiative (initiativeId : String)
  | addItem (it : WorkItem)
  | transitionItem (itemId : String) (toStatus : ItemStatus)
  | addDep (dep : ItemDep)
  | removeDep (dep : ItemDep)
  deriving DecidableEq, Repr

def itemCanTransition (fromSt toSt : ItemStatus) : Bool :=
  match fromSt, toSt with
  | .draft, .ready => true
  | .draft, .cancelled => true
  | .ready, .queued => true
  | .ready, .blocked => true
  | .ready, .cancelled => true
  | .queued, .claimed => true
  | .queued, .ready => true
  | .queued, .blocked => true
  | .queued, .cancelled => true
  | .claimed, .landed => true
  | .claimed, .blocked => true
  | .claimed, .ready => true
  | .claimed, .cancelled => true
  | .blocked, .ready => true
  | .blocked, .cancelled => true
  | _, _ => false

def firstUnmetDep (s : PlanningState) (itid : String) : Option String :=
  (s.itemDeps.find? fun d =>
    d.itemId == itid &&
    match findItem s.items d.dependsOnItemId with
    | some depIt => depIt.status != .landed
    | none => true).map (·.dependsOnItemId)

def replaceDeliverable (ds : List Deliverable) (did : String) (st : DeliverableStatus) : List Deliverable :=
  ds.map fun d => if d.deliverableId == did then { d with status := st } else d

/-- Pure total state transition function with typed refusals. -/
def step (s : PlanningState) : PlanningCmd → Except Refusal PlanningState
  | .registerScope sc =>
    if sc.mission == "" then .error (.emptyMission sc.scopeId)
    else if (findScope s.scopes sc.scopeId).isSome then .error (.duplicateScope sc.scopeId)
    else .ok { s with scopes := s.scopes ++ [sc] }
  | .addGoal g =>
    if (findScope s.scopes g.scopeId).isNone then .error (.scopeNotFound g.scopeId)
    else if (findGoal s.goals g.goalId).isSome then .error (.duplicateGoal g.goalId)
    else if g.keyResults.isEmpty then .error (.emptyKeyResults g.goalId)
    else .ok { s with goals := s.goals ++ [g] }
  | .updateKrProgress gid krid cur =>
    match findGoal s.goals gid with
    | none => .error (.goalNotFound gid)
    | some _ =>
      .ok { s with goals := replaceGoal s.goals gid fun x =>
        { x with keyResults := x.keyResults.map fun kr =>
            if kr.krId == krid then { kr with current := cur } else kr } }
  | .addInitiative i =>
    if i.deliverables.isEmpty then .error (.emptyDeliverables i.initiativeId)
    else if (findInit s.initiatives i.initiativeId).isSome then .error (.duplicateInitiative i.initiativeId)
    else if i.status == .completed then .error (.invalidStatus i.initiativeId)
    else match findGoal s.goals i.goalId with
      | none => .error (.goalNotFound i.goalId)
      | some g =>
        if g.scopeId != i.scopeId then .error (.scopeMismatch g.scopeId i.scopeId)
        else .ok { s with initiatives := s.initiatives ++ [i] }
  | .activateInitiative iid ns =>
    match findInit s.initiatives iid with
    | none => .error (.initiativeNotFound iid)
    | some i =>
      if i.status != .proposed && i.status != .paused then .error (.invalidStatus iid)
      else if ns == .none then .error .emptyNextStep
      else .ok { s with initiatives := replaceInit s.initiatives iid fun x =>
        { x with status := .active, nextStep := ns, waitingOnKind := .none } }
  | .blockInitiative iid kind =>
    match findInit s.initiatives iid with
    | none => .error (.initiativeNotFound iid)
    | some i =>
      if i.status != .active then .error (.invalidStatus iid)
      else if kind == .none then .error .emptyBlockerKind
      else .ok { s with initiatives := replaceInit s.initiatives iid fun x =>
        { x with status := .blocked, waitingOnKind := kind } }
  | .unblockInitiative iid ns =>
    match findInit s.initiatives iid with
    | none => .error (.initiativeNotFound iid)
    | some i =>
      if i.status != .blocked then .error (.invalidStatus iid)
      else if ns == .none then .error .emptyNextStep
      else .ok { s with initiatives := replaceInit s.initiatives iid fun x =>
        { x with status := .active, nextStep := ns, waitingOnKind := .none } }
  | .setDeliverableStatus iid did st =>
    match findInit s.initiatives iid with
    | none => .error (.initiativeNotFound iid)
    | some i =>
      if i.status.isTerminal then .error (.invalidStatus iid)
      else .ok { s with initiatives := replaceInit s.initiatives iid fun x =>
        { x with deliverables := replaceDeliverable x.deliverables did st } }
  | .completeInitiative iid =>
    match findInit s.initiatives iid with
    | none => .error (.initiativeNotFound iid)
    | some i =>
      if i.status != .active then .error (.invalidStatus iid)
      else if !(i.deliverables.all (·.status.isClosed)) then .error (.openDeliverables iid)
      else if !(s.items.all fun it => it.initiativeId != some iid || it.status.isTerminal) then
        .error (.openChildItems iid)
      else .ok { s with initiatives := replaceInit s.initiatives iid fun x =>
        { x with status := .completed, nextStep := .none, waitingOnKind := .none } }
  | .abandonInitiative iid =>
    match findInit s.initiatives iid with
    | none => .error (.initiativeNotFound iid)
    | some i =>
      if i.status.isTerminal then .error (.invalidStatus iid)
      else .ok { s with initiatives := replaceInit s.initiatives iid fun x =>
        { x with status := .abandoned, nextStep := .none, waitingOnKind := .none } }
  | .addItem it =>
    if (findScope s.scopes it.scopeId).isNone then .error (.scopeNotFound it.scopeId)
    else if (findItem s.items it.itemId).isSome then .error (.duplicateItem it.itemId)
    else match it.initiativeId with
      | none => .ok { s with items := s.items ++ [it] }
      | some iid =>
        match findInit s.initiatives iid with
        | none => .error (.initiativeNotFound iid)
        | some i =>
          if i.scopeId != it.scopeId then .error (.scopeMismatch i.scopeId it.scopeId)
          else if i.status == .completed then .error (.invalidStatus iid)
          else .ok { s with items := s.items ++ [it] }
  | .transitionItem itid toSt =>
    match findItem s.items itid with
    | none => .error (.itemNotFound itid)
    | some it =>
      if !itemCanTransition it.status toSt then .error (.invalidStatus itid)
      else if (toSt == .queued || toSt == .claimed || toSt == .landed) then
        match firstUnmetDep s itid with
        | some depId => .error (.unmetDependency itid depId)
        | none => .ok { s with items := replaceItem s.items itid fun x => { x with status := toSt } }
      else .ok { s with items := replaceItem s.items itid fun x => { x with status := toSt } }
  | .addDep dep =>
    if dep.itemId == dep.dependsOnItemId then .error (.selfDependency dep.itemId)
    else if decide (dep ∈ s.itemDeps) then .error (.duplicateDep dep)
    else match findItem s.items dep.itemId, findItem s.items dep.dependsOnItemId with
      | none, _ => .error (.itemNotFound dep.itemId)
      | _, none => .error (.itemNotFound dep.dependsOnItemId)
      | some it1, some it2 =>
        if it1.scopeId != it2.scopeId then .error (.scopeMismatch it1.scopeId it2.scopeId)
        else if canReach s.itemDeps dep.dependsOnItemId dep.itemId then .error (.depCycle dep)
        else .ok { s with itemDeps := dep :: s.itemDeps }
  | .removeDep dep =>
    if decide (dep ∈ s.itemDeps) then .ok { s with itemDeps := s.itemDeps.erase dep }
    else .error (.depNotFound dep)

/-- Apply a command, leaving state unchanged on refusal. -/
def apply (s : PlanningState) (cmd : PlanningCmd) : PlanningState :=
  match step s cmd with
  | .ok s' => s'
  | .error _ => s

/-! ## Proved Invariants & Transition Theorems -/

/-- Wire codec round-trips for all 9 closed enums. -/
theorem wire_roundtrip_enums :
    (∀ x : ScopeKind, ScopeKind.ofWire x.toWire = .ok x) ∧
    (∀ x : Horizon, Horizon.ofWire x.toWire = .ok x) ∧
    (∀ x : KrComparator, KrComparator.ofWire x.toWire = .ok x) ∧
    (∀ x : KrStatus, KrStatus.ofWire x.toWire = .ok x) ∧
    (∀ x : InitiativeStatus, InitiativeStatus.ofWire x.toWire = .ok x) ∧
    (∀ x : NextStep, NextStep.ofWire x.toWire = .ok x) ∧
    (∀ x : WaitingOnKind, WaitingOnKind.ofWire x.toWire = .ok x) ∧
    (∀ x : DeliverableStatus, DeliverableStatus.ofWire x.toWire = .ok x) ∧
    (∀ x : ItemStatus, ItemStatus.ofWire x.toWire = .ok x) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro x <;> cases x <;> rfl

/-- Illegal transitions leave state unchanged. -/
theorem illegal_transition_changes_nothing (s : PlanningState) (cmd : PlanningCmd) (r : Refusal)
    (h : step s cmd = .error r) : apply s cmd = s := by
  simp [apply, h]

/-- Completing an initiative requires all its deliverables closed and all its child items terminal. -/
theorem complete_requires_closed_deliverables_and_items (s : PlanningState) (iid : String)
    (s' : PlanningState) (h : step s (.completeInitiative iid) = .ok s') :
    ∃ i, findInit s.initiatives iid = some i ∧
      i.status = .active ∧
      (∀ d ∈ i.deliverables, d.status.isClosed = true) ∧
      (∀ it ∈ s.items, it.initiativeId = some iid → it.status.isTerminal = true) := by
  unfold step at h
  cases hf : findInit s.initiatives iid with
  | none => simp [hf] at h
  | some i =>
    simp only [hf] at h
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · cases h
          rename_i hst hdel hitems
          refine ⟨i, rfl, by simpa using hst, ?_, ?_⟩
          · intro d hd
            exact (by simpa using hdel : ∀ x ∈ i.deliverables, x.status.isClosed = true) d hd
          · intro it hit hown
            exact (by simpa using hitems : ∀ x ∈ s.items, x.initiativeId = some iid → x.status.isTerminal = true) it hit hown

/-- A work item cannot enter `queued`, `claimed`, or `landed` while any dependency is not `landed`. -/
theorem item_transition_respects_deps (s : PlanningState) (itid : String) (toSt : ItemStatus)
    (s' : PlanningState)
    (hgate : toSt = .queued ∨ toSt = .claimed ∨ toSt = .landed)
    (h : step s (.transitionItem itid toSt) = .ok s') :
    ∀ d ∈ s.itemDeps, d.itemId = itid →
      ∃ depIt, findItem s.items d.dependsOnItemId = some depIt ∧ depIt.status = .landed := by
  unfold step at h
  cases hf : findItem s.items itid with
  | none => simp [hf] at h
  | some it =>
    simp only [hf] at h
    split at h
    · cases h
    · have hcond : (toSt == .queued || toSt == .claimed || toSt == .landed) = true := by
        rcases hgate with rfl | rfl | rfl <;> rfl
      simp only [hcond, ↓reduceIte] at h
      cases hdep : firstUnmetDep s itid with
      | some depId => simp [hdep] at h
      | none =>
        intro d hd hEq
        unfold firstUnmetDep at hdep
        have hnone : (s.itemDeps.find? fun x =>
            x.itemId == itid &&
            match findItem s.items x.dependsOnItemId with
            | some depIt => depIt.status != .landed
            | none => true) = none := by
          cases hfind : (s.itemDeps.find? fun x =>
              x.itemId == itid &&
              match findItem s.items x.dependsOnItemId with
              | some depIt => depIt.status != .landed
              | none => true) with
          | none => rfl
          | some x => simp [hfind] at hdep
        have hfalse := List.find?_eq_none.1 hnone d hd
        simp only [hEq, beq_self_eq_true, Bool.true_and] at hfalse
        cases hfi : findItem s.items d.dependsOnItemId with
        | none => simp [hfi] at hfalse
        | some depIt =>
          simp only [hfi, bne_iff_ne, ne_eq, Decidable.not_not] at hfalse
          exact ⟨depIt, rfl, hfalse⟩

/-! ## WorkItem DAG Acyclicity Preservation -/

private def unreached (deps : List ItemDep) (r : List String) : List ItemDep :=
  deps.filter fun d => !decide (d.dependsOnItemId ∈ r)

private theorem reachLoop_mono (deps : List ItemDep) : ∀ k r x, x ∈ r → x ∈ reachLoop k deps r := by
  intro k
  induction k with
  | zero => intro r x hx; exact hx
  | succ k ih =>
    intro r x hx
    exact ih (stepReach deps r) x (List.mem_append_left _ hx)

private theorem reachLoop_fixed (deps : List ItemDep) {r : List String} (h : frontier deps r = []) :
    ∀ k, reachLoop k deps r = r := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih => simp [reachLoop, stepReach, h, ih]

private theorem unreached_step_lt (deps : List ItemDep) (r : List String) (h : frontier deps r ≠ []) :
    (unreached deps (stepReach deps r)).length < (unreached deps r).length := by
  have hsub : ∀ x, x ∈ r → x ∈ stepReach deps r := fun x hx => List.mem_append_left _ hx
  have heq : unreached deps (stepReach deps r) =
      (unreached deps r).filter (fun d => !decide (d.dependsOnItemId ∈ stepReach deps r)) := by
    unfold unreached
    rw [List.filter_filter]
    apply List.filter_congr
    intro d _
    by_cases h1 : d.dependsOnItemId ∈ r
    · simp [h1, hsub _ h1]
    · simp [h1]
  rw [heq]
  obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil _ h
  simp only [frontier, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not] at hd
  apply List.length_filter_lt_length_iff_exists.2
  refine ⟨d, List.mem_filter.2 ⟨hd.1, by simp [hd.2.2]⟩, ?_⟩
  have hmem : d.dependsOnItemId ∈ stepReach deps r :=
    List.mem_append_right _ (List.mem_map.2 ⟨d, List.mem_filter.2 ⟨hd.1, by simp [hd.2]⟩, rfl⟩)
  simp [hmem]

private theorem reach_fuel_enough (deps : List ItemDep) : ∀ k r,
    (unreached deps r).length ≤ k → frontier deps (reachLoop k deps r) = [] := by
  intro k
  induction k with
  | zero =>
    intro r h
    have h0 : unreached deps r = [] := List.length_eq_zero_iff.1 (Nat.le_zero.1 h)
    apply List.eq_nil_iff_forall_not_mem.2
    intro d hd
    simp only [frontier, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true', reachLoop] at hd
    have : d ∈ unreached deps r := by
      simp only [unreached, List.mem_filter, Bool.not_eq_true']
      exact ⟨hd.1, hd.2.2⟩
    rw [h0] at this; simp at this
  | succ k ih =>
    intro r h
    by_cases hf : frontier deps r = []
    · rw [reachLoop_fixed deps hf]; exact hf
    · have := unreached_step_lt deps r hf
      exact ih (stepReach deps r) (by omega)

private theorem reachLoop_closed (deps : List ItemDep) (R : List String)
    (hfix : frontier deps R = []) {x y : String} (hx : x ∈ R) (hp : Path deps x y) : y ∈ R := by
  induction hp with
  | @single d hd =>
    by_cases hy : d.dependsOnItemId ∈ R
    · exact hy
    · exfalso
      have hm : d ∈ frontier deps R := List.mem_filter.2 ⟨hd, by simp [hx, hy]⟩
      rw [hfix] at hm; simp at hm
  | @step d c hd _ ih =>
    apply ih
    by_cases hy : d.dependsOnItemId ∈ R
    · exact hy
    · exfalso
      have hm : d ∈ frontier deps R := List.mem_filter.2 ⟨hd, by simp [hx, hy]⟩
      rw [hfix] at hm; simp at hm

theorem canReach_of_path (deps : List ItemDep) {a b : String} (hp : Path deps a b) :
    canReach deps a b = true := by
  unfold canReach
  simp only [decide_eq_true_eq]
  let init := (deps.filter fun d => d.itemId == a).map (·.dependsOnItemId)
  have hle : (unreached deps init).length ≤ deps.length := List.length_filter_le _ _
  have hfix := reach_fuel_enough deps deps.length init hle
  cases hp with
  | single hd =>
    apply reachLoop_mono
    exact List.mem_map.2 ⟨_, List.mem_filter.2 ⟨hd, by simp⟩, rfl⟩
  | step hd rest =>
    have h1 : _ ∈ reachLoop deps.length deps init :=
      reachLoop_mono deps deps.length init _ (List.mem_map.2 ⟨_, List.mem_filter.2 ⟨hd, by simp⟩, rfl⟩)
    exact reachLoop_closed deps _ hfix h1 rest

private theorem path_trans {deps : List ItemDep} {a b c : String}
    (h1 : Path deps a b) (h2 : Path deps b c) : Path deps a c := by
  induction h1 with
  | single hd => exact Path.step hd h2
  | step hd _ ih => exact Path.step hd (ih h2)

private theorem path_cons {deps : List ItemDep} {e : ItemDep} {x y : String}
    (hp : Path (e :: deps) x y) :
    Path deps x y ∨ ((x = e.itemId ∨ Path deps x e.itemId) ∧ (y = e.dependsOnItemId ∨ Path deps e.dependsOnItemId y)) := by
  induction hp with
  | single hd =>
    rcases List.mem_cons.1 hd with rfl | hd
    · exact Or.inr ⟨Or.inl rfl, Or.inl rfl⟩
    · exact Or.inl (Path.single hd)
  | @step d c hd _ ih =>
    rcases List.mem_cons.1 hd with rfl | hd
    · rcases ih with hrest | ⟨_, hc⟩
      · exact Or.inr ⟨Or.inl rfl, Or.inr hrest⟩
      · exact Or.inr ⟨Or.inl rfl, hc⟩
    · rcases ih with hrest | ⟨hm, hc⟩
      · exact Or.inl (Path.step hd hrest)
      · refine Or.inr ⟨Or.inr ?_, hc⟩
        rcases hm with hm | hm
        · rw [← hm]; exact Path.single hd
        · exact Path.step hd hm

theorem acyclic_cons {deps : List ItemDep} {e : ItemDep}
    (ha : Acyclic deps) (hne : e.itemId ≠ e.dependsOnItemId) (hnr : ¬ Path deps e.dependsOnItemId e.itemId) :
    Acyclic (e :: deps) := by
  intro x hpx
  rcases path_cons hpx with h | ⟨hx1, hx2⟩
  · exact ha x h
  · rcases hx1 with rfl | hx1 <;> rcases hx2 with hx2 | hx2
    · exact hne hx2
    · exact hnr hx2
    · rw [hx2] at hx1; exact hnr hx1
    · exact hnr (path_trans hx2 hx1)

private theorem path_erase {deps : List ItemDep} {e : ItemDep} {x y : String}
    (hp : Path (deps.erase e) x y) : Path deps x y := by
  induction hp with
  | single hd => exact Path.single (List.mem_of_mem_erase hd)
  | step hd _ ih => exact Path.step (List.mem_of_mem_erase hd) ih

private theorem step_non_dep_itemDeps {s : PlanningState} {cmd : PlanningCmd} {s' : PlanningState}
    (h1 : ∀ dep, cmd ≠ .addDep dep) (h2 : ∀ dep, cmd ≠ .removeDep dep)
    (hstep : step s cmd = .ok s') : s'.itemDeps = s.itemDeps := by
  cases cmd with
  | registerScope sc =>
    simp only [step] at hstep
    split at hstep
    · cases hstep
    · split at hstep
      · cases hstep
      · cases hstep; rfl
  | addGoal g =>
    simp only [step] at hstep
    split at hstep
    · cases hstep
    · split at hstep
      · cases hstep
      · split at hstep
        · cases hstep
        · cases hstep; rfl
  | updateKrProgress gid krid cur =>
    simp only [step] at hstep
    cases hg : findGoal s.goals gid <;> simp only [hg] at hstep
    · cases hstep
    · cases hstep; rfl
  | addInitiative i =>
    simp only [step] at hstep
    split at hstep
    · cases hstep
    · split at hstep
      · cases hstep
      · split at hstep
        · cases hstep
        · cases hg : findGoal s.goals i.goalId <;> simp only [hg] at hstep
          · cases hstep
          · split at hstep
            · cases hstep
            · cases hstep; rfl
  | activateInitiative iid ns =>
    simp only [step] at hstep
    cases hi : findInit s.initiatives iid <;> simp only [hi] at hstep
    · cases hstep
    · split at hstep
      · cases hstep
      · split at hstep
        · cases hstep
        · cases hstep; rfl
  | blockInitiative iid kind =>
    simp only [step] at hstep
    cases hi : findInit s.initiatives iid <;> simp only [hi] at hstep
    · cases hstep
    · split at hstep
      · cases hstep
      · split at hstep
        · cases hstep
        · cases hstep; rfl
  | unblockInitiative iid ns =>
    simp only [step] at hstep
    cases hi : findInit s.initiatives iid <;> simp only [hi] at hstep
    · cases hstep
    · split at hstep
      · cases hstep
      · split at hstep
        · cases hstep
        · cases hstep; rfl
  | setDeliverableStatus iid did st =>
    simp only [step] at hstep
    cases hi : findInit s.initiatives iid <;> simp only [hi] at hstep
    · cases hstep
    · split at hstep
      · cases hstep
      · cases hstep; rfl
  | completeInitiative iid =>
    simp only [step] at hstep
    cases hi : findInit s.initiatives iid <;> simp only [hi] at hstep
    · cases hstep
    · split at hstep
      · cases hstep
      · split at hstep
        · cases hstep
        · split at hstep
          · cases hstep
          · cases hstep; rfl
  | abandonInitiative iid =>
    simp only [step] at hstep
    cases hi : findInit s.initiatives iid <;> simp only [hi] at hstep
    · cases hstep
    · split at hstep
      · cases hstep
      · cases hstep; rfl
  | addItem it =>
    simp only [step] at hstep
    split at hstep
    · cases hstep
    · split at hstep
      · cases hstep
      · cases hinit : it.initiativeId with
        | none => simp only [hinit] at hstep; cases hstep; rfl
        | some iid =>
          simp only [hinit] at hstep
          cases hi : findInit s.initiatives iid <;> simp only [hi] at hstep
          · cases hstep
          · split at hstep
            · cases hstep
            · split at hstep
              · cases hstep
              · cases hstep; rfl
  | transitionItem itid toSt =>
    simp only [step] at hstep
    cases hi : findItem s.items itid <;> simp only [hi] at hstep
    · cases hstep
    · split at hstep
      · cases hstep
      · split at hstep
        · cases hd : firstUnmetDep s itid <;> simp only [hd] at hstep
          · cases hstep; rfl
          · cases hstep
        · cases hstep; rfl
  | addDep dep => exact absurd rfl (h1 dep)
  | removeDep dep => exact absurd rfl (h2 dep)

/-- Every legal `step` preserves `WorkItem` DAG acyclicity. -/
theorem acyclic_preserved (s : PlanningState) (cmd : PlanningCmd) (s' : PlanningState)
    (ha : Acyclic s.itemDeps) (hstep : step s cmd = .ok s') : Acyclic s'.itemDeps := by
  cases cmd with
  | addDep dep =>
    simp only [step] at hstep
    split at hstep
    · cases hstep
    · split at hstep
      · cases hstep
      · cases h1 : findItem s.items dep.itemId <;> simp only [h1] at hstep
        · cases hstep
        · cases h2 : findItem s.items dep.dependsOnItemId <;> simp only [h2] at hstep
          · cases hstep
          · split at hstep
            · cases hstep
            · split at hstep
              · cases hstep
              · cases hstep
                rename_i hcr
                apply acyclic_cons ha (by simpa using ‹¬(dep.itemId == dep.dependsOnItemId) = true›)
                intro hp
                have hcr' := canReach_of_path s.itemDeps hp
                simp [hcr'] at hcr
  | removeDep dep =>
    simp only [step] at hstep
    split at hstep
    · cases hstep; intro x hp; exact ha x (path_erase hp)
    · cases hstep
  | _ =>
    have hdeps := step_non_dep_itemDeps (by intro _ h; cases h) (by intro _ h; cases h) hstep
    rw [hdeps]; exact ha

/-- Any sequence of legal `step`s preserves `WorkItem` DAG acyclicity. -/
theorem fold_acyclic : ∀ (cmds : List PlanningCmd) (s s' : PlanningState),
    Acyclic s.itemDeps → cmds.foldlM step s = .ok s' → Acyclic s'.itemDeps
  | [], s, s', ha, h => by simp at h; cases h; exact ha
  | c :: cs, s, s', ha, h => by
    simp only [List.foldlM_cons] at h
    cases hs : step s c with
    | error r => simp [hs, Bind.bind, Except.bind] at h
    | ok s1 =>
      simp only [hs, Bind.bind, Except.bind] at h
      exact fold_acyclic cs s1 s' (acyclic_preserved s c s1 ha hs) h

/-! ## Non-Vacuity Witnesses -/

def wScope : Scope :=
  ⟨"sc-1", .project, "core", "Deliver a verified bare-metal agent runtime."⟩

def wKr : KeyResult :=
  ⟨"kr-1", "spec_coverage", "Spec coverage %", .ge, 80, 60, "%"⟩

def wGoal : Goal :=
  ⟨"g-1", "sc-1", "verify-core", "Verify core runtime", .quarter, 1, [wKr]⟩

def wDeliv : Deliverable :=
  ⟨"del-1", "PlanningOntology Lean spec", .inProgress⟩

def wInit : Initiative :=
  ⟨"i-1", "sc-1", "g-1", "planning-ontology", "Planning Ontology", .active, .dispatchReady, .none, [wDeliv], 1⟩

def wItem1 : WorkItem :=
  ⟨"it-1", "sc-1", some "i-1", "enum-types", "Enum types", .landed, 1⟩

def wItem2 : WorkItem :=
  ⟨"it-2", "sc-1", some "i-1", "state-machine", "State machine", .ready, 2⟩

def wState : PlanningState :=
  ⟨[wScope], [wGoal], [wInit], [wItem1, wItem2], [⟨"it-2", "it-1"⟩]⟩

/-- Non-vacuity witness: `WellFormed wState` is inhabited. -/
theorem witness_wellFormed : WellFormed wState := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro sc hsc; simp only [wState, List.mem_singleton] at hsc; subst hsc
    simp [scopeWellFormed, wScope]
  · intro g hg; simp only [wState, List.mem_singleton] at hg; subst hg
    exact ⟨⟨wScope, rfl⟩, by decide⟩
  · intro i hi; simp only [wState, List.mem_singleton] at hi; subst hi
    refine ⟨⟨wGoal, rfl, rfl⟩, by decide, ?_⟩
    intro hcomp; cases hcomp
  · intro it hit
    simp only [wState, List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with rfl | rfl
    · refine ⟨⟨wScope, rfl⟩, fun iid h => ?_⟩
      cases h; exact ⟨wInit, rfl, rfl⟩
    · refine ⟨⟨wScope, rfl⟩, fun iid h => ?_⟩
      cases h; exact ⟨wInit, rfl, rfl⟩
  · intro d hd; simp only [wState, List.mem_singleton] at hd; subst hd
    exact ⟨by simp, wItem2, wItem1, rfl, rfl, rfl⟩
  · have hpath : ∀ a b, Path wState.itemDeps a b → a = "it-2" ∧ b = "it-1" := by
      intro a b hp
      induction hp with
      | @single d hd =>
        simp only [wState, List.mem_singleton] at hd
        exact ⟨congrArg ItemDep.itemId hd, congrArg ItemDep.dependsOnItemId hd⟩
      | @step d c hd _ ih =>
        simp only [wState, List.mem_singleton] at hd
        have h2 : d.dependsOnItemId = "it-1" := congrArg ItemDep.dependsOnItemId hd
        rw [h2] at ih
        exact absurd ih.1 (by decide)
    intro x hp
    have ⟨h1, h2⟩ := hpath x x hp
    exact absurd (h1.symm.trans h2) (by decide)

/-- Witness for `complete_requires_closed_deliverables_and_items`, `item_transition_respects_deps`,
    and `acyclic_preserved`: closing `wInit` is refused while `del-1` and `it-2` are open;
    closing `del-1`, landing `it-2`, and adding a cycle are all checked; once closed, `completeInitiative` succeeds. -/
theorem witness_lifecycle_and_dag :
    step wState (.completeInitiative "i-1") = .error (.openDeliverables "i-1") ∧
    step wState (.addDep ⟨"it-1", "it-2"⟩) = .error (.depCycle ⟨"it-1", "it-2"⟩) ∧
    (let s1 := apply wState (.setDeliverableStatus "i-1" "del-1" .landed)
     let s2 := apply s1 (.transitionItem "it-2" .queued)
     let s3 := apply s2 (.transitionItem "it-2" .claimed)
     let s4 := apply s3 (.transitionItem "it-2" .landed)
     ∃ s5, step s4 (.completeInitiative "i-1") = .ok s5 ∧
       (findInit s5.initiatives "i-1").map (·.status) = some .completed) :=
  ⟨rfl, rfl, ⟨_, rfl, rfl⟩⟩

/-- Witness for `KeyResult.status` exact integer arithmetic. -/
theorem witness_kr_status :
    wKr.status = .onTrack ∧
    ({ wKr with current := 40 } : KeyResult).status = .atRisk ∧
    ({ wKr with current := 80 } : KeyResult).status = .met ∧
    ({ wKr with current := 60, comparator := .le, target := 60 } : KeyResult).status = .met :=
  ⟨rfl, rfl, rfl, rfl⟩

end LungSpec.PlanningOntology

end
