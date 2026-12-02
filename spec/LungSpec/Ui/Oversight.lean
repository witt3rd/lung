import LeanJson.Compat
import LungSpec.PlanState
import LungSpec.ScopeGraph
import LungSpec.KeyResults
import LungSpec.JsonRead

/-! # LungSpec.Ui.Oversight: Typed View-Model Specification for the Oversight UI (decision 0068)

Pure specification of the Oversight UI view model (`LeanJson.Compat`, zero `Lean.Data.Json`).
Defines closed inductive types for the 5 core oversight primitives, where `WorkUnit`
(`running | queued | landed | planning`) and `IncidentCase` (`Symptom / RootCause / Action / Prevention`)
are **strictly disjoint** types, plus pure total projections for:
1. Contains-only Scope breadcrumbs (`ScopeCrumb`, `scopeBreadcrumbs`)
2. Objective / Key Result scorecards (`KrScorecardEntry`, `ObjectiveScorecard`, `projectObjectiveScorecard`)
3. Initiative `NextStep` badges (`NextStepBadge`, `NextStepTone`, `projectNextStepBadge`)
4. `WorkUnit` vs `IncidentCase` (`OversightRecord` — strictly disjoint sum, never conflated)
5. `DrawerModel` (`DrawerKind`, `DrawerModel`, `projectDrawerModel`)

Proved theorems (each beside a non-vacuity witness):
* `workUnit_never_incident`: a `WorkUnit` never projects to an `IncidentCase` (and vice versa),
  and `OversightRecord.workUnit` / `OversightRecord.incidentCase` are strictly disjoint in both
  the Lean type and the encoded JSON `"kind"` tag (`"work_unit"` vs `"incident_case"`).
* `breadcrumb_contains_only`: `scopeBreadcrumbs` only follows `"contains"` edges (any non-contains edge
  is excluded from the parent map and cannot contribute a breadcrumb step).
* `okr_rollup_exact`: `projectObjectiveScorecard` computes exact counts (`totalKrs`, `metKrs`,
  `onTrackKrs`, `atRiskKrs`, `redKrs`) summing to `totalKrs` and exact `landedItems + remainingItems = totalItems`.
* `nextStep_total`: `projectNextStepBadge` is a total function over every `PlanState.NextStep`
  constructor with non-empty label for every actionable step and `none` iff `.none`.

Generic: no project, host, person, or vendor is named; everything is data.
Uses `LeanJson.Compat` (never `Lean.Data.Json`). -/
namespace LungSpec.Ui.Oversight

open LeanJson.Compat
open LungSpec.PlanState
open LungSpec.ScopeGraph
open LungSpec.KeyResults

/-! ## 1. Strictly Disjoint Primitives: `WorkUnit` vs `IncidentCase` -/

/-- Closed lifecycle state of a normal `WorkUnit` (never an incident or failure case). -/
inductive WorkUnitState where
  | running
  | queued
  | landed
  | planning
  deriving DecidableEq, Repr

def WorkUnitState.wire : WorkUnitState → String
  | .running  => "running"
  | .queued   => "queued"
  | .landed   => "landed"
  | .planning => "planning"

def WorkUnitState.label : WorkUnitState → String
  | .running  => "Running"
  | .queued   => "Queued"
  | .landed   => "Landed"
  | .planning => "Planning Run"

instance : ToJson WorkUnitState where
  toJson s := Json.str s.wire

/-- A normal unit of work (`running | queued | landed | planning`), strictly disjoint from `IncidentCase`. -/
structure WorkUnit where
  itemId         : String
  slug           : String
  title          : String
  state          : WorkUnitState
  priority       : Nat
  initiativeSlug : Option String := none
  host           : Option String := none
  landedSha      : Option String := none
  spentPico      : Option Nat := none
  deriving DecidableEq, Repr

def WorkUnit.fields (w : WorkUnit) : List (String × Json) :=
  [ ("kind", Json.str "work_unit")
  , ("item_id", LeanJson.Compat.toJson w.itemId)
  , ("slug", LeanJson.Compat.toJson w.slug)
  , ("title", LeanJson.Compat.toJson w.title)
  , ("state", LeanJson.Compat.toJson w.state)
  , ("state_label", Json.str w.state.label)
  , ("priority", LeanJson.Compat.toJson w.priority) ] ++
  Json.opt "initiative_slug" w.initiativeSlug ++
  Json.opt "host" w.host ++
  Json.opt "landed_sha" w.landedSha ++
  Json.opt "spent_pico" w.spentPico

def WorkUnit.toJson (w : WorkUnit) : Json :=
  Json.mkObj w.fields

instance : ToJson WorkUnit := ⟨WorkUnit.toJson⟩

/-- Closed four-slot causal structure of an `IncidentCase` (self-healing or blocked case). -/
inductive IncidentSlot where
  | symptom
  | rootCause
  | action
  | prevention
  deriving DecidableEq, Repr

def IncidentSlot.wire : IncidentSlot → String
  | .symptom    => "symptom"
  | .rootCause  => "root_cause"
  | .action     => "action"
  | .prevention => "prevention"

def IncidentSlot.label : IncidentSlot → String
  | .symptom    => "Symptom"
  | .rootCause  => "Root Cause"
  | .action     => "Action"
  | .prevention => "Prevention"

instance : ToJson IncidentSlot where
  toJson s := Json.str s.wire

/-- Closed severity/lifecycle status of an `IncidentCase`. -/
inductive IncidentCaseStatus where
  | open_
  | investigating
  | remediated
  | blocked
  | resolved
  deriving DecidableEq, Repr

def IncidentCaseStatus.wire : IncidentCaseStatus → String
  | .open_         => "open"
  | .investigating => "investigating"
  | .remediated    => "remediated"
  | .blocked       => "blocked"
  | .resolved      => "resolved"

instance : ToJson IncidentCaseStatus where
  toJson s := Json.str s.wire

/-- One populated slot in an `IncidentCase` four-slot causal ladder. -/
structure IncidentStage where
  slot   : IncidentSlot
  title  : String
  detail : String := ""
  deriving DecidableEq, Repr

instance : ToJson IncidentStage where
  toJson st := Json.mkObj
    [ ("slot", toJson st.slot)
    , ("slot_label", Json.str st.slot.label)
    , ("title", toJson st.title)
    , ("detail", toJson st.detail) ]

/-- An incident or blocked case with explicit `Symptom / RootCause / Action / Prevention` slots,
strictly disjoint from `WorkUnit`. -/
structure IncidentCase where
  incidentId      : String
  patternKey      : String
  title           : String
  status          : IncidentCaseStatus
  occurrenceCount : Nat
  symptom         : String
  rootCause       : String
  action          : String
  prevention      : String
  fixItemId       : Option String := none
  resolvedCommit  : Option String := none
  deriving DecidableEq, Repr

def IncidentCase.stages (c : IncidentCase) : List IncidentStage :=
  [ { slot := .symptom,    title := c.symptom }
  , { slot := .rootCause,  title := c.rootCause }
  , { slot := .action,     title := c.action }
  , { slot := .prevention, title := c.prevention } ]

def IncidentCase.fields (c : IncidentCase) : List (String × Json) :=
  [ ("kind", Json.str "incident_case")
  , ("incident_id", LeanJson.Compat.toJson c.incidentId)
  , ("pattern_key", LeanJson.Compat.toJson c.patternKey)
  , ("title", LeanJson.Compat.toJson c.title)
  , ("status", LeanJson.Compat.toJson c.status)
  , ("occurrence_count", LeanJson.Compat.toJson c.occurrenceCount)
  , ("symptom", LeanJson.Compat.toJson c.symptom)
  , ("root_cause", LeanJson.Compat.toJson c.rootCause)
  , ("action", LeanJson.Compat.toJson c.action)
  , ("prevention", LeanJson.Compat.toJson c.prevention)
  , ("stages", Json.arr (c.stages.map LeanJson.Compat.toJson).toArray) ] ++
  Json.opt "fix_item_id" c.fixItemId ++
  Json.opt "resolved_commit" c.resolvedCommit

def IncidentCase.toJson (c : IncidentCase) : Json :=
  Json.mkObj c.fields

instance : ToJson IncidentCase := ⟨IncidentCase.toJson⟩

/-- Strictly disjoint tagged union of `WorkUnit` and `IncidentCase` in the Oversight UI. -/
inductive OversightRecord where
  | workUnit     (unit : WorkUnit)
  | incidentCase (case_ : IncidentCase)
  deriving DecidableEq, Repr

def OversightRecord.isWorkUnit : OversightRecord → Bool
  | .workUnit _     => true
  | .incidentCase _ => false

def OversightRecord.isIncidentCase : OversightRecord → Bool
  | .workUnit _     => false
  | .incidentCase _ => true

def OversightRecord.toWorkUnit? : OversightRecord → Option WorkUnit
  | .workUnit w     => some w
  | .incidentCase _ => none

def OversightRecord.toIncidentCase? : OversightRecord → Option IncidentCase
  | .workUnit _     => none
  | .incidentCase c => some c

instance : ToJson OversightRecord where
  toJson
    | .workUnit w     => w.toJson
    | .incidentCase c => c.toJson

/-! ## 2. Contains-Only Scope Breadcrumbs -/

/-- Edge classification in the scope graph: only `contains` edges form the zoom breadcrumb hierarchy. -/
inductive ScopeEdgeKind where
  | contains
  | dependsOn
  | feeds
  deriving DecidableEq, Repr

def ScopeEdgeKind.wire : ScopeEdgeKind → String
  | .contains  => "contains"
  | .dependsOn => "depends_on"
  | .feeds     => "feeds"

instance : ToJson ScopeEdgeKind where
  toJson k := Json.str k.wire

/-- Typed scope edge with explicit edge kind. -/
structure TypedScopeEdge where
  parentScopeId : String
  childScopeId  : String
  edgeKind      : ScopeEdgeKind
  deriving DecidableEq, Repr

instance : ToJson TypedScopeEdge where
  toJson e := Json.mkObj
    [ ("parent_scope_id", toJson e.parentScopeId)
    , ("child_scope_id", toJson e.childScopeId)
    , ("edge_kind", toJson e.edgeKind) ]

/-- One step in the Oversight scope breadcrumb bar. -/
structure ScopeCrumb where
  scopeId : String
  slug    : String
  title   : String
  kind    : ScopeKind
  active  : Bool
  deriving DecidableEq, Repr

instance : ToJson ScopeCrumb where
  toJson c := Json.mkObj
    [ ("scope_id", toJson c.scopeId)
    , ("slug", toJson c.slug)
    , ("title", toJson c.title)
    , ("kind", toJson c.kind)
    , ("active", Json.bool c.active) ]

/-- Filter a list of typed scope edges down to `contains` edges only. -/
def containsEdgesOnly (edges : List TypedScopeEdge) : List TypedScopeEdge :=
  edges.filter (fun e => e.edgeKind == .contains)

/-- Look up the direct `contains`-parent of `childId` (first matching `contains` edge). -/
def containsParent? (edges : List TypedScopeEdge) (childId : String) : Option String :=
  (containsEdgesOnly edges).find? (fun e => e.childScopeId == childId) |>.map (·.parentScopeId)

/-- Walk upward along `contains` edges (cycle-guarded by fuel `nodes.length`) to build
the root-to-target chain of scope IDs. Non-`contains` edges are never traversed. -/
def scopeAncestryIdsAux (nodes : List ScopeNode) (edges : List TypedScopeEdge)
    (curId : String) (visited : List String) : Nat → List String
  | 0 => [curId]
  | fuel + 1 =>
    if visited.contains curId then []
    else
      match containsParent? edges curId with
      | none => [curId]
      | some pid =>
        if nodes.any (fun n => n.id == pid) then
          scopeAncestryIdsAux nodes edges pid (curId :: visited) fuel ++ [curId]
        else
          [curId]

/-- Pure projection of contains-only scope breadcrumbs from `nodes` and `edges` to `targetScopeId`. -/
def scopeBreadcrumbs (nodes : List ScopeNode) (edges : List TypedScopeEdge)
    (targetScopeId : String) : List ScopeCrumb :=
  let ids := scopeAncestryIdsAux nodes edges targetScopeId [] nodes.length
  ids.filterMap fun sid =>
    nodes.find? (fun n => n.id == sid) |>.map fun n =>
      { scopeId := n.id
      , slug := n.slug
      , title := n.title
      , kind := n.kind
      , active := sid == targetScopeId }

/-! ## 3. Objective / Key Result Scorecards -/

/-- Exact completion split for an objective or initiative (landed vs remaining items). -/
structure ItemsSplit where
  landed    : Nat
  remaining : Nat
  deriving DecidableEq, Repr

def ItemsSplit.total (s : ItemsSplit) : Nat := s.landed + s.remaining

instance : ToJson ItemsSplit where
  toJson s := Json.mkObj
    [ ("landed", toJson s.landed)
    , ("remaining", toJson s.remaining)
    , ("total", toJson s.total) ]

/-- Projected scorecard entry for a single Key Result. -/
structure KrScorecardEntry where
  metricKey  : String
  label      : String
  comparator : Comparator
  target     : Nat
  current    : Nat
  unit       : String
  status     : KrStatus
  deriving DecidableEq, Repr

def KrScorecardEntry.ofKeyResult (kr : KeyResult) : KrScorecardEntry :=
  { metricKey := kr.metricKey
  , label := kr.label
  , comparator := kr.comparator
  , target := kr.target
  , current := kr.current
  , unit := kr.unit
  , status := deriveStatus kr.comparator kr.target kr.current }

instance : ToJson KrScorecardEntry where
  toJson e := Json.mkObj
    [ ("metric_key", toJson e.metricKey)
    , ("label", toJson e.label)
    , ("comparator", toJson e.comparator)
    , ("target", toJson e.target)
    , ("current", toJson e.current)
    , ("unit", toJson e.unit)
    , ("status", toJson e.status) ]

/-- Exact rollup summary counts across an objective's Key Results. -/
structure KrStatusCounts where
  total   : Nat
  met     : Nat
  onTrack : Nat
  atRisk  : Nat
  red     : Nat
  deriving DecidableEq, Repr

instance : ToJson KrStatusCounts where
  toJson c := Json.mkObj
    [ ("total", toJson c.total)
    , ("met", toJson c.met)
    , ("on_track", toJson c.onTrack)
    , ("at_risk", toJson c.atRisk)
    , ("red", toJson c.red) ]

def countKrStatuses (entries : List KrScorecardEntry) : KrStatusCounts :=
  entries.foldl
    (fun acc e =>
      match e.status with
      | .met     => { acc with total := acc.total + 1, met := acc.met + 1 }
      | .onTrack => { acc with total := acc.total + 1, onTrack := acc.onTrack + 1 }
      | .atRisk  => { acc with total := acc.total + 1, atRisk := acc.atRisk + 1 }
      | .red     => { acc with total := acc.total + 1, red := acc.red + 1 })
    { total := 0, met := 0, onTrack := 0, atRisk := 0, red := 0 }

/-- Complete Objective/KR scorecard view model. -/
structure ObjectiveScorecard where
  objectiveId : String
  scopeId     : String
  slug        : String
  title       : String
  priority    : Nat
  krs         : List KrScorecardEntry
  krCounts    : KrStatusCounts
  itemsSplit  : ItemsSplit
  totalItems  : Nat
  deriving DecidableEq, Repr

def projectObjectiveScorecard (obj : Objective) (krs : List KeyResult)
    (landedItems remainingItems : Nat) : ObjectiveScorecard :=
  let entries := krs.map KrScorecardEntry.ofKeyResult
  let counts := countKrStatuses entries
  let split : ItemsSplit := { landed := landedItems, remaining := remainingItems }
  { objectiveId := obj.id
  , scopeId := obj.scopeId
  , slug := obj.slug
  , title := obj.title
  , priority := obj.priority
  , krs := entries
  , krCounts := counts
  , itemsSplit := split
  , totalItems := split.total }

instance : ToJson ObjectiveScorecard where
  toJson s := Json.mkObj
    [ ("objective_id", toJson s.objectiveId)
    , ("scope_id", toJson s.scopeId)
    , ("slug", toJson s.slug)
    , ("title", toJson s.title)
    , ("priority", toJson s.priority)
    , ("krs", Json.arr (s.krs.map toJson).toArray)
    , ("kr_counts", toJson s.krCounts)
    , ("items_split", toJson s.itemsSplit)
    , ("total_items", toJson s.totalItems) ]

/-! ## 4. Initiative `NextStep` Badges -/

/-- Closed semantic badge tone for an initiative's `NextStep` (mirrors `ui/src/lib/okr.ts`). -/
inductive NextStepTone where
  | insight
  | running
  | cost
  | progress
  deriving DecidableEq, Repr

def NextStepTone.wire : NextStepTone → String
  | .insight  => "insight"
  | .running  => "running"
  | .cost     => "cost"
  | .progress => "progress"

instance : ToJson NextStepTone where
  toJson t := Json.str t.wire

/-- Typed badge projection for an initiative's `NextStep`. -/
structure NextStepBadge where
  step  : NextStep
  label : String
  tone  : NextStepTone
  deriving DecidableEq, Repr

def nextStepWire : NextStep → String
  | .planItems       => "plan_items"
  | .dispatchReady   => "dispatch_ready"
  | .waitForAsk      => "wait_for_ask"
  | .waitForUpstream => "wait_for_upstream"
  | .verifyOutcome   => "verify_outcome"
  | .close           => "close"
  | .none            => "none"

instance : ToJson NextStepBadge where
  toJson b := Json.mkObj
    [ ("step", Json.str (nextStepWire b.step))
    , ("label", Json.str b.label)
    , ("tone", LeanJson.Compat.toJson b.tone) ]

/-- Total pure projection from `PlanState.NextStep` to `Option NextStepBadge`.
Returns `none` iff `step = .none`; every actionable `NextStep` maps to a typed badge with a non-empty label. -/
def projectNextStepBadge : NextStep → Option NextStepBadge
  | .planItems       => some { step := .planItems,       label := "Needs plan",       tone := .insight }
  | .dispatchReady   => some { step := .dispatchReady,   label := "Queued to run",    tone := .running }
  | .verifyOutcome   => some { step := .verifyOutcome,   label := "In flight",        tone := .running }
  | .waitForAsk      => some { step := .waitForAsk,      label := "Needs decision",   tone := .cost }
  | .waitForUpstream => some { step := .waitForUpstream, label := "Waiting upstream", tone := .cost }
  | .close           => some { step := .close,           label := "Ready to close",   tone := .progress }
  | .none            => none

/-! ## 5. `DrawerModel` (Closed Inductive Sum of Oversight Drawers) -/

/-- Closed kind tag for the currently open detail drawer in the Oversight UI. -/
inductive DrawerKind where
  | closed
  | workUnit
  | incidentCase
  | initiative
  | decisionAsk
  | kpiDetail
  deriving DecidableEq, Repr

def DrawerKind.wire : DrawerKind → String
  | .closed       => "closed"
  | .workUnit     => "work_unit"
  | .incidentCase => "incident_case"
  | .initiative   => "initiative"
  | .decisionAsk  => "decision_ask"
  | .kpiDetail    => "kpi_detail"

instance : ToJson DrawerKind where
  toJson k := Json.str k.wire

/-- Closed KPI detail categories. -/
inductive KpiDetailKind where
  | fleet
  | finished24h
  | needsYou
  | spend24h
  deriving DecidableEq, Repr

def KpiDetailKind.wire : KpiDetailKind → String
  | .fleet       => "fleet"
  | .finished24h => "finished_24h"
  | .needsYou    => "needs_you"
  | .spend24h    => "spend_24h"

instance : ToJson KpiDetailKind where
  toJson k := Json.str k.wire

/-- Initiative drawer payload. -/
structure InitiativeDrawerData where
  initiativeId : String
  slug         : String
  title        : String
  status       : InitiativeStatus
  nextStep     : NextStep
  badge        : Option NextStepBadge
  deriving DecidableEq, Repr

instance : ToJson InitiativeDrawerData where
  toJson d := Json.mkObj <|
    [ ("initiative_id", toJson d.initiativeId)
    , ("slug", toJson d.slug)
    , ("title", toJson d.title)
    , ("next_step", Json.str (nextStepWire d.nextStep)) ] ++
    Json.opt "badge" d.badge

/-- Decision ask drawer payload. -/
structure DecisionAskDrawerData where
  askId        : String
  title        : String
  reasonCode   : String
  priorityRank : Nat
  deriving DecidableEq, Repr

instance : ToJson DecisionAskDrawerData where
  toJson d := Json.mkObj
    [ ("ask_id", toJson d.askId)
    , ("title", toJson d.title)
    , ("reason_code", toJson d.reasonCode)
    , ("priority_rank", toJson d.priorityRank) ]

/-- Closed inductive `DrawerModel`: at most one typed drawer is open at a time,
and `workUnit` vs `incidentCase` are strictly disjoint constructors. -/
inductive DrawerModel where
  | closed
  | workUnit     (unit : WorkUnit)
  | incidentCase (case_ : IncidentCase)
  | initiative   (data : InitiativeDrawerData)
  | decisionAsk  (data : DecisionAskDrawerData)
  | kpiDetail    (kind : KpiDetailKind)
  deriving DecidableEq, Repr

def DrawerModel.kind : DrawerModel → DrawerKind
  | .closed         => .closed
  | .workUnit _     => .workUnit
  | .incidentCase _ => .incidentCase
  | .initiative _   => .initiative
  | .decisionAsk _  => .decisionAsk
  | .kpiDetail _    => .kpiDetail

def DrawerModel.isOpen : DrawerModel → Bool
  | .closed => false
  | _       => true

def DrawerModel.toJson : DrawerModel → Json
  | .closed =>
    Json.mkObj [("drawer", LeanJson.Compat.toJson DrawerKind.closed)]
  | .workUnit w =>
    Json.mkObj [("drawer", LeanJson.Compat.toJson DrawerKind.workUnit), ("payload", LeanJson.Compat.toJson w)]
  | .incidentCase c =>
    Json.mkObj [("drawer", LeanJson.Compat.toJson DrawerKind.incidentCase), ("payload", LeanJson.Compat.toJson c)]
  | .initiative d =>
    Json.mkObj [("drawer", LeanJson.Compat.toJson DrawerKind.initiative), ("payload", LeanJson.Compat.toJson d)]
  | .decisionAsk d =>
    Json.mkObj [("drawer", LeanJson.Compat.toJson DrawerKind.decisionAsk), ("payload", LeanJson.Compat.toJson d)]
  | .kpiDetail k =>
    Json.mkObj [("drawer", LeanJson.Compat.toJson DrawerKind.kpiDetail), ("payload", Json.mkObj [("kpi", LeanJson.Compat.toJson k)])]

instance : ToJson DrawerModel := ⟨DrawerModel.toJson⟩

/-- Pure projection from an `OversightRecord` (or `none` when closed) to `DrawerModel`. -/
def projectDrawerModel : Option OversightRecord → DrawerModel
  | none                        => .closed
  | some (.workUnit w)          => .workUnit w
  | some (.incidentCase c)      => .incidentCase c

/-! ## 6. Top-Level Oversight View-Model Envelope -/

/-- Complete Oversight UI view model combining the 5 primitives. -/
structure OversightViewModel where
  breadcrumbs : List ScopeCrumb
  scorecards  : List ObjectiveScorecard
  records     : List OversightRecord
  nextBadges  : List NextStepBadge
  drawer      : DrawerModel
  deriving DecidableEq, Repr

def OversightViewModel.toJson (vm : OversightViewModel) : Json :=
  Json.mkObj
    [ ("breadcrumbs", Json.arr (vm.breadcrumbs.map LeanJson.Compat.toJson).toArray)
    , ("scorecards", Json.arr (vm.scorecards.map LeanJson.Compat.toJson).toArray)
    , ("records", Json.arr (vm.records.map LeanJson.Compat.toJson).toArray)
    , ("next_badges", Json.arr (vm.nextBadges.map LeanJson.Compat.toJson).toArray)
    , ("drawer", vm.drawer.toJson) ]

instance : ToJson OversightViewModel := ⟨OversightViewModel.toJson⟩

/-! ## 7. Proved Theorems & Non-Vacuity Witnesses -/

/-- **Theorem (`workUnit_never_incident`)**:
1. A `WorkUnit` wrapped in `OversightRecord.workUnit` is never an `IncidentCase` (`isIncidentCase = false`,
   `toIncidentCase? = none`), and an `IncidentCase` wrapped in `OversightRecord.incidentCase` is never a
   `WorkUnit` (`isWorkUnit = false`, `toWorkUnit? = none`).
2. `projectDrawerModel (some (.workUnit w))` never equals `.incidentCase c`, and their encoded JSON
   `"kind"` tags (`"work_unit"` vs `"incident_case"`) are strictly distinct. -/
theorem workUnit_never_incident (w : WorkUnit) (c : IncidentCase) :
    (OversightRecord.workUnit w).isIncidentCase = false ∧
    (OversightRecord.workUnit w).toIncidentCase? = none ∧
    (OversightRecord.incidentCase c).isWorkUnit = false ∧
    (OversightRecord.incidentCase c).toWorkUnit? = none ∧
    OversightRecord.workUnit w ≠ OversightRecord.incidentCase c ∧
    projectDrawerModel (some (.workUnit w)) ≠ DrawerModel.incidentCase c ∧
    w.toJson.getObjVal? "kind" ≠ c.toJson.getObjVal? "kind" := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · intro h; cases h
  · intro h; cases h
  · have hw : w.toJson.getObjVal? "kind" = .ok (Json.str "work_unit") := by
      refine LungSpec.Records.mkObj_get w.fields (w.fields.map Prod.fst) rfl ?_ (by simp [WorkUnit.fields])
      simp only [WorkUnit.fields, Json.opt, List.map_append, List.map_cons, List.map_nil]
      cases w.initiativeSlug <;> cases w.host <;> cases w.landedSha <;> cases w.spentPico <;> simp
    have hc : c.toJson.getObjVal? "kind" = .ok (Json.str "incident_case") := by
      refine LungSpec.Records.mkObj_get c.fields (c.fields.map Prod.fst) rfl ?_ (by simp [IncidentCase.fields])
      simp only [IncidentCase.fields, Json.opt, List.map_append, List.map_cons, List.map_nil]
      cases c.fixItemId <;> cases c.resolvedCommit <;> simp
    rw [hw, hc]
    intro heq
    injection heq with h1
    injection h1 with h2
    exact absurd h2 (by decide)

/-- Non-vacuity witness for `workUnit_never_incident`. -/
def sampleWorkUnit : WorkUnit :=
  { itemId := "item-1"
  , slug := "spec-oversight"
  , title := "Specify oversight view model"
  , state := .running
  , priority := 1
  , initiativeSlug := some "oversight-ui" }

def sampleIncidentCase : IncidentCase :=
  { incidentId := "inc-1"
  , patternKey := "timeout_retry"
  , title := "Worker stalled on gateway"
  , status := .investigating
  , occurrenceCount := 2
  , symptom := "Worker heartbeat missed"
  , rootCause := "Transient socket stall"
  , action := "Requeued item"
  , prevention := "Enforce socket timeout" }

theorem witness_workUnit_never_incident :
    (OversightRecord.workUnit sampleWorkUnit).isIncidentCase = false ∧
    OversightRecord.workUnit sampleWorkUnit ≠ OversightRecord.incidentCase sampleIncidentCase := by
  have h := workUnit_never_incident sampleWorkUnit sampleIncidentCase
  exact ⟨h.1, h.2.2.2.2.1⟩

/-- **Theorem (`breadcrumb_contains_only`)**:
1. Every edge retained by `containsEdgesOnly` has `edgeKind = .contains`.
2. Removing or adding any non-`contains` edge (`dependsOn` or `feeds`) leaves `containsEdgesOnly`,
   `containsParent?`, and `scopeBreadcrumbs` completely unchanged. -/
theorem breadcrumb_contains_only (nodes : List ScopeNode) (edges : List TypedScopeEdge)
    (e : TypedScopeEdge) (hne : e.edgeKind ≠ .contains) (targetId : String) :
    (∀ x ∈ containsEdgesOnly edges, x.edgeKind = .contains) ∧
    containsEdgesOnly (e :: edges) = containsEdgesOnly edges ∧
    containsParent? (e :: edges) targetId = containsParent? edges targetId ∧
    scopeBreadcrumbs nodes (e :: edges) targetId = scopeBreadcrumbs nodes edges targetId := by
  have hdrop : containsEdgesOnly (e :: edges) = containsEdgesOnly edges := by
    cases hk : e.edgeKind with
    | contains => exact absurd hk hne
    | dependsOn => simp [containsEdgesOnly, hk]
    | feeds => simp [containsEdgesOnly, hk]
  have haux : ∀ (cur : String) (vis : List String) (fuel : Nat),
      scopeAncestryIdsAux nodes (e :: edges) cur vis fuel =
        scopeAncestryIdsAux nodes edges cur vis fuel := by
    intro cur vis fuel
    induction fuel generalizing cur vis with
    | zero => rfl
    | succ f ih =>
      simp only [scopeAncestryIdsAux, containsParent?, hdrop]
      split
      · rfl
      · cases hpar : (containsEdgesOnly edges |>.find? (fun x => x.childScopeId == cur) |>.map (·.parentScopeId)) with
        | none => rfl
        | some pid =>
          dsimp only
          split
          · rw [ih pid (cur :: vis)]
          · rfl
  refine ⟨?_, hdrop, ?_, ?_⟩
  · intro x hx
    simp [containsEdgesOnly] at hx
    exact hx.2
  · simp [containsParent?, hdrop]
  · simp [scopeBreadcrumbs, haux]

/-- Non-vacuity witness for `breadcrumb_contains_only`: a `dependsOn` edge between sibling projects
is ignored when computing breadcrumbs from `portfolio -> project-a`. -/
def sampleNodes : List ScopeNode :=
  [ { id := "s-root", kind := .portfolio, slug := "root", title := "Portfolio" }
  , { id := "s-a",    kind := .project,   slug := "proj-a", title := "Project A" }
  , { id := "s-b",    kind := .project,   slug := "proj-b", title := "Project B" } ]

def sampleContainsEdges : List TypedScopeEdge :=
  [ { parentScopeId := "s-root", childScopeId := "s-a", edgeKind := .contains }
  , { parentScopeId := "s-root", childScopeId := "s-b", edgeKind := .contains } ]

def sampleDepEdge : TypedScopeEdge :=
  { parentScopeId := "s-b", childScopeId := "s-a", edgeKind := .dependsOn }

theorem witness_breadcrumb_contains_only :
    scopeBreadcrumbs sampleNodes (sampleDepEdge :: sampleContainsEdges) "s-a" =
      [ { scopeId := "s-root", slug := "root", title := "Portfolio", kind := .portfolio, active := false }
      , { scopeId := "s-a",    slug := "proj-a", title := "Project A", kind := .project, active := true } ] := by
  have h := (breadcrumb_contains_only sampleNodes sampleContainsEdges sampleDepEdge (by decide) "s-a").2.2.2
  rw [h]
  decide

/-- Helper lemma: `countKrStatuses` preserves the invariant `total = met + onTrack + atRisk + red`
and `total = entries.length`. -/
private theorem countKrStatuses_foldl_inv (entries : List KrScorecardEntry) (acc : KrStatusCounts)
    (htot : acc.total = acc.met + acc.onTrack + acc.atRisk + acc.red) :
    let res := entries.foldl
      (fun a e =>
        match e.status with
        | .met     => { a with total := a.total + 1, met := a.met + 1 }
        | .onTrack => { a with total := a.total + 1, onTrack := a.onTrack + 1 }
        | .atRisk  => { a with total := a.total + 1, atRisk := a.atRisk + 1 }
        | .red     => { a with total := a.total + 1, red := a.red + 1 })
      acc
    res.total = res.met + res.onTrack + res.atRisk + res.red ∧
    res.total = acc.total + entries.length := by
  induction entries generalizing acc with
  | nil => simp [htot]
  | cons hd tl ih =>
    cases hs : hd.status with
    | met =>
      simp only [List.foldl_cons, hs]
      have h := ih { acc with total := acc.total + 1, met := acc.met + 1 } (by simp; omega)
      exact ⟨h.1, by simp only [h.2, List.length_cons]; omega⟩
    | onTrack =>
      simp only [List.foldl_cons, hs]
      have h := ih { acc with total := acc.total + 1, onTrack := acc.onTrack + 1 } (by simp; omega)
      exact ⟨h.1, by simp only [h.2, List.length_cons]; omega⟩
    | atRisk =>
      simp only [List.foldl_cons, hs]
      have h := ih { acc with total := acc.total + 1, atRisk := acc.atRisk + 1 } (by simp; omega)
      exact ⟨h.1, by simp only [h.2, List.length_cons]; omega⟩
    | red =>
      simp only [List.foldl_cons, hs]
      have h := ih { acc with total := acc.total + 1, red := acc.red + 1 } (by simp; omega)
      exact ⟨h.1, by simp only [h.2, List.length_cons]; omega⟩

/-- **Theorem (`okr_rollup_exact`)**:
`projectObjectiveScorecard` computes exact integer counts:
1. `krCounts.total = krs.length`
2. `krCounts.total = krCounts.met + krCounts.onTrack + krCounts.atRisk + krCounts.red`
3. `totalItems = itemsSplit.landed + itemsSplit.remaining` -/
theorem okr_rollup_exact (obj : Objective) (krs : List KeyResult) (landed remaining : Nat) :
    let sc := projectObjectiveScorecard obj krs landed remaining
    sc.krCounts.total = krs.length ∧
    sc.krCounts.total = sc.krCounts.met + sc.krCounts.onTrack + sc.krCounts.atRisk + sc.krCounts.red ∧
    sc.totalItems = sc.itemsSplit.landed + sc.itemsSplit.remaining := by
  have h := countKrStatuses_foldl_inv (krs.map KrScorecardEntry.ofKeyResult)
    { total := 0, met := 0, onTrack := 0, atRisk := 0, red := 0 } rfl
  simp only [List.length_map, Nat.zero_add] at h
  exact ⟨h.2, h.1, rfl⟩

/-- Non-vacuity witness for `okr_rollup_exact`. -/
def sampleObjective : Objective :=
  { id := "obj-1", scopeId := "s-a", slug := "reliability", title := "Reliability", priority := 1 }

def sampleKrs : List KeyResult :=
  [ KeyResult.mkDerived "failure_rate" "Failure rate" .le 50 30 "permille"
  , KeyResult.mkDerived "landed_count" "Landed count" .ge 10 8 "items"
  , KeyResult.mkDerived "blocked_items" "Blocked items" .eq 0 1 "items" ]

theorem witness_okr_rollup_exact :
    let sc := projectObjectiveScorecard sampleObjective sampleKrs 7 3
    sc.krCounts = { total := 3, met := 1, onTrack := 1, atRisk := 1, red := 0 } ∧
    sc.totalItems = 10 := by
  decide

/-- **Theorem (`nextStep_total`)**:
`projectNextStepBadge` is total over every `NextStep`:
1. `projectNextStepBadge s = none ↔ s = .none`
2. Whenever `s ≠ .none`, `projectNextStepBadge s` yields `some b` with `b.step = s` and `b.label ≠ ""`. -/
theorem nextStep_total (s : NextStep) :
    (projectNextStepBadge s = none ↔ s = .none) ∧
    (s ≠ .none → ∃ b, projectNextStepBadge s = some b ∧ b.step = s ∧ b.label ≠ "") := by
  cases s with
  | none =>
    exact ⟨⟨fun _ => rfl, fun _ => rfl⟩, fun h => absurd rfl h⟩
  | planItems =>
    exact ⟨Iff.intro (fun h => by cases h) (fun h => by cases h), fun _ => ⟨_, rfl, rfl, by decide⟩⟩
  | dispatchReady =>
    exact ⟨Iff.intro (fun h => by cases h) (fun h => by cases h), fun _ => ⟨_, rfl, rfl, by decide⟩⟩
  | waitForAsk =>
    exact ⟨Iff.intro (fun h => by cases h) (fun h => by cases h), fun _ => ⟨_, rfl, rfl, by decide⟩⟩
  | waitForUpstream =>
    exact ⟨Iff.intro (fun h => by cases h) (fun h => by cases h), fun _ => ⟨_, rfl, rfl, by decide⟩⟩
  | verifyOutcome =>
    exact ⟨Iff.intro (fun h => by cases h) (fun h => by cases h), fun _ => ⟨_, rfl, rfl, by decide⟩⟩
  | close =>
    exact ⟨Iff.intro (fun h => by cases h) (fun h => by cases h), fun _ => ⟨_, rfl, rfl, by decide⟩⟩

/-- Non-vacuity witness for `nextStep_total`. -/
theorem witness_nextStep_total :
    projectNextStepBadge .planItems = some { step := .planItems, label := "Needs plan", tone := .insight } ∧
    projectNextStepBadge .none = none := by
  decide

end LungSpec.Ui.Oversight
