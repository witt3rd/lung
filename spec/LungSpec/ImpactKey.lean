import LeanJson.Compat
import LungSpec.ImpactClasses
import LungSpec.JsonRead
/-! # LungSpec.ImpactKey: hierarchical key, accountable-human resolution, and `effectiveCutHierarchy` (I-09, **unwired**)

Unwired spec module (branch by abstraction, decision 0081): imported by nothing in `impl/` and
does not import `VbmImpact.*` until `vbm-impact` is born in `witt3rd/vbm` and pinned in `.land/pins.lock`.

Implements §1.3 (4), §2.2 (2), §2.3 (1), §3.1 of `docs/studies/impact/libraries.md` and
§4 of `docs/studies/impact/model.md`:
1. **`ProfileLevel`**: closed 5-variant hierarchy (`worker`, `project_steward`, `portfolio_steward`,
   `org_steward`, `being`) with ordinal `levelRank : Nat` and fail-closed wire codec (`ofName?` / `toName`).
2. **`ImpactKey`**: `(accountableHuman, project, actionClass, profileLevel)` with non-empty validation
   and canonical `toJson` / `fromJson?` round-trip.
3. **`HierarchyCeilings` & `effectiveCutHierarchy`**: computes
   `min(orgCeiling, portfolioCeiling, projectCeiling, humanCap, learnedCut, 3)` (plus optional
   parent-profile cap narrowing), proving `effectiveCutHierarchy_le_three`,
   `effectiveCutHierarchy_narrows` (never widens past any level in the hierarchy),
   `effectiveCutHierarchy_monotone`, and `lower_profile_bounded_by_parent`.
4. **Accountable-human resolution (`resolveAccountableHuman`)**: resolves from typed ownership data
   (domain owner → project owner), never chosen by the acting agent, and fails closed (`none`, waiting)
   when no owner is configured (`unconfigured_owner_waits`).

All definitions are pure, total, and free of I/O, clocks, floats, and vendor/host literals.
incubating: candidate vbm-impact (`VbmImpact.Key` core; `ActionClass` mapping stays in `LungSpec`).

## What is proved (each conditional theorem has a `witness_*` beside it)
- `ProfileLevel.ofName_toName`, `ProfileLevel.mem_all`: closed 5-variant enumeration and codec roundtrip.
- `ImpactKey.fromJson_toJson`: fail-closed JSON roundtrip for every valid `ImpactKey`.
- `effectiveCutHierarchy_le_three`: `effectiveCutHierarchy c learned ≤ 3` for all inputs.
- `effectiveCutHierarchy_narrows`: if `r < effectiveCutHierarchy c learned` (i.e. autonomous), then
  `r` is strictly below `orgCeiling`, `portfolioCeiling`, `projectCeiling`, `humanCap`, `learned`, and `3`.
- `effectiveCutHierarchy_monotone`: tightening any ceiling or `learned` never increases `effectiveCutHierarchy`.
- `lower_profile_bounded_by_parent`: composing a child's `effectiveCutHierarchy` with its parent's
  `effectiveCut` (`min (effectiveCutHierarchy child learned) parentCut`) never exceeds `parentCut`.
- `unconfigured_owner_waits`: when neither domain owner nor project owner is configured (empty or `none`),
  `resolveAccountableHuman` returns `none` (fails closed to waiting, never falls back to `actingAgent`).
-/

namespace LungSpec.ImpactKey

open LeanJson.Compat
open LungSpec.ImpactClasses
open LungSpec.Records (mkObj_get)

/-- Agent profile level in the accountability hierarchy (`docs/studies/impact/model.md` §4). -/
inductive ProfileLevel where
  | worker
  | projectSteward
  | portfolioSteward
  | orgSteward
  | being
  deriving DecidableEq, Repr

namespace ProfileLevel

def all : List ProfileLevel :=
  [.worker, .projectSteward, .portfolioSteward, .orgSteward, .being]

theorem mem_all (p : ProfileLevel) : p ∈ all := by
  cases p <;> simp [all]

def toName : ProfileLevel → String
  | .worker           => "worker"
  | .projectSteward   => "project_steward"
  | .portfolioSteward => "portfolio_steward"
  | .orgSteward       => "org_steward"
  | .being            => "being"

def ofName? : String → Option ProfileLevel
  | "worker"            => some .worker
  | "project_steward"   => some .projectSteward
  | "portfolio_steward" => some .portfolioSteward
  | "org_steward"       => some .orgSteward
  | "being"             => some .being
  | _                   => none

theorem ofName_toName (p : ProfileLevel) : ofName? p.toName = some p := by
  cases p <;> rfl

/-- Ordinal authority level in the profile hierarchy (`0` = worker .. `4` = being). -/
def levelRank : ProfileLevel → Nat
  | .worker           => 0
  | .projectSteward   => 1
  | .portfolioSteward => 2
  | .orgSteward       => 3
  | .being            => 4

def toJson (p : ProfileLevel) : Json :=
  Json.str p.toName

def fromJson? (j : Json) : Except String ProfileLevel := do
  let s ← j.getStr?
  match ofName? s with
  | some p => pure p
  | none   => throw s!"unknown profile_level: {s}"

end ProfileLevel

/-- Canonical key `(accountable_human, project, class, profile_level)` for a learned line
(`docs/studies/impact/model.md` §4, `0014_impact_tables.json`). -/
structure ImpactKey where
  accountableHuman : String
  project          : String
  actionClass      : ActionClass
  profileLevel     : ProfileLevel
  deriving DecidableEq, Repr

/-- Non-empty string check matching SQL `check (btrim(x) <> '')`:
true iff `s` contains at least one non-whitespace character. -/
def isNonEmpty (s : String) : Bool :=
  s.toList.any (fun c => !c.isWhitespace)

/-- Validity predicate for `ImpactKey`: `accountableHuman` and `project` must be non-empty. -/
def ImpactKey.Valid (k : ImpactKey) : Prop :=
  isNonEmpty k.accountableHuman = true ∧ isNonEmpty k.project = true

/-- Smart constructor failing closed on blank `accountableHuman` or `project`. -/
def mkImpactKey? (accountableHuman project : String) (actionClass : ActionClass)
    (profileLevel : ProfileLevel) : Option ImpactKey :=
  if isNonEmpty accountableHuman && isNonEmpty project then
    some { accountableHuman, project, actionClass, profileLevel }
  else
    none

def ImpactKey.fields (k : ImpactKey) : List (String × Json) :=
  [ ("accountable_human", Json.str k.accountableHuman)
  , ("project", Json.str k.project)
  , ("class_id", k.actionClass.toJson)
  , ("profile_level", k.profileLevel.toJson) ]

def ImpactKey.toJson (k : ImpactKey) : Json :=
  Json.mkObj k.fields

def ImpactKey.fromJson? (j : Json) : Except String ImpactKey := do
  let human ← match j.getObjVal? "accountable_human" with
    | .ok v => v.getStr?
    | .error e => throw e
  let project ← match j.getObjVal? "project" with
    | .ok v => v.getStr?
    | .error e => throw e
  let clsJson ← j.getObjVal? "class_id"
  let cls ← ActionClass.fromJson? clsJson
  let lvlJson ← j.getObjVal? "profile_level"
  let lvl ← ProfileLevel.fromJson? lvlJson
  match mkImpactKey? human project cls lvl with
  | some k => pure k
  | none   => throw "impact key requires non-empty accountable_human and project"

/-- Hierarchical ceilings from `impact_policy` (`docs/studies/impact/model.md` §4). -/
structure HierarchyCeilings where
  orgCeiling       : Nat
  portfolioCeiling : Nat
  projectCeiling   : Nat
  humanCap         : Nat
  deriving DecidableEq, Repr

/-- Contributing limits snapshot stored in `impact_decision.contributing_limits`. -/
structure ContributingLimits where
  ceilings     : HierarchyCeilings
  learnedCut   : Nat
  effectiveCut : Nat
  deriving DecidableEq, Repr

/-- Hierarchical effective cut:
`min(org_ceiling, portfolio_ceiling, project_policy_ceiling, human_cap, learned_cut, 3)`.
Narrowing only: never exceeds any ceiling or `3`. -/
def effectiveCutHierarchy (c : HierarchyCeilings) (learned : Nat) : Nat :=
  min (min c.orgCeiling c.portfolioCeiling)
      (min (min c.projectCeiling c.humanCap) (min learned 3))

/-- Snapshot of all contributing limits alongside the computed `effectiveCut`. -/
def resolveContributingLimits (c : HierarchyCeilings) (learned : Nat) : ContributingLimits :=
  { ceilings := c, learnedCut := learned, effectiveCut := effectiveCutHierarchy c learned }

/-- Child profile cut bounded by parent profile cut (`docs/studies/impact/model.md` §4:
"a lower profile level's cut is never above the level above it"). -/
def effectiveCutWithParent (c : HierarchyCeilings) (learned parentCut : Nat) : Nat :=
  min (effectiveCutHierarchy c learned) parentCut

/-- Typed ownership sources for resolving the accountable human (`model.md` §4).
Never accepts an arbitrary choice from `actingAgent`. -/
structure OwnershipConfig where
  domainOwner  : Option String := none
  projectOwner : Option String := none
  deriving DecidableEq, Repr

private def nonEmptyOpt (o : Option String) : Option String :=
  match o with
  | some s => if isNonEmpty s then some s else none
  | none   => none

/-- Resolve `accountable_human` from typed ownership data: `domainOwner` first, then
`projectOwner`; returns `none` (wait) if neither is configured. Never falls back to an agent. -/
def resolveAccountableHuman (cfg : OwnershipConfig) : Option String :=
  match nonEmptyOpt cfg.domainOwner with
  | some h => some h
  | none   => nonEmptyOpt cfg.projectOwner

/-! ## Theorems -/

theorem mkImpactKey_valid {h p : String} {c : ActionClass} {l : ProfileLevel} {k : ImpactKey}
    (hok : mkImpactKey? h p c l = some k) : k.Valid := by
  unfold mkImpactKey? at hok
  split at hok
  · rename_i hne
    injection hok with hk
    subst hk
    simp only [Bool.and_eq_true] at hne
    exact hne
  · cases hok

private theorem getObjVal_fields (k : ImpactKey) {key : String} {v : Json}
    (hm : (key, v) ∈ k.fields) : k.toJson.getObjVal? key = .ok v :=
  mkObj_get k.fields ["accountable_human", "project", "class_id", "profile_level"] rfl (by decide) hm

/-- Fail-closed JSON roundtrip for every valid `ImpactKey`. -/
theorem ImpactKey.fromJson_toJson (k : ImpactKey) (hk : k.Valid) :
    ImpactKey.fromJson? k.toJson = .ok k := by
  rcases hk with ⟨hh, hp⟩
  have h1 : k.toJson.getObjVal? "accountable_human" = .ok (Json.str k.accountableHuman) :=
    getObjVal_fields k (by simp [ImpactKey.fields])
  have h2 : k.toJson.getObjVal? "project" = .ok (Json.str k.project) :=
    getObjVal_fields k (by simp [ImpactKey.fields])
  have h3 : k.toJson.getObjVal? "class_id" = .ok k.actionClass.toJson :=
    getObjVal_fields k (by simp [ImpactKey.fields])
  have h4 : ActionClass.fromJson? k.actionClass.toJson = .ok k.actionClass := by
    simp [ActionClass.toJson, ActionClass.fromJson?, bind, Except.bind, Json.getStr?, decode_encode, pure, Except.pure]
  have h5 : k.toJson.getObjVal? "profile_level" = .ok k.profileLevel.toJson :=
    getObjVal_fields k (by simp [ImpactKey.fields])
  have h6 : ProfileLevel.fromJson? k.profileLevel.toJson = .ok k.profileLevel := by
    simp [ProfileLevel.toJson, ProfileLevel.fromJson?, bind, Except.bind, Json.getStr?, ProfileLevel.ofName_toName, pure, Except.pure]
  have hmk : mkImpactKey? k.accountableHuman k.project k.actionClass k.profileLevel = some k := by
    simp [mkImpactKey?, hh, hp]
  unfold ImpactKey.fromJson?
  simp only [bind, Except.bind, h1, h2, h3, h4, h5, h6, hmk, Json.getStr?, pure, Except.pure]

/-- `effectiveCutHierarchy` is always bounded above by `3`. -/
theorem effectiveCutHierarchy_le_three (c : HierarchyCeilings) (learned : Nat) :
    effectiveCutHierarchy c learned ≤ 3 := by
  unfold effectiveCutHierarchy
  omega

/-- **Narrowing never widens**: if rank `r` is strictly below `effectiveCutHierarchy c learned`,
then `r` is strictly below every ceiling in the hierarchy (`org`, `portfolio`, `project`, `humanCap`),
below `learned`, and below `3`. -/
theorem effectiveCutHierarchy_narrows (c : HierarchyCeilings) (learned r : Nat)
    (h : r < effectiveCutHierarchy c learned) :
    r < c.orgCeiling ∧ r < c.portfolioCeiling ∧ r < c.projectCeiling ∧
    r < c.humanCap ∧ r < learned ∧ r < 3 := by
  unfold effectiveCutHierarchy at h
  omega

/-- **Monotonicity**: tightening any ceiling or `learned` never increases `effectiveCutHierarchy`. -/
theorem effectiveCutHierarchy_monotone (c c' : HierarchyCeilings) (l l' : Nat)
    (hOrg : c.orgCeiling ≤ c'.orgCeiling)
    (hPort : c.portfolioCeiling ≤ c'.portfolioCeiling)
    (hProj : c.projectCeiling ≤ c'.projectCeiling)
    (hCap : c.humanCap ≤ c'.humanCap)
    (hLearned : l ≤ l') :
    effectiveCutHierarchy c l ≤ effectiveCutHierarchy c' l' := by
  unfold effectiveCutHierarchy
  omega

/-- A lower profile level's cut (`effectiveCutWithParent`) never exceeds its parent level's cut. -/
theorem lower_profile_bounded_by_parent (c : HierarchyCeilings) (learned parentCut : Nat) :
    effectiveCutWithParent c learned parentCut ≤ parentCut ∧
    effectiveCutWithParent c learned parentCut ≤ effectiveCutHierarchy c learned := by
  unfold effectiveCutWithParent
  omega

/-- **Fail closed on unconfigured owner**: when neither `domainOwner` nor `projectOwner` is a
non-empty string, `resolveAccountableHuman` returns `none` (waiting), never falling back to an agent. -/
theorem unconfigured_owner_waits (cfg : OwnershipConfig)
    (hDom : ∀ s, cfg.domainOwner = some s → isNonEmpty s = false)
    (hProj : ∀ s, cfg.projectOwner = some s → isNonEmpty s = false) :
    resolveAccountableHuman cfg = none := by
  have hd : nonEmptyOpt cfg.domainOwner = none := by
    cases hd0 : cfg.domainOwner with
    | none => rfl
    | some s =>
        have hs := hDom s hd0
        simp [nonEmptyOpt, hs]
  have hp : nonEmptyOpt cfg.projectOwner = none := by
    cases hp0 : cfg.projectOwner with
    | none => rfl
    | some s =>
        have hs := hProj s hp0
        simp [nonEmptyOpt, hs]
  simp [resolveAccountableHuman, hd, hp]

/-! ## Non-vacuity witnesses -/

private def sampleCeilings : HierarchyCeilings :=
  { orgCeiling := 3, portfolioCeiling := 2, projectCeiling := 3, humanCap := 2 }

/-- Witness for `effectiveCutHierarchy_narrows` and `effectiveCutHierarchy_le_three`:
portfolio ceiling (2) and human cap (2) narrow `learned = 3` down to `2`. -/
example :
    effectiveCutHierarchy sampleCeilings 3 = 2 ∧
    effectiveCutHierarchy sampleCeilings 3 ≤ 3 := by
  decide

/-- Witness for `lower_profile_bounded_by_parent`: a worker with `effectiveCutHierarchy = 2`
under a `project_steward` whose `parentCut = 1` is bounded to `1`. -/
example :
    effectiveCutWithParent sampleCeilings 3 1 = 1 := by
  decide

/-- Witness for `ImpactKey.fromJson_toJson` and `mkImpactKey?`: valid key roundtrips,
and blank human or project fails closed to `none`. -/
example :
    (match mkImpactKey? "alice" "proj-alpha" .codeLand .worker with
     | some k => (match ImpactKey.fromJson? k.toJson with | .ok k' => k' == k | .error _ => false)
     | none => false) = true ∧
    mkImpactKey? "   " "proj-alpha" .codeLand .worker = none ∧
    mkImpactKey? "alice" "" .codeLand .worker = none := by
  decide +kernel

/-- Witness for `unconfigured_owner_waits` and domain-over-project precedence. -/
example :
    resolveAccountableHuman { domainOwner := none, projectOwner := some "  " } = none ∧
    resolveAccountableHuman { domainOwner := none, projectOwner := some "owner-a" } = some "owner-a" ∧
    resolveAccountableHuman { domainOwner := some "domain-b", projectOwner := some "owner-a" } = some "domain-b" := by
  decide +kernel

/-- All 5 `ProfileLevel` variants roundtrip through `toName` / `ofName?`. -/
example : ProfileLevel.all.all (fun p => ProfileLevel.ofName? p.toName == some p) = true := by
  decide

end LungSpec.ImpactKey
