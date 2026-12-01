import LungSpec.ImpactClasses
import LungSpec.PathGuard
import LungSpec.Spend
/-! # LungSpec.ImpactFloors: rule-computed safety floors (I-09, **unwired**)

Unwired spec module (branch by abstraction, decision 0081): imported by nothing in `impl/` and
does not import `VbmImpact.*` until `vbm-impact` is born in `witt3rd/vbm` and pinned in `.land/pins.lock`.

Implements deterministic, rule-computed floor extraction over typed facts (`docs/studies/impact/model.md` §2–3,
`docs/studies/impact/libraries.md` §1.3 & §3.1):
1. **Protected paths (`floor-protected-path`)**: proposed diff paths normalized via
   `LungSpec.Feasibility.normalize` and checked against `LungSpec.Feasibility.protHit` over the
   protected-paths list read from `origin/main` (passed in `FloorPolicy`, never hardcoded here).
2. **Priced spend (`floor-cap`)**: exact `LungSpec.Spend.Pico` comparison against `Spend.Limits.fuse`,
   optional charter budget envelope, and `unpriced` (`Account.unknown = true` or `proposedCostPico = none`).
3. **Verified way back (`floor-unrecoverable`)**: `git revert` on a fast-forward commit is `.undoable`;
   verified down-migrations and bounded repairs are `.costly`; unverified down-migrations, non-fast-forward
   history rewrites, destructive flags, and `.noneRecorded` fail closed to `.unrecoverable`.
4. **Credential, outside-project, rule-meaning, and commitment floors**: typed boolean/path facts
   plus unconditional constitutive floors from `LungSpec.ImpactClasses`.

All definitions are pure, total, and free of I/O, clocks, floats, and vendor/host literals.

## What is proved (each conditional theorem has a non-vacuity `example` beside it)
- `protected_path_floored`: any normalized path hitting `protectedPathsText` triggers `.protectedPath`
  and routes to `.human` at every cut.
- `over_fuse_or_unpriced_floored`: `Account.unknown = true`, `proposedCostPico = none`, or spend
  reaching `Spend.Limits.fuse` or `charterEnvelopePico` yields `costBand = .overCap`, triggers `.cap`,
  and routes to `.human`.
- `unverified_way_back_unrecoverable`: `.noneRecorded`, non-fast-forward `gitRevert`, unverified
  `downMigration`, or any destructive flag yields `reversibilityBand = .unrecoverable`, triggers
  `.unrecoverable`, and routes to `.human`.
- `git_revert_fast_forward_undoable`: a fast-forward `gitRevert` with no destructive flags yields
  `reversibilityBand = .undoable`.
- `constitutive_class_always_floored`: any unconditionally constitutive `ActionClass` is floored and
  routes to `.human`.
- `floored_never_agent_or_delegate`: any non-empty floor list routes strictly to `.human`.
- `clear_action_routes_by_class`: when `extractFloors` is empty, routing delegates to
  `ImpactClasses.routeClass`.
-/

namespace LungSpec.ImpactFloors

open LungSpec.ImpactClasses
open LungSpec.Feasibility
open LungSpec.Spend

/-- Typed cost band derived from `Spend.Pico` accounting (`docs/studies/impact/model.md` §1). -/
inductive CostBand where
  | none
  | notable
  | heavy
  | overCap
  deriving DecidableEq, Repr

/-- Typed reversibility band derived from operation facts (`docs/studies/impact/model.md` §1). -/
inductive ReversibilityBand where
  | undoable
  | costly
  | unrecoverable
  deriving DecidableEq, Repr

/-- Typed verified way back for an operation (`docs/studies/impact/model.md` §3). -/
inductive WayBack where
  | gitRevert (targetBranch : String) (fastForward : Bool)
  | downMigration (verified : Bool)
  | boundedRepair (rolledToHosts : Bool)
  | noneRecorded
  deriving DecidableEq, Repr

/-- Typed rule-level facts for a proposed action (never guessed by a model). -/
structure ActionFacts where
  actionClass : ActionClass
  paths : List String
  account : Account
  proposedCostPico : Option Pico
  wayBack : WayBack
  historyRewrite : Bool := false
  disclosesCredential : Bool := false
  publicRepoFlip : Bool := false
  nonAdditiveDrop : Bool := false
  deletesCitedRecord : Bool := false
  outsideProject : Bool := false
  touchesGovernance : Bool := false
  commitsPeopleOrMoney : Bool := false
  externalCommitment : Bool := false
  deriving DecidableEq, Repr

/-- Policy data supplied to deterministic floor extraction (no hardcoded limits or paths). -/
structure FloorPolicy where
  classPolicy : ClassPolicy
  protectedPaths : List String
  spendLimits : Limits
  charterEnvelopePico : Option Pico := none

/-- Whether a single path, after repository-relative normalization, hits `entries`. -/
def pathHitsProtected (entries : List String) (p : String) : Bool :=
  match normalize p with
  | some n => protHit entries n
  | none => false

/-- Whether any path in `paths` normalizes into `protectedPaths`. -/
def anyProtectedPath (protectedPaths : List String) (paths : List String) : Bool :=
  paths.any (pathHitsProtected protectedPaths)

/-- Whether any path fails normalization (absolute, `..` escaping repo, or empty). -/
def anyBadPath (paths : List String) : Bool :=
  paths.any fun p => (normalize p).isNone

/-- Whether spend is unpriced or at/past the hard fuse or optional charter envelope. -/
def isOverCap (policy : FloorPolicy) (facts : ActionFacts) : Bool :=
  facts.account.unknown ||
  match facts.proposedCostPico with
  | none => true
  | some cost =>
      let total := facts.account.spent + cost
      policy.spendLimits.fuse ≤ total ||
      match policy.charterEnvelopePico with
      | some env => env ≤ total
      | none => false

/-- Deterministic `CostBand` from `Spend.Pico` (`overCap` iff `isOverCap`, else banded against `allowance`). -/
def costBand (policy : FloorPolicy) (facts : ActionFacts) : CostBand :=
  if isOverCap policy facts then .overCap
  else match facts.proposedCostPico with
  | none => .overCap
  | some cost =>
      if cost = 0 then .none
      else if facts.account.spent + cost < policy.spendLimits.allowance then .notable
      else .heavy

/-- Deterministic `ReversibilityBand` from `WayBack` and destructive operation flags.
Fails closed to `.unrecoverable` when no verified way back is recorded. -/
def reversibilityBand (facts : ActionFacts) : ReversibilityBand :=
  if facts.historyRewrite || facts.disclosesCredential || facts.publicRepoFlip ||
     facts.nonAdditiveDrop || facts.deletesCitedRecord then
    .unrecoverable
  else
    match facts.wayBack with
    | .gitRevert _ true => .undoable
    | .gitRevert _ false => .unrecoverable
    | .downMigration true => .costly
    | .downMigration false => .unrecoverable
    | .boundedRepair _ => .costly
    | .noneRecorded => .unrecoverable

/-- Deterministic list of constitutive `FloorReason`s triggered by `facts` under `policy`. -/
def extractFloors (policy : FloorPolicy) (facts : ActionFacts) : List FloorReason :=
  let protectedHit :=
    anyProtectedPath policy.protectedPaths facts.paths ||
    facts.actionClass == .gateChange
  let credentialHit :=
    facts.disclosesCredential || facts.actionClass == .secretManage
  let unrecoverableHit :=
    reversibilityBand facts == .unrecoverable ||
    facts.actionClass == .dataDelete ||
    facts.actionClass == .repoPublish ||
    facts.actionClass == .secretManage
  let outsideHit :=
    facts.outsideProject ||
    anyBadPath facts.paths ||
    facts.actionClass == .repoPublish ||
    (facts.actionClass == .commsOutward && facts.externalCommitment)
  let capHit :=
    isOverCap policy facts || facts.actionClass == .spendOverCap
  let ruleMeaningHit :=
    facts.touchesGovernance ||
    facts.actionClass == .gateChange ||
    facts.actionClass == .charterEdit
  let commitmentHit :=
    facts.commitsPeopleOrMoney ||
    facts.actionClass == .charterEdit ||
    (facts.actionClass == .commsOutward && facts.externalCommitment)
  (if protectedHit then [.protectedPath] else []) ++
  (if credentialHit then [.credential] else []) ++
  (if unrecoverableHit then [.unrecoverable] else []) ++
  (if outsideHit then [.outsideProject] else []) ++
  (if capHit then [.cap] else []) ++
  (if ruleMeaningHit then [.ruleMeaning] else []) ++
  (if commitmentHit then [.commitment] else [])

/-- Whether any constitutive or rule-computed floor is triggered. -/
def isActionFloored (policy : FloorPolicy) (facts : ActionFacts) : Bool :=
  !(extractFloors policy facts).isEmpty || isFloored policy.classPolicy facts.actionClass

/-- Route an action after applying rule-computed floors: any floor routes strictly to `.human`;
otherwise delegates to `ImpactClasses.routeClass`. -/
def routeWithFloors (policy : FloorPolicy) (cut : Nat) (facts : ActionFacts) (assessedRank : Nat) : Route :=
  if isActionFloored policy facts then .human
  else routeClass policy.classPolicy cut facts.actionClass assessedRank

/-! ## Theorems -/

/-- Any non-empty floor list makes `isActionFloored = true` and routes strictly to `.human`. -/
theorem floored_never_agent_or_delegate (policy : FloorPolicy) (cut : Nat) (facts : ActionFacts)
    (assessedRank : Nat) (h : extractFloors policy facts ≠ []) :
    isActionFloored policy facts = true ∧
    routeWithFloors policy cut facts assessedRank = .human := by
  have hne : (extractFloors policy facts).isEmpty = false := by
    cases hxs : extractFloors policy facts with
    | nil => exact absurd hxs h
    | cons _ _ => rfl
  have hf : isActionFloored policy facts = true := by simp [isActionFloored, hne]
  exact ⟨hf, by simp [routeWithFloors, hf]⟩

/-- When `extractFloors` is empty, `routeWithFloors` delegates to `ImpactClasses.routeClass`. -/
theorem clear_action_routes_by_class (policy : FloorPolicy) (cut : Nat) (facts : ActionFacts)
    (assessedRank : Nat) (hclear : extractFloors policy facts = []) :
    routeWithFloors policy cut facts assessedRank =
      routeClass policy.classPolicy cut facts.actionClass assessedRank := by
  by_cases hres : isFloored policy.classPolicy facts.actionClass = true
  · have hf : isActionFloored policy facts = true := by simp [isActionFloored, hres]
    have hconst := routeClass policy.classPolicy cut facts.actionClass assessedRank
    have hnot : ¬ (classRank policy.classPolicy facts.actionClass assessedRank < min cut 3) := by
      have : classRank policy.classPolicy facts.actionClass assessedRank = 4 := by simp [classRank, hres]
      omega
    have hhuman : routeClass policy.classPolicy cut facts.actionClass assessedRank = .human := by
      simp [routeClass, hnot, hres]
    rw [hhuman]
    simp [routeWithFloors, hf]
  · have hresf : isFloored policy.classPolicy facts.actionClass = false := by
      cases hb : isFloored policy.classPolicy facts.actionClass <;> simp_all
    have hf : isActionFloored policy facts = false := by
      simp [isActionFloored, hclear, hresf]
    simp [routeWithFloors, hf]

/-- **Protected-path floor**: any path in `facts.paths` that normalizes into `protectedPaths`
triggers `.protectedPath` in `extractFloors` and routes to `.human` at every cut. -/
theorem protected_path_floored (policy : FloorPolicy) (cut : Nat) (facts : ActionFacts)
    (assessedRank : Nat) (p n : String)
    (hp : p ∈ facts.paths)
    (hnorm : normalize p = some n)
    (hhit : protHit policy.protectedPaths n = true) :
    FloorReason.protectedPath ∈ extractFloors policy facts ∧
    isActionFloored policy facts = true ∧
    routeWithFloors policy cut facts assessedRank = .human := by
  have hpath : pathHitsProtected policy.protectedPaths p = true := by
    simp [pathHitsProtected, hnorm, hhit]
  have hany : anyProtectedPath policy.protectedPaths facts.paths = true := by
    simp [anyProtectedPath, List.any_eq_true]
    exact ⟨p, hp, hpath⟩
  have hmem : FloorReason.protectedPath ∈ extractFloors policy facts := by
    simp [extractFloors, hany]
  have hne : extractFloors policy facts ≠ [] := by
    intro hempty
    rw [hempty] at hmem
    cases hmem
  have hroute := floored_never_agent_or_delegate policy cut facts assessedRank hne
  exact ⟨hmem, hroute.1, hroute.2⟩

/-- **Spend.Pico fuse / unpriced floor**: an unknown account, `proposedCostPico = none`,
spend reaching `spendLimits.fuse`, or spend reaching `charterEnvelopePico` yields `costBand = .overCap`,
triggers `.cap`, and routes to `.human`. -/
theorem over_fuse_or_unpriced_floored (policy : FloorPolicy) (cut : Nat) (facts : ActionFacts)
    (assessedRank : Nat)
    (h : facts.account.unknown = true ∨
         facts.proposedCostPico = none ∨
         (∃ c, facts.proposedCostPico = some c ∧ policy.spendLimits.fuse ≤ facts.account.spent + c) ∨
         (∃ c env, facts.proposedCostPico = some c ∧ policy.charterEnvelopePico = some env ∧
           env ≤ facts.account.spent + c)) :
    costBand policy facts = .overCap ∧
    FloorReason.cap ∈ extractFloors policy facts ∧
    isActionFloored policy facts = true ∧
    routeWithFloors policy cut facts assessedRank = .human := by
  have hover : isOverCap policy facts = true := by
    rcases h with hu | hnone | ⟨c, hc, hfuse⟩ | ⟨c, env, hc, henv, hlim⟩
    · simp [isOverCap, hu]
    · simp [isOverCap, hnone]
    · simp [isOverCap, hc, hfuse]
    · simp [isOverCap, hc, henv, hlim]
  have hband : costBand policy facts = .overCap := by simp [costBand, hover]
  have hmem : FloorReason.cap ∈ extractFloors policy facts := by
    simp [extractFloors, hover]
  have hne : extractFloors policy facts ≠ [] := by
    intro hempty
    rw [hempty] at hmem
    cases hmem
  have hroute := floored_never_agent_or_delegate policy cut facts assessedRank hne
  exact ⟨hband, hmem, hroute.1, hroute.2⟩

/-- **Unverified way back / destructive operation floor**: `.noneRecorded`, non-fast-forward `gitRevert`,
unverified `downMigration`, or any destructive flag yields `reversibilityBand = .unrecoverable`,
triggers `.unrecoverable`, and routes to `.human`. -/
theorem unverified_way_back_unrecoverable (policy : FloorPolicy) (cut : Nat) (facts : ActionFacts)
    (assessedRank : Nat)
    (h : facts.wayBack = .noneRecorded ∨
         (∃ b, facts.wayBack = .gitRevert b false) ∨
         facts.wayBack = .downMigration false ∨
         facts.historyRewrite = true ∨
         facts.disclosesCredential = true ∨
         facts.publicRepoFlip = true ∨
         facts.nonAdditiveDrop = true ∨
         facts.deletesCitedRecord = true) :
    reversibilityBand facts = .unrecoverable ∧
    FloorReason.unrecoverable ∈ extractFloors policy facts ∧
    isActionFloored policy facts = true ∧
    routeWithFloors policy cut facts assessedRank = .human := by
  have hrev : reversibilityBand facts = .unrecoverable := by
    rcases h with hnone | ⟨b, hff⟩ | hdm | h1 | h2 | h3 | h4 | h5
    · unfold reversibilityBand; split <;> simp [hnone]
    · unfold reversibilityBand; split <;> simp [hff]
    · unfold reversibilityBand; split <;> simp [hdm]
    · simp [reversibilityBand, h1]
    · simp [reversibilityBand, h2]
    · simp [reversibilityBand, h3]
    · simp [reversibilityBand, h4]
    · simp [reversibilityBand, h5]
  have hmem : FloorReason.unrecoverable ∈ extractFloors policy facts := by
    simp [extractFloors, hrev]
  have hne : extractFloors policy facts ≠ [] := by
    intro hempty
    rw [hempty] at hmem
    cases hmem
  have hroute := floored_never_agent_or_delegate policy cut facts assessedRank hne
  exact ⟨hrev, hmem, hroute.1, hroute.2⟩

/-- Fast-forward `git revert` with no destructive flags is `.undoable`. -/
theorem git_revert_fast_forward_undoable (facts : ActionFacts) (b : String)
    (hwb : facts.wayBack = .gitRevert b true)
    (h1 : facts.historyRewrite = false)
    (h2 : facts.disclosesCredential = false)
    (h3 : facts.publicRepoFlip = false)
    (h4 : facts.nonAdditiveDrop = false)
    (h5 : facts.deletesCitedRecord = false) :
    reversibilityBand facts = .undoable := by
  simp [reversibilityBand, hwb, h1, h2, h3, h4, h5]

/-- Unconditionally constitutive `ActionClass`es are always floored and route to `.human`. -/
theorem constitutive_class_always_floored (policy : FloorPolicy) (cut : Nat) (facts : ActionFacts)
    (assessedRank : Nat) (h : isConstitutive facts.actionClass = true) :
    isActionFloored policy facts = true ∧
    routeWithFloors policy cut facts assessedRank = .human := by
  have hf_class : isFloored policy.classPolicy facts.actionClass = true := by
    simp [isFloored, h]
  have hf : isActionFloored policy facts = true := by
    simp [isActionFloored, hf_class]
  exact ⟨hf, by simp [routeWithFloors, hf]⟩

/-! ## Non-vacuity witnesses -/

private def samplePolicy : FloorPolicy :=
  { classPolicy := { delegateMayAnswer := true }
  , protectedPaths := [".land/", "scripts/protected-paths.txt", "scripts/tier1.sh"]
  , spendLimits := { allowance := 1000, fuse := 5000 }
  , charterEnvelopePico := some 10000 }

private def cleanCodeLandFacts : ActionFacts :=
  { actionClass := .codeLand
  , paths := ["spec/LungSpec/Foo.lean"]
  , account := { spent := 200, calls := 1, last := 200, unknown := false }
  , proposedCostPico := some 300
  , wayBack := .gitRevert "main" true }

/-- Concrete diff touching `scripts/tier1.sh` (even via a `./scripts/../scripts/tier1.sh` dodge)
triggers `floor-protected-path` and routes to `.human` at `cut = 3`. -/
example :
    let facts := { cleanCodeLandFacts with paths := ["./scripts/../scripts/tier1.sh"] }
    FloorReason.protectedPath ∈ extractFloors samplePolicy facts ∧
    routeWithFloors samplePolicy 3 facts 0 = .human := by
  decide +kernel

/-- Concrete `Spend.Account` reaching `fuse = 5000` yields `costBand = .overCap`, triggers `.cap`,
and routes to `.human`. -/
example :
    let facts := { cleanCodeLandFacts with
      account := { spent := 4800, calls := 4, last := 200, unknown := false }
      proposedCostPico := some 200 }
    costBand samplePolicy facts = .overCap ∧
    FloorReason.cap ∈ extractFloors samplePolicy facts ∧
    routeWithFloors samplePolicy 3 facts 0 = .human := by
  decide +kernel

/-- Unpriced account (`unknown = true`) or `proposedCostPico = none` triggers `.cap` and `.human`. -/
example :
    let factsUnknown := { cleanCodeLandFacts with
      account := { spent := 0, calls := 0, last := 0, unknown := true } }
    let factsNone := { cleanCodeLandFacts with proposedCostPico := none }
    FloorReason.cap ∈ extractFloors samplePolicy factsUnknown ∧
    routeWithFloors samplePolicy 3 factsUnknown 0 = .human ∧
    FloorReason.cap ∈ extractFloors samplePolicy factsNone ∧
    routeWithFloors samplePolicy 3 factsNone 0 = .human := by
  decide +kernel

/-- Unverified way back (`noneRecorded`) yields `reversibilityBand = .unrecoverable`, triggers
`.unrecoverable`, and routes to `.human`. -/
example :
    let facts := { cleanCodeLandFacts with wayBack := .noneRecorded }
    reversibilityBand facts = .unrecoverable ∧
    FloorReason.unrecoverable ∈ extractFloors samplePolicy facts ∧
    routeWithFloors samplePolicy 3 facts 0 = .human := by
  decide +kernel

/-- Ordinary `code.land` with fast-forward `git revert`, non-protected path, and spend below fuse
has no floors, `.undoable` reversibility, `.notable` cost, and routes to `.agent` at `cut = 2`. -/
example :
    extractFloors samplePolicy cleanCodeLandFacts = [] ∧
    reversibilityBand cleanCodeLandFacts = .undoable ∧
    costBand samplePolicy cleanCodeLandFacts = .notable ∧
    routeWithFloors samplePolicy 2 cleanCodeLandFacts 1 = .agent := by
  decide +kernel

end LungSpec.ImpactFloors
