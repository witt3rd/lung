import LungSpec.PathGuard

/-! # Autonomy classification for self-healing proposed actions (decision 0078, aligned with 0081)

Every `ProposedAction` emitted by an investigation is classified before enqueueing by a total, pure
specification over typed data only (`AutonomyPolicy` and `ProposedAction`). Any action touching a
protected path (checked after path normalization via `LungSpec.Feasibility.normalize` and
`LungSpec.Feasibility.protHit`), acting outside the project repository, naming an invalid/escaping
path, touching a secret or credential, performing an irreversible operation, editing governance
rules/charters, or exceeding the project spend ceiling is classified as `mustAskOwner`. Only actions
clearing all non-compensatory floors are `withinAutonomy` (and still pass through the normal queue
and gate).

Nothing here performs I/O, reads prose, or names a project, host, or person: protected and
governance path patterns and spend ceilings are supplied as data in `AutonomyPolicy`.

**What is proved.**
- `classify_withinAutonomy_iff`: `classify` returns `.withinAutonomy` iff `triggeredFloors` is empty.
- `protected_never_autonomous`: if any non-compensatory floor holds (protected path, outside-project
  or unnormalizable path, secret, irreversible action, over spend ceiling, or governance edit),
  `classify policy action ≠ .withinAutonomy`.
- Individual floor lemmas (`protectedPath_never_autonomous`, `outsideProject_never_autonomous`,
  `badPath_never_autonomous`, `secret_never_autonomous`, `irreversible_never_autonomous`,
  `overCeiling_never_autonomous`, `governance_never_autonomous`).
- `non_protected_reversible_autonomous` and concrete `example` non-vacuity witnesses for
  `withinAutonomy`, path-normalization dodges, and every floor of `mustAskOwner`. -/
namespace LungSpec.AutonomyClass

/-- Non-compensatory safety floors that force owner authorization (`mustAskOwner`). -/
inductive AutonomyFloor where
  | protectedPath
  | badOrOutsidePath
  | touchesSecret
  | irreversible
  | overSpendCeiling
  | governanceEdit
  deriving DecidableEq, Repr

/-- The autonomy classification of a proposed self-healing action. -/
inductive AutonomyDecision where
  | withinAutonomy
  | mustAskOwner (floors : List AutonomyFloor)
  deriving DecidableEq, Repr

/-- Typed description of a proposed action emitted by an investigation. -/
structure ProposedAction where
  paths : List String
  outsideProject : Bool
  reversible : Bool
  touchesSecret : Bool
  touchesGovernance : Bool
  estimatedSpendPico : Nat
  deriving DecidableEq, Repr

/-- Project-supplied autonomy policy data (never hardcoded in `spec/`). -/
structure AutonomyPolicy where
  protectedPaths : List String
  governancePaths : List String
  spendCeilingPico : Nat
  deriving DecidableEq, Repr

/-- Does a path, once normalized into the repository, match any pattern in `patterns`? -/
def pathHitsPatterns (patterns : List String) (p : String) : Bool :=
  match LungSpec.Feasibility.normalize p with
  | some n => LungSpec.Feasibility.protHit patterns n
  | none => false

/-- Is a path invalid or escaping the repository (absolute, `..` past root, or empty)? -/
def pathInvalidOrOutside (p : String) : Bool :=
  (LungSpec.Feasibility.normalize p).isNone

def anyProtectedPath (policy : AutonomyPolicy) (paths : List String) : Bool :=
  paths.any (pathHitsPatterns policy.protectedPaths)

def anyGovernancePath (policy : AutonomyPolicy) (paths : List String) : Bool :=
  paths.any (pathHitsPatterns policy.governancePaths)

def anyBadPath (paths : List String) : Bool :=
  paths.any pathInvalidOrOutside

/-- Collect all non-compensatory floors triggered by `action` under `policy`. -/
def triggeredFloors (policy : AutonomyPolicy) (action : ProposedAction) : List AutonomyFloor :=
  (if anyProtectedPath policy action.paths then [.protectedPath] else []) ++
  (if action.outsideProject || anyBadPath action.paths then [.badOrOutsidePath] else []) ++
  (if action.touchesSecret then [.touchesSecret] else []) ++
  (if !action.reversible then [.irreversible] else []) ++
  (if decide (action.estimatedSpendPico > policy.spendCeilingPico) then [.overSpendCeiling] else []) ++
  (if action.touchesGovernance || anyGovernancePath policy action.paths then [.governanceEdit] else [])

/-- **Total, pure autonomy classifier**: `withinAutonomy` iff no floor is triggered; otherwise
`mustAskOwner` with the triggered floors. -/
def classify (policy : AutonomyPolicy) (action : ProposedAction) : AutonomyDecision :=
  let floors := triggeredFloors policy action
  if floors.isEmpty then .withinAutonomy else .mustAskOwner floors

/-- `classify` returns `.withinAutonomy` iff `triggeredFloors` is empty. -/
theorem classify_withinAutonomy_iff (policy : AutonomyPolicy) (action : ProposedAction) :
    classify policy action = .withinAutonomy ↔ triggeredFloors policy action = [] := by
  unfold classify
  cases h : (triggeredFloors policy action).isEmpty with
  | true =>
    have hNil : triggeredFloors policy action = [] := List.isEmpty_iff.mp h
    simp [hNil]
  | false =>
    simp only [h, Bool.false_eq_true, ↓reduceIte]
    constructor
    · intro hAbs; cases hAbs
    · intro hNil; simp [hNil] at h

private theorem triggeredFloors_nonempty_of_any
    (policy : AutonomyPolicy) (action : ProposedAction)
    (h : anyProtectedPath policy action.paths = true ∨
         action.outsideProject = true ∨
         anyBadPath action.paths = true ∨
         action.touchesSecret = true ∨
         action.reversible = false ∨
         action.estimatedSpendPico > policy.spendCeilingPico ∨
         action.touchesGovernance = true ∨
         anyGovernancePath policy action.paths = true) :
    triggeredFloors policy action ≠ [] := by
  unfold triggeredFloors
  rcases h with hp | ho | hb | hs | hr | hc | hg | hgp
  · simp [hp]
  · simp [ho]
  · simp [hb]
  · simp [hs]
  · simp [hr]
  · simp [hc]
  · simp [hg]
  · simp [hgp]

/-- **Protected and floored actions are never autonomous.** If any non-compensatory floor holds
(protected path, outside-project or invalid path, secret, irreversible action, spend above ceiling,
or governance edit), `classify` never returns `.withinAutonomy`. -/
theorem protected_never_autonomous (policy : AutonomyPolicy) (action : ProposedAction)
    (h : anyProtectedPath policy action.paths = true ∨
         action.outsideProject = true ∨
         anyBadPath action.paths = true ∨
         action.touchesSecret = true ∨
         action.reversible = false ∨
         action.estimatedSpendPico > policy.spendCeilingPico ∨
         action.touchesGovernance = true ∨
         anyGovernancePath policy action.paths = true) :
    classify policy action ≠ .withinAutonomy := by
  intro hc
  rw [classify_withinAutonomy_iff] at hc
  exact triggeredFloors_nonempty_of_any policy action h hc

/-- Any action naming a path that normalizes into `policy.protectedPaths` is never autonomous. -/
theorem protectedPath_never_autonomous (policy : AutonomyPolicy) (action : ProposedAction)
    (p : String) (hp : p ∈ action.paths)
    (hhit : pathHitsPatterns policy.protectedPaths p = true) :
    classify policy action ≠ .withinAutonomy := by
  apply protected_never_autonomous
  left
  simp only [anyProtectedPath, List.any_eq_true]
  exact ⟨p, hp, hhit⟩

/-- Any action acting outside the project is never autonomous. -/
theorem outsideProject_never_autonomous (policy : AutonomyPolicy) (action : ProposedAction)
    (h : action.outsideProject = true) :
    classify policy action ≠ .withinAutonomy :=
  protected_never_autonomous policy action (Or.inr (Or.inl h))

/-- Any action naming an invalid or escaping path is never autonomous. -/
theorem badPath_never_autonomous (policy : AutonomyPolicy) (action : ProposedAction)
    (p : String) (hp : p ∈ action.paths)
    (hbad : LungSpec.Feasibility.normalize p = none) :
    classify policy action ≠ .withinAutonomy := by
  apply protected_never_autonomous
  right; right; left
  simp only [anyBadPath, List.any_eq_true, pathInvalidOrOutside]
  exact ⟨p, hp, by simp [hbad]⟩

/-- Any action touching a secret or credential is never autonomous. -/
theorem secret_never_autonomous (policy : AutonomyPolicy) (action : ProposedAction)
    (h : action.touchesSecret = true) :
    classify policy action ≠ .withinAutonomy :=
  protected_never_autonomous policy action (Or.inr (Or.inr (Or.inr (Or.inl h))))

/-- Any irreversible action is never autonomous. -/
theorem irreversible_never_autonomous (policy : AutonomyPolicy) (action : ProposedAction)
    (h : action.reversible = false) :
    classify policy action ≠ .withinAutonomy :=
  protected_never_autonomous policy action (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))

/-- Any action whose estimated spend exceeds the policy ceiling is never autonomous. -/
theorem overCeiling_never_autonomous (policy : AutonomyPolicy) (action : ProposedAction)
    (h : action.estimatedSpendPico > policy.spendCeilingPico) :
    classify policy action ≠ .withinAutonomy :=
  protected_never_autonomous policy action (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))

/-- Any action touching governance rules or paths is never autonomous. -/
theorem governance_never_autonomous (policy : AutonomyPolicy) (action : ProposedAction)
    (h : action.touchesGovernance = true ∨ anyGovernancePath policy action.paths = true) :
    classify policy action ≠ .withinAutonomy := by
  rcases h with hg | hgp
  · exact protected_never_autonomous policy action (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hg)))))))
  · exact protected_never_autonomous policy action (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hgp)))))))

/-- **Non-vacuity theorem**: an in-project, reversible, non-secret, non-governance action with
non-protected paths and spend within ceiling is classified as `.withinAutonomy`. -/
theorem non_protected_reversible_autonomous (policy : AutonomyPolicy) (action : ProposedAction)
    (hp : anyProtectedPath policy action.paths = false)
    (ho : action.outsideProject = false)
    (hb : anyBadPath action.paths = false)
    (hs : action.touchesSecret = false)
    (hr : action.reversible = true)
    (hc : action.estimatedSpendPico ≤ policy.spendCeilingPico)
    (hg : action.touchesGovernance = false)
    (hgp : anyGovernancePath policy action.paths = false) :
    classify policy action = .withinAutonomy := by
  rw [classify_withinAutonomy_iff]
  unfold triggeredFloors
  have hgt : ¬ (action.estimatedSpendPico > policy.spendCeilingPico) := Nat.not_lt.mpr hc
  simp [hp, ho, hb, hs, hr, hgt, hg, hgp]

/-! ## Non-vacuity witnesses -/

private def samplePolicy : AutonomyPolicy :=
  { protectedPaths := ["scripts/gate.sh", "scripts/protected-paths.txt", "keys/"]
  , governancePaths := ["AGENTS.md", "docs/decisions/", "charters/"]
  , spendCeilingPico := 5000000000000 }

/-- Witness: a reversible, in-project fix to a non-protected file within spend ceiling is `withinAutonomy`. -/
example :
    classify samplePolicy
      { paths := ["src/baseline.txt", "spec/Foo.lean"]
      , outsideProject := false
      , reversible := true
      , touchesSecret := false
      , touchesGovernance := false
      , estimatedSpendPico := 1000000000000 } = .withinAutonomy := by
  decide +kernel

/-- Witness: a protected path (even disguised with `./` and `..` segments) is `mustAskOwner`. -/
example :
    classify samplePolicy
      { paths := ["./scripts/sub/../gate.sh"]
      , outsideProject := false
      , reversible := true
      , touchesSecret := false
      , touchesGovernance := false
      , estimatedSpendPico := 1000000000000 } = .mustAskOwner [.protectedPath] := by
  decide +kernel

/-- Witness: an escaping path `../outside` is `mustAskOwner [.badOrOutsidePath]`. -/
example :
    classify samplePolicy
      { paths := ["../outside"]
      , outsideProject := false
      , reversible := true
      , touchesSecret := false
      , touchesGovernance := false
      , estimatedSpendPico := 0 } = .mustAskOwner [.badOrOutsidePath] := by
  decide +kernel

/-- Witness: an action touching a secret, irreversible, over ceiling, or editing governance is `mustAskOwner`. -/
example :
    classify samplePolicy
      { paths := ["AGENTS.md"]
      , outsideProject := false
      , reversible := false
      , touchesSecret := true
      , touchesGovernance := true
      , estimatedSpendPico := 9000000000000 } =
      .mustAskOwner [.touchesSecret, .irreversible, .overSpendCeiling, .governanceEdit] := by
  decide +kernel

end LungSpec.AutonomyClass
