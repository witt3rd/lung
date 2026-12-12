import LungSpec.PathGuard
import LungSpec.ImpactOutcomes

/-! # LungSpec.StewardRedMain: Duty 4 red-main revert, fix-item submission, and kept-patch rescue (I-07, **unwired**)

Pure, total specification for Duties 4 & 9 (`docs/studies/self-governance/duties.md`, `handover.md` Order 6):
- **Duty 4 (triage a red `main`)**: when Tier 1 on `main` or `land-release --rc` reports a red `main` on
  `offendingSha`, emit an independent `ImpactOutcomes.OutcomeFact` (`red_main`, `harmful`) and—unless
  the offending commit touched protected/escaping paths—emit `gitRevert offendingSha` and `submitFixItem`.
  If the offending commit touched protected or invalid/escaping paths (`PathGuard`), never auto-revert:
  escalate to the accountable owner via `askOwner`.
- **Duty 9 (kept-patch rescue)**: inspect a preserved `kept/<id>/change.patch` (`KeptPatch`) and either
  resubmit it (`submitRescueItem`), do nothing (`noop`) when empty/already landed/already rescued, or
  escalate (`askOwner`) when it touches protected/escaping paths or when discarding unmerged work is
  requested (`floor-unrecoverable`).

Unwired spec module (branch by abstraction, decision 0081): imported by nothing in `impl/`.
Generic: names no machine, network address, project, forge, or person; protected paths, steward id,
and recorder id are supplied as data in `Policy`.

## What is proved (each conditional theorem has a `witness_*` beside it)
- `redMain_emits_outcome_when_valid`: valid independent inputs emit `OutcomeFact` with `kind = .redMain`
  and `Independent`.
- `redMain_harmful_signal`: any emitted `OutcomeFact` projects to `.harmful ev.riskRank`.
- `redMain_self_outcome_never_silent`: if `recorderId = actingAgent`, no `emitOutcome` is produced and
  `askOwner .selfOutcomeConflict` is emitted instead.
- `redMain_protected_never_reverts`: touching protected or invalid/escaping paths never emits `gitRevert`
  or `submitFixItem` and always escalates with `askOwner`.
- `redMain_unprotected_reverts_and_submits_fix`: non-protected red `main` with `alreadyReverted = false`
  and `fixAlreadyQueued = false` emits both `gitRevert` and `submitFixItem`.
- `redMain_already_reverted_no_duplicate_revert`: `alreadyReverted = true` never emits `gitRevert`.
- `keptPatch_protected_never_rescued`: protected or invalid/escaping kept patches never emit `submitRescueItem`.
- `keptPatch_discard_asks_owner`: discarding non-empty unmerged work always emits `askOwner .unmergedDiscard`.
- `keptPatch_valid_rescues`: valid non-protected kept patches emit `submitRescueItem`.
- `triageRedMain_nonempty` and `triageKeptPatch_nonempty`: total, never empty. -/

namespace LungSpec.StewardRedMain

open LungSpec.Feasibility
open LungSpec.ImpactOutcomes

/-- Where a red-main event originated. -/
inductive RedMainSource where
  | tier1Main
  | releaseCandidate
  deriving DecidableEq, Repr

/-- Typed red-main event read from Tier 1 / RC failure + git plumbing. -/
structure RedMainEvent where
  eventId          : String
  source           : RedMainSource
  offendingSha     : String
  actingAgent      : String
  decisionId       : String
  touchedPaths     : List String
  alreadyReverted  : Bool := false
  fixAlreadyQueued : Bool := false
  riskRank         : Nat := 1
  createdAt        : Nat := 0
  deriving DecidableEq, Repr

/-- Typed refusal reason for a preserved `kept/<id>/change.patch`. -/
inductive PatchRefusalKind where
  | unableToReview
  | landRefusedProtected
  | landRefusedOther
  | fuseStopped
  | other
  deriving DecidableEq, Repr

/-- Typed metadata for a preserved `kept/<id>/change.patch` (`Duty 9`). -/
structure KeptPatch where
  itemId         : String
  patchDir       : String
  touchedPaths   : List String
  nonEmpty       : Bool
  refusalKind    : PatchRefusalKind
  alreadyRescued : Bool := false
  alreadyLanded  : Bool := false
  deriving DecidableEq, Repr

/-- Caller-supplied policy data (never hardcoded in `spec/`). -/
structure Policy where
  stewardId        : String
  recorderId       : String
  protectedPaths   : List String
  discardRequested : Bool := false
  deriving DecidableEq, Repr

/-- Reason an action must be escalated to the accountable human (`asks`). -/
inductive AskReason where
  | protectedPath
  | invalidOrOutsidePath
  | unmergedDiscard
  | selfOutcomeConflict
  deriving DecidableEq, Repr

/-- Typed effects emitted by `triageRedMain` and `triageKeptPatch`. -/
inductive Action where
  | gitRevert (sha : String)
  | submitFixItem (offendingSha : String) (paths : List String)
  | submitRescueItem (itemId patchDir : String) (paths : List String)
  | emitOutcome (fact : OutcomeFact)
  | askOwner (reason : AskReason) (ref : String) (paths : List String)
  | noop
  deriving DecidableEq, Repr

/-- Does any path normalize into `protectedPaths`? -/
def touchesProtected (protectedPaths paths : List String) : Bool :=
  paths.any fun p =>
    match normalize p with
    | some n => protHit protectedPaths n
    | none => false

/-- Is any path invalid or escaping the repository (absolute, `..` past root, or empty)? -/
def hasInvalidPath (paths : List String) : Bool :=
  paths.any fun p => (normalize p).isNone

/-- Pure Duty 4 decision: triage a red `main` event into typed actions. -/
def triageRedMain (pol : Policy) (ev : RedMainEvent) : List Action :=
  if ev.offendingSha == "" then
    [.askOwner .invalidOrOutsidePath ev.eventId ev.touchedPaths]
  else
    let outcomeAct : Action :=
      match fromRedMain ev.eventId ev.decisionId ev.actingAgent pol.recorderId ev.riskRank ev.offendingSha ev.createdAt with
      | .ok fact => .emitOutcome fact
      | .error _ => .askOwner .selfOutcomeConflict ev.offendingSha ev.touchedPaths
    let prot := touchesProtected pol.protectedPaths ev.touchedPaths
    let bad := hasInvalidPath ev.touchedPaths
    let followActs : List Action :=
      if prot then
        [.askOwner .protectedPath ev.offendingSha ev.touchedPaths]
      else if bad then
        [.askOwner .invalidOrOutsidePath ev.offendingSha ev.touchedPaths]
      else
        (if !ev.alreadyReverted then [.gitRevert ev.offendingSha] else []) ++
        (if !ev.fixAlreadyQueued then [.submitFixItem ev.offendingSha ev.touchedPaths] else [])
    outcomeAct :: followActs

/-- Pure Duty 9 decision: triage a preserved `kept/<id>/change.patch` into typed actions. -/
def triageKeptPatch (pol : Policy) (kp : KeptPatch) : List Action :=
  if kp.alreadyLanded || kp.alreadyRescued || !kp.nonEmpty then
    [.noop]
  else if pol.discardRequested then
    [.askOwner .unmergedDiscard kp.itemId kp.touchedPaths]
  else if kp.refusalKind == .landRefusedProtected || touchesProtected pol.protectedPaths kp.touchedPaths then
    [.askOwner .protectedPath kp.itemId kp.touchedPaths]
  else if hasInvalidPath kp.touchedPaths then
    [.askOwner .invalidOrOutsidePath kp.itemId kp.touchedPaths]
  else
    [.submitRescueItem kp.itemId kp.patchDir kp.touchedPaths]

/-! ## Proofs -/

def Action.isRevert : Action → Bool
  | .gitRevert _ => true
  | _ => false

def Action.isFixItem : Action → Bool
  | .submitFixItem _ _ => true
  | _ => false

def Action.isRescue : Action → Bool
  | .submitRescueItem _ _ _ => true
  | _ => false

def Action.isEmitOutcome : Action → Bool
  | .emitOutcome _ => true
  | _ => false

def Action.isAskOwner : Action → Bool
  | .askOwner _ _ _ => true
  | _ => false

theorem triageRedMain_nonempty (pol : Policy) (ev : RedMainEvent) :
    triageRedMain pol ev ≠ [] := by
  unfold triageRedMain
  split <;> simp

theorem triageKeptPatch_nonempty (pol : Policy) (kp : KeptPatch) :
    triageKeptPatch pol kp ≠ [] := by
  unfold triageKeptPatch
  split
  · simp
  · split
    · simp
    · split
      · simp
      · split <;> simp

theorem redMain_emits_outcome_when_valid (pol : Policy) (ev : RedMainEvent) (fact : OutcomeFact)
    (hsha : ev.offendingSha ≠ "")
    (hok : fromRedMain ev.eventId ev.decisionId ev.actingAgent pol.recorderId ev.riskRank ev.offendingSha ev.createdAt = .ok fact) :
    Action.emitOutcome fact ∈ triageRedMain pol ev ∧ fact.kind = .redMain ∧ fact.Independent := by
  unfold fromRedMain at hok
  have hind := (recordOutcome_independent hok).1
  have hfeq := (recordOutcome_independent hok).2
  have hkind : fact.kind = .redMain := by rw [hfeq]
  have hmem : Action.emitOutcome fact ∈ triageRedMain pol ev := by
    unfold triageRedMain
    have hbeq : (ev.offendingSha == "") = false := beq_false_of_ne hsha
    simp [hbeq, fromRedMain, hok]
  exact ⟨hmem, hkind, hind⟩

theorem redMain_harmful_signal (ev : RedMainEvent) (recorderId : String) (fact : OutcomeFact)
    (hok : fromRedMain ev.eventId ev.decisionId ev.actingAgent recorderId ev.riskRank ev.offendingSha ev.createdAt = .ok fact)
    (wc hfa rs : Bool) :
    toLearnSignal fact wc hfa rs = .harmful ev.riskRank := by
  unfold fromRedMain at hok
  have hfeq := (recordOutcome_independent hok).2
  have hharm : fact.kind.isHarmful = true := by rw [hfeq]; rfl
  have hr : fact.riskRank = ev.riskRank := by rw [hfeq]
  rw [harmful_kinds_emit_harmful fact hharm wc hfa rs, hr]

theorem redMain_self_outcome_never_silent (pol : Policy) (ev : RedMainEvent)
    (hsha : ev.offendingSha ≠ "")
    (he : ev.eventId ≠ "") (hd : ev.decisionId ≠ "") (ha : ev.actingAgent ≠ "")
    (heq : pol.recorderId = ev.actingAgent) :
    (∀ a ∈ triageRedMain pol ev, a.isEmitOutcome = false) ∧
    Action.askOwner .selfOutcomeConflict ev.offendingSha ev.touchedPaths ∈ triageRedMain pol ev := by
  have hself : fromRedMain ev.eventId ev.decisionId ev.actingAgent pol.recorderId ev.riskRank ev.offendingSha ev.createdAt =
      .error (.selfOutcome ev.actingAgent) := by
    unfold fromRedMain
    exact self_outcome_rejected _ he hd ha heq
  have hbeq : (ev.offendingSha == "") = false := beq_false_of_ne hsha
  unfold triageRedMain
  simp only [hbeq, Bool.false_eq_true, ↓reduceIte, hself]
  constructor
  · intro a haMem
    simp only [List.mem_cons] at haMem
    rcases haMem with rfl | htail
    · rfl
    · split at htail
      · simp at htail; subst htail; rfl
      · split at htail
        · simp at htail; subst htail; rfl
        · simp only [List.mem_append] at htail
          rcases htail with h1 | h2
          · split at h1 <;> simp at h1; subst h1; rfl
          · split at h2 <;> simp at h2; subst h2; rfl
  · exact List.mem_cons_self ..

theorem redMain_protected_never_reverts (pol : Policy) (ev : RedMainEvent)
    (hfloor : touchesProtected pol.protectedPaths ev.touchedPaths = true ∨ hasInvalidPath ev.touchedPaths = true) :
    (∀ a ∈ triageRedMain pol ev, a.isRevert = false ∧ a.isFixItem = false) ∧
    ∃ r ref ps, Action.askOwner r ref ps ∈ triageRedMain pol ev := by
  unfold triageRedMain
  split
  · constructor
    · intro a ha
      simp at ha; subst ha; exact ⟨rfl, rfl⟩
    · exact ⟨.invalidOrOutsidePath, ev.eventId, ev.touchedPaths, by simp⟩
  · rcases hfloor with hp | hb
    · simp only [hp, ↓reduceIte]
      constructor
      · intro a ha
        simp only [List.mem_cons] at ha
        rcases ha with rfl | ha
        · split <;> exact ⟨rfl, rfl⟩
        · simp at ha; subst ha; exact ⟨rfl, rfl⟩
      · exact ⟨.protectedPath, ev.offendingSha, ev.touchedPaths, by simp⟩
    · by_cases hp : touchesProtected pol.protectedPaths ev.touchedPaths = true
      · simp only [hp, ↓reduceIte]
        constructor
        · intro a ha
          simp only [List.mem_cons] at ha
          rcases ha with rfl | ha
          · split <;> exact ⟨rfl, rfl⟩
          · simp at ha; subst ha; exact ⟨rfl, rfl⟩
        · exact ⟨.protectedPath, ev.offendingSha, ev.touchedPaths, by simp⟩
      · simp only [hp, Bool.false_eq_true, ↓reduceIte, hb]
        constructor
        · intro a ha
          simp only [List.mem_cons] at ha
          rcases ha with rfl | ha
          · split <;> exact ⟨rfl, rfl⟩
          · simp at ha; subst ha; exact ⟨rfl, rfl⟩
        · exact ⟨.invalidOrOutsidePath, ev.offendingSha, ev.touchedPaths, by simp⟩

theorem redMain_unprotected_reverts_and_submits_fix (pol : Policy) (ev : RedMainEvent)
    (hsha : ev.offendingSha ≠ "")
    (hnp : touchesProtected pol.protectedPaths ev.touchedPaths = false)
    (hnb : hasInvalidPath ev.touchedPaths = false)
    (hnr : ev.alreadyReverted = false) (hnf : ev.fixAlreadyQueued = false) :
    Action.gitRevert ev.offendingSha ∈ triageRedMain pol ev ∧
    Action.submitFixItem ev.offendingSha ev.touchedPaths ∈ triageRedMain pol ev := by
  have hbeq : (ev.offendingSha == "") = false := beq_false_of_ne hsha
  unfold triageRedMain
  simp [hbeq, hnp, hnb, hnr, hnf]

theorem redMain_already_reverted_no_duplicate_revert (pol : Policy) (ev : RedMainEvent)
    (hrev : ev.alreadyReverted = true) :
    ∀ a ∈ triageRedMain pol ev, a.isRevert = false := by
  unfold triageRedMain
  split
  · intro a ha; simp at ha; subst ha; rfl
  · intro a ha
    simp only [List.mem_cons] at ha
    rcases ha with rfl | htail
    · split <;> rfl
    · split at htail
      · simp at htail; subst htail; rfl
      · split at htail
        · simp at htail; subst htail; rfl
        · simp only [hrev, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.nil_append] at htail
          split at htail
          · simp at htail; subst htail; rfl
          · simp at htail

theorem keptPatch_protected_never_rescued (pol : Policy) (kp : KeptPatch)
    (hfloor : kp.refusalKind = .landRefusedProtected ∨
              touchesProtected pol.protectedPaths kp.touchedPaths = true ∨
              hasInvalidPath kp.touchedPaths = true) :
    ∀ a ∈ triageKeptPatch pol kp, a.isRescue = false := by
  unfold triageKeptPatch
  split
  · intro a ha; simp at ha; subst ha; rfl
  · split
    · intro a ha; simp at ha; subst ha; rfl
    · rcases hfloor with hr | hp | hb
      · simp [hr]; rfl
      · simp [hp]; rfl
      · split
        · intro a ha; simp at ha; subst ha; rfl
        · intro a ha; simp at ha; subst ha; rfl

theorem keptPatch_discard_asks_owner (pol : Policy) (kp : KeptPatch)
    (hnl : kp.alreadyLanded = false) (hnr : kp.alreadyRescued = false) (hne : kp.nonEmpty = true)
    (hdisc : pol.discardRequested = true) :
    triageKeptPatch pol kp = [.askOwner .unmergedDiscard kp.itemId kp.touchedPaths] := by
  unfold triageKeptPatch
  simp [hnl, hnr, hne, hdisc]

theorem keptPatch_valid_rescues (pol : Policy) (kp : KeptPatch)
    (hnl : kp.alreadyLanded = false) (hnr : kp.alreadyRescued = false) (hne : kp.nonEmpty = true)
    (hndisc : pol.discardRequested = false)
    (hnref : kp.refusalKind ≠ .landRefusedProtected)
    (hnp : touchesProtected pol.protectedPaths kp.touchedPaths = false)
    (hnb : hasInvalidPath kp.touchedPaths = false) :
    triageKeptPatch pol kp = [.submitRescueItem kp.itemId kp.patchDir kp.touchedPaths] := by
  have hbeq : (kp.refusalKind == .landRefusedProtected) = false := beq_false_of_ne hnref
  unfold triageKeptPatch
  simp [hnl, hnr, hne, hndisc, hbeq, hnp, hnb]

/-! ## Non-vacuity Witnesses -/

private def samplePolicy : Policy :=
  { stewardId := "steward-proj"
  , recorderId := "ci-runner"
  , protectedPaths := ["scripts/tier1.sh", ".land/"]
  , discardRequested := false }

/-- Duty 4 witness: unprotected red-main emits independent `red_main` outcome, `gitRevert`, and `submitFixItem`. -/
theorem witness_redMain_revert_and_fix :
    let ev : RedMainEvent :=
      { eventId := "ev-1", source := .tier1Main, offendingSha := "deadbeef", actingAgent := "worker-1",
        decisionId := "dec-1", touchedPaths := ["src/Main.lean"], riskRank := 1, createdAt := 100 }
    let fact : OutcomeFact :=
      ⟨"ev-1", "dec-1", "worker-1", "ci-runner", .redMain, 1, some "deadbeef", none, none, 100⟩
    triageRedMain samplePolicy ev =
      [.emitOutcome fact, .gitRevert "deadbeef", .submitFixItem "deadbeef" ["src/Main.lean"]] := by
  decide +kernel

/-- Duty 4 witness: red-main touching a protected path (even via `./` dodge) never reverts and escalates to owner. -/
theorem witness_redMain_protected_escalates :
    let ev : RedMainEvent :=
      { eventId := "ev-2", source := .releaseCandidate, offendingSha := "badc0de", actingAgent := "worker-1",
        decisionId := "dec-2", touchedPaths := ["./scripts/../scripts/tier1.sh"], riskRank := 1, createdAt := 200 }
    let fact : OutcomeFact :=
      ⟨"ev-2", "dec-2", "worker-1", "ci-runner", .redMain, 1, some "badc0de", none, none, 200⟩
    triageRedMain samplePolicy ev =
      [.emitOutcome fact, .askOwner .protectedPath "badc0de" ["./scripts/../scripts/tier1.sh"]] := by
  decide +kernel

/-- Duty 4 witness: self-outcome conflict (`recorderId = actingAgent`) is never silent and escalates. -/
theorem witness_redMain_self_outcome_escalates :
    let pol : Policy := { samplePolicy with recorderId := "worker-1" }
    let ev : RedMainEvent :=
      { eventId := "ev-3", source := .tier1Main, offendingSha := "cafebabe", actingAgent := "worker-1",
        decisionId := "dec-3", touchedPaths := ["src/A.lean"], alreadyReverted := true, fixAlreadyQueued := true }
    triageRedMain pol ev = [.askOwner .selfOutcomeConflict "cafebabe" ["src/A.lean"]] := by
  decide +kernel

/-- Duty 9 witness: valid non-protected kept patch is rescued. -/
theorem witness_keptPatch_rescues :
    let kp : KeptPatch :=
      { itemId := "it-1", patchDir := "kept/it-1/", touchedPaths := ["spec/A.lean"],
        nonEmpty := true, refusalKind := .unableToReview }
    triageKeptPatch samplePolicy kp = [.submitRescueItem "it-1" "kept/it-1/" ["spec/A.lean"]] := by
  decide +kernel

/-- Duty 9 witness: kept patch touching protected path is never rescued and escalates to owner. -/
theorem witness_keptPatch_protected_escalates :
    let kp : KeptPatch :=
      { itemId := "it-2", patchDir := "kept/it-2/", touchedPaths := [".land/land.conf"],
        nonEmpty := true, refusalKind := .landRefusedProtected }
    triageKeptPatch samplePolicy kp = [.askOwner .protectedPath "it-2" [".land/land.conf"]] := by
  decide +kernel

/-- Duty 9 witness: discarding non-empty unmerged work always asks owner (`floor-unrecoverable`). -/
theorem witness_keptPatch_discard_asks_owner :
    let pol : Policy := { samplePolicy with discardRequested := true }
    let kp : KeptPatch :=
      { itemId := "it-3", patchDir := "kept/it-3/", touchedPaths := ["src/B.lean"],
        nonEmpty := true, refusalKind := .fuseStopped }
    triageKeptPatch pol kp = [.askOwner .unmergedDiscard "it-3" ["src/B.lean"]] := by
  decide +kernel

/-- Duty 4 witness: `alreadyReverted = true` suppresses `gitRevert` while still emitting `OutcomeFact` and `submitFixItem`. -/
example :
    let ev : RedMainEvent :=
      { eventId := "ev-4", source := .tier1Main, offendingSha := "deadbeef", actingAgent := "worker-1",
        decisionId := "dec-4", touchedPaths := ["src/Main.lean"], alreadyReverted := true,
        fixAlreadyQueued := false, riskRank := 2, createdAt := 300 }
    let fact : OutcomeFact :=
      ⟨"ev-4", "dec-4", "worker-1", "ci-runner", .redMain, 2, some "deadbeef", none, none, 300⟩
    triageRedMain samplePolicy ev =
      [.emitOutcome fact, .submitFixItem "deadbeef" ["src/Main.lean"]] ∧
    (∀ a ∈ triageRedMain samplePolicy ev, a.isRevert = false) := by
  refine ⟨by decide +kernel, redMain_already_reverted_no_duplicate_revert samplePolicy _ rfl⟩

/-- Duty 4 witness: `redMain_harmful_signal` projects an accepted `red_main` `OutcomeFact` to `.harmful ev.riskRank`. -/
example :
    let ev : RedMainEvent :=
      { eventId := "ev-5", source := .releaseCandidate, offendingSha := "deadbeef", actingAgent := "worker-1",
        decisionId := "dec-5", touchedPaths := ["src/Main.lean"], riskRank := 3, createdAt := 400 }
    let fact : OutcomeFact :=
      ⟨"ev-5", "dec-5", "worker-1", "ci-runner", .redMain, 3, some "deadbeef", none, none, 400⟩
    fromRedMain ev.eventId ev.decisionId ev.actingAgent samplePolicy.recorderId ev.riskRank ev.offendingSha ev.createdAt = .ok fact ∧
    toLearnSignal fact true true false = .harmful 3 := by
  intro ev fact
  refine ⟨by decide +kernel, redMain_harmful_signal ev samplePolicy.recorderId fact (by decide +kernel) true true false⟩

/-- Duty 4 witness: invalid/escaping path (`../secret`) never reverts or submits fix and escalates with `.invalidOrOutsidePath`. -/
example :
    let ev : RedMainEvent :=
      { eventId := "ev-6", source := .tier1Main, offendingSha := "deadbeef", actingAgent := "worker-1",
        decisionId := "dec-6", touchedPaths := ["../secret"], riskRank := 1, createdAt := 500 }
    let fact : OutcomeFact :=
      ⟨"ev-6", "dec-6", "worker-1", "ci-runner", .redMain, 1, some "deadbeef", none, none, 500⟩
    hasInvalidPath ev.touchedPaths = true ∧
    triageRedMain samplePolicy ev =
      [.emitOutcome fact, .askOwner .invalidOrOutsidePath "deadbeef" ["../secret"]] := by
  decide +kernel

/-- Duty 9 witness: empty or already-landed kept patch emits `[.noop]`. -/
example :
    let kpLanded : KeptPatch :=
      { itemId := "it-4", patchDir := "kept/it-4/", touchedPaths := ["src/C.lean"],
        nonEmpty := true, refusalKind := .other, alreadyLanded := true }
    let kpEmpty : KeptPatch :=
      { itemId := "it-5", patchDir := "kept/it-5/", touchedPaths := [],
        nonEmpty := false, refusalKind := .other }
    triageKeptPatch samplePolicy kpLanded = [.noop] ∧
    triageKeptPatch samplePolicy kpEmpty = [.noop] := by
  decide +kernel

end LungSpec.StewardRedMain
