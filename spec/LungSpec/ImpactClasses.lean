import LeanJson.Compat
/-! # LungSpec.ImpactClasses: closed action catalogue and constitutive floors (I-09, decision 0081)

Every action proposed or executed by any agent (worker, steward, investigator, or being)
maps to a typed `ActionClass` in this closed catalogue. Typing the action class as a finite
enumeration rather than a free string or raw `Nat` prevents arbitrary or misspelled class
names from bypassing constitutive floors.

## Scope & placement
`incubating`: lung-side product binding ready to map `ActionClass` to `VbmImpact.ClassId`
once `vbm-impact` is born in `witt3rd/vbm` and pinned in `.land/pins.lock` (`docs/studies/impact/libraries.md` §1.3).
All definitions are pure, total, and free of I/O, clocks, floats, and vendor/host literals.

## Catalogue & constitutive floors
The catalogue covers the 17 entries of `docs/studies/impact/model.md` §2 (splitting entry 12
into `spend.extend` below the fuse and `spend.overCap` at/past the fuse, as listed in
`docs/studies/impact/libraries.md` §1.3).

- Seven constitutive floor reasons (`FloorReason`) encode the non-compensatory boundaries:
  `protectedPath`, `credential`, `unrecoverable`, `outsideProject`, `cap`, `ruleMeaning`, `commitment`.
- Five classes are unconditionally constitutive (`isConstitutive`):
  `gateChange`, `charterEdit`, `secretManage`, `dataDelete`, `repoPublish`.
  (`repoProtected`, `spendOverCap`, and `commsOutward` carry rule/subtype floors checked in `ImpactFloors`.)
- `constitutive_classes_floored` proves that every unconditionally constitutive class is
  floored (`isFloored = true`) and routes to `.human` at every cut (including `cut = 3`).
- `decode_encode` proves roundtrip fidelity on all 18 constructors, and `decode` fails closed
  (`none`) on any unknown string.
-/

open LeanJson.Compat

namespace LungSpec.ImpactClasses

/-- Closed action-class catalogue (`docs/studies/impact/model.md` §2, `libraries.md` §1.3).
Represents the 17 action entries with entry 12 split into `spendExtend` (below fuse) and
`spendOverCap` (at/past fuse or unpriced). -/
inductive ActionClass where
  | codeLand
  | repoProtected
  | gateChange
  | charterEdit
  | queueManage
  | flagToggle
  | modelSwitch
  | hostRoll
  | profileEdit
  | schemaMigrate
  | secretManage
  | spendExtend
  | spendOverCap
  | repoPublish
  | dataDelete
  | commsOutward
  | decisionDelegate
  | decisionEscalate
  deriving DecidableEq, Repr

/-- Every `ActionClass` in canonical order. -/
def ActionClass.all : List ActionClass :=
  [ .codeLand, .repoProtected, .gateChange, .charterEdit, .queueManage, .flagToggle
  , .modelSwitch, .hostRoll, .profileEdit, .schemaMigrate, .secretManage, .spendExtend
  , .spendOverCap, .repoPublish, .dataDelete, .commsOutward, .decisionDelegate, .decisionEscalate ]

/-- Stable `Nat` class id for binding to `VbmImpact.ClassId` (`Nat`). -/
def ActionClass.classId : ActionClass → Nat
  | .codeLand         => 0
  | .repoProtected    => 1
  | .gateChange       => 2
  | .charterEdit      => 3
  | .queueManage      => 4
  | .flagToggle       => 5
  | .modelSwitch      => 6
  | .hostRoll         => 7
  | .profileEdit      => 8
  | .schemaMigrate    => 9
  | .secretManage     => 10
  | .spendExtend      => 11
  | .spendOverCap     => 12
  | .repoPublish      => 13
  | .dataDelete       => 14
  | .commsOutward     => 15
  | .decisionDelegate => 16
  | .decisionEscalate => 17

/-- Canonical wire/storage name (`docs/studies/impact/model.md` §2). -/
def ActionClass.encode : ActionClass → String
  | .codeLand         => "code.land"
  | .repoProtected    => "repo.protected"
  | .gateChange       => "gate.change"
  | .charterEdit      => "charter.edit"
  | .queueManage      => "queue.manage"
  | .flagToggle       => "flag.toggle"
  | .modelSwitch      => "model.switch"
  | .hostRoll         => "host.roll"
  | .profileEdit      => "profile.edit"
  | .schemaMigrate    => "schema.migrate"
  | .secretManage     => "secret.manage"
  | .spendExtend      => "spend.extend"
  | .spendOverCap     => "spend.overCap"
  | .repoPublish      => "repo.publish"
  | .dataDelete       => "data.delete"
  | .commsOutward     => "comms.outward"
  | .decisionDelegate => "decision.delegate"
  | .decisionEscalate => "decision.escalate"

/-- Fail-closed decoder from wire/storage string. Unknown strings return `none`. -/
def ActionClass.decode : String → Option ActionClass
  | "code.land"         => some .codeLand
  | "repo.protected"    => some .repoProtected
  | "gate.change"       => some .gateChange
  | "charter.edit"      => some .charterEdit
  | "queue.manage"      => some .queueManage
  | "flag.toggle"       => some .flagToggle
  | "model.switch"      => some .modelSwitch
  | "host.roll"         => some .hostRoll
  | "profile.edit"      => some .profileEdit
  | "schema.migrate"    => some .schemaMigrate
  | "secret.manage"     => some .secretManage
  | "spend.extend"      => some .spendExtend
  | "spend.overCap"     => some .spendOverCap
  | "repo.publish"      => some .repoPublish
  | "data.delete"       => some .dataDelete
  | "comms.outward"     => some .commsOutward
  | "decision.delegate" => some .decisionDelegate
  | "decision.escalate" => some .decisionEscalate
  | _                   => none

/-- Encode `ActionClass` as a JSON string. -/
def ActionClass.toJson (c : ActionClass) : Json :=
  Json.str c.encode

/-- Fail-closed JSON decoder for `ActionClass`. -/
def ActionClass.fromJson? (j : Json) : Except String ActionClass := do
  let s ← j.getStr?
  match ActionClass.decode s with
  | some c => pure c
  | none   => throw s!"unknown action class: {s}"

/-- The seven constitutive floor reasons (`docs/studies/impact/model.md` §2, decision 0081). -/
inductive FloorReason where
  | protectedPath
  | credential
  | unrecoverable
  | outsideProject
  | cap
  | ruleMeaning
  | commitment
  deriving DecidableEq, Repr

/-- Canonical wire/storage code for `FloorReason` (`docs/studies/impact/model.md` §6). -/
def FloorReason.encode : FloorReason → String
  | .protectedPath  => "floor-protected-path"
  | .credential     => "floor-credential"
  | .unrecoverable  => "floor-unrecoverable"
  | .outsideProject => "floor-outside-project"
  | .cap            => "floor-cap"
  | .ruleMeaning    => "floor-rule-meaning"
  | .commitment     => "floor-commitment"

/-- Unconditionally constitutive classes (`docs/studies/impact/libraries.md` §3.1):
`gate.change`, `charter.edit`, `secret.manage`, `data.delete`, `repo.publish`
are always floored regardless of parameters or learned cut. -/
def isConstitutive : ActionClass → Bool
  | .gateChange   => true
  | .charterEdit  => true
  | .secretManage => true
  | .dataDelete   => true
  | .repoPublish  => true
  | _             => false

/-- Constitutive floor reasons inherent to an unconditionally constitutive class. -/
def constitutiveFloors : ActionClass → List FloorReason
  | .gateChange   => [.protectedPath, .ruleMeaning]
  | .charterEdit  => [.ruleMeaning, .commitment]
  | .secretManage => [.credential, .unrecoverable]
  | .dataDelete   => [.unrecoverable]
  | .repoPublish  => [.outsideProject, .unrecoverable]
  | _             => []

/-- Route for an action decision (`VbmImpact.Risk.Route` mirror). -/
inductive Route where
  | agent
  | delegate
  | human
  deriving DecidableEq, Repr

/-- Policy parameters needed for class-level routing prior to `vbm-impact` wiring. -/
structure ClassPolicy where
  delegateMayAnswer : Bool
  extraReserved : ActionClass → Bool := fun _ => false

/-- Whether an action class is floored under `p` (either unconditionally constitutive
or marked reserved by `p.extraReserved`). -/
def isFloored (p : ClassPolicy) (c : ActionClass) : Bool :=
  isConstitutive c || p.extraReserved c

/-- Risk rank of an action class given an assessed rank `assessedRank` (0..3, or 4 if unassessed).
A floored class always has rank `4` (unbounded). -/
def classRank (p : ClassPolicy) (c : ActionClass) (assessedRank : Nat) : Nat :=
  if isFloored p c then 4 else min assessedRank 4

/-- Class-level route: floored or rank ≥ `min cut 3` never routes to `.agent`;
floored never routes to `.delegate`. -/
def routeClass (p : ClassPolicy) (cut : Nat) (c : ActionClass) (assessedRank : Nat) : Route :=
  if classRank p c assessedRank < min cut 3 then .agent
  else if isFloored p c then .human
  else if p.delegateMayAnswer then .delegate
  else .human

/-! ## Theorems -/

/-- JSON/wire roundtrip: `decode (encode c) = some c` for all 18 classes. -/
theorem decode_encode (c : ActionClass) : ActionClass.decode c.encode = some c := by
  cases c <;> rfl

/-- `ActionClass.classId` is injective: distinct classes have distinct numeric ids. -/
theorem classId_injective {a b : ActionClass} (h : a.classId = b.classId) : a = b := by
  cases a <;> cases b <;> simp_all [ActionClass.classId]

/-- Every unconditionally constitutive class has a non-empty list of `FloorReason`s. -/
theorem constitutive_has_floors {c : ActionClass} (h : isConstitutive c = true) :
    constitutiveFloors c ≠ [] := by
  cases c <;> simp_all [isConstitutive, constitutiveFloors]

/-- **Constitutive floors always route to `.human`**: for any `ClassPolicy` (even with
`delegateMayAnswer = true`), any `cut` (even `cut = 3`), and any `assessedRank`,
an unconditionally constitutive class is floored and routes to `.human`. -/
theorem constitutive_classes_floored (p : ClassPolicy) (cut : Nat) (c : ActionClass)
    (assessedRank : Nat) (h : isConstitutive c = true) :
    isFloored p c = true ∧ routeClass p cut c assessedRank = .human := by
  have hf : isFloored p c = true := by simp [isFloored, h]
  have hr : classRank p c assessedRank = 4 := by simp [classRank, hf]
  have hnot : ¬ (classRank p c assessedRank < min cut 3) := by omega
  exact ⟨hf, by simp [routeClass, hnot, hf]⟩

/-- Floored classes never route to `.delegate`. -/
theorem floored_never_delegate (p : ClassPolicy) (cut : Nat) (c : ActionClass)
    (assessedRank : Nat) (h : isFloored p c = true) :
    routeClass p cut c assessedRank ≠ .delegate := by
  have hr : classRank p c assessedRank = 4 := by simp [classRank, h]
  have hnot : ¬ (classRank p c assessedRank < min cut 3) := by omega
  simp [routeClass, hnot, h]

/-! ## Non-vacuity witnesses -/

/-- Every unconditionally constitutive class evaluates to `.human` at `cut = 3` even when
`delegateMayAnswer = true` and `assessedRank = 0`. -/
example :
    let p : ClassPolicy := { delegateMayAnswer := true }
    routeClass p 3 .gateChange 0 = .human ∧
    routeClass p 3 .charterEdit 0 = .human ∧
    routeClass p 3 .secretManage 0 = .human ∧
    routeClass p 3 .dataDelete 0 = .human ∧
    routeClass p 3 .repoPublish 0 = .human := by
  decide

/-- Non-constitutive `code.land` and `decision.escalate` route to `.agent` when under `cut = 2`
and not extra-reserved. -/
example :
    let p : ClassPolicy := { delegateMayAnswer := true }
    routeClass p 2 .codeLand 1 = .agent ∧
    routeClass p 2 .decisionEscalate 0 = .agent := by
  decide

/-- Unknown wire string fails closed to `none`. -/
example : ActionClass.decode "unknown.action" = none := rfl

/-- All 18 `ActionClass` values roundtrip through `encode`/`decode`. -/
example : ActionClass.all.all (fun c => ActionClass.decode c.encode == some c) = true := by
  decide

end LungSpec.ImpactClasses
