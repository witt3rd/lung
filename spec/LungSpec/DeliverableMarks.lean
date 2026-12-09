module

/-! # LungSpec.DeliverableMarks: runtime-only deliverable verification marks (migration 0046)

STATUS: unwired (spec lands first; runtime wiring follows in a separate change).

Models the closed vocabulary and fail-closed authorization & transition laws for
runtime-stamped deliverable verification marks (`lung.deliverable_marks` and
`public.lung_record_deliverable_mark` in `pool/migrations/0046_deliverable_marks_and_triggers.json`,
paired with `LungSpec.PlanningOntology.DeliverableStatus`).

**Core invariant — runtime-only stamping, never models:**
* `MarkActor` models every actor kind that may attempt to stamp a deliverable mark:
  `.runtime`, `.gate`, `.owner`, or `.model`.
* `MarkActor.isAuthorized` is `true` **only** for `.runtime`, `.gate`, and `.owner`, and
  `false` for `.model` (and wire decoding `MarkRecorder.ofWire` rejects `"model"` or any
  unrecognized string).
* `recordDeliverableMark` fails closed with `.forbiddenModel` whenever a model attempts to stamp
  a mark, and with `.emptyDeliverableId` when `deliverableId.trim` is empty, leaving the
  deliverable mark log and initiative deliverable status completely unchanged.
* Only a `.verified` mark from an authorized actor flips the matching deliverable's
  `DeliverableStatus` to `.landed` and attaches its `markId`; a `.failed` mark appends to
  the mark log without flipping the deliverable to `.landed`.

Generic: no project, host, person, or vendor is named; everything is data. -/

@[expose] public section

namespace LungSpec.DeliverableMarks

/-! ## Closed Enums & Canonical Wire Codecs -/

/-- Kind of verifier that produced a deliverable mark. -/
inductive VerifierKind where
  | leanTarget
  | tier1Script
  | httpRoute
  | sqlKpi
  | manualOwner
  deriving DecidableEq, Repr

def VerifierKind.toWire : VerifierKind → String
  | .leanTarget => "lean_target"
  | .tier1Script => "tier1_script"
  | .httpRoute => "http_route"
  | .sqlKpi => "sql_kpi"
  | .manualOwner => "manual_owner"

def VerifierKind.ofWire : String → Except String VerifierKind
  | "lean_target" => .ok .leanTarget
  | "tier1_script" => .ok .tier1Script
  | "http_route" => .ok .httpRoute
  | "sql_kpi" => .ok .sqlKpi
  | "manual_owner" => .ok .manualOwner
  | s => .error s!"invalid verifier_kind: {s}"

/-- Outcome status of a deliverable verification check. -/
inductive MarkStatus where
  | verified
  | failed
  deriving DecidableEq, Repr

def MarkStatus.toWire : MarkStatus → String
  | .verified => "verified"
  | .failed => "failed"

def MarkStatus.ofWire : String → Except String MarkStatus
  | "verified" => .ok .verified
  | "failed" => .ok .failed
  | s => .error s!"invalid mark_status: {s}"

/-- Authorized recorder of a deliverable mark (matches `recorded_by` CHECK in migration 0046). -/
inductive MarkRecorder where
  | runtime
  | gate
  | owner
  deriving DecidableEq, Repr

def MarkRecorder.toWire : MarkRecorder → String
  | .runtime => "runtime"
  | .gate => "gate"
  | .owner => "owner"

def MarkRecorder.ofWire : String → Except String MarkRecorder
  | "runtime" => .ok .runtime
  | "gate" => .ok .gate
  | "owner" => .ok .owner
  | s => .error s!"forbidden recorded_by (only runtime, gate, or owner allowed): {s}"

/-- Actor attempting to stamp a deliverable mark, including `.model` so the prohibition
    on model-stamped marks is stated and proved directly inside the spec. -/
inductive MarkActor where
  | runtime
  | gate
  | owner
  | model
  deriving DecidableEq, Repr

/-- Convert an attempted `MarkActor` to an authorized `MarkRecorder` if permitted. -/
def MarkActor.toRecorder? : MarkActor → Option MarkRecorder
  | .runtime => some .runtime
  | .gate => some .gate
  | .owner => some .owner
  | .model => none

def MarkActor.isAuthorized (a : MarkActor) : Bool :=
  a.toRecorder?.isSome

/-- Lifecycle status of an initiative deliverable (aligned with `PlanningOntology.DeliverableStatus`). -/
inductive DeliverableStatus where
  | open
  | inProgress
  | landed
  | waived
  deriving DecidableEq, Repr

def DeliverableStatus.isClosed : DeliverableStatus → Bool
  | .landed | .waived => true
  | _ => false

/-! ## Records & State -/

/-- Request to record a deliverable verification mark. -/
structure MarkRequest where
  markId : String
  initiativeId : String
  deliverableId : String
  verifierKind : VerifierKind
  verifierRef : String
  commitSha : Option String
  status : MarkStatus
  actor : MarkActor
  detail : String
  deriving DecidableEq, Repr

/-- Immutable deliverable mark record persisted in `lung.deliverable_marks`. -/
structure DeliverableMark where
  markId : String
  initiativeId : String
  deliverableId : String
  verifierKind : VerifierKind
  verifierRef : String
  commitSha : Option String
  status : MarkStatus
  recordedBy : MarkRecorder
  detail : String
  deriving DecidableEq, Repr

/-- Deliverable entry on an initiative, optionally stamped with `verifiedMarkId`. -/
structure DeliverableEntry where
  deliverableId : String
  title : String
  status : DeliverableStatus
  verifiedMarkId : Option String
  deriving DecidableEq, Repr

/-- State of an initiative's deliverable checklist and its append-only verification mark log. -/
structure MarksState where
  initiativeId : String
  deliverables : List DeliverableEntry
  marks : List DeliverableMark
  deriving DecidableEq, Repr

/-- Typed refusals for `recordDeliverableMark`. -/
inductive MarkRefusal where
  | forbiddenModel
  | emptyDeliverableId
  | initiativeMismatch (expected actual : String)
  deriving DecidableEq, Repr

/-! ## Transition Function -/

def isAsciiSpace (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\n' || c == '\r'

def dropLeadingSpace : List Char → List Char
  | [] => []
  | c :: cs => if isAsciiSpace c then dropLeadingSpace cs else c :: cs

/-- Trim leading and trailing ASCII whitespace using kernel-reducible `List Char` operations. -/
def trimAsciiStr (s : String) : String :=
  String.ofList (dropLeadingSpace (dropLeadingSpace s.toList).reverse).reverse

def normalizeCommitSha (sha : Option String) : Option String :=
  match sha with
  | none => none
  | some s =>
    let t := trimAsciiStr s
    if t.isEmpty then none else some t

/-- Apply a verified mark to matching deliverables, flipping `status` to `.landed`
    and stamping `verifiedMarkId`. A `.failed` mark leaves deliverables untouched. -/
def applyMarkToDeliverables (did markId : String) (st : MarkStatus)
    (ds : List DeliverableEntry) : List DeliverableEntry :=
  match st with
  | .failed => ds
  | .verified =>
    ds.map fun d =>
      if d.deliverableId == did then
        { d with status := .landed, verifiedMarkId := some markId }
      else
        d

/-- Total, fail-closed transition for stamping a deliverable verification mark.
    Only `.runtime`, `.gate`, and `.owner` may stamp marks; `.model` is always refused. -/
def recordDeliverableMark (s : MarksState) (req : MarkRequest) :
    Except MarkRefusal MarksState :=
  match req.actor.toRecorder? with
  | none => .error .forbiddenModel
  | some rec =>
    let did := trimAsciiStr req.deliverableId
    if did.isEmpty then
      .error .emptyDeliverableId
    else if req.initiativeId != s.initiativeId then
      .error (.initiativeMismatch s.initiativeId req.initiativeId)
    else
      let mark : DeliverableMark := {
        markId := req.markId
        initiativeId := req.initiativeId
        deliverableId := did
        verifierKind := req.verifierKind
        verifierRef := req.verifierRef
        commitSha := normalizeCommitSha req.commitSha
        status := req.status
        recordedBy := rec
        detail := req.detail
      }
      .ok {
        s with
        deliverables := applyMarkToDeliverables did req.markId req.status s.deliverables
        marks := s.marks ++ [mark]
      }

/-- Total application wrapper that leaves state unchanged on refusal. -/
def applyMark (s : MarksState) (req : MarkRequest) : MarksState :=
  (recordDeliverableMark s req).toOption.getD s

/-- All deliverables on an initiative are closed (`.landed` or `.waived`). -/
def allDeliverablesClosed (ds : List DeliverableEntry) : Bool :=
  !ds.isEmpty && ds.all (·.status.isClosed)

/-- Every `.landed` deliverable backed by a verified mark has a corresponding `.verified`
    mark in `s.marks` recorded by an authorized `MarkRecorder`. -/
def verifiedMarksGrounded (s : MarksState) : Prop :=
  ∀ d ∈ s.deliverables, ∀ mid,
    d.verifiedMarkId = some mid →
    ∃ m ∈ s.marks,
      m.markId = mid ∧ m.deliverableId = d.deliverableId ∧ m.status = .verified

/-! ## Proved Theorems -/

/-- Round-trip laws for closed wire codecs (`VerifierKind`, `MarkStatus`, `MarkRecorder`). -/
theorem wire_roundtrip :
    (∀ k : VerifierKind, VerifierKind.ofWire k.toWire = .ok k) ∧
    (∀ st : MarkStatus, MarkStatus.ofWire st.toWire = .ok st) ∧
    (∀ r : MarkRecorder, MarkRecorder.ofWire r.toWire = .ok r) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k; cases k <;> rfl
  · intro st; cases st <;> rfl
  · intro r; cases r <;> rfl

/-- A model is never an authorized mark recorder, and `MarkRecorder.ofWire "model"` fails closed. -/
theorem model_never_authorized :
    MarkActor.isAuthorized .model = false ∧
    (∃ e, MarkRecorder.ofWire "model" = .error e) := by
  exact ⟨rfl, "forbidden recorded_by (only runtime, gate, or owner allowed): model", rfl⟩

/-- Any request whose actor is `.model` is unconditionally refused with `.forbiddenModel`. -/
theorem model_stamp_refused (s : MarksState) (req : MarkRequest)
    (hmodel : req.actor = .model) :
    recordDeliverableMark s req = .error .forbiddenModel := by
  simp [recordDeliverableMark, hmodel, MarkActor.toRecorder?]

/-- A refused `applyMark` leaves `s` (both `deliverables` and `marks`) completely unchanged. -/
theorem applyMark_refusal_preserves_state (s : MarksState) (req : MarkRequest) (e : MarkRefusal)
    (herr : recordDeliverableMark s req = .error e) :
    applyMark s req = s := by
  simp [applyMark, herr, Except.toOption]

/-- A `.failed` mark never changes any deliverable's status or `verifiedMarkId`. -/
theorem failed_mark_preserves_deliverables (s : MarksState) (req : MarkRequest) (s' : MarksState)
    (hfail : req.status = .failed)
    (hok : recordDeliverableMark s req = .ok s') :
    s'.deliverables = s.deliverables := by
  unfold recordDeliverableMark at hok
  cases hrec : req.actor.toRecorder? with
  | none => simp [hrec] at hok
  | some rec =>
    simp only [hrec] at hok
    split at hok
    · simp at hok
    · split at hok
      · simp at hok
      · simp only [Except.ok.injEq] at hok
        subst hok
        simp [applyMarkToDeliverables, hfail]

/-- Every mark appended by `recordDeliverableMark` is strictly from `.runtime`, `.gate`, or `.owner`. -/
theorem recorded_marks_authorized_only (s : MarksState) (req : MarkRequest) (s' : MarksState)
    (hok : recordDeliverableMark s req = .ok s') :
    req.actor ≠ .model ∧
    ∃ m, s'.marks = s.marks ++ [m] ∧
      (m.recordedBy = .runtime ∨ m.recordedBy = .gate ∨ m.recordedBy = .owner) := by
  unfold recordDeliverableMark at hok
  cases hrec : req.actor.toRecorder? with
  | none => simp [hrec] at hok
  | some rec =>
    have hne : req.actor ≠ .model := by
      intro hm
      rw [hm] at hrec
      simp [MarkActor.toRecorder?] at hrec
    simp only [hrec] at hok
    split at hok
    · simp at hok
    · split at hok
      · simp at hok
      · simp only [Except.ok.injEq] at hok
        subst hok
        refine ⟨hne, _, rfl, ?_⟩
        cases rec <;> simp

/-- A `.verified` mark from an authorized actor flips the matching deliverable to `.landed`
    and attaches `req.markId`. -/
theorem verified_mark_lands_deliverable (s : MarksState) (req : MarkRequest) (s' : MarksState)
    (d : DeliverableEntry)
    (hver : req.status = .verified)
    (hok : recordDeliverableMark s req = .ok s')
    (hd : d ∈ s.deliverables)
    (heq : d.deliverableId = trimAsciiStr req.deliverableId) :
    { d with status := .landed, verifiedMarkId := some req.markId } ∈ s'.deliverables := by
  unfold recordDeliverableMark at hok
  cases hrec : req.actor.toRecorder? with
  | none => simp [hrec] at hok
  | some rec =>
    simp only [hrec] at hok
    split at hok
    · simp at hok
    · split at hok
      · simp at hok
      · simp only [Except.ok.injEq] at hok
        subst hok
        simp only [applyMarkToDeliverables, hver, List.mem_map]
        refine ⟨d, hd, ?_⟩
        simp [heq]

/-- `recordDeliverableMark` preserves `verifiedMarksGrounded`. -/
theorem recordDeliverableMark_preserves_grounded (s : MarksState) (req : MarkRequest) (s' : MarksState)
    (hground : verifiedMarksGrounded s)
    (hok : recordDeliverableMark s req = .ok s') :
    verifiedMarksGrounded s' := by
  unfold recordDeliverableMark at hok
  cases hrec : req.actor.toRecorder? with
  | none => simp [hrec] at hok
  | some rec =>
    simp only [hrec] at hok
    split at hok
    · simp at hok
    · split at hok
      · simp at hok
      · simp only [Except.ok.injEq] at hok
        subst hok
        intro d' hd' mid hmid
        cases hst : req.status with
        | failed =>
          simp only [applyMarkToDeliverables, hst] at hd'
          obtain ⟨m, hm, h1, h2, h3⟩ := hground d' hd' mid hmid
          exact ⟨m, List.mem_append.mpr (Or.inl hm), h1, h2, h3⟩
        | verified =>
          simp only [applyMarkToDeliverables, hst, List.mem_map] at hd'
          rcases hd' with ⟨d, hd, rfl⟩
          by_cases heq : (d.deliverableId == trimAsciiStr req.deliverableId) = true
          · simp only [heq, ↓reduceIte] at hmid ⊢
            simp only [Option.some.injEq] at hmid
            subst hmid
            refine ⟨_, List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl)), rfl, ?_, rfl⟩
            simp only [beq_iff_eq] at heq
            exact heq.symm
          · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hmid ⊢
            obtain ⟨m, hm, h1, h2, h3⟩ := hground d hd mid hmid
            exact ⟨m, List.mem_append.mpr (Or.inl hm), h1, h2, h3⟩

/-! ## Non-Vacuity Witnesses -/

def wEntry : DeliverableEntry :=
  { deliverableId := "del-1", title := "Deliverable 1", status := .open, verifiedMarkId := none }

def wState : MarksState :=
  { initiativeId := "init-1", deliverables := [wEntry], marks := [] }

def wGateReq (actor : MarkActor) (st : MarkStatus) : MarkRequest :=
  { markId := "mark-1"
    initiativeId := "init-1"
    deliverableId := "del-1"
    verifierKind := .tier1Script
    verifierRef := "scripts/tier1.sh"
    commitSha := some "abc1234"
    status := st
    actor := actor
    detail := "ok" }

/-- Non-vacuity witness:
    1. A `.model` attempt is refused with `.forbiddenModel` and `applyMark` leaves `wState` unchanged.
    2. A `.failed` mark from `.gate` appends the mark without closing the deliverable.
    3. A `.verified` mark from `.gate` lands the deliverable, stamps `verifiedMarkId`, and closes all deliverables. -/
theorem witness_deliverable_marks :
    recordDeliverableMark wState (wGateReq .model .verified) = .error .forbiddenModel ∧
    applyMark wState (wGateReq .model .verified) = wState ∧
    (let sFail := applyMark wState (wGateReq .gate .failed)
     sFail.marks.length = 1 ∧ allDeliverablesClosed sFail.deliverables = false) ∧
    (let sPass := applyMark wState (wGateReq .gate .verified)
     sPass.marks.length = 1 ∧
     allDeliverablesClosed sPass.deliverables = true ∧
     sPass.deliverables.head?.bind (·.verifiedMarkId) = some "mark-1") := by
  refine ⟨rfl, rfl, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩

end LungSpec.DeliverableMarks
