import Std.Time.Date.PlainDate
import LungSpec.Judge
import LungSpec.MemoryNote
import LungSpec.MemoryRoute
import LungSpec.MemoryWire

/-! # LungSpec.MemoryPromote: second-look review truth table, promotion key, and revocation (slice 18, decision 0076)

incubating: candidate vbm-memory-judge

Pure, unwired specification for `I-12` (slice 18, decision `0076`):
- **Promotion mode & owner mark** (`PromoteMode`, `OwnerMark`, `PromoteMode.allows`):
  during calibration `promote` defaults to `.owner` (the reviewer only recommends, and an explicit
  `OwnerMark.promote` is required to promote). `PromoteMode.auto` is the owner's switch.
  Under `PromoteMode.owner` with `OwnerMark.none`, nothing is ever promoted (`owner_mode_never_auto`).
- **Second-look review truth table** (`Review`, `SecondLookJudgments`, `Decision`, `RejectReason`, `verdict`):
  promotes `b` (`Decision.promote b`) **iff all hold** (`promote_iff`):
  1. `OwnerMark` is not `.reject _`;
  2. `decoded = some n`, `fromPool = true`, `outcomeMatches = true`, `notAlreadyRejected = true`;
  3. `b = routedTarget`, `b ∈ attached` (cannot widen scope: `promote_bank_is_routed`);
  4. `decayOk today n.decays`, `hasCueAndDiff n`, `rightKind n.kind`, and `n.kind = .preference → b = .identity`;
  5. Every second-look judgment passes (`supported`, `durable`, `isNew`, `routeAgrees` are `.yes`;
     `secret` is `.no`; `b = .cls → priv` is `.no`; `contradicts` is `.no`);
  6. `mode.allows mark = true`.
- **Fail closed**:
  - `contradicts` `.yes`, `.unsettled`, or `.failed` never promotes (`contradicts_never_promotes`);
    when code checks pass and no judgment failed, `contradicts` `.yes` or `.unsettled` yields `.hold`.
  - Any `.failed` required judgment never promotes (`failed_defers`), yielding `.defer` when code checks pass.
  - Expired or `.state` notes never promote (`expired_never_promoted`).
- **Idempotent promotion key** (`promoteKey`, `promote_key_idempotent`):
  `lung:promote:<stagedKey>` retains at most once per `(bank, source)` under `MemoryWire.retainBySource`.
- **Revocation** (`RevokedEntry`, `isRevoked`, `filterRevoked`, `revoked_not_candidate`):
  a revoked `(bank, id)` is removed from candidates before recall judging.

Pure: no I/O, no heuristic, no numeric cap.
-/

namespace LungSpec.MemoryPromote

open LungSpec.Judge (Tri Thresholds Judgment)
open LungSpec.MemoryNote (Note Kind Target Decay)
open LungSpec.MemoryRoute (decayOk hasCueAndDiff rightKind)
open LungSpec.MemoryWire (Record retainBySource sameKey)

/-! ## Promotion authority mode and owner mark -/

/-- Promotion authority mode (`memory.promote` in host profile):
    `owner` (default during calibration) requires an explicit owner mark; `auto` promotes when all checks pass. -/
inductive PromoteMode where
  | owner
  | auto
  deriving DecidableEq, Repr

/-- Owner's explicit mark on a staged note. -/
inductive OwnerMark where
  | none
  | promote
  | reject (reason : String)
  deriving DecidableEq, Repr

/-- Whether `(mode, mark)` permits promotion. An owner rejection always blocks promotion;
    under `.owner` mode, `.none` never permits promotion. -/
def PromoteMode.allows (mode : PromoteMode) (mark : OwnerMark) : Bool :=
  match mode, mark with
  | _, .reject _ => false
  | .auto, _ => true
  | .owner, .promote => true
  | .owner, .none => false

/-! ## Second-look judgments and review truth table -/

/-- Second-look judgments for a staged note against a fresh search of the target bank. -/
structure SecondLookJudgments where
  supported : Judgment
  durable : Judgment
  secret : Judgment
  priv : Judgment
  isNew : Judgment
  routeAgrees : Judgment
  contradicts : Judgment
  deriving DecidableEq, Repr

/-- Typed rejection reason when a staged note fails review. -/
inductive RejectReason where
  | ownerRejected
  | undecodable
  | notFromPool
  | outcomeMismatch
  | alreadyRejected
  | targetNotAttached
  | expired
  | missingCueOrDiff
  | wrongKind
  | preferenceNotIdentity
  | unsupported
  | notDurable
  | secret
  | privateInClass
  | notNew
  | routeDisagrees
  deriving DecidableEq, Repr

/-- Review decision for one staged note. -/
inductive Decision where
  | promote (bank : Target)
  | hold
  | reject (reason : RejectReason)
  | defer
  deriving DecidableEq, Repr

/-- All typed inputs to the second-look review of one staged note. -/
structure Review where
  today : Std.Time.PlainDate
  thresholds : Thresholds
  mode : PromoteMode
  mark : OwnerMark
  attached : List Target
  routedTarget : Target
  decoded : Option Note
  fromPool : Bool
  outcomeMatches : Bool
  notAlreadyRejected : Bool
  judgments : SecondLookJudgments
  deriving DecidableEq, Repr

private def isYes (t : Thresholds) (j : Judgment) : Bool :=
  Judge.decide1 t false (fun tri => tri == .yes) j

private def isNo (t : Thresholds) (j : Judgment) : Bool :=
  Judge.decide1 t false (fun tri => tri == .no) j

private def anyFailed (target : Target) (js : SecondLookJudgments) : Bool :=
  js.supported == .failed ||
  js.durable == .failed ||
  js.secret == .failed ||
  (target == .cls && js.priv == .failed) ||
  js.isNew == .failed ||
  js.routeAgrees == .failed ||
  js.contradicts == .failed

private def codeReject? (r : Review) : Option RejectReason :=
  match r.mark with
  | .reject _ => some .ownerRejected
  | _ =>
    match r.decoded with
    | none => some .undecodable
    | some n =>
      if !r.fromPool then some .notFromPool
      else if !r.outcomeMatches then some .outcomeMismatch
      else if !r.notAlreadyRejected then some .alreadyRejected
      else if !r.attached.contains r.routedTarget then some .targetNotAttached
      else if !decayOk r.today n.decays then some .expired
      else if !hasCueAndDiff n then some .missingCueOrDiff
      else if !rightKind n.kind then some .wrongKind
      else if n.kind == .preference && r.routedTarget != .identity then some .preferenceNotIdentity
      else none

/-- **Second-look review truth table** (fail closed):
    1. Code checks failing -> `.reject reason`;
    2. Any required judgment `.failed` -> `.defer`;
    3. `contradicts` not `.no` (`.yes` or `.unsettled`) -> `.hold`;
    4. Any other second-look judgment failing -> `.reject reason`;
    5. Owner mode gate (`!mode.allows mark`) -> `.hold`;
    6. Otherwise -> `.promote r.routedTarget`. -/
def verdict (r : Review) : Decision :=
  match codeReject? r with
  | some reason => .reject reason
  | none =>
    if anyFailed r.routedTarget r.judgments then .defer
    else if !isNo r.thresholds r.judgments.contradicts then .hold
    else if !isYes r.thresholds r.judgments.supported then .reject .unsupported
    else if !isYes r.thresholds r.judgments.durable then .reject .notDurable
    else if !isNo r.thresholds r.judgments.secret then .reject .secret
    else if r.routedTarget == .cls && !isNo r.thresholds r.judgments.priv then .reject .privateInClass
    else if !isYes r.thresholds r.judgments.isNew then .reject .notNew
    else if !isYes r.thresholds r.judgments.routeAgrees then .reject .routeDisagrees
    else if !r.mode.allows r.mark then .hold
    else .promote r.routedTarget

/-! ## Core Theorems -/

private theorem codeReject_none_iff (r : Review) :
    codeReject? r = none ↔
      (∀ s, r.mark ≠ .reject s) ∧
      (∃ n, r.decoded = some n ∧
        decayOk r.today n.decays = true ∧
        hasCueAndDiff n = true ∧
        rightKind n.kind = true ∧
        (n.kind = .preference → r.routedTarget = .identity)) ∧
      r.fromPool = true ∧
      r.outcomeMatches = true ∧
      r.notAlreadyRejected = true ∧
      r.routedTarget ∈ r.attached := by
  unfold codeReject?
  cases hm : r.mark with
  | reject s => simp
  | none =>
    cases hd : r.decoded with
    | none => simp
    | some n =>
      dsimp only
      by_cases h1 : r.fromPool = true <;> simp [h1]
      by_cases h2 : r.outcomeMatches = true <;> simp [h2]
      by_cases h3 : r.notAlreadyRejected = true <;> simp [h3]
      by_cases h4 : r.routedTarget ∈ r.attached <;> simp [h4]
      by_cases h5 : decayOk r.today n.decays = true <;> simp [h5]
      by_cases h6 : hasCueAndDiff n = true <;> simp [h6]
      by_cases h7 : rightKind n.kind = true <;> simp [h7]
  | promote =>
    cases hd : r.decoded with
    | none => simp
    | some n =>
      dsimp only
      by_cases h1 : r.fromPool = true <;> simp [h1]
      by_cases h2 : r.outcomeMatches = true <;> simp [h2]
      by_cases h3 : r.notAlreadyRejected = true <;> simp [h3]
      by_cases h4 : r.routedTarget ∈ r.attached <;> simp [h4]
      by_cases h5 : decayOk r.today n.decays = true <;> simp [h5]
      by_cases h6 : hasCueAndDiff n = true <;> simp [h6]
      by_cases h7 : rightKind n.kind = true <;> simp [h7]

private theorem isYes_not_failed {t : Thresholds} {j : Judgment} (h : isYes t j = true) : j ≠ .failed := by
  intro hf; simp [hf, isYes, Judge.decide1] at h

private theorem isNo_not_failed {t : Thresholds} {j : Judgment} (h : isNo t j = true) : j ≠ .failed := by
  intro hf; simp [hf, isNo, Judge.decide1] at h

/-- **Complete characterization**: `verdict r = .promote b` iff every code check, second-look
    judgment, scope check, and owner-mode check passes. -/
theorem promote_iff (r : Review) (b : Target) :
    verdict r = .promote b ↔
      (∀ s, r.mark ≠ .reject s) ∧
      (∃ n, r.decoded = some n ∧
        decayOk r.today n.decays = true ∧
        hasCueAndDiff n = true ∧
        rightKind n.kind = true ∧
        (n.kind = .preference → b = .identity)) ∧
      r.fromPool = true ∧
      r.outcomeMatches = true ∧
      r.notAlreadyRejected = true ∧
      b = r.routedTarget ∧
      b ∈ r.attached ∧
      isYes r.thresholds r.judgments.supported = true ∧
      isYes r.thresholds r.judgments.durable = true ∧
      isNo r.thresholds r.judgments.secret = true ∧
      (b = .cls → isNo r.thresholds r.judgments.priv = true) ∧
      isYes r.thresholds r.judgments.isNew = true ∧
      isYes r.thresholds r.judgments.routeAgrees = true ∧
      isNo r.thresholds r.judgments.contradicts = true ∧
      r.mode.allows r.mark = true := by
  constructor
  · intro hv
    unfold verdict at hv
    cases hc : codeReject? r with
    | some _ => simp [hc] at hv
    | none =>
      simp only [hc] at hv
      by_cases hf : anyFailed r.routedTarget r.judgments = true
      · simp [hf] at hv
      · simp only [hf, Bool.false_eq_true, ↓reduceIte] at hv
        by_cases hcon : isNo r.thresholds r.judgments.contradicts = true
        · simp only [hcon, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hv
          by_cases hsup : isYes r.thresholds r.judgments.supported = true <;> simp [hsup] at hv
          by_cases hdur : isYes r.thresholds r.judgments.durable = true <;> simp [hdur] at hv
          by_cases hsec : isNo r.thresholds r.judgments.secret = true <;> simp [hsec] at hv
          by_cases hpriv : r.routedTarget = Target.cls ∧ isNo r.thresholds r.judgments.priv = false <;>
            simp [hpriv] at hv
          by_cases hnew : isYes r.thresholds r.judgments.isNew = true <;> simp [hnew] at hv
          by_cases hrt : isYes r.thresholds r.judgments.routeAgrees = true <;> simp [hrt] at hv
          by_cases hown : r.mode.allows r.mark = true <;> simp [hown] at hv
          subst hv
          obtain ⟨hm, ⟨n, hd, hdec, hcd, hrk, hpref⟩, hfp, hom, hnr, hatt⟩ := (codeReject_none_iff r).mp hc
          refine ⟨hm, ⟨n, hd, hdec, hcd, hrk, hpref⟩, hfp, hom, hnr, rfl, hatt,
            hsup, hdur, hsec, ?_, hnew, hrt, hcon, hown⟩
          intro hcls
          cases hpv : isNo r.thresholds r.judgments.priv with
          | true => rfl
          | false => exact absurd ⟨hcls, hpv⟩ hpriv
        · simp [hcon] at hv
  · rintro ⟨hm, ⟨n, hd, hdec, hcd, hrk, hpref⟩, hfp, hom, hnr, rfl, hatt,
      hsup, hdur, hsec, hpriv, hnew, hrt, hcon, hown⟩
    have hc : codeReject? r = none :=
      (codeReject_none_iff r).mpr ⟨hm, ⟨n, hd, hdec, hcd, hrk, hpref⟩, hfp, hom, hnr, hatt⟩
    have hnsup : r.judgments.supported ≠ .failed := isYes_not_failed hsup
    have hndur : r.judgments.durable ≠ .failed := isYes_not_failed hdur
    have hnsec : r.judgments.secret ≠ .failed := isNo_not_failed hsec
    have hnnew : r.judgments.isNew ≠ .failed := isYes_not_failed hnew
    have hnrt : r.judgments.routeAgrees ≠ .failed := isYes_not_failed hrt
    have hncon : r.judgments.contradicts ≠ .failed := isNo_not_failed hcon
    have hfail : anyFailed r.routedTarget r.judgments = false := by
      unfold anyFailed
      simp [hnsup, hndur, hnsec, hnnew, hnrt, hncon]
      intro hcls
      exact isNo_not_failed (hpriv hcls)
    have hpriv' : (r.routedTarget == .cls && !isNo r.thresholds r.judgments.priv) = false := by
      cases ht : r.routedTarget with
      | cls => simp [hpriv ht]
      | domain => simp
      | identity => simp
    unfold verdict
    simp [hc, hfail, hcon, hsup, hdur, hsec, hpriv', hnew, hrt, hown]

/-- **`contradicts` never promotes**: if `contradicts` is `.yes`, `.unsettled`, or `.failed`
    (i.e. not `.no`), `verdict r` is never `.promote b`. -/
theorem contradicts_never_promotes (r : Review)
    (h : isNo r.thresholds r.judgments.contradicts = false) (b : Target) :
    verdict r ≠ .promote b := by
  intro hp
  have hcon := ((promote_iff r b).mp hp).2.2.2.2.2.2.2.2.2.2.2.2.2.1
  simp [h] at hcon

/-- When code checks pass and no judgment failed, `contradicts` `.yes` or `.unsettled` yields `.hold`. -/
theorem contradicts_holds_when_judged (r : Review)
    (hc : codeReject? r = none) (hf : anyFailed r.routedTarget r.judgments = false)
    (h : isNo r.thresholds r.judgments.contradicts = false) :
    verdict r = .hold := by
  simp [verdict, hc, hf, h]

/-- **Failed judgments defer**: any `.failed` required judgment never promotes, and yields `.defer`
    when code checks pass. -/
theorem failed_never_promotes (r : Review) (hf : anyFailed r.routedTarget r.judgments = true) (b : Target) :
    verdict r ≠ .promote b := by
  intro hp
  unfold verdict at hp
  cases hc : codeReject? r with
  | some _ => simp [hc] at hp
  | none => simp [hc, hf] at hp

theorem failed_defers (r : Review) (hc : codeReject? r = none)
    (hf : anyFailed r.routedTarget r.judgments = true) :
    verdict r = .defer := by
  simp [verdict, hc, hf]

/-- **Owner mode never auto-promotes**: under `PromoteMode.owner` with `OwnerMark.none`,
    nothing is ever promoted. -/
theorem owner_mode_never_auto (r : Review) (hm : r.mode = .owner) (hk : r.mark = .none) (b : Target) :
    verdict r ≠ .promote b := by
  intro hp
  have ha := ((promote_iff r b).mp hp).2.2.2.2.2.2.2.2.2.2.2.2.2.2
  simp [hm, hk, PromoteMode.allows] at ha

/-- **Scope safety**: a promoted target is always the staged note's `routedTarget` and is in `attached`. -/
theorem promote_bank_is_routed (r : Review) (b : Target) (hp : verdict r = .promote b) :
    b = r.routedTarget ∧ b ∈ r.attached := by
  have h := (promote_iff r b).mp hp
  exact ⟨h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩

/-- **Expired or state notes never promote**. -/
theorem expired_never_promoted (r : Review) (n : Note) (hd : r.decoded = some n)
    (hexp : decayOk r.today n.decays = false) (b : Target) :
    verdict r ≠ .promote b := by
  intro hp
  obtain ⟨m, hm, hdec, _⟩ := ((promote_iff r b).mp hp).2.1
  rw [hd] at hm
  cases hm
  simp [hexp] at hdec

/-! ## Promotion key and idempotency -/

/-- Idempotent promotion retain key: `lung:promote:<stagedKey>`. -/
def promoteKey (stagedKey : String) : String :=
  "lung:promote:" ++ stagedKey

theorem promoteKey_inj {k₁ k₂ : String} (h : promoteKey k₁ = promoteKey k₂) : k₁ = k₂ := by
  unfold promoteKey at h
  have hs := congrArg String.toList h
  simp only [String.toList_append] at hs
  exact String.toList_injective (List.append_cancel_left hs)

/-- **Idempotent promotion write**: retaining the same `(bank, promoteKey stagedKey)` a second time
    leaves only one entry with that `(bank, source)` key. -/
theorem promote_key_idempotent (held : List Record) (r : Record) :
    (retainBySource (retainBySource held r) r).countP (fun x => sameKey x r) = 1 := by
  unfold retainBySource
  rw [List.filter_append, List.countP_append, List.countP_append]
  have hzero : ∀ (l : List Record),
      (l.filter (fun x => !sameKey x r)).countP (fun x => sameKey x r) = 0 := by
    intro l
    rw [List.countP_eq_zero]
    intro x hx
    simp only [List.mem_filter, Bool.not_eq_true'] at hx
    simp [hx.2]
  have hfilt : ([r].filter (fun x => !sameKey x r)) = [] := by
    simp [sameKey]
  have h1 : ([r].countP (fun x => sameKey x r)) = 1 := by
    simp [sameKey]
  rw [hzero, hfilt, h1]
  simp

/-! ## Revocation -/

/-- A revoked promoted note, identified by `(bank, id)`. -/
structure RevokedEntry where
  bank : String
  id : String
  deriving DecidableEq, Repr

/-- Whether a candidate `Record` matches any entry in `revoked`. -/
def isRevoked (revoked : List RevokedEntry) (r : Record) : Bool :=
  revoked.any (fun e => e.bank == r.bank && e.id == r.id)

/-- Remove all revoked `(bank, id)` entries from `candidates` before recall judging. -/
def filterRevoked (revoked : List RevokedEntry) (candidates : List Record) : List Record :=
  candidates.filter (fun r => !isRevoked revoked r)

/-- **Revoked notes are never recall candidates**: any `Record` matching a `RevokedEntry` in `revoked`
    is excluded by `filterRevoked`. -/
theorem revoked_not_candidate (revoked : List RevokedEntry) (candidates : List Record)
    (r : Record) (e : RevokedEntry) (he : e ∈ revoked) (hb : e.bank = r.bank) (hi : e.id = r.id) :
    r ∉ filterRevoked revoked candidates := by
  intro hm
  unfold filterRevoked at hm
  rw [List.mem_filter] at hm
  have hrev : isRevoked revoked r = true := by
    unfold isRevoked
    rw [List.any_eq_true]
    exact ⟨e, he, by simp [hb, hi]⟩
  simp [hrev] at hm

/-- `filterRevoked` preserves provider order and never invents candidates. -/
theorem filterRevoked_sublist (revoked : List RevokedEntry) (candidates : List Record) :
    (filterRevoked revoked candidates).Sublist candidates :=
  List.filter_sublist

/-! ## Non-vacuity witnesses -/

private def wToday : Std.Time.PlainDate :=
  (Std.Time.PlainDate.ofYearMonthDay? 2026 11 22).getD ⟨0, 1, 1, by decide⟩

private def wPast : Std.Time.PlainDate :=
  (Std.Time.PlainDate.ofYearMonthDay? 2026 11 01).getD ⟨0, 1, 1, by decide⟩

private def wNote : Note :=
  { statement := "given is a reserved keyword in Lean 4.35.0"
    appliesWhen := "writing a Lean spec parameter"
    targetRole := "engineer"
    doDifferently := "name the parameter supplied instead"
    evidenceHead := ⟨"run-42", .gate "tier1"⟩
    evidenceTail := []
    kind := .fact
    bank := .domain
    confidence := 900
    decays := .durable }

private def wAllPassJudgments : SecondLookJudgments :=
  { supported := .answer 900
    durable := .answer 900
    secret := .answer 50
    priv := .answer 50
    isNew := .answer 900
    routeAgrees := .answer 900
    contradicts := .answer 50 }

private def wBaseReview : Review :=
  { today := wToday
    thresholds := Thresholds.default
    mode := .owner
    mark := .promote
    attached := [.domain, .cls]
    routedTarget := .domain
    decoded := some wNote
    fromPool := true
    outcomeMatches := true
    notAlreadyRejected := true
    judgments := wAllPassJudgments }

-- All-pass with owner mark promotes to `.domain`.
#guard verdict wBaseReview == .promote .domain

-- Same with `contradicts = 800` holds.
#guard verdict { wBaseReview with judgments := { wAllPassJudgments with contradicts := .answer 800 } } == .hold

-- Same under `.owner` mode with no mark holds (never auto-promotes).
#guard verdict { wBaseReview with mark := .none } == .hold

-- Same under `.auto` mode with no mark promotes.
#guard verdict { wBaseReview with mode := .auto, mark := .none } == .promote .domain

-- Failed judgment defers.
#guard verdict { wBaseReview with judgments := { wAllPassJudgments with supported := .failed } } == .defer

-- Expired note rejects.
#guard verdict { wBaseReview with decoded := some { wNote with decays := .untilDate wPast } } == .reject .expired

-- Revoked candidate is dropped before judging.
private def wRec1 : Record := ⟨"lung-domain-lung", "id-1", "text 1", "lung:promote:k1", "2026-11-22"⟩
private def wRec2 : Record := ⟨"lung-domain-lung", "id-2", "text 2", "lung:promote:k2", "2026-11-22"⟩
#guard filterRevoked [⟨"lung-domain-lung", "id-1"⟩] [wRec1, wRec2] == [wRec2]

end LungSpec.MemoryPromote
