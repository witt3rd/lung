import LungSpec.JudgeWire
import LungSpec.MemoryNote

/-! # LungSpec.MemoryRoute: per-note admission-test truth table and choice reader (slice 14, decision 0076)

incubating: candidate vbm-memory-judge

Pure, unwired specification for `I-12` (slice 14, decision `0076`):
- **Admission-test truth table** (`NoteJudgments`, `Verdict`, `verdict`, `reasonOf`, `DropReason`):
  a candidate `Note` is admitted to a target bank `b` (`Verdict.write b`) **iff all hold** (`verdict_write_iff`):
  1. `decayOk`: `decays` is `.durable` or `.untilDate d` not yet past `today` (`dateLe today d`);
  2. `hasCueAndDiff`: non-empty `statement`, `appliesWhen`, `targetRole`, and `doDifferently` (`Note.storable` also checks decay ≠ `state`);
  3. `rightKind`: `kind` is `.fact`, `.observation`, or `.preference` (`Kind` already refines `Procedure`/`Rule` out);
  4. `durable` judgment is `.yes`;
  5. `supported` judgment is `.yes`;
  6. `new` judgment is `.yes`;
  7. `notIndexed` judgment is `.yes`;
  8. `secret` judgment is `.no`;
  9. `routeOf` returns `some b` (offered bank choice at or above `routeHi`);
  10. `b = .cls` implies `private` judgment is `.no`;
  11. `n.kind = .preference` implies `b = .identity`.
- **Choice reader** (`routeOf`): reads a decoded `JudgeWire.Answer.choice k ps` against the offered
  `MemoryNote.Target` options (in canonical narrower-first order: `domain`, `cls`, `identity`, filtered by what is offered)
  and a route threshold `hi`. Returns `some b` only if `k` is an offered option, `ps` has one entry per offered option
  matching the offered keys, and the winning probability is `≥ hi` (`routeOf_none_of_malformed`).
  On ties in probability, **narrower scope wins** (`domain` before `cls`, `cls` before `identity`: `tie_goes_narrower`).
- **Fail closed**: any `.failed` or `.unsettled` judgment drops (`drops_on_failed`, `unsettled_drops`),
  `secret = .yes` always drops (`secret_yes_drops`), `private ≠ .no` never writes `.cls` (`private_never_class`),
  `preference` only writes `.identity` (`preference_only_identity`), and the verdict ignores `n.bank` and `n.confidence`
  (`verdict_ignores_proposed_bank`, `verdict_ignores_confidence`).

Pure: no I/O, no heuristic, no numeric cap.
-/

namespace LungSpec.MemoryRoute

open LungSpec.Judge (Tri Thresholds Judgment)
open LungSpec.MemoryNote (Note Kind Target Decay nonEmptyField)

/-! ## Thresholds and date comparison -/

/-- Thresholds for per-note retain judgment: `noul` band thresholds plus the minimum permille `routeHi`
    for the `bank` choice answer. -/
structure RouteThresholds where
  noul : Thresholds
  routeHi : Nat
  deriving DecidableEq, Repr

namespace RouteThresholds

def WellFormed (t : RouteThresholds) : Prop :=
  t.noul.WellFormed ∧ t.routeHi ≤ 1000

def default : RouteThresholds :=
  ⟨Thresholds.default, Thresholds.default.hi⟩

theorem default_wellFormed : default.WellFormed :=
  ⟨Thresholds.default_wellFormed, by decide⟩

end RouteThresholds

/-- Total date comparison `a ≤ b` via `Ord Std.Time.PlainDate`. -/
def dateLe (a b : Std.Time.PlainDate) : Bool :=
  compare a b != .gt

/-- Admission decay check: `.durable` passes; `.untilDate d` passes iff `today ≤ d`; `.state` fails. -/
def decayOk (today : Std.Time.PlainDate) : Decay → Bool
  | .durable => true
  | .untilDate d => dateLe today d
  | .state => false

/-- Admission-test cue & behavioral-difference check: `statement`, `appliesWhen`, `targetRole`,
    and `doDifferently` must all be non-empty. -/
def hasCueAndDiff (n : Note) : Bool :=
  nonEmptyField n.statement &&
  nonEmptyField n.appliesWhen &&
  nonEmptyField n.targetRole &&
  nonEmptyField n.doDifferently

/-- Right-kind check: `MemoryNote.Kind` already refines `Procedure` and `Rule` out of memory,
    so every `Kind` (`.fact | .observation | .preference`) is a memory-admissible kind. -/
def rightKind : Kind → Bool
  | .fact => true
  | .observation => true
  | .preference => true

/-! ## Choice reader (`routeOf`) with narrower-scope tie-breaking -/

/-- Scope narrowness rank: `domain` (0, narrowest) < `cls` (1) < `identity` (2, or ordered after `cls`).
    Wait: canonical offered order is `domain`, `cls`, `identity`. Smaller index = narrower in `domain` vs `cls`. -/
def Target.order : List Target :=
  [.domain, .cls, .identity]

/-- Filter `Target.order` to the offered targets, preserving canonical narrower-first order (`domain`, `cls`, `identity`). -/
def offeredTargets (offered : List Target) : List Target :=
  Target.order.filter (fun t => offered.contains t)

private theorem mem_offeredTargets {offered : List Target} {t : Target} :
    t ∈ offeredTargets offered ↔ t ∈ offered := by
  unfold offeredTargets Target.order
  cases t <;> simp [List.mem_filter]

private def probOf? (ps : List (String × Nat)) (k : String) : Option Nat :=
  (ps.find? (fun p => p.1 == k)).map Prod.snd

private def bestOptionAux (hi : Nat) : List (Target × Nat) → Option (Target × Nat) → Option Target
  | [], best => best.map Prod.fst
  | (t, p) :: rest, none =>
      if hi ≤ p then bestOptionAux hi rest (some (t, p))
      else bestOptionAux hi rest none
  | (t, p) :: rest, some (bt, bp) =>
      -- Strict `bp < p` ensures ties (`p == bp`) keep the earlier (narrower) `bt`.
      if bp < p then bestOptionAux hi rest (some (t, p))
      else bestOptionAux hi rest (some (bt, bp))

private def collectOfferedProbs (ps : List (String × Nat)) : List Target → Option (List (Target × Nat))
  | [] => some []
  | t :: ts => do
      let p ← probOf? ps t.word
      let rest ← collectOfferedProbs ps ts
      pure ((t, p) :: rest)

/-- **Choice reader (`routeOf`)**:
    Reads a decoded `JudgeWire.Answer.choice k ps` against the `offered` targets and threshold `routeHi`.
    Returns `some b` only if:
    1. `k` decodes to a `Target` in `offeredTargets offered`;
    2. `ps` has length equal to `(offeredTargets offered).length` and every offered target's word appears in `ps`;
    3. The highest-probability offered option has probability `≥ routeHi` (with ties broken toward the
       earlier option in `offeredTargets offered`, i.e. narrower scope: `domain` before `cls`).
    Returns `none` on `.noul`, `.score`, unoffered `k`, mismatched probability count, or probability `< routeHi`. -/
def routeOf (offered : List Target) (routeHi : Nat) (ans : JudgeWire.Answer) : Option Target :=
  let opts := offeredTargets offered
  match ans with
  | .choice k ps =>
      match Target.ofWord? k with
      | none => none
      | some tk =>
          if opts.contains tk && ps.length == opts.length then
            match collectOfferedProbs ps opts with
            | none => none
            | some pairs => bestOptionAux routeHi pairs none
          else
            none
  | .noul _ => none
  | .score _ => none

/-! ## Per-note judgments and truth table -/

/-- All judgments for one candidate note from the per-note judge request. -/
structure NoteJudgments where
  durable : Judgment
  supported : Judgment
  isNew : Judgment
  notIndexed : Judgment
  secret : Judgment
  priv : Judgment
  bank : Option JudgeWire.Answer
  deriving DecidableEq, Repr

/-- Typed drop reason (the first failing clause in fixed truth-table order). -/
inductive DropReason where
  | decayed
  | missingCueOrDiff
  | wrongKind
  | notDurable
  | unsupported
  | notNew
  | alreadyIndexed
  | secret
  | noRoute
  | privateInClass
  | preferenceNotIdentity
  deriving DecidableEq, Repr

/-- Per-note retain verdict. -/
inductive Verdict where
  | write (bank : Target)
  | drop (reason : DropReason)
  deriving DecidableEq, Repr

def Verdict.isWrite : Verdict → Bool
  | .write _ => true
  | .drop _ => false

def reasonOf : Verdict → Option DropReason
  | .write _ => none
  | .drop r => some r

private def isYes (t : Thresholds) (j : Judgment) : Bool :=
  Judge.decide1 t false (fun tri => tri == .yes) j

private def isNo (t : Thresholds) (j : Judgment) : Bool :=
  Judge.decide1 t false (fun tri => tri == .no) j

private theorem isYes_iff (t : Thresholds) (j : Judgment) :
    isYes t j = true ↔ ∃ p, j = .answer p ∧ t.tri p = .yes := by
  cases j with
  | failed => simp [isYes, Judge.decide1]
  | answer p => simp [isYes, Judge.decide1]

private theorem isNo_iff (t : Thresholds) (j : Judgment) :
    isNo t j = true ↔ ∃ p, j = .answer p ∧ t.tri p = .no := by
  cases j with
  | failed => simp [isNo, Judge.decide1]
  | answer p => simp [isNo, Judge.decide1]

/-- **Per-note admission truth table** (fail closed toward dropping).
    Writes `b` iff every clause holds in fixed order; otherwise drops with the first failing reason. -/
def verdict (t : RouteThresholds) (today : Std.Time.PlainDate) (offered : List Target)
    (n : Note) (js : NoteJudgments) : Verdict :=
  if !decayOk today n.decays then .drop .decayed
  else if !hasCueAndDiff n then .drop .missingCueOrDiff
  else if !rightKind n.kind then .drop .wrongKind
  else if !isYes t.noul js.durable then .drop .notDurable
  else if !isYes t.noul js.supported then .drop .unsupported
  else if !isYes t.noul js.isNew then .drop .notNew
  else if !isYes t.noul js.notIndexed then .drop .alreadyIndexed
  else if !isNo t.noul js.secret then .drop .secret
  else
    match js.bank.bind (routeOf offered t.routeHi) with
    | none => .drop .noRoute
    | some b =>
        if b == .cls && !isNo t.noul js.priv then .drop .privateInClass
        else if n.kind == .preference && b != .identity then .drop .preferenceNotIdentity
        else .write b

/-! ## Core Theorems -/

/-- **Complete characterization**: `verdict ... = .write b` iff every admission clause holds. -/
theorem verdict_write_iff (t : RouteThresholds) (today : Std.Time.PlainDate) (offered : List Target)
    (n : Note) (js : NoteJudgments) (b : Target) :
    verdict t today offered n js = .write b ↔
      decayOk today n.decays = true ∧
      hasCueAndDiff n = true ∧
      rightKind n.kind = true ∧
      isYes t.noul js.durable = true ∧
      isYes t.noul js.supported = true ∧
      isYes t.noul js.isNew = true ∧
      isYes t.noul js.notIndexed = true ∧
      isNo t.noul js.secret = true ∧
      js.bank.bind (routeOf offered t.routeHi) = some b ∧
      (b = .cls → isNo t.noul js.priv = true) ∧
      (n.kind = .preference → b = .identity) := by
  unfold verdict
  by_cases h1 : decayOk today n.decays = true <;> simp [h1]
  by_cases h2 : hasCueAndDiff n = true <;> simp [h2]
  by_cases h3 : rightKind n.kind = true <;> simp [h3]
  by_cases h4 : isYes t.noul js.durable = true <;> simp [h4]
  by_cases h5 : isYes t.noul js.supported = true <;> simp [h5]
  by_cases h6 : isYes t.noul js.isNew = true <;> simp [h6]
  by_cases h7 : isYes t.noul js.notIndexed = true <;> simp [h7]
  by_cases h8 : isNo t.noul js.secret = true <;> simp [h8]
  cases h9 : js.bank.bind (routeOf offered t.routeHi) with
  | none => simp
  | some b' =>
    dsimp only
    cases b' <;> cases b <;> cases n.kind <;> by_cases hp : isNo t.noul js.priv = true <;>
      simp [hp]

/-- A note with `decays = .state` never writes. -/
theorem state_never_writes (t : RouteThresholds) (today : Std.Time.PlainDate) (offered : List Target)
    (n : Note) (js : NoteJudgments) (hs : n.decays = .state) (b : Target) :
    verdict t today offered n js ≠ .write b := by
  intro h
  have hdec := ((verdict_write_iff t today offered n js b).mp h).1
  simp [decayOk, hs] at hdec

/-- Failed `durable` drops. -/
theorem drops_on_failed_durable (t : RouteThresholds) (today : Std.Time.PlainDate) (offered : List Target)
    (n : Note) (js : NoteJudgments) (h : js.durable = .failed) (b : Target) :
    verdict t today offered n js ≠ .write b := by
  intro hw
  have hy := ((verdict_write_iff t today offered n js b).mp hw).2.2.2.1
  simp [isYes, Judge.decide1, h] at hy

/-- Failed `supported` drops. -/
theorem drops_on_failed_supported (t : RouteThresholds) (today : Std.Time.PlainDate) (offered : List Target)
    (n : Note) (js : NoteJudgments) (h : js.supported = .failed) (b : Target) :
    verdict t today offered n js ≠ .write b := by
  intro hw
  have hy := ((verdict_write_iff t today offered n js b).mp hw).2.2.2.2.1
  simp [isYes, Judge.decide1, h] at hy

/-- Failed `isNew` drops. -/
theorem drops_on_failed_new (t : RouteThresholds) (today : Std.Time.PlainDate) (offered : List Target)
    (n : Note) (js : NoteJudgments) (h : js.isNew = .failed) (b : Target) :
    verdict t today offered n js ≠ .write b := by
  intro hw
  have hy := ((verdict_write_iff t today offered n js b).mp hw).2.2.2.2.2.1
  simp [isYes, Judge.decide1, h] at hy

/-- Failed `notIndexed` drops. -/
theorem drops_on_failed_notIndexed (t : RouteThresholds) (today : Std.Time.PlainDate) (offered : List Target)
    (n : Note) (js : NoteJudgments) (h : js.notIndexed = .failed) (b : Target) :
    verdict t today offered n js ≠ .write b := by
  intro hw
  have hy := ((verdict_write_iff t today offered n js b).mp hw).2.2.2.2.2.2.1
  simp [isYes, Judge.decide1, h] at hy

/-- Failed `secret` drops. -/
theorem drops_on_failed_secret (t : RouteThresholds) (today : Std.Time.PlainDate) (offered : List Target)
    (n : Note) (js : NoteJudgments) (h : js.secret = .failed) (b : Target) :
    verdict t today offered n js ≠ .write b := by
  intro hw
  have hy := ((verdict_write_iff t today offered n js b).mp hw).2.2.2.2.2.2.2.1
  simp [isNo, Judge.decide1, h] at hy

/-- Failed `priv` drops when routed to `cls`. -/
theorem drops_on_failed_private_cls (t : RouteThresholds) (today : Std.Time.PlainDate) (offered : List Target)
    (n : Note) (js : NoteJudgments) (h : js.priv = .failed) :
    verdict t today offered n js ≠ .write .cls := by
  intro hw
  have hp := ((verdict_write_iff t today offered n js .cls).mp hw).2.2.2.2.2.2.2.2.2.1 rfl
  simp [isNo, Judge.decide1, h] at hp

/-- Missing `bank` answer drops. -/
theorem drops_on_missing_route (t : RouteThresholds) (today : Std.Time.PlainDate) (offered : List Target)
    (n : Note) (js : NoteJudgments) (h : js.bank = none) (b : Target) :
    verdict t today offered n js ≠ .write b := by
  intro hw
  have hr := ((verdict_write_iff t today offered n js b).mp hw).2.2.2.2.2.2.2.2.1
  simp [h] at hr

/-- Unsettled `durable` drops. -/
theorem unsettled_durable_drops (t : RouteThresholds) (today : Std.Time.PlainDate) (offered : List Target)
    (n : Note) (js : NoteJudgments) (p : Nat) (hd : js.durable = .answer p)
    (hu : t.noul.tri p = .unsettled) (b : Target) :
    verdict t today offered n js ≠ .write b := by
  intro hw
  have hy := ((verdict_write_iff t today offered n js b).mp hw).2.2.2.1
  simp [isYes, Judge.decide1, hd, hu] at hy

/-- Secret `yes` (or any non-`no` band) always drops, for every bank. -/
theorem secret_yes_drops (t : RouteThresholds) (hwf : t.noul.WellFormed) (today : Std.Time.PlainDate)
    (offered : List Target) (n : Note) (js : NoteJudgments) (p : Nat)
    (hs : js.secret = .answer p) (hy : t.noul.tri p = .yes) (b : Target) :
    verdict t today offered n js ≠ .write b := by
  intro hw
  have hn := ((verdict_write_iff t today offered n js b).mp hw).2.2.2.2.2.2.2.1
  have _ := hwf
  simp [isNo, Judge.decide1, hs, hy] at hn

/-- Private `yes` (or unsettled) never writes to `.cls`. -/
theorem private_never_class (t : RouteThresholds) (today : Std.Time.PlainDate) (offered : List Target)
    (n : Note) (js : NoteJudgments) (p : Nat) (hp : js.priv = .answer p)
    (hnot : t.noul.tri p ≠ .no) :
    verdict t today offered n js ≠ .write .cls := by
  intro hw
  have hpriv := ((verdict_write_iff t today offered n js .cls).mp hw).2.2.2.2.2.2.2.2.2.1 rfl
  simp [isNo, Judge.decide1, hp, hnot] at hpriv

/-- A `preference` note can only write to `.identity`. -/
theorem preference_only_identity (t : RouteThresholds) (today : Std.Time.PlainDate) (offered : List Target)
    (n : Note) (js : NoteJudgments) (hk : n.kind = .preference) (b : Target)
    (hw : verdict t today offered n js = .write b) :
    b = .identity :=
  ((verdict_write_iff t today offered n js b).mp hw).2.2.2.2.2.2.2.2.2.2 hk

/-- The written bank is always the judge's `routeOf` choice. -/
theorem bank_is_judges_choice (t : RouteThresholds) (today : Std.Time.PlainDate) (offered : List Target)
    (n : Note) (js : NoteJudgments) (b : Target) (hw : verdict t today offered n js = .write b) :
    js.bank.bind (routeOf offered t.routeHi) = some b :=
  ((verdict_write_iff t today offered n js b).mp hw).2.2.2.2.2.2.2.2.1

/-- The verdict completely ignores `n.bank` (the reflector's proposed bank). -/
theorem verdict_ignores_proposed_bank (t : RouteThresholds) (today : Std.Time.PlainDate) (offered : List Target)
    (n : Note) (b1 b2 : Target) (js : NoteJudgments) :
    verdict t today offered { n with bank := b1 } js =
    verdict t today offered { n with bank := b2 } js := by
  rfl

/-- The verdict completely ignores `n.confidence` (the reflector's self-reported confidence). -/
theorem verdict_ignores_confidence (t : RouteThresholds) (today : Std.Time.PlainDate) (offered : List Target)
    (n : Note) (c1 c2 : Nat) (js : NoteJudgments) :
    verdict t today offered { n with confidence := c1 } js =
    verdict t today offered { n with confidence := c2 } js := by
  rfl

/-! ## `routeOf` theorems -/

private theorem bestOptionAux_mem (hi : Nat) : ∀ (pairs : List (Target × Nat)) (best : Option (Target × Nat)) (t : Target),
    bestOptionAux hi pairs best = some t →
    (∃ p, (t, p) ∈ pairs) ∨ (∃ p, best = some (t, p))
  | [], none, t, h => by simp [bestOptionAux] at h
  | [], some (bt, bp), t, h => by
      simp [bestOptionAux] at h
      subst h
      right; exact ⟨bp, rfl⟩
  | (x, p) :: rest, none, t, h => by
      unfold bestOptionAux at h
      split at h
      · rcases bestOptionAux_mem hi rest (some (x, p)) t h with ⟨q, hq⟩ | ⟨q, hq⟩
        · left; exact ⟨q, List.mem_cons_of_mem _ hq⟩
        · simp at hq; rcases hq with ⟨rfl, rfl⟩; left; exact ⟨p, List.mem_cons_self ..⟩
      · rcases bestOptionAux_mem hi rest none t h with ⟨q, hq⟩ | ⟨q, hq⟩
        · left; exact ⟨q, List.mem_cons_of_mem _ hq⟩
        · simp at hq
  | (x, p) :: rest, some (bt, bp), t, h => by
      unfold bestOptionAux at h
      split at h
      · rcases bestOptionAux_mem hi rest (some (x, p)) t h with ⟨q, hq⟩ | ⟨q, hq⟩
        · left; exact ⟨q, List.mem_cons_of_mem _ hq⟩
        · simp at hq; rcases hq with ⟨rfl, rfl⟩; left; exact ⟨p, List.mem_cons_self ..⟩
      · rcases bestOptionAux_mem hi rest (some (bt, bp)) t h with ⟨q, hq⟩ | ⟨q, hq⟩
        · left; exact ⟨q, List.mem_cons_of_mem _ hq⟩
        · right; exact ⟨q, hq⟩

private theorem collectOfferedProbs_mem (ps : List (String × Nat)) :
    ∀ (ts : List Target) (pairs : List (Target × Nat)),
    collectOfferedProbs ps ts = some pairs →
    ∀ t p, (t, p) ∈ pairs → t ∈ ts
  | [], pairs, h, t, p, hm => by simp [collectOfferedProbs] at h; subst h; simp at hm
  | x :: xs, pairs, h, t, p, hm => by
      unfold collectOfferedProbs at h
      cases hp : probOf? ps x.word with
      | none => simp [hp] at h
      | some px =>
        simp [hp] at h
        cases hr : collectOfferedProbs ps xs with
        | none => simp [hr] at h
        | some rest =>
          simp [hr] at h
          subst h
          rcases List.mem_cons.mp hm with h1 | h2
          · simp at h1; rcases h1 with ⟨rfl, rfl⟩; exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem _ (collectOfferedProbs_mem ps xs rest hr t p h2)

/-- Every target returned by `routeOf` is in `offered`. -/
theorem routeOf_mem_offered (offered : List Target) (routeHi : Nat) (ans : JudgeWire.Answer) (b : Target)
    (h : routeOf offered routeHi ans = some b) : b ∈ offered := by
  unfold routeOf at h
  cases ans with
  | noul _ => simp at h
  | score _ => simp at h
  | choice k ps =>
    simp only at h
    cases hk : Target.ofWord? k with
    | none => simp [hk] at h
    | some tk =>
      simp only [hk] at h
      split at h
      · cases hc : collectOfferedProbs ps (offeredTargets offered) with
        | none => simp [hc] at h
        | some pairs =>
          simp only [hc] at h
          rcases bestOptionAux_mem routeHi pairs none b h with ⟨p, hp⟩ | ⟨p, hp⟩
          · exact mem_offeredTargets.mp (collectOfferedProbs_mem ps (offeredTargets offered) pairs hc b p hp)
          · simp at hp
      · simp at h

/-- A written bank is always one of the `offered` targets. -/
theorem write_target_attached (t : RouteThresholds) (today : Std.Time.PlainDate) (offered : List Target)
    (n : Note) (js : NoteJudgments) (b : Target) (hw : verdict t today offered n js = .write b) :
    b ∈ offered := by
  have hr := bank_is_judges_choice t today offered n js b hw
  cases hb : js.bank with
  | none => simp [hb] at hr
  | some ans =>
    simp [hb] at hr
    exact routeOf_mem_offered offered t.routeHi ans b hr

/-- Malformed choice answers (non-choice, unoffered key, or wrong probability count) yield `none`. -/
theorem routeOf_none_of_noul (offered : List Target) (routeHi p : Nat) :
    routeOf offered routeHi (.noul p) = none := rfl

theorem routeOf_none_of_score (offered : List Target) (routeHi : Nat) (ps : List Nat) :
    routeOf offered routeHi (.score ps) = none := rfl

theorem routeOf_none_of_count_mismatch (offered : List Target) (routeHi : Nat) (k : String)
    (ps : List (String × Nat)) (hne : ps.length ≠ (offeredTargets offered).length) :
    routeOf offered routeHi (.choice k ps) = none := by
  unfold routeOf
  simp only
  cases hk : Target.ofWord? k with
  | none => rfl
  | some tk =>
    simp only [Bool.and_eq_true, beq_iff_eq]
    split
    · next h => exact absurd h.2 hne
    · rfl

/-- **Tie-breaking**: when `domain` and `cls` are both offered and tie at probability `p ≥ routeHi`,
    `routeOf` chooses `.domain` (the narrower scope) regardless of which key the model named. -/
theorem tie_goes_narrower (routeHi p : Nat) (hhi : routeHi ≤ p) (k : String)
    (hk : k = "domain" ∨ k = "class") :
    routeOf [.domain, .cls] routeHi (.choice k [("domain", p), ("class", p)]) = some .domain := by
  rcases hk with rfl | rfl <;>
  · simp [routeOf, offeredTargets, Target.order, Target.ofWord?, Target.word,
      collectOfferedProbs, probOf?, bestOptionAux, hhi]

/-! ## Non-vacuity witnesses -/

private def wToday : Std.Time.PlainDate :=
  (Std.Time.PlainDate.ofYearMonthDay? 2026 11 22).getD ⟨0, 1, 1, by decide⟩

private def wFuture : Std.Time.PlainDate :=
  (Std.Time.PlainDate.ofYearMonthDay? 2026 12 31).getD ⟨0, 1, 1, by decide⟩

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
    bank := .cls
    confidence := 900
    decays := .durable }

private def wAllPass : NoteJudgments :=
  { durable := .answer 900
    supported := .answer 900
    isNew := .answer 900
    notIndexed := .answer 900
    secret := .answer 50
    priv := .answer 50
    bank := some (.choice "domain" [("domain", 900), ("class", 100)]) }

-- All clauses pass -> writes `.domain` (ignoring `wNote.bank = .cls`).
#guard verdict RouteThresholds.default wToday [.domain, .cls] wNote wAllPass == .write .domain

-- Flipping each clause drops with its typed reason:
#guard verdict RouteThresholds.default wToday [.domain, .cls] { wNote with decays := .untilDate wPast } wAllPass == .drop .decayed
#guard verdict RouteThresholds.default wToday [.domain, .cls] { wNote with decays := .untilDate wFuture } wAllPass == .write .domain
#guard verdict RouteThresholds.default wToday [.domain, .cls] { wNote with appliesWhen := "   " } wAllPass == .drop .missingCueOrDiff
#guard verdict RouteThresholds.default wToday [.domain, .cls] wNote { wAllPass with durable := .answer 500 } == .drop .notDurable
#guard verdict RouteThresholds.default wToday [.domain, .cls] wNote { wAllPass with supported := .failed } == .drop .unsupported
#guard verdict RouteThresholds.default wToday [.domain, .cls] wNote { wAllPass with isNew := .answer 100 } == .drop .notNew
#guard verdict RouteThresholds.default wToday [.domain, .cls] wNote { wAllPass with notIndexed := .answer 100 } == .drop .alreadyIndexed
#guard verdict RouteThresholds.default wToday [.domain, .cls] wNote { wAllPass with secret := .answer 900 } == .drop .secret
#guard verdict RouteThresholds.default wToday [.domain, .cls] wNote { wAllPass with bank := some (.choice "domain" [("domain", 500), ("class", 500)]) } == .drop .noRoute
#guard verdict RouteThresholds.default wToday [.domain, .cls] wNote { wAllPass with priv := .answer 900, bank := some (.choice "class" [("domain", 100), ("class", 900)]) } == .drop .privateInClass
#guard verdict RouteThresholds.default wToday [.domain, .cls] { wNote with kind := .preference } wAllPass == .drop .preferenceNotIdentity
#guard verdict RouteThresholds.default wToday [.domain, .cls, .identity] { wNote with kind := .preference } { wAllPass with bank := some (.choice "identity" [("domain", 50), ("class", 50), ("identity", 900)]) } == .write .identity

-- Tie between domain and class goes to narrower (`domain`).
#guard routeOf [.domain, .cls] 700 (.choice "class" [("domain", 800), ("class", 800)]) == some .domain

/-- Non-vacuity for `RouteThresholds.default_wellFormed`, `verdict_write_iff`, `bank_is_judges_choice`, `write_target_attached`, `routeOf_mem_offered`, `verdict_ignores_proposed_bank`, and `verdict_ignores_confidence`. -/
example :
    RouteThresholds.default.WellFormed ∧
    verdict RouteThresholds.default wToday [.domain, .cls] wNote wAllPass = .write .domain ∧
    wAllPass.bank.bind (routeOf [.domain, .cls] RouteThresholds.default.routeHi) = some .domain ∧
    Target.domain ∈ ([.domain, .cls] : List Target) ∧
    verdict RouteThresholds.default wToday [.domain, .cls] { wNote with bank := .cls } wAllPass =
      verdict RouteThresholds.default wToday [.domain, .cls] { wNote with bank := .identity } wAllPass ∧
    verdict RouteThresholds.default wToday [.domain, .cls] { wNote with confidence := 100 } wAllPass =
      verdict RouteThresholds.default wToday [.domain, .cls] { wNote with confidence := 999 } wAllPass := by
  have hw : verdict RouteThresholds.default wToday [.domain, .cls] wNote wAllPass = .write .domain := by decide
  exact ⟨RouteThresholds.default_wellFormed,
    hw,
    bank_is_judges_choice RouteThresholds.default wToday [.domain, .cls] wNote wAllPass .domain hw,
    write_target_attached RouteThresholds.default wToday [.domain, .cls] wNote wAllPass .domain hw,
    verdict_ignores_proposed_bank RouteThresholds.default wToday [.domain, .cls] wNote .cls .identity wAllPass,
    verdict_ignores_confidence RouteThresholds.default wToday [.domain, .cls] wNote 100 999 wAllPass⟩

/-- Non-vacuity for `state_never_writes` and all `drops_on_failed_*` / `drops_on_missing_route` theorems. -/
example :
    verdict RouteThresholds.default wToday [.domain, .cls] { wNote with decays := .state } wAllPass ≠ .write .domain ∧
    verdict RouteThresholds.default wToday [.domain, .cls] wNote { wAllPass with durable := .failed } ≠ .write .domain ∧
    verdict RouteThresholds.default wToday [.domain, .cls] wNote { wAllPass with supported := .failed } ≠ .write .domain ∧
    verdict RouteThresholds.default wToday [.domain, .cls] wNote { wAllPass with isNew := .failed } ≠ .write .domain ∧
    verdict RouteThresholds.default wToday [.domain, .cls] wNote { wAllPass with notIndexed := .failed } ≠ .write .domain ∧
    verdict RouteThresholds.default wToday [.domain, .cls] wNote { wAllPass with secret := .failed } ≠ .write .domain ∧
    verdict RouteThresholds.default wToday [.domain, .cls] wNote { wAllPass with priv := .failed } ≠ .write .cls ∧
    verdict RouteThresholds.default wToday [.domain, .cls] wNote { wAllPass with bank := none } ≠ .write .domain :=
  ⟨state_never_writes _ _ _ _ _ rfl _,
   drops_on_failed_durable _ _ _ _ _ rfl _,
   drops_on_failed_supported _ _ _ _ _ rfl _,
   drops_on_failed_new _ _ _ _ _ rfl _,
   drops_on_failed_notIndexed _ _ _ _ _ rfl _,
   drops_on_failed_secret _ _ _ _ _ rfl _,
   drops_on_failed_private_cls _ _ _ _ _ rfl,
   drops_on_missing_route _ _ _ _ _ rfl _⟩

/-- Non-vacuity for `unsettled_durable_drops`, `secret_yes_drops`, `private_never_class`, and `preference_only_identity`. -/
example :
    (RouteThresholds.default.noul.tri 500 = .unsettled ∧
      verdict RouteThresholds.default wToday [.domain, .cls] wNote { wAllPass with durable := .answer 500 } ≠ .write .domain) ∧
    (RouteThresholds.default.noul.tri 900 = .yes ∧
      verdict RouteThresholds.default wToday [.domain, .cls] wNote { wAllPass with secret := .answer 900 } ≠ .write .domain) ∧
    (RouteThresholds.default.noul.tri 900 ≠ .no ∧
      verdict RouteThresholds.default wToday [.domain, .cls] wNote { wAllPass with priv := .answer 900 } ≠ .write .cls) ∧
    (∃ b, verdict RouteThresholds.default wToday [.domain, .cls, .identity] { wNote with kind := .preference }
        { wAllPass with bank := some (.choice "identity" [("domain", 50), ("class", 50), ("identity", 900)]) } = .write b ∧ b = .identity) := by
  have hu : RouteThresholds.default.noul.tri 500 = .unsettled := by decide
  have hy : RouteThresholds.default.noul.tri 900 = .yes := by decide
  have hnot : RouteThresholds.default.noul.tri 900 ≠ .no := by decide
  have hp : verdict RouteThresholds.default wToday [.domain, .cls, .identity] { wNote with kind := .preference }
      { wAllPass with bank := some (.choice "identity" [("domain", 50), ("class", 50), ("identity", 900)]) } = .write .identity := by decide
  exact ⟨⟨hu, unsettled_durable_drops _ _ _ _ _ 500 rfl hu _⟩,
    ⟨hy, secret_yes_drops _ RouteThresholds.default_wellFormed.1 _ _ _ _ 900 rfl hy _⟩,
    ⟨hnot, private_never_class _ _ _ _ _ 900 rfl hnot⟩,
    ⟨.identity, hp, preference_only_identity _ _ _ _ _ rfl _ hp⟩⟩

/-- Non-vacuity for `routeOf_none_of_noul`, `routeOf_none_of_score`, `routeOf_none_of_count_mismatch`, and `tie_goes_narrower`. -/
example :
    routeOf [.domain, .cls] 700 (.noul 900) = none ∧
    routeOf [.domain, .cls] 700 (.score [900, 100]) = none ∧
    ([("domain", 900)].length ≠ (offeredTargets [.domain, .cls]).length ∧
      routeOf [.domain, .cls] 700 (.choice "domain" [("domain", 900)]) = none) ∧
    ((700 : Nat) ≤ 800 ∧
      routeOf [.domain, .cls] 700 (.choice "class" [("domain", 800), ("class", 800)]) = some .domain) := by
  have hne : [("domain", 900)].length ≠ (offeredTargets [.domain, .cls]).length := by decide
  have hle : (700 : Nat) ≤ 800 := by decide
  exact ⟨routeOf_none_of_noul _ _ _,
    routeOf_none_of_score _ _ _,
    ⟨hne, routeOf_none_of_count_mismatch _ _ _ _ hne⟩,
    ⟨hle, tie_goes_narrower 700 800 hle "class" (Or.inr rfl)⟩⟩

end LungSpec.MemoryRoute
