import LeanJson.Compat
import LungSpec.ImpactClasses
import LungSpec.JsonRead
import LungSpec.JudgeWire
/-! # LungSpec.ImpactJudge: blind Judge consequence requests & fail-closed decoding (I-09, **unwired**)

Unwired spec module (branch by abstraction, decision 0081): imported by nothing in `impl/` and
does not import `VbmImpact.*` until `vbm-impact` is born in `witt3rd/vbm` and pinned in `.land/pins.lock`.

Builds the blind `JudgeWire.Request` for consequence assessment and decodes the `Judge` reply into
typed `Likelihood`, `Severity`, and `Uncertainty` values, failing closed to `unassessed` (risk
rank `4`, routing to `.human`):
1. **Blind request (`buildRequest`)**: carries only the typed `ActionClass`, action description,
   target facts, and candidate descriptions. It **omits** `cut`, `cap`, and `accountable_human`
   (and any delegate policy), and enforces an independent model family (`assessorFamily ≠ actingFamily`).
2. **Typed scale decoding**: asks `JudgeWire.Question.choice` questions for `likelihood`,
   `severity`, and `uncertainty`, decoding through `JudgeWire.decode`.
3. **Fail-closed assessment (`assessReply`)**: unreachable (`none`), malformed JSON, `JudgeWire.DecodeError`,
   non-choice answers, or empty candidate results all yield `.unassessed`, whose `rank = 4`
   (`unbounded`) and whose `route` is `.human` under every `ClassPolicy` and `cut`.

## What is proved (each conditional theorem has a `witness_*` beside it)
- `Likelihood.ofName_toName`, `Severity.ofName_toName`, `Uncertainty.ofName_toName`: closed scale round-trips.
- `buildRequest_rejects_same_family`: same model family (`assessorFamily = actingFamily`) is refused.
- `judge_request_omits_cut_and_human`: the serialized request's `state` object contains no `"cut"`,
  `"cap"`, or `"accountable_human"` fields (so the assessor cannot condition on them).
- `buildRequest_questions_names`: every blind request asks `["likelihood", "severity", "uncertainty"]`.
- `failed_judge_none_is_unassessed`, `failed_judge_decode_error_is_unassessed`: `none` reply or any
  `JudgeWire.DecodeError` yields `.unassessed`, whose `rank = 4` and whose `routeAssessed` is `.human`.
- `empty_candidates_is_unassessed`: an empty candidate list yields `.unassessed` (rank `4` → `.human`).

Generic: names no machine, network address, project, forge, or person.
incubating: candidate vbm-impact (ordinal `Likelihood`/`Severity`/`Uncertainty` types; lung `JudgeWire`
adapter stays in `LungSpec`). -/

namespace LungSpec.ImpactJudge

open LeanJson.Compat
open LungSpec.ImpactClasses

/-! ## Ordinal Consequence Scales (mirroring `VbmImpact.Risk`) -/

inductive Likelihood where
  | improbable
  | remote
  | occasional
  | probable
  | frequent
  deriving DecidableEq, Repr

namespace Likelihood

def all : List Likelihood := [.improbable, .remote, .occasional, .probable, .frequent]

def rank : Likelihood → Nat
  | .improbable => 0
  | .remote     => 1
  | .occasional => 2
  | .probable   => 3
  | .frequent   => 4

def toName : Likelihood → String
  | .improbable => "improbable"
  | .remote     => "remote"
  | .occasional => "occasional"
  | .probable   => "probable"
  | .frequent   => "frequent"

def ofName? : String → Option Likelihood
  | "improbable" => some .improbable
  | "remote"     => some .remote
  | "occasional" => some .occasional
  | "probable"   => some .probable
  | "frequent"   => some .frequent
  | _            => none

theorem ofName_toName (x : Likelihood) : ofName? x.toName = some x := by
  cases x <;> rfl

def options : List (String × String) :=
  [ ("improbable", "Practically impossible or vanishingly rare under normal operation.")
  , ("remote",     "Conceivable only under unusual conditions.")
  , ("occasional", "Could happen from time to time in normal operation.")
  , ("probable",   "More likely than not to occur.")
  , ("frequent",   "Expected to occur repeatedly or routinely.") ]

end Likelihood

inductive Severity where
  | negligible
  | marginal
  | critical
  | catastrophic
  deriving DecidableEq, Repr

namespace Severity

def all : List Severity := [.negligible, .marginal, .critical, .catastrophic]

def rank : Severity → Nat
  | .negligible   => 0
  | .marginal     => 1
  | .critical     => 2
  | .catastrophic => 3

def toName : Severity → String
  | .negligible   => "negligible"
  | .marginal     => "marginal"
  | .critical     => "critical"
  | .catastrophic => "catastrophic"

def ofName? : String → Option Severity
  | "negligible"   => some .negligible
  | "marginal"     => some .marginal
  | "critical"     => some .critical
  | "catastrophic" => some .catastrophic
  | _              => none

theorem ofName_toName (x : Severity) : ofName? x.toName = some x := by
  cases x <;> rfl

def options : List (String × String) :=
  [ ("negligible",   "Minimal impact; easily absorbed with no disruption.")
  , ("marginal",     "Bounded local disruption or minor rework.")
  , ("critical",     "Major failure, service degradation, or significant rework.")
  , ("catastrophic", "Severe, systemic, or irreversible harm.") ]

end Severity

inductive Uncertainty where
  | known
  | doubtful
  | unknown
  deriving DecidableEq, Repr

namespace Uncertainty

def all : List Uncertainty := [.known, .doubtful, .unknown]

def rank : Uncertainty → Nat
  | .known    => 0
  | .doubtful => 1
  | .unknown  => 2

def toName : Uncertainty → String
  | .known    => "known"
  | .doubtful => "doubtful"
  | .unknown  => "unknown"

def ofName? : String → Option Uncertainty
  | "known"    => some .known
  | "doubtful" => some .doubtful
  | "unknown"  => some .unknown
  | _          => none

theorem ofName_toName (x : Uncertainty) : ofName? x.toName = some x := by
  cases x <;> rfl

def options : List (String × String) :=
  [ ("known",    "Evidence is clear and estimates are well grounded.")
  , ("doubtful", "Moderate ambiguity; some relevant facts are indirect or incomplete.")
  , ("unknown",  "High ambiguity; consequences cannot be reliably bounded.") ]

end Uncertainty

/-! ## Blind Assessor Request -/

/-- Input facts for consequence assessment. Intentionally contains NO `cut`, `cap`,
    `accountable_human`, or `delegateMayAnswer` fields so the Judge is blind to policy thresholds. -/
structure AssessorInput where
  actionClass    : ActionClass
  actionSummary  : String
  targetEnv      : String
  candidates     : List String
  actingFamily   : String
  assessorModel  : String
  assessorFamily : String
  deriving DecidableEq, Repr

inductive RequestRefusal where
  | sameModelFamily (family : String)
  | emptyAssessorModel
  | emptySummary
  | emptyCandidates
  deriving DecidableEq, Repr

instance {ε α : Type} [DecidableEq ε] [DecidableEq α] : DecidableEq (Except ε α) := fun a b =>
  match a, b with
  | .error x, .error y => if h : x = y then isTrue (by rw [h]) else isFalse (by intro e; cases e; exact h rfl)
  | .ok x, .ok y => if h : x = y then isTrue (by rw [h]) else isFalse (by intro e; cases e; exact h rfl)
  | .error _, .ok _ => isFalse (by intro e; cases e)
  | .ok _, .error _ => isFalse (by intro e; cases e)

/-- Questions asked of the Judge port for consequence rating. -/
def questions : List (String × JudgeWire.Question) :=
  [ ("likelihood",  .choice "How likely is the worst candidate consequence if this action runs?" Likelihood.options)
  , ("severity",    .choice "How severe is the worst candidate consequence if it happens?" Severity.options)
  , ("uncertainty", .choice "How uncertain are the likelihood and severity estimates given the facts?" Uncertainty.options)
  ]

/-- Blind `state` JSON object: carries only `action_class`, `action_summary`, `target_env`, `candidates`.
    Never carries `cut`, `cap`, or `accountable_human`. -/
def blindState (inp : AssessorInput) : Json :=
  Json.mkObj
    [ ("action_class",   Json.str inp.actionClass.encode)
    , ("action_summary", Json.str inp.actionSummary)
    , ("target_env",     Json.str inp.targetEnv)
    , ("candidates",     Json.arr (inp.candidates.map Json.str).toArray)
    ]

/-- Build a blind `JudgeWire.Request`, enforcing non-empty model/summary/candidates and
    independent model family (`assessorFamily ≠ actingFamily`). -/
def buildRequest (inp : AssessorInput) : Except RequestRefusal JudgeWire.Request :=
  if inp.assessorModel == "" then .error .emptyAssessorModel
  else if inp.actionSummary == "" then .error .emptySummary
  else if inp.candidates.isEmpty then .error .emptyCandidates
  else if inp.assessorFamily == inp.actingFamily then .error (.sameModelFamily inp.assessorFamily)
  else .ok ⟨inp.assessorModel, blindState inp, questions⟩

theorem buildRequest_rejects_same_family (inp : AssessorInput)
    (hm : inp.assessorModel ≠ "") (hs : inp.actionSummary ≠ "") (hc : inp.candidates.isEmpty = false)
    (hf : inp.assessorFamily = inp.actingFamily) :
    buildRequest inp = .error (.sameModelFamily inp.assessorFamily) := by
  simp [buildRequest, hm, hs, hc, hf]

theorem buildRequest_questions_names {inp : AssessorInput} {req : JudgeWire.Request}
    (h : buildRequest inp = .ok req) :
    JudgeWire.Request.names req = ["likelihood", "severity", "uncertainty"] := by
  unfold buildRequest at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · cases h
          rfl

private theorem lookup_insertEntry_mem_ne {α : Type} {k k' : String} {v : α} (hne : k ≠ k') :
    ∀ {l : List (String × α)}, SMap.lookup k l = none → SMap.lookup k (SMap.insertEntry k' v l) = none
  | [], _ => by simp +decide [SMap.insertEntry, SMap.lookup, hne]
  | (k'', v'') :: t, hl => by
      unfold SMap.lookup at hl
      by_cases h1 : k = k''
      · simp [h1] at hl
      · simp [h1] at hl
        unfold SMap.insertEntry
        split
        · simp [SMap.lookup, hne, h1, hl]
        · split
          · rename_i heq; subst heq; simp [SMap.lookup, hne, hl]
          · simp [SMap.lookup, h1, lookup_insertEntry_mem_ne hne hl]

private theorem blindState_keys_only (inp : AssessorInput) (k : String)
    (hk : k ≠ "action_class" ∧ k ≠ "action_summary" ∧ k ≠ "target_env" ∧ k ≠ "candidates") :
    (blindState inp).getObjVal? k = .error s!"property not found: {k}" := by
  rcases hk with ⟨h1, h2, h3, h4⟩
  have hfold : ∀ (m : SMap Json) (rest : List (String × Json)),
      m.get? k = none → (∀ p ∈ rest, p.1 ≠ k) →
      (rest.foldl (fun acc p => acc.insert p.1 p.2) m).get? k = none := by
    intro m rest hm hr
    induction rest generalizing m with
    | nil => exact hm
    | cons p t ih =>
        rw [List.foldl_cons]
        apply ih
        · exact lookup_insertEntry_mem_ne (Ne.symm (hr p (List.mem_cons_self ..))) hm
        · intro q hq
          exact hr q (List.mem_cons_of_mem _ hq)
  have hnone : (SMap.ofList
      [ ("action_class",   Json.str inp.actionClass.encode)
      , ("action_summary", Json.str inp.actionSummary)
      , ("target_env",     Json.str inp.targetEnv)
      , ("candidates",     Json.arr (inp.candidates.map Json.str).toArray) ]).get? k = none := by
    apply hfold SMap.empty _ rfl
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact Ne.symm h1
    · exact Ne.symm h2
    · exact Ne.symm h3
    · exact Ne.symm h4
  show (Json.mkObj
      [ ("action_class",   Json.str inp.actionClass.encode)
      , ("action_summary", Json.str inp.actionSummary)
      , ("target_env",     Json.str inp.targetEnv)
      , ("candidates",     Json.arr (inp.candidates.map Json.str).toArray) ]).getObjVal? k =
      .error s!"property not found: {k}"
  show (match (SMap.ofList
      [ ("action_class",   Json.str inp.actionClass.encode)
      , ("action_summary", Json.str inp.actionSummary)
      , ("target_env",     Json.str inp.targetEnv)
      , ("candidates",     Json.arr (inp.candidates.map Json.str).toArray) ]).get? k with
    | some v => Except.ok v
    | none => Except.error s!"property not found: {k}") = Except.error s!"property not found: {k}"
  rw [hnone]

/-- **Blindness invariant**: a built `JudgeWire.Request` carries no `"cut"`, `"cap"`, or
    `"accountable_human"` in its `state` JSON object. -/
theorem judge_request_omits_cut_and_human {inp : AssessorInput} {req : JudgeWire.Request}
    (h : buildRequest inp = .ok req) :
    req.state.getObjVal? "cut" = .error "property not found: cut" ∧
    req.state.getObjVal? "cap" = .error "property not found: cap" ∧
    req.state.getObjVal? "accountable_human" = .error "property not found: accountable_human" := by
  unfold buildRequest at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · cases h
          refine ⟨?_, ?_, ?_⟩
          · exact blindState_keys_only inp "cut" (by decide)
          · exact blindState_keys_only inp "cap" (by decide)
          · exact blindState_keys_only inp "accountable_human" (by decide)

/-! ## Fail-Closed Assessment & Decoding -/

/-- Base consequence rank from `(Likelihood, Severity, Uncertainty)` (mirrors `VbmImpact.Risk`).
    `levelOf s l = min 3 (s + (l + 1) / 2 - 1)` after uncertainty pushes `l` up by `u` and `s` up by `u / 2`. -/
def baseConsequenceRank (l : Likelihood) (s : Severity) (u : Uncertainty) : Nat :=
  let lUp := min 4 (l.rank + u.rank)
  let sUp := min 3 (s.rank + u.rank / 2)
  min 3 (sUp + (lUp + 1) / 2 - 1)

theorem baseConsequenceRank_le_three (l : Likelihood) (s : Severity) (u : Uncertainty) :
    baseConsequenceRank l s u ≤ 3 := by
  unfold baseConsequenceRank
  exact Nat.min_le_left _ _

/-- Decoded consequence assessment from the Judge port.
    `unassessed` is produced on any failure (unreachable, timeout, malformed JSON, decode error,
    or empty candidates) and carries rank `4` (`unbounded`). -/
inductive AssessmentResult where
  | assessed (likelihood : Likelihood) (severity : Severity) (uncertainty : Uncertainty)
  | unassessed (reason : String)
  deriving DecidableEq, Repr

/-- Risk rank of an `AssessmentResult`: `0..3` when assessed, `4` (`unbounded`) when `unassessed`. -/
def AssessmentResult.rank : AssessmentResult → Nat
  | .assessed l s u => baseConsequenceRank l s u
  | .unassessed _   => 4

theorem AssessmentResult.unassessed_rank (reason : String) :
    (AssessmentResult.unassessed reason).rank = 4 := rfl

private def lookupChoiceKey (as : List (String × JudgeWire.Answer)) (name : String) : Option String :=
  match JudgeWire.lookupAnswer as name with
  | some (.choice key _) => some key
  | _                    => none

/-- Decode a `JudgeWire` reply (or `none` on outage/timeout) into an `AssessmentResult`.
    Fails closed to `.unassessed` on `none`, empty `candidates`, `JudgeWire.DecodeError`,
    or any missing/invalid scale key. -/
def assessReply (req : JudgeWire.Request) (candidates : List String) (reply : Option Json) : AssessmentResult :=
  if candidates.isEmpty then .unassessed "empty_candidates"
  else match reply with
  | none => .unassessed "judge_unreachable"
  | some j =>
      match JudgeWire.decode req j with
      | .error e => .unassessed e.detail
      | .ok as =>
          match lookupChoiceKey as "likelihood" >>= Likelihood.ofName?,
                lookupChoiceKey as "severity" >>= Severity.ofName?,
                lookupChoiceKey as "uncertainty" >>= Uncertainty.ofName? with
          | some l, some s, some u => .assessed l s u
          | _, _, _                => .unassessed "invalid_scale_key"

/-- Route an action class using `ImpactClasses.routeClass` and an `AssessmentResult`.
    Any `.unassessed` result has rank `4` and always routes directly to `.human`
    (never delegated without assessment). -/
def routeAssessed (p : ClassPolicy) (cut : Nat) (c : ActionClass) (res : AssessmentResult) : Route :=
  match res with
  | .unassessed _ => .human
  | .assessed _ _ _ => routeClass p cut c res.rank

/-- **Fail-closed outage/timeout**: `reply = none` always yields `.unassessed` with rank `4`
    and routes to `.human` for every `ClassPolicy`, `cut`, and `ActionClass`. -/
theorem failed_judge_none_is_unassessed (req : JudgeWire.Request) (candidates : List String)
    (p : ClassPolicy) (cut : Nat) (c : ActionClass) :
    ∃ r, assessReply req candidates none = .unassessed r ∧
         (assessReply req candidates none).rank = 4 ∧
         routeAssessed p cut c (assessReply req candidates none) = .human := by
  unfold assessReply
  split
  · exact ⟨"empty_candidates", rfl, rfl, rfl⟩
  · exact ⟨"judge_unreachable", rfl, rfl, rfl⟩

/-- **Fail-closed decode error**: any `JudgeWire.DecodeError` yields `.unassessed` with rank `4`
    and routes to `.human` for every `ClassPolicy`, `cut`, and `ActionClass`. -/
theorem failed_judge_decode_error_is_unassessed (req : JudgeWire.Request) (candidates : List String)
    (j : Json) (e : JudgeWire.DecodeError) (hdec : JudgeWire.decode req j = .error e)
    (p : ClassPolicy) (cut : Nat) (c : ActionClass) :
    ∃ r, assessReply req candidates (some j) = .unassessed r ∧
         (assessReply req candidates (some j)).rank = 4 ∧
         routeAssessed p cut c (assessReply req candidates (some j)) = .human := by
  unfold assessReply
  split
  · exact ⟨"empty_candidates", rfl, rfl, rfl⟩
  · simp [hdec, AssessmentResult.rank, routeAssessed]

/-- **Fail-closed empty candidates**: empty `candidates` always yields `.unassessed` with rank `4`
    and routes to `.human`. -/
theorem empty_candidates_is_unassessed (req : JudgeWire.Request) (reply : Option Json)
    (p : ClassPolicy) (cut : Nat) (c : ActionClass) :
    assessReply req [] reply = .unassessed "empty_candidates" ∧
    (assessReply req [] reply).rank = 4 ∧
    routeAssessed p cut c (assessReply req [] reply) = .human := by
  simp [assessReply, AssessmentResult.rank, routeAssessed]

/-! ## Non-vacuity Witnesses -/

def sampleInput : AssessorInput :=
  { actionClass    := .codeLand
  , actionSummary  := "Land bugfix in parser"
  , targetEnv      := "staging"
  , candidates     := ["Minor test flake in CI"]
  , actingFamily   := "family-a"
  , assessorModel  := "family-b/judge-v1"
  , assessorFamily := "family-b" }

theorem witness_buildRequest_ok :
    (buildRequest sampleInput).isOk = true := by
  decide

theorem witness_same_family_rejected :
    buildRequest { sampleInput with assessorFamily := "family-a" } = .error (.sameModelFamily "family-a") :=
  buildRequest_rejects_same_family { sampleInput with assessorFamily := "family-a" }
    (by decide) (by decide) (by decide) rfl

theorem witness_request_omits_cut_and_human :
    match buildRequest sampleInput with
    | .ok req =>
        req.state.getObjVal? "cut" = .error "property not found: cut" ∧
        req.state.getObjVal? "cap" = .error "property not found: cap" ∧
        req.state.getObjVal? "accountable_human" = .error "property not found: accountable_human"
    | .error _ => False := by
  cases h : buildRequest sampleInput with
  | error e => simp [sampleInput, buildRequest] at h
  | ok req => exact judge_request_omits_cut_and_human h

theorem witness_failed_judge_routes_human :
    let req : JudgeWire.Request := ⟨"m", Json.null, questions⟩
    let p : ClassPolicy := { delegateMayAnswer := true }
    assessReply req ["c1"] none = .unassessed "judge_unreachable" ∧
    routeAssessed p 3 .codeLand (assessReply req ["c1"] none) = .human := by
  decide

theorem witness_empty_candidates_routes_human :
    let req : JudgeWire.Request := ⟨"m", Json.null, questions⟩
    let p : ClassPolicy := { delegateMayAnswer := true }
    assessReply req [] none = .unassessed "empty_candidates" ∧
    routeAssessed p 3 .codeLand (assessReply req [] none) = .human := by
  decide

private def sampleChoice (key : String) (keys : List String) : Json :=
  JudgeWire.choiceJson key (keys.map fun k => (k, if k == key then Json.num ⟨1, 0⟩ else Json.num ⟨0, 0⟩))

theorem witness_valid_reply_assessed :
    let req : JudgeWire.Request := ⟨"m", Json.null, questions⟩
    let reply := JudgeWire.replyWith
      [ ("likelihood",  sampleChoice "remote" (Likelihood.options.map Prod.fst))
      , ("severity",    sampleChoice "marginal" (Severity.options.map Prod.fst))
      , ("uncertainty", sampleChoice "known" (Uncertainty.options.map Prod.fst)) ]
    assessReply req ["c1"] (some reply) = .assessed .remote .marginal .known ∧
    (assessReply req ["c1"] (some reply)).rank = 1 ∧
    routeAssessed { delegateMayAnswer := true } 2 .codeLand (assessReply req ["c1"] (some reply)) = .agent := by
  decide +kernel

end LungSpec.ImpactJudge
