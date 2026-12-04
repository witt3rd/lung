import LeanJson.Compat
import LungSpec.Addressing
import LungSpec.ImpactCard
import LungSpec.JsonRead
import LungSpec.QueueCli
/-! # LungSpec.ShadowGate: generic sequential shadow-gate evaluator, futility detector, and self-addressed DecisionCard triggers (I-20), **unwired**

Unwired spec module (branch by abstraction, decision 0081): imported by nothing in `impl/` yet.
Implements the shared core of `docs/studies/shadow-gates.md`:
1. **Owner-configured floors (`GateFloors`)**: `minSamples` and `minCyclesForUncollected` are
   caller-supplied data (never hardcoded constants); zero floors are refused (`zero_floor_refused`).
2. **Sequential decisive & futile evaluation (`evaluateGate`)**:
   - `futile_uncollected`: shadow enabled for `≥ minCyclesForUncollected` cycles with `0` shadow records.
   - `decisive_delete`: sample floor met and safety violation or strict underperformance.
   - `futile_zero_disagreement`: sample floor met with `0` disagreements (no signal).
   - `decisive_promote`: sample floor met, no safety violations, non-zero signal, and quality met.
   - `continue_sampling`: otherwise.
3. **7-part `DecisionCard` builder (`buildShadowCard?`)**: constructs a validated `ImpactCard.DecisionCard`
   via `ImpactCard.mkCard?` whenever the verdict is decisive; `SilenceDefault` is strictly
   `.wait` or `.declineAndPark`, never `.accept` (`silence_never_approves`).
4. **Self-addressed inbox trigger (`buildTrigger?`)**: wraps the card in a `LungSpec.Addressing`
   message addressed `to := some selfIdentity` (with `replyTo := none` and `profile := none`)
   for `pgmq` inbox delivery.

All definitions are pure, total, and free of I/O, clocks, floats, and host/project/vendor literals.

## What is proved (each conditional theorem has a non-vacuity `example` beside it)
- `GateVerdict.ofName_toName`: closed 5-variant codec roundtrip.
- `silence_never_approves`: `GateFloors.silenceDefault` and any built card never evaluate to `.accept`.
- `zero_floor_refused`: `minSamples = 0` or `minCyclesForUncollected = 0` is refused with `.zeroFloor`.
- `futile_uncollected_detected`: `0` shadow records across `≥ minCyclesForUncollected` cycles yields `.futile_uncollected`.
- `futile_zero_disagreement_detected`: sample floor met with `0` disagreements (and no safety violation) yields `.futile_zero_disagreement`.
- `decisive_raises_card`: every decisive verdict on valid spec/metrics raises a valid 7-part `DecisionCard` and a valid self-addressed `SelfTriggerMessage`.
- `continue_raises_no_card`: `.continue_sampling` raises neither a card nor a trigger message.
-/

namespace LungSpec.ShadowGate

open LeanJson.Compat
open LungSpec.Addressing
open LungSpec.ImpactCard
open LungSpec.ImpactKey (isNonEmpty)

/-- Refusal reasons for shadow-gate configuration and evaluation. -/
inductive Refusal where
  | zeroFloor
  | blankField (field : String)
  deriving DecidableEq, Repr

/-- Owner-configured floors and silence policy for a shadow gate (data, never hardcoded). -/
structure GateFloors where
  minSamples              : Nat
  minCyclesForUncollected : Nat
  silenceDefault          : SilenceDefault := .wait
  reminderSchedule        : String := "owner-cadence"
  deriving DecidableEq, Repr

/-- Smart constructor refusing zero floors or blank reminder schedule. -/
def mkGateFloors? (minSamples minCyclesForUncollected : Nat)
    (silenceDefault : SilenceDefault := .wait)
    (reminderSchedule : String := "owner-cadence") : Except Refusal GateFloors :=
  if minSamples == 0 || minCyclesForUncollected == 0 then
    .error .zeroFloor
  else if !isNonEmpty reminderSchedule then
    .error (.blankField "reminder_schedule")
  else
    .ok { minSamples, minCyclesForUncollected, silenceDefault, reminderSchedule }

/-- Generic typed metrics supplied by a domain shadow-gate report. -/
structure GateMetrics where
  totalSamples     : Nat
  disagreements    : Nat
  shadowRecords    : Nat
  enabledCycles    : Nat
  safetyViolations : Nat
  qualityMet       : Bool
  underperforms    : Bool
  baselineSummary  : String
  shadowSummary    : String
  evidenceRefs     : List String
  deriving DecidableEq, Repr

/-- Five-variant verdict of a sequential shadow gate (`docs/studies/shadow-gates.md` §1.3). -/
inductive GateVerdict where
  | continue_sampling
  | decisive_promote
  | decisive_delete
  | futile_zero_disagreement
  | futile_uncollected
  deriving DecidableEq, Repr

namespace GateVerdict

def toName : GateVerdict → String
  | .continue_sampling        => "continue_sampling"
  | .decisive_promote         => "decisive_promote"
  | .decisive_delete          => "decisive_delete"
  | .futile_zero_disagreement => "futile_zero_disagreement"
  | .futile_uncollected       => "futile_uncollected"

def ofName? : String → Option GateVerdict
  | "continue_sampling"        => some .continue_sampling
  | "decisive_promote"         => some .decisive_promote
  | "decisive_delete"          => some .decisive_delete
  | "futile_zero_disagreement" => some .futile_zero_disagreement
  | "futile_uncollected"       => some .futile_uncollected
  | _                          => none

theorem ofName_toName (v : GateVerdict) : ofName? v.toName = some v := by
  cases v <;> rfl

def isDecisive : GateVerdict → Bool
  | .continue_sampling => false
  | _                  => true

def toJson (v : GateVerdict) : Json :=
  Json.str v.toName

end GateVerdict

/-- Pure sequential evaluation assuming valid positive floors. -/
def evaluateVerdict (floors : GateFloors) (m : GateMetrics) : GateVerdict :=
  if m.shadowRecords == 0 && m.enabledCycles >= floors.minCyclesForUncollected then
    .futile_uncollected
  else if m.totalSamples < floors.minSamples then
    .continue_sampling
  else if m.safetyViolations > 0 || m.underperforms then
    .decisive_delete
  else if m.disagreements == 0 then
    .futile_zero_disagreement
  else if m.qualityMet then
    .decisive_promote
  else
    .continue_sampling

/-- Validated sequential evaluation: refuses zero floors before evaluating metrics. -/
def evaluateGate (floors : GateFloors) (m : GateMetrics) : Except Refusal GateVerdict :=
  if floors.minSamples == 0 || floors.minCyclesForUncollected == 0 then
    .error .zeroFloor
  else
    .ok (evaluateVerdict floors m)

/-- Domain metadata describing a specific shadow gate for 7-part `DecisionCard` rendering. -/
structure ShadowGateSpec where
  gateId             : String
  triggerKind        : String
  recordTypes        : String
  promoteAction      : String
  deleteAction       : String
  promoteConsequence : String
  deleteConsequence  : String
  whyYoursReason     : CardReason := .floorCommitment
  deriving DecidableEq, Repr

def ShadowGateSpec.Valid (s : ShadowGateSpec) : Bool :=
  isNonEmpty s.gateId &&
  isNonEmpty s.triggerKind &&
  isNonEmpty s.recordTypes &&
  isNonEmpty s.promoteAction &&
  isNonEmpty s.deleteAction &&
  isNonEmpty s.promoteConsequence &&
  isNonEmpty s.deleteConsequence

private def verdictQuestion (s : ShadowGateSpec) : GateVerdict → String
  | .continue_sampling        => ""
  | .decisive_promote         => "Shadow gate '" ++ s.gateId ++ "' is decisive: " ++ s.promoteAction ++ "?"
  | .decisive_delete          => "Shadow gate '" ++ s.gateId ++ "' underperformed: " ++ s.deleteAction ++ "?"
  | .futile_zero_disagreement => "Shadow gate '" ++ s.gateId ++ "' has zero disagreement signal: " ++ s.deleteAction ++ "?"
  | .futile_uncollected       => "Shadow gate '" ++ s.gateId ++ "' emitted no shadow records: " ++ s.deleteAction ++ "?"

private def verdictOptions (s : ShadowGateSpec) : GateVerdict → List CardOption
  | .continue_sampling => []
  | .decisive_promote =>
      [ { optionId := "promote", label := s.promoteAction, costSummary := "replaces off-path"
        , reversibility := .undoable, isRecommended := true, isSmallest := true }
      , { optionId := "decline_and_park", label := "Keep in shadow and park", costSummary := "no change"
        , reversibility := .undoable, isDecline := true } ]
  | .decisive_delete | .futile_zero_disagreement | .futile_uncollected =>
      [ { optionId := "delete_shadow", label := s.deleteAction, costSummary := "removes shadow path"
        , reversibility := .undoable, isRecommended := true, isSmallest := true }
      , { optionId := "decline_and_park", label := "Keep in shadow and park", costSummary := "no change"
        , reversibility := .undoable, isDecline := true } ]

private def verdictConsequence (s : ShadowGateSpec) : GateVerdict → String
  | .continue_sampling => ""
  | .decisive_promote  => s.promoteConsequence
  | .decisive_delete | .futile_zero_disagreement | .futile_uncollected => s.deleteConsequence

private def nonEmptyOr (s fallback : String) : String :=
  if isNonEmpty s then s else fallback

/-- Construct a validated 7-part `ImpactCard.DecisionCard` iff `verdict` is decisive. -/
def buildShadowCard? (s : ShadowGateSpec) (floors : GateFloors) (m : GateMetrics)
    (v : GateVerdict) : Option DecisionCard :=
  if !v.isDecisive then none
  else
    let decisionId := "shadow-gate:" ++ s.gateId ++ ":" ++ v.toName ++ ":" ++ toString m.totalSamples
    let question := verdictQuestion s v
    let baseText := nonEmptyOr m.baselineSummary "baseline=recorded"
    let shadText := nonEmptyOr m.shadowSummary "shadow=recorded"
    let whyText := "Compared " ++ s.recordTypes ++ " over " ++ toString m.totalSamples ++ " samples (" ++ v.toName ++ "): baseline [" ++ baseText ++ "] vs shadow [" ++ shadText ++ "]."
    let worst := verdictConsequence s v
    let opts := verdictOptions s v
    let sched := nonEmptyOr floors.reminderSchedule "owner-cadence"
    let ev :=
      let nonBlank := m.evidenceRefs.filter isNonEmpty
      if nonBlank.isEmpty then [decisionId] else nonBlank
    mkCard? decisionId .proposed question s.whyYoursReason whyText worst opts
      { silenceDefault := floors.silenceDefault, reminderSchedule := sched }
      { allowAcceptAsProposed := true, allowChooseOther := true, allowSayNo := true, allowLineActions := false }
      ev

/-- Self-addressed inbox message (`LungSpec.Addressing` + `pgmq`) raising a `DecisionCard`. -/
structure SelfTriggerMessage where
  address        : Addressing.Addressing
  triggerKind    : String
  gateId         : String
  verdict        : GateVerdict
  idempotencyKey : String
  card           : DecisionCard
  deriving DecidableEq, Repr

/-- Build a self-addressed `SelfTriggerMessage` iff `verdict` is decisive and the card is valid.
Addressed `to := some selfIdentity` with `profile := none` and `replyTo := none`. -/
def buildTrigger? (selfIdentity : String) (s : ShadowGateSpec) (floors : GateFloors)
    (m : GateMetrics) (v : GateVerdict) : Option SelfTriggerMessage :=
  if !isNonEmpty selfIdentity then none
  else
    (buildShadowCard? s floors m v).map fun card =>
      { address := { to := some selfIdentity, thread := some ("shadow-gate:" ++ s.gateId) }
      , triggerKind := s.triggerKind
      , gateId := s.gateId
      , verdict := v
      , idempotencyKey := "shadow-gate:" ++ s.gateId ++ ":" ++ v.toName ++ ":" ++ toString m.totalSamples
      , card := card }

/-- Canonical JSON payload for posting a `SelfTriggerMessage` to the `pgmq` inbox. -/
def SelfTriggerMessage.toJson (msg : SelfTriggerMessage) : Json :=
  Json.mkObj
    [ ("address", Addressing.encode msg.address)
    , ("trigger_kind", Json.str msg.triggerKind)
    , ("gate_id", Json.str msg.gateId)
    , ("verdict", msg.verdict.toJson)
    , ("idempotency_key", Json.str msg.idempotencyKey)
    , ("decision_id", Json.str msg.card.decisionId)
    , ("question", Json.str msg.card.question)
    , ("why_yours", Json.str msg.card.whyYoursText)
    , ("worst_consequence", Json.str msg.card.worstConsequence)
    , ("silence_default", msg.card.silenceRule.silenceDefault.toJson)
    , ("evidence", Json.arr (msg.card.evidence.map Json.str).toArray)
    ]

/-! ## Postgres/pgmq delivery orchestration (`ShadowGatePort` boundary) -/

/-- Result of attempting to deliver a `ShadowGate.SelfTriggerMessage` to `pgmq`. -/
inductive DeliveryResult where
  /-- First delivery: `lung.send` enqueued the message and returned `msg_id`. -/
  | enqueued (msgId : Nat)
  /-- Duplicate `idempotency_key`: `lung.send` suppressed the duplicate (`NULL`). -/
  | deduplicated
  /-- No trigger was built (`none`): nothing sent to Postgres. -/
  | skipped
  deriving DecidableEq, Repr

/-- Parameterised `psql` query invoking `lung.send` with `-v` variables (`q`, `id`, `body`, `delay`). -/
def enqueueSelfTriggerSql : String :=
  "select lung.send(:'q', :'id', :'body'::jsonb, :'delay'::int)"

/-- `-v` variable bindings for `enqueueSelfTriggerSql`. -/
def sendTriggerVars (targetQueue : String) (msg : SelfTriggerMessage) (delay : Nat := 0) :
    List (String × String) :=
  [ ("q", targetQueue)
  , ("id", msg.idempotencyKey)
  , ("body", msg.toJson.compress)
  , ("delay", toString delay)
  ]

/-- Convert `lung.send`'s optional `msg_id` into `DeliveryResult`. -/
def deliveryOfOpt : Option Nat → DeliveryResult
  | some msgId => .enqueued msgId
  | none => .deduplicated

/-- Monadic orchestration for `sendTrigger`: invokes `runSql enqueueSelfTriggerSql (sendTriggerVars ...)`,
    decodes `msg_id` via `QueueCli.readMsg`, and maps to `DeliveryResult`. -/
def sendTriggerM {m : Type → Type} [Monad m]
    (runSql : String → List (String × String) → m (Except QueueCli.Err String))
    (targetQueue : String) (msg : SelfTriggerMessage) (delay : Nat := 0) :
    m (Except QueueCli.Err DeliveryResult) := do
  match ← runSql enqueueSelfTriggerSql (sendTriggerVars targetQueue msg delay) with
  | .error e => pure (.error e)
  | .ok out =>
    match (LungSpec.QueueCli.readMsg out).mapError LungSpec.QueueCli.Err.refused with
    | .error e => pure (.error e)
    | .ok msgId? => pure (.ok (deliveryOfOpt msgId?))

/-- Monadic orchestration for `sendTrigger?`: delivers `some msg` via `sendTriggerM`,
    or returns `.skipped` on `none` without invoking `runSql`. -/
def sendTriggerOptM {m : Type → Type} [Monad m]
    (runSql : String → List (String × String) → m (Except QueueCli.Err String))
    (targetQueue : String) (msg? : Option SelfTriggerMessage) (delay : Nat := 0) :
    m (Except QueueCli.Err DeliveryResult) :=
  match msg? with
  | none => pure (.ok .skipped)
  | some msg => sendTriggerM runSql targetQueue msg delay

/-- Monadic orchestration for `evaluateAndSend`: evaluates `ShadowGate` and delivers its
    `SelfTriggerMessage` iff the verdict is decisive and `selfIdentity` is non-empty. -/
def evaluateAndSendM {m : Type → Type} [Monad m]
    (runSql : String → List (String × String) → m (Except QueueCli.Err String))
    (targetQueue selfIdentity : String)
    (gateSpec : ShadowGateSpec) (floors : GateFloors) (metrics : GateMetrics)
    (delay : Nat := 0) :
    m (Except QueueCli.Err (Except Refusal (GateVerdict × DeliveryResult))) := do
  match evaluateGate floors metrics with
  | .error r => pure (.ok (.error r))
  | .ok v =>
    match ← sendTriggerOptM runSql targetQueue (buildTrigger? selfIdentity gateSpec floors metrics v) delay with
    | .error e => pure (.error e)
    | .ok res => pure (.ok (.ok (v, res)))

/-! ## Helper lemmas -/

private theorem isNonEmpty_nonEmptyOr (s fallback : String) (hf : isNonEmpty fallback = true) :
    isNonEmpty (nonEmptyOr s fallback) = true := by
  unfold nonEmptyOr
  split
  · assumption
  · exact hf

private theorem isNonEmpty_append_left (a b : String) (ha : isNonEmpty a = true) :
    isNonEmpty (a ++ b) = true := by
  simp only [isNonEmpty, String.toList_append, List.any_append, Bool.or_eq_true]
  exact Or.inl ha

private theorem isNonEmpty_lit_shadow : isNonEmpty "shadow-gate:" = true := by decide
private theorem isNonEmpty_lit_compared : isNonEmpty "Compared " = true := by decide
private theorem isNonEmpty_lit_cadence : isNonEmpty "owner-cadence" = true := by decide
private theorem isNonEmpty_lit_sg_q : isNonEmpty "Shadow gate '" = true := by decide

/-! ## Theorems -/

/-- **Silence never approves**: `GateFloors.silenceDefault` can never evaluate to `.accept`. -/
theorem silence_never_approves (floors : GateFloors) :
    floors.silenceDefault.toOutcome ≠ .accept :=
  silence_never_accept floors.silenceDefault

/-- **Zero floor refused**: `evaluateGate` refuses `minSamples = 0` or `minCyclesForUncollected = 0`. -/
theorem zero_floor_refused (floors : GateFloors) (m : GateMetrics)
    (h : floors.minSamples = 0 ∨ floors.minCyclesForUncollected = 0) :
    evaluateGate floors m = .error .zeroFloor := by
  rcases h with h0 | h0 <;> simp [evaluateGate, h0]

/-- **Uncollected / unreachable futility**: zero shadow records across `≥ minCyclesForUncollected`
cycles (with positive floors) evaluates to `.futile_uncollected`. -/
theorem futile_uncollected_detected (floors : GateFloors) (m : GateMetrics)
    (hMinS : 0 < floors.minSamples) (hMinC : 0 < floors.minCyclesForUncollected)
    (hZero : m.shadowRecords = 0) (hCycles : floors.minCyclesForUncollected ≤ m.enabledCycles) :
    evaluateGate floors m = .ok .futile_uncollected := by
  have h1 : floors.minSamples ≠ 0 := Nat.ne_of_gt hMinS
  have h2 : floors.minCyclesForUncollected ≠ 0 := Nat.ne_of_gt hMinC
  simp [evaluateGate, evaluateVerdict, h1, h2, hZero, hCycles]

/-- **Zero-disagreement futility**: when sample floor is met, no safety violations or
underperformance hold, and `disagreements = 0` (while not uncollected), the verdict is
`.futile_zero_disagreement`. -/
theorem futile_zero_disagreement_detected (floors : GateFloors) (m : GateMetrics)
    (hMinS : 0 < floors.minSamples) (hMinC : 0 < floors.minCyclesForUncollected)
    (hNotUncoll : ¬(m.shadowRecords = 0 ∧ floors.minCyclesForUncollected ≤ m.enabledCycles))
    (hSamples : floors.minSamples ≤ m.totalSamples)
    (hSafe : m.safetyViolations = 0) (hUnder : m.underperforms = false)
    (hDis : m.disagreements = 0) :
    evaluateGate floors m = .ok .futile_zero_disagreement := by
  have h1 : floors.minSamples ≠ 0 := Nat.ne_of_gt hMinS
  have h2 : floors.minCyclesForUncollected ≠ 0 := Nat.ne_of_gt hMinC
  have hLt : ¬(m.totalSamples < floors.minSamples) := Nat.not_lt.mpr hSamples
  have hCond : (m.shadowRecords == 0 && decide (m.enabledCycles ≥ floors.minCyclesForUncollected)) = false := by
    by_cases hs : m.shadowRecords = 0
    · have hc : ¬(floors.minCyclesForUncollected ≤ m.enabledCycles) := fun hle => hNotUncoll ⟨hs, hle⟩
      simp [hs, hc]
    · simp [hs]
  simp [evaluateGate, evaluateVerdict, h1, h2, hCond, hLt, hSafe, hUnder, hDis]

/-- **Continue raises no card**: `.continue_sampling` produces neither a card nor a trigger message. -/
theorem continue_raises_no_card (selfId : String) (s : ShadowGateSpec) (floors : GateFloors) (m : GateMetrics) :
    buildShadowCard? s floors m .continue_sampling = none ∧
    buildTrigger? selfId s floors m .continue_sampling = none := by
  simp [buildShadowCard?, buildTrigger?, GateVerdict.isDecisive]

private theorem buildShadowCard_valid_of_decisive (s : ShadowGateSpec) (floors : GateFloors)
    (m : GateMetrics) (v : GateVerdict)
    (hDec : v.isDecisive = true)
    (hSpec : s.Valid = true) :
    ∃ card, buildShadowCard? s floors m v = some card ∧ card.Valid = true := by
  have hs :
      isNonEmpty s.gateId = true ∧
      isNonEmpty s.triggerKind = true ∧
      isNonEmpty s.recordTypes = true ∧
      isNonEmpty s.promoteAction = true ∧
      isNonEmpty s.deleteAction = true ∧
      isNonEmpty s.promoteConsequence = true ∧
      isNonEmpty s.deleteConsequence = true := by
    simp only [ShadowGateSpec.Valid, Bool.and_eq_true] at hSpec
    exact ⟨hSpec.1.1.1.1.1.1, hSpec.1.1.1.1.1.2, hSpec.1.1.1.1.2, hSpec.1.1.1.2, hSpec.1.1.2, hSpec.1.2, hSpec.2⟩
  rcases hs with ⟨_, _, _, hPromA, hDelA, hPromC, hDelC⟩
  let decisionId := "shadow-gate:" ++ s.gateId ++ ":" ++ v.toName ++ ":" ++ toString m.totalSamples
  let whyText := "Compared " ++ s.recordTypes ++ " over " ++ toString m.totalSamples ++ " samples (" ++ v.toName ++ "): baseline [" ++ nonEmptyOr m.baselineSummary "baseline=recorded" ++ "] vs shadow [" ++ nonEmptyOr m.shadowSummary "shadow=recorded" ++ "]."
  let ev := if (m.evidenceRefs.filter isNonEmpty).isEmpty then [decisionId] else m.evidenceRefs.filter isNonEmpty
  have hDecId : isNonEmpty decisionId = true := by
    dsimp [decisionId]
    simp only [String.append_assoc]
    exact isNonEmpty_append_left "shadow-gate:" _ isNonEmpty_lit_shadow
  have hWhy : isNonEmpty whyText = true := by
    dsimp [whyText]
    simp only [String.append_assoc]
    exact isNonEmpty_append_left "Compared " _ isNonEmpty_lit_compared
  have hSched : isNonEmpty (nonEmptyOr floors.reminderSchedule "owner-cadence") = true :=
    isNonEmpty_nonEmptyOr _ _ isNonEmpty_lit_cadence
  have hEv1 : (!(ev.isEmpty)) = true := by
    dsimp [ev]
    split
    · rfl
    · rename_i hne; simp [hne]
  have hEv2 : ev.all isNonEmpty = true := by
    dsimp [ev]
    split
    · simp [hDecId]
    · simp [List.all_eq_true]
  have hQ : isNonEmpty (verdictQuestion s v) = true := by
    cases v with
    | continue_sampling => simp [GateVerdict.isDecisive] at hDec
    | decisive_promote | decisive_delete | futile_zero_disagreement | futile_uncollected =>
      dsimp [verdictQuestion]
      simp only [String.append_assoc]
      exact isNonEmpty_append_left "Shadow gate '" _ isNonEmpty_lit_sg_q
  have hW : isNonEmpty (verdictConsequence s v) = true := by
    cases v with
    | continue_sampling => simp [GateVerdict.isDecisive] at hDec
    | decisive_promote => simpa [verdictConsequence] using hPromC
    | decisive_delete | futile_zero_disagreement | futile_uncollected =>
      simpa [verdictConsequence] using hDelC
  have hOpts :
      (verdictOptions s v).all CardOption.Valid = true ∧
      ((verdictOptions s v).countP (·.isRecommended) == 1) = true ∧
      (verdictOptions s v).any (·.isSmallest) = true ∧
      (verdictOptions s v).any (·.isDecline) = true := by
    cases v with
    | continue_sampling => simp [GateVerdict.isDecisive] at hDec
    | decisive_promote =>
      have hp1 : isNonEmpty "promote" = true := by decide
      have hp2 : isNonEmpty "replaces off-path" = true := by decide
      have hp3 : isNonEmpty "decline_and_park" = true := by decide
      have hp4 : isNonEmpty "Keep in shadow and park" = true := by decide
      have hp5 : isNonEmpty "no change" = true := by decide
      simp [verdictOptions, CardOption.Valid, hPromA, hp1, hp2, hp3, hp4, hp5]
    | decisive_delete | futile_zero_disagreement | futile_uncollected =>
      have hd1 : isNonEmpty "delete_shadow" = true := by decide
      have hd2 : isNonEmpty "removes shadow path" = true := by decide
      have hd3 : isNonEmpty "decline_and_park" = true := by decide
      have hd4 : isNonEmpty "Keep in shadow and park" = true := by decide
      have hd5 : isNonEmpty "no change" = true := by decide
      simp [verdictOptions, CardOption.Valid, hDelA, hd1, hd2, hd3, hd4, hd5]
  let card : DecisionCard :=
    { decisionId := decisionId
    , stage := .proposed
    , question := verdictQuestion s v
    , whyYours := s.whyYoursReason
    , whyYoursText := whyText
    , worstConsequence := verdictConsequence s v
    , options := verdictOptions s v
    , silenceRule := { silenceDefault := floors.silenceDefault, reminderSchedule := nonEmptyOr floors.reminderSchedule "owner-cadence" }
    , controls := { allowAcceptAsProposed := true, allowChooseOther := true, allowSayNo := true, allowLineActions := false }
    , evidence := ev }
  have hCardValid : card.Valid = true := by
    change (isNonEmpty decisionId && isNonEmpty (verdictQuestion s v) && isNonEmpty whyText &&
      isNonEmpty (verdictConsequence s v) && isNonEmpty (nonEmptyOr floors.reminderSchedule "owner-cadence") &&
      !ev.isEmpty && ev.all isNonEmpty && (verdictOptions s v).all CardOption.Valid &&
      ((verdictOptions s v).countP (·.isRecommended) == 1) && (verdictOptions s v).any (·.isSmallest) &&
      (verdictOptions s v).any (·.isDecline)) = true
    rw [hDecId, hQ, hWhy, hW, hSched, hEv1, hEv2, hOpts.1, hOpts.2.1, hOpts.2.2.1, hOpts.2.2.2]
    rfl
  have hNotDec : (!v.isDecisive) = false := by simp [hDec]
  refine ⟨card, ?_, hCardValid⟩
  change (if !v.isDecisive then none else mkCard? decisionId .proposed (verdictQuestion s v) s.whyYoursReason
    whyText (verdictConsequence s v) (verdictOptions s v)
    { silenceDefault := floors.silenceDefault, reminderSchedule := nonEmptyOr floors.reminderSchedule "owner-cadence" }
    { allowAcceptAsProposed := true, allowChooseOther := true, allowSayNo := true, allowLineActions := false }
    ev) = some card
  rw [hNotDec]
  change mkCard? decisionId .proposed (verdictQuestion s v) s.whyYoursReason
    whyText (verdictConsequence s v) (verdictOptions s v)
    { silenceDefault := floors.silenceDefault, reminderSchedule := nonEmptyOr floors.reminderSchedule "owner-cadence" }
    { allowAcceptAsProposed := true, allowChooseOther := true, allowSayNo := true, allowLineActions := false }
    ev = some card
  change (if card.Valid then some card else none) = some card
  rw [hCardValid]
  rfl

/-- **Decisive verdict raises a valid 7-part card and valid self-addressed trigger**:
when `v.isDecisive = true` and `s.Valid = true` and `selfId` is non-empty, `buildShadowCard?`
returns `some card` with `card.Valid = true`, and `buildTrigger?` returns `some msg` with
`msg.address.valid = true` and `msg.address.to = some selfId` and `msg.address.replyTo = none`. -/
theorem decisive_raises_card (selfId : String) (s : ShadowGateSpec) (floors : GateFloors)
    (m : GateMetrics) (v : GateVerdict)
    (hDec : v.isDecisive = true)
    (hSpec : s.Valid = true)
    (hSelf : isNonEmpty selfId = true) :
    ∃ card msg,
      buildShadowCard? s floors m v = some card ∧
      card.Valid = true ∧
      buildTrigger? selfId s floors m v = some msg ∧
      msg.card = card ∧
      msg.address.valid = true ∧
      msg.address.to = some selfId ∧
      msg.address.replyTo = none := by
  obtain ⟨card, hCardEq, hCardValid⟩ := buildShadowCard_valid_of_decisive s floors m v hDec hSpec
  refine ⟨card, {
      address := { to := some selfId, thread := some ("shadow-gate:" ++ s.gateId) }
      triggerKind := s.triggerKind
      gateId := s.gateId
      verdict := v
      idempotencyKey := "shadow-gate:" ++ s.gateId ++ ":" ++ v.toName ++ ":" ++ toString m.totalSamples
      card := card
    }, hCardEq, hCardValid, ?_, rfl, ?_, rfl, rfl⟩
  · simp [buildTrigger?, hSelf, hCardEq]
  · simp [Addressing.valid]

/-! ## Non-vacuity witnesses -/

private def sampleSpec : ShadowGateSpec :=
  { gateId := "judge-progress"
  , triggerKind := "judgeShadowDecisive"
  , recordTypes := "round + end"
  , promoteAction := "Promote shadow decisionOf"
  , deleteAction := "Delete JudgeShadow"
  , promoteConsequence := "Shadow becomes primary; off-path keys deleted."
  , deleteConsequence := "Shadow path removed; baseline judge unchanged." }

private def sampleFloors : GateFloors :=
  { minSamples := 20, minCyclesForUncollected := 5, silenceDefault := .wait, reminderSchedule := "owner-cadence" }

private def samplePromoteMetrics : GateMetrics :=
  { totalSamples := 25, disagreements := 4, shadowRecords := 25, enabledCycles := 5
  , safetyViolations := 0, qualityMet := true, underperforms := false
  , baselineSummary := "wrong=2, right=18", shadowSummary := "wrong=1, right=20"
  , evidenceRefs := ["ev-round-1", "ev-end-25"] }

private def sampleZeroDisMetrics : GateMetrics :=
  { samplePromoteMetrics with disagreements := 0 }

private def sampleUncollectedMetrics : GateMetrics :=
  { totalSamples := 0, disagreements := 0, shadowRecords := 0, enabledCycles := 5
  , safetyViolations := 0, qualityMet := false, underperforms := false
  , baselineSummary := "wrong=0, right=5", shadowSummary := "records=0"
  , evidenceRefs := ["ev-cycle-5"] }

private def sampleContinueMetrics : GateMetrics :=
  { samplePromoteMetrics with totalSamples := 5, shadowRecords := 5, enabledCycles := 2 }

/-- Witness for `silence_never_approves` and `zero_floor_refused`. -/
example :
    sampleFloors.silenceDefault.toOutcome ≠ .accept ∧
    evaluateGate { sampleFloors with minSamples := 0 } samplePromoteMetrics = .error .zeroFloor ∧
    evaluateGate { sampleFloors with minCyclesForUncollected := 0 } samplePromoteMetrics = .error .zeroFloor := by
  refine ⟨by decide, rfl, rfl⟩

/-- Witness for `futile_uncollected_detected` and `futile_zero_disagreement_detected`. -/
example :
    evaluateGate sampleFloors sampleUncollectedMetrics = .ok .futile_uncollected ∧
    evaluateGate sampleFloors sampleZeroDisMetrics = .ok .futile_zero_disagreement ∧
    evaluateGate sampleFloors samplePromoteMetrics = .ok .decisive_promote ∧
    evaluateGate sampleFloors sampleContinueMetrics = .ok .continue_sampling := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Witness for `decisive_raises_card` and `continue_raises_no_card`. -/
example :
    (buildShadowCard? sampleSpec sampleFloors samplePromoteMetrics .decisive_promote).isSome = true ∧
    (buildTrigger? "steward:proj" sampleSpec sampleFloors samplePromoteMetrics .decisive_promote).isSome = true ∧
    (buildTrigger? "steward:proj" sampleSpec sampleFloors sampleUncollectedMetrics .futile_uncollected).isSome = true ∧
    buildShadowCard? sampleSpec sampleFloors sampleContinueMetrics .continue_sampling = none ∧
    buildTrigger? "steward:proj" sampleSpec sampleFloors sampleContinueMetrics .continue_sampling = none := by
  decide +kernel

/-! ## Delivery orchestration theorems & non-vacuity witnesses -/

/-- `sendTriggerVars` binds `q`, `id`, `body`, `delay` in order with `msg.idempotencyKey` and `msg.toJson.compress`. -/
theorem sendTriggerVars_keys (targetQueue : String) (msg : SelfTriggerMessage) (delay : Nat) :
    sendTriggerVars targetQueue msg delay =
      [ ("q", targetQueue)
      , ("id", msg.idempotencyKey)
      , ("body", msg.toJson.compress)
      , ("delay", toString delay)
      ] := rfl

/-- `sendTriggerOptM` skips without invoking SQL whenever `msg? = none`. -/
theorem sendTriggerOptM_none_no_sql (targetQueue : String) (delay : Nat) :
    (sendTriggerOptM (m := StateM (List String))
      (fun sql _ => do modify (· ++ [sql]); pure (.ok "")) targetQueue none delay).run [] =
    (.ok .skipped, []) := by
  simp [sendTriggerOptM, pure, StateT.pure, StateT.run]

/-- `sendTriggerM` propagates SQL runner errors without decoding. -/
theorem sendTriggerM_sql_error (targetQueue : String) (msg : SelfTriggerMessage) (delay : Nat)
    (e : QueueCli.Err) :
    sendTriggerM (m := Id) (fun _ _ => (.error e : Id (Except QueueCli.Err String))) targetQueue msg delay =
    .error e := rfl

/-- `sendTriggerM` maps empty `lung.send` output (`NULL`) to `.deduplicated` and numeric output to `.enqueued`
    whenever `QueueCli.readMsg out = .ok (some msgId)`. -/
theorem sendTriggerM_dedup_and_enqueued (targetQueue : String) (msg : SelfTriggerMessage) (delay : Nat)
    (out : String) (msgId : Nat) (hread : QueueCli.readMsg out = .ok (some msgId)) :
    sendTriggerM (m := Id) (fun _ _ => (.ok "" : Id (Except QueueCli.Err String))) targetQueue msg delay =
      .ok .deduplicated ∧
    sendTriggerM (m := Id) (fun _ _ => (.ok out : Id (Except QueueCli.Err String))) targetQueue msg delay =
      .ok (.enqueued msgId) := by
  refine ⟨rfl, ?_⟩
  simp [sendTriggerM, bind, pure, hread, deliveryOfOpt, Except.mapError]

/-- `evaluateAndSendM` never invokes SQL when `evaluateGate` refuses (e.g., zero floors). -/
theorem evaluateAndSendM_refusal_no_sql (targetQueue selfIdentity : String)
    (gateSpec : ShadowGateSpec) (floors : GateFloors) (metrics : GateMetrics) (delay : Nat)
    (r : Refusal) (href : evaluateGate floors metrics = .error r) :
    (evaluateAndSendM (m := StateM (List String))
      (fun sql _ => do modify (· ++ [sql]); pure (.ok ""))
      targetQueue selfIdentity gateSpec floors metrics delay).run [] =
    (.ok (.error r), []) := by
  simp [evaluateAndSendM, href, pure, StateT.pure, StateT.run]

/-- `evaluateAndSendM` never invokes SQL when the verdict is `.continue_sampling`. -/
theorem evaluateAndSendM_continue_no_sql (targetQueue selfIdentity : String)
    (gateSpec : ShadowGateSpec) (floors : GateFloors) (metrics : GateMetrics) (delay : Nat)
    (hcont : evaluateGate floors metrics = .ok .continue_sampling) :
    (evaluateAndSendM (m := StateM (List String))
      (fun sql _ => do modify (· ++ [sql]); pure (.ok ""))
      targetQueue selfIdentity gateSpec floors metrics delay).run [] =
    (.ok (.ok (.continue_sampling, .skipped)), []) := by
  simp [evaluateAndSendM, hcont, buildTrigger?, buildShadowCard?, GateVerdict.isDecisive,
    sendTriggerOptM, bind, StateT.bind, pure, StateT.pure, StateT.run]

/-- Witness: `evaluateAndSendM` skips SQL on zero floor and `continue_sampling`, and executes
    `enqueueSelfTriggerSql` once on a decisive verdict. -/
example :
    let rZero : Except QueueCli.Err (Except Refusal (GateVerdict × DeliveryResult)) × List String :=
      (evaluateAndSendM (m := StateM (List String))
        (fun sql _ => do modify (· ++ [sql]); pure (.ok "77"))
        "inbox_steward_proj" "steward:proj" sampleSpec { sampleFloors with minSamples := 0 } samplePromoteMetrics 0).run []
    let rCont : Except QueueCli.Err (Except Refusal (GateVerdict × DeliveryResult)) × List String :=
      (evaluateAndSendM (m := StateM (List String))
        (fun sql _ => do modify (· ++ [sql]); pure (.ok "77"))
        "inbox_steward_proj" "steward:proj" sampleSpec sampleFloors sampleContinueMetrics 0).run []
    let rDec : Except QueueCli.Err (Except Refusal (GateVerdict × DeliveryResult)) × List String :=
      (evaluateAndSendM (m := StateM (List String))
        (fun sql _ => do modify (· ++ [sql]); pure (.ok "77"))
        "inbox_steward_proj" "steward:proj" sampleSpec sampleFloors samplePromoteMetrics 0).run []
    (match rZero.1 with | .ok (.error .zeroFloor) => true | _ => false) = true ∧
    rZero.2 = [] ∧
    (match rCont.1 with | .ok (.ok (.continue_sampling, .skipped)) => true | _ => false) = true ∧
    rCont.2 = [] ∧
    (match rDec.1 with | .ok (.ok (.decisive_promote, .enqueued 77)) => true | _ => false) = true ∧
    rDec.2 = [enqueueSelfTriggerSql] := by
  native_decide

end LungSpec.ShadowGate
