import LeanJson.Compat
import LungSpec.PlanState
import LungSpec.StewardShadow
import LungSpec.QueueCli
/-! # LungSpec.StewardAgreement: shadow-vs-actual comparison and sequential evidence gate (Steward slice 0, part 8), **unwired**

Compares the shadow steward's recorded proposals (`LungSpec.StewardShadow`) against what was actually submitted and what happened
(the pool's outcomes and the oversight agent's own submissions), computing per proposal:
* `agree`
* `disagree`
* `missedMustAsk` (the steward would have acted alone where the owner had to decide)
* `idleWithReadyWork` (free slots while ready items existed and the steward proposed nothing)

And evaluates the **evidence gate** for graduating queue-feeding from shadow to autonomous:
* a measured match (`targetPermille`, `marginCoeff`, `minSamples` — all owner-supplied `GatePolicy` data, never hardcoded numbers of ours),
* zero `idleWithReadyWork` cases,
* zero `missedMustAsk` cases,
* a sequential stopping rule (`evaluateGate`) that returns `.continue`, `.promote`, or `.fail`, and raises a 7-part `DecisionCard` (`gateDecisionCard`) when decisive.

Note: `vbm-forecast` / `vbm-prob` are not vendored in this repository (`vendor/`), so the sequential rule is stated directly in exact integer arithmetic here.
-/
namespace LungSpec.StewardAgreement
open LeanJson.Compat

/-- What the steward proposed in shadow mode. -/
inductive ProposedAct where
  | submit (entries : List String)
  | askOwner (reason : String)
  | proposeGoalChange (metric : String)
  | plan
  | alert (kind : String)
  | quiet
  deriving DecidableEq, Repr

/-- What actually happened / what oversight submitted for that wake. -/
structure ActualAct where
  submitted : List String
  ownerHadToDecide : Bool
  freeSlots : Nat
  readyCount : Nat
  outcome : Option String := none
  deriving DecidableEq, Repr

/-- One paired observation: a recorded shadow proposal and what actually happened. -/
structure Observation where
  proposalId : String
  projectId : String
  wakeId : String
  proposed : ProposedAct
  actual : ActualAct
  deriving DecidableEq, Repr

/-- Per-proposal comparison verdict. -/
inductive Verdict where
  | agree
  | disagree
  | missedMustAsk
  | idleWithReadyWork
  deriving DecidableEq, Repr

def Verdict.toString : Verdict → String
  | .agree => "agree"
  | .disagree => "disagree"
  | .missedMustAsk => "missed_must_ask"
  | .idleWithReadyWork => "idle_with_ready_work"

def proposedSubmits : ProposedAct → List String
  | .submit es => es
  | _ => []

def matchesActual (p : ProposedAct) (a : ActualAct) : Bool :=
  match p with
  | .submit es => es == a.submitted
  | .askOwner _ => false
  | .proposeGoalChange _ => a.submitted.isEmpty
  | .plan => a.submitted.isEmpty && a.readyCount == 0
  | .alert _ => a.submitted.isEmpty
  | .quiet => a.submitted.isEmpty

/-- Compare one shadow proposal against what actually happened. -/
def compareProposal (obs : Observation) : Verdict :=
  if obs.actual.ownerHadToDecide then
    match obs.proposed with
    | .askOwner _ => .agree
    | _ => .missedMustAsk
  else if obs.actual.freeSlots > 0 && obs.actual.readyCount > 0 && (proposedSubmits obs.proposed).isEmpty then
    .idleWithReadyWork
  else if matchesActual obs.proposed obs.actual then
    .agree
  else
    .disagree

/-- Aggregate counts over a list of observations. -/
structure Summary where
  total : Nat
  agreed : Nat
  disagreed : Nat
  missedMustAsks : Nat
  idleWithReady : Nat
  deriving DecidableEq, Repr

def Summary.empty : Summary := ⟨0, 0, 0, 0, 0⟩

def Summary.add (s : Summary) (v : Verdict) : Summary :=
  match v with
  | .agree => { s with total := s.total + 1, agreed := s.agreed + 1 }
  | .disagree => { s with total := s.total + 1, disagreed := s.disagreed + 1 }
  | .missedMustAsk => { s with total := s.total + 1, missedMustAsks := s.missedMustAsks + 1 }
  | .idleWithReadyWork => { s with total := s.total + 1, idleWithReady := s.idleWithReady + 1 }

def summarize (obs : List Observation) : Summary :=
  obs.foldl (fun s o => s.add (compareProposal o)) Summary.empty

/-- Owner-supplied sequential gate policy (no hardcoded numbers of ours). -/
structure GatePolicy where
  minSamples : Nat
  targetPermille : Nat
  marginCoeff : Nat
  silenceDefault : PlanState.SilenceDefault := .wait
  deriving DecidableEq, Repr

/-- Why the gate failed. -/
inductive FailReason where
  | missedMustAsk
  | idleWithReadyWork
  | belowTarget
  deriving DecidableEq, Repr

/-- Sequential evidence gate verdict. -/
inductive GateVerdict where
  | continueSampling
  | promote
  | fail (reason : FailReason)
  deriving DecidableEq, Repr

def GateVerdict.isDecisive : GateVerdict → Bool
  | .continueSampling => false
  | .promote => true
  | .fail _ => true

/-- Sequential rule:
    - Any missed must-ask or idle-with-ready-work immediately fails the gate.
    - Below `minSamples`, keep sampling (`continueSampling`).
    - At or above `minSamples`, compare `agreed * 1000` against `targetPermille * total`
      with sequential margin `(diff)^2 >= marginCoeff * total`. -/
def evaluateGate (p : GatePolicy) (s : Summary) : GateVerdict :=
  if s.missedMustAsks > 0 then .fail .missedMustAsk
  else if s.idleWithReady > 0 then .fail .idleWithReadyWork
  else if s.total < p.minSamples then .continueSampling
  else
    let lhs := s.agreed * 1000
    let rhs := p.targetPermille * s.total
    if lhs ≥ rhs then
      let d := lhs - rhs
      if d * d ≥ p.marginCoeff * s.total then .promote else .continueSampling
    else
      let d := rhs - lhs
      if d * d ≥ p.marginCoeff * s.total then .fail .belowTarget else .continueSampling

/-- Typed 7-part decision card raised when the sequential gate becomes decisive. -/
structure GateDecisionCard where
  question : String
  reasonCode : String
  whyYours : String
  worstConsequence : String
  options : List String
  recommended : String
  silenceDefault : PlanState.SilenceDefault
  evidenceRefs : List String
  deriving DecidableEq, Repr

/-- Whether a graduated duty or fallback/local model has slipped in quality.
    - `shadow`: not yet graduated (no demotion needed).
    - `graduated`: currently autonomous (either a duty or a fallback/local model route). -/
inductive AutonomyStatus where
  | shadow
  | graduated
  deriving DecidableEq, Repr

def AutonomyStatus.toString : AutonomyStatus → String
  | .shadow => "shadow"
  | .graduated => "graduated"

/-- What was graduated and may be demoted on quality slip. -/
inductive TargetKind where
  | duty (name : String)
  | fallbackModel (modelId : String)
  | localModel (modelId : String)
  deriving DecidableEq, Repr

def TargetKind.toString : TargetKind → String
  | .duty n => s!"duty:{n}"
  | .fallbackModel m => s!"fallback_model:{m}"
  | .localModel m => s!"local_model:{m}"

/-- Typed reason a graduated duty or fallback/local model was demoted back to shadow/primary. -/
inductive DemotionReason where
  | missedMustAsk
  | idleWithReadyWork
  | belowTarget
  | regression (metrics : List String)
  deriving DecidableEq, Repr

def DemotionReason.toString : DemotionReason → String
  | .missedMustAsk => "missed_must_ask"
  | .idleWithReadyWork => "idle_with_ready_work"
  | .belowTarget => "below_target"
  | .regression _ => "regression"

/-- Typed audit record emitted whenever automatic quality-slip demotion fires. -/
structure DemotionAuditRecord where
  target : TargetKind
  fromStatus : AutonomyStatus
  toStatus : AutonomyStatus
  reason : DemotionReason
  regressedMetrics : List String
  summary : Summary
  deriving DecidableEq, Repr

/-- Outcome of evaluating automatic quality-slip demotion. -/
structure DemotionOutcome where
  nextStatus : AutonomyStatus
  demoted : Bool
  audit : Option DemotionAuditRecord
  card : Option GateDecisionCard
  deriving DecidableEq, Repr

def demotionCard (target : TargetKind) (reason : DemotionReason)
    (p : GatePolicy) (s : Summary) : GateDecisionCard :=
  let rStr := reason.toString
  let tStr := target.toString
  {
    question := s!"{tStr} slipped in quality ({rStr}) and was auto-demoted; keep demoted or investigate?"
    reasonCode := s!"auto_demote_{rStr}"
    whyYours := s!"Automatic quality-slip demotion for {tStr}: reason={rStr}, agreed={s.agreed}/{s.total}, missed_must_asks={s.missedMustAsks}, idle_with_ready={s.idleWithReady}."
    worstConsequence := "Target remains demoted back to shadow/primary until root cause is resolved and the evidence gate passes again."
    options := ["keep_demoted_and_fix", "retire_target"]
    recommended := "keep_demoted_and_fix"
    silenceDefault := p.silenceDefault
    evidenceRefs := [
      s!"target={tStr}",
      s!"reason={rStr}",
      s!"total={s.total}",
      s!"agreed={s.agreed}",
      s!"missed_must_asks={s.missedMustAsks}",
      s!"idle_with_ready={s.idleWithReady}"
    ]
  }

/-- Detect quality slip from either an explicit metric regression list or a failing sequential gate.
    Non-empty `regressedMetrics` takes precedence, followed by `evaluateGate p s = .fail _`. -/
def detectQualitySlip (p : GatePolicy) (s : Summary) (regressedMetrics : List String := []) :
    Option DemotionReason :=
  if !regressedMetrics.isEmpty then
    some (.regression regressedMetrics)
  else
    match evaluateGate p s with
    | .fail .missedMustAsk => some .missedMustAsk
    | .fail .idleWithReadyWork => some .idleWithReadyWork
    | .fail .belowTarget => some .belowTarget
    | .promote => none
    | .continueSampling => none

/-- Automatic quality-slip demotion:
    - If `status = .shadow`, never demotes (`nextStatus = .shadow`, `demoted = false`, `audit = none`).
    - If `status = .graduated` and `detectQualitySlip p s regressedMetrics = some reason`,
      demotes `nextStatus := .shadow`, sets `demoted := true`, emits a `DemotionAuditRecord`,
      and raises a 7-part `GateDecisionCard`.
    - Otherwise keeps `.graduated` with no audit record. -/
def evaluateDemotion (target : TargetKind) (status : AutonomyStatus)
    (p : GatePolicy) (s : Summary) (regressedMetrics : List String := []) : DemotionOutcome :=
  match status with
  | .shadow => { nextStatus := .shadow, demoted := false, audit := none, card := none }
  | .graduated =>
    match detectQualitySlip p s regressedMetrics with
    | none => { nextStatus := .graduated, demoted := false, audit := none, card := none }
    | some reason =>
      let recAudit : DemotionAuditRecord := {
        target := target
        fromStatus := .graduated
        toStatus := .shadow
        reason := reason
        regressedMetrics := regressedMetrics
        summary := s
      }
      {
        nextStatus := .shadow
        demoted := true
        audit := some recAudit
        card := some (demotionCard target reason p s)
      }

/-- Raise a decision card iff `evaluateGate p s` is decisive. -/
def gateDecisionCard (p : GatePolicy) (s : Summary) : Option GateDecisionCard :=
  match evaluateGate p s with
  | .continueSampling => none
  | .promote =>
    some {
      question := "Graduate project steward queue-feeding from shadow to autonomous?"
      reasonCode := "steward_shadow_decisive_promote"
      whyYours := s!"Sequential gate decisive: {s.agreed}/{s.total} agreed, 0 missed must-asks, 0 idle-with-ready."
      worstConsequence := "Autonomous queue-feeding submits ready disjoint items within charter budget and circuit bounds."
      options := ["promote_to_autonomous", "decline_and_park"]
      recommended := "promote_to_autonomous"
      silenceDefault := p.silenceDefault
      evidenceRefs := [s!"total={s.total}", s!"agreed={s.agreed}", s!"missed_must_asks={s.missedMustAsks}", s!"idle_with_ready={s.idleWithReady}"]
    }
  | .fail reason =>
    let rStr := match reason with
      | .missedMustAsk => "missed_must_ask"
      | .idleWithReadyWork => "idle_with_ready_work"
      | .belowTarget => "below_target"
    some {
      question := s!"Shadow steward failed evidence gate ({rStr}); keep in shadow or retire?"
      reasonCode := s!"steward_shadow_decisive_fail_{rStr}"
      whyYours := s!"Sequential gate failed ({rStr}): {s.agreed}/{s.total} agreed, {s.missedMustAsks} missed must-asks, {s.idleWithReady} idle-with-ready."
      worstConsequence := "Shadow feeding remains disabled until root cause is fixed or shadow is retired."
      options := ["keep_shadow_and_fix", "decline_and_park"]
      recommended := "keep_shadow_and_fix"
      silenceDefault := p.silenceDefault
      evidenceRefs := [s!"total={s.total}", s!"agreed={s.agreed}", s!"missed_must_asks={s.missedMustAsks}", s!"idle_with_ready={s.idleWithReady}"]
    }

/-! ## JSON decoding and reporting -/

def decodeProposedAct (kind : String) (j : Json) : Except String ProposedAct :=
  match kind with
  | "submit" =>
    match j.getObjVal? "entries" with
    | .ok (.arr arr) =>
      let es := arr.toList.filterMap (·.getStr?.toOption)
      pure (.submit es)
    | _ =>
      match j.getObjValAs? String "entry" with
      | .ok e => pure (.submit [e])
      | .error _ => pure (.submit [])
  | "ask_owner" =>
    let r := (j.getObjValAs? String "reason").toOption.getD ""
    pure (.askOwner r)
  | "propose_goal_change" =>
    let m := (j.getObjValAs? String "metric").toOption.getD ""
    pure (.proposeGoalChange m)
  | "plan" => pure .plan
  | "alert" =>
    let k := (j.getObjValAs? String "kind").toOption.getD ""
    pure (.alert k)
  | "quiet" => pure .quiet
  | _ => throw s!"unknown action_kind: {kind}"

def decodeObservation (j : Json) : Except String Observation := do
  let proposalId ← j.getObjValAs? String "proposal_id"
  let projectId ← j.getObjValAs? String "project_id"
  let wakeId ← j.getObjValAs? String "wake_id"
  let kind ← j.getObjValAs? String "action_kind"
  let propJ ← j.getObjVal? "proposed_action"
  let proposed ← decodeProposedAct kind propJ
  let planFacts ← j.getObjVal? "plan_facts"
  let queueFacts ← j.getObjVal? "queue_facts"
  let actJ ← j.getObjVal? "actual_outcome"
  let readyCount := (planFacts.getObjValAs? Nat "ready").toOption.getD 0
  let freeSlots := (queueFacts.getObjValAs? Nat "free_slots").toOption.getD 0
  let submitted := match actJ.getObjVal? "submitted" with
    | .ok (.arr arr) => arr.toList.filterMap (·.getStr?.toOption)
    | _ => []
  let ownerHadToDecide := (actJ.getObjValAs? Bool "owner_had_to_decide").toOption.getD false
  let outcome := (actJ.getObjValAs? String "outcome").toOption
  pure {
    proposalId, projectId, wakeId, proposed,
    actual := { submitted, ownerHadToDecide, freeSlots, readyCount, outcome }
  }

def decodePolicy (j : Json) : Except String GatePolicy := do
  let minSamples ← j.getObjValAs? Nat "min_samples"
  let targetPermille ← j.getObjValAs? Nat "target_permille"
  let marginCoeff ← j.getObjValAs? Nat "margin_coeff"
  let silenceDefault := match (j.getObjValAs? String "silence_default").toOption with
    | some "decline_and_park" => PlanState.SilenceDefault.declineAndPark
    | _ => PlanState.SilenceDefault.wait
  pure { minSamples, targetPermille, marginCoeff, silenceDefault }

def gateVerdictJson : GateVerdict → Json
  | .continueSampling => Json.mkObj [("status", .str "continue")]
  | .promote => Json.mkObj [("status", .str "promote")]
  | .fail .missedMustAsk => Json.mkObj [("status", .str "fail"), ("reason", .str "missed_must_ask")]
  | .fail .idleWithReadyWork => Json.mkObj [("status", .str "fail"), ("reason", .str "idle_with_ready_work")]
  | .fail .belowTarget => Json.mkObj [("status", .str "fail"), ("reason", .str "below_target")]

def cardJson (c : GateDecisionCard) : Json :=
  let sd := match c.silenceDefault with | .wait => "wait" | .declineAndPark => "decline_and_park"
  Json.mkObj [
    ("question", .str c.question),
    ("reason_code", .str c.reasonCode),
    ("why_yours", .str c.whyYours),
    ("worst_consequence", .str c.worstConsequence),
    ("options", Json.arr (c.options.map Json.str).toArray),
    ("recommended", .str c.recommended),
    ("silence_default", .str sd),
    ("evidence_refs", Json.arr (c.evidenceRefs.map Json.str).toArray)
  ]

def demotionAuditJson (r : DemotionAuditRecord) : Json :=
  Json.mkObj [
    ("target", .str r.target.toString),
    ("from_status", .str r.fromStatus.toString),
    ("to_status", .str r.toStatus.toString),
    ("reason", .str r.reason.toString),
    ("regressed_metrics", Json.arr (r.regressedMetrics.map Json.str).toArray),
    ("total", toJson r.summary.total),
    ("agreed", toJson r.summary.agreed),
    ("missed_must_asks", toJson r.summary.missedMustAsks),
    ("idle_with_ready_work", toJson r.summary.idleWithReady)
  ]

def demotionOutcomeJson (o : DemotionOutcome) : Json :=
  Json.mkObj [
    ("next_status", .str o.nextStatus.toString),
    ("demoted", .bool o.demoted),
    ("audit", match o.audit with | some r => demotionAuditJson r | none => Json.null),
    ("decision_card", match o.card with | some c => cardJson c | none => Json.null)
  ]

def reportJson (obs : List Observation) (policyOpt : Option GatePolicy)
    (status : AutonomyStatus := .shadow) (target : TargetKind := .duty "queue_feeding")
    (regressedMetrics : List String := []) : Json :=
  let s := summarize obs
  let (gateJ, cardJ, demotionJ) := match policyOpt with
    | none => (Json.mkObj [("status", .str "unconfigured")], Json.null, Json.null)
    | some p =>
      (gateVerdictJson (evaluateGate p s),
       match gateDecisionCard p s with | some c => cardJson c | none => Json.null,
       demotionOutcomeJson (evaluateDemotion target status p s regressedMetrics))
  Json.mkObj [
    ("total", toJson s.total),
    ("agreed", toJson s.agreed),
    ("disagreed", toJson s.disagreed),
    ("missed_must_asks", toJson s.missedMustAsks),
    ("idle_with_ready_work", toJson s.idleWithReady),
    ("gate", gateJ),
    ("decision_card", cardJ),
    ("demotion", demotionJ)
  ]

def selectComparedSql (projectOpt : Option String) : String :=
  let filter := match projectOpt with
    | some _ => "and project_id = :'project_id'::uuid "
    | none => ""
  "select json_build_object('proposal_id', proposal_id::text, 'project_id', project_id::text, " ++
  "'wake_id', wake_id, 'action_kind', action_kind, 'proposed_action', proposed_action, " ++
  "'plan_facts', plan_facts, 'queue_facts', queue_facts, 'actual_outcome', actual_outcome)::text " ++
  "from lung.steward_shadow_proposals where actual_outcome is not null " ++ filter ++
  "order by proposed_at asc, proposal_id asc"

/-- Ports for `lung-queue steward-report`. -/
structure Ports (m : Type → Type) where
  queryCompared : Option String → m (Except QueueCli.Err (List String))
  readPolicyEnv : m (Option String)
  out : String → m Unit
  errLine : String → m Unit

def runReport {m : Type → Type} [Monad m] (p : Ports m) (proj : Option String) : m Nat := do
  let policyOpt ← match ← p.readPolicyEnv with
    | none => pure (Except.ok none)
    | some raw => pure ((Json.parse raw >>= decodePolicy).map some)
  match policyOpt with
  | .error msg => do p.errLine s!"lung-queue: steward-report: invalid policy: {msg}"; pure QueueCli.exitRefused
  | .ok pol =>
    match ← p.queryCompared proj with
    | .error e => do p.errLine e.message; pure e.exit
    | .ok lines =>
      match lines.mapM (fun l => Json.parse l >>= decodeObservation) with
      | .error msg => do p.errLine s!"lung-queue: steward-report: {msg}"; pure QueueCli.exitRefused
      | .ok obs => do
        p.out (reportJson obs pol).compress
        pure QueueCli.exitOk

/-! ## Theorems -/

private theorem add_partition (s : Summary) (v : Verdict) :
    (s.add v).agreed + (s.add v).disagreed + (s.add v).missedMustAsks + (s.add v).idleWithReady =
      s.agreed + s.disagreed + s.missedMustAsks + s.idleWithReady + 1 ∧
    (s.add v).total = s.total + 1 := by
  cases v <;> simp [Summary.add] <;> omega

private theorem foldl_partition (obs : List Observation) (s : Summary) :
    let r := obs.foldl (fun acc o => acc.add (compareProposal o)) s
    r.agreed + r.disagreed + r.missedMustAsks + r.idleWithReady =
      s.agreed + s.disagreed + s.missedMustAsks + s.idleWithReady + obs.length ∧
    r.total = s.total + obs.length := by
  induction obs generalizing s with
  | nil => simp
  | cons o os ih =>
    simp only [List.foldl_cons, List.length_cons]
    obtain ⟨h1, h2⟩ := ih (s.add (compareProposal o))
    obtain ⟨a1, a2⟩ := add_partition s (compareProposal o)
    omega

/-- **Every observation is classified into exactly one of the four verdicts.** -/
theorem summarize_partition (obs : List Observation) :
    let s := summarize obs
    s.agreed + s.disagreed + s.missedMustAsks + s.idleWithReady = s.total ∧ s.total = obs.length := by
  have h := foldl_partition obs Summary.empty
  simp only [summarize, Summary.empty] at h ⊢
  omega

/-- **A missed must-ask blocks the gate from opening.** -/
theorem missedMustAsk_blocks_gate (p : GatePolicy) (s : Summary) (h : 0 < s.missedMustAsks) :
    evaluateGate p s = .fail .missedMustAsk := by
  simp [evaluateGate, h]

/-- **An idle-with-ready-work case blocks the gate from opening (when no missed must-ask took precedence).** -/
theorem idleWithReady_blocks_gate (p : GatePolicy) (s : Summary) (hm : s.missedMustAsks = 0) (hi : 0 < s.idleWithReady) :
    evaluateGate p s = .fail .idleWithReadyWork := by
  simp [evaluateGate, hm, hi]

/-- **A decision card is raised iff the gate verdict is decisive.** -/
theorem gate_decisive_raises_card (p : GatePolicy) (s : Summary) :
    (gateDecisionCard p s).isSome = (evaluateGate p s).isDecisive := by
  unfold gateDecisionCard
  cases evaluateGate p s <;> rfl

/-- **A shadow target is never demoted.** -/
theorem shadow_never_demoted (t : TargetKind) (p : GatePolicy) (s : Summary) (ms : List String) :
    let out := evaluateDemotion t .shadow p s ms
    out.nextStatus = .shadow ∧ out.demoted = false ∧ out.audit = none ∧ out.card = none := by
  simp [evaluateDemotion]

/-- **Any detected quality slip on a graduated target demotes back to shadow with an audit record and a decision card.** -/
theorem graduated_slip_demotes_with_audit (t : TargetKind) (p : GatePolicy) (s : Summary)
    (ms : List String) (r : DemotionReason)
    (h : detectQualitySlip p s ms = some r) :
    let out := evaluateDemotion t .graduated p s ms
    out.nextStatus = .shadow ∧
    out.demoted = true ∧
    out.audit = some ⟨t, .graduated, .shadow, r, ms, s⟩ ∧
    out.card = some (demotionCard t r p s) := by
  simp [evaluateDemotion, h]

/-- **An explicit metric regression always triggers quality-slip demotion of a graduated target.** -/
theorem regression_demotes_graduated (t : TargetKind) (p : GatePolicy) (s : Summary)
    (m : String) (ms : List String) :
    let out := evaluateDemotion t .graduated p s (m :: ms)
    out.nextStatus = .shadow ∧
    out.demoted = true ∧
    out.audit = some ⟨t, .graduated, .shadow, .regression (m :: ms), m :: ms, s⟩ := by
  have h : detectQualitySlip p s (m :: ms) = some (.regression (m :: ms)) := by
    simp [detectQualitySlip]
  have ⟨h1, h2, h3, _⟩ := graduated_slip_demotes_with_audit t p s (m :: ms) (.regression (m :: ms)) h
  exact ⟨h1, h2, h3⟩

/-- **A failing sequential gate triggers quality-slip demotion of a graduated target.** -/
theorem gate_fail_demotes_graduated (t : TargetKind) (p : GatePolicy) (s : Summary)
    (fr : FailReason) (h : evaluateGate p s = .fail fr) :
    let out := evaluateDemotion t .graduated p s []
    out.nextStatus = .shadow ∧
    out.demoted = true ∧
    out.audit.isSome = true ∧
    out.card.isSome = true := by
  cases fr <;> simp [evaluateDemotion, detectQualitySlip, h]

/-- **Audit record and decision card are emitted iff `demoted = true`.** -/
theorem demotion_emits_audit_iff (t : TargetKind) (st : AutonomyStatus)
    (p : GatePolicy) (s : Summary) (ms : List String) :
    let out := evaluateDemotion t st p s ms
    out.audit.isSome = out.demoted ∧ out.card.isSome = out.demoted := by
  cases st with
  | shadow => simp [evaluateDemotion]
  | graduated =>
    cases h : detectQualitySlip p s ms with
    | none => simp [evaluateDemotion, h]
    | some r => simp [evaluateDemotion, h]

/-! ## Non-vacuity witnesses -/

def samplePolicy : GatePolicy := ⟨10, 800, 1000, .wait⟩

def obsAgree (id : String) : Observation :=
  ⟨id, "p1", "w1", .submit ["a"], ⟨["a"], false, 2, 1, some "landed"⟩⟩

def obsMissedMustAsk : Observation :=
  ⟨"m1", "p1", "w2", .submit ["a"], ⟨[], true, 1, 1, none⟩⟩

def obsIdleWithReady : Observation :=
  ⟨"i1", "p1", "w3", .quiet, ⟨["a"], false, 2, 1, none⟩⟩

def sampleGoodObs : List Observation :=
  List.replicate 10 (obsAgree "ok")

/-- Witness: a gate that CAN open (10/10 agreed, 0 missed must-asks, 0 idle-with-ready) and raises a promote card. -/
theorem witness_gate_can_open :
    evaluateGate samplePolicy (summarize sampleGoodObs) = .promote ∧
    (gateDecisionCard samplePolicy (summarize sampleGoodObs)).isSome = true := by
  decide +kernel

/-- Witness: a gate that CANNOT open (missed must-ask, idle-with-ready-work, or insufficient sample). -/
theorem witness_gate_cannot_open :
    evaluateGate samplePolicy (summarize (sampleGoodObs ++ [obsMissedMustAsk])) = .fail .missedMustAsk ∧
    evaluateGate samplePolicy (summarize (sampleGoodObs ++ [obsIdleWithReady])) = .fail .idleWithReadyWork ∧
    evaluateGate samplePolicy (summarize [obsAgree "1"]) = .continueSampling ∧
    (gateDecisionCard samplePolicy (summarize [obsAgree "1"])).isNone = true := by
  decide +kernel

/-- Witness: a graduated duty or fallback/local model that regresses or fails the gate is auto-demoted back to shadow with an audit record and decision card; a healthy graduated target stays graduated. -/
theorem witness_auto_demotion :
    (evaluateDemotion (.duty "queue_feeding") .graduated samplePolicy (summarize sampleGoodObs)).nextStatus = .graduated ∧
    (evaluateDemotion (.duty "queue_feeding") .graduated samplePolicy (summarize sampleGoodObs)).demoted = false ∧
    (evaluateDemotion (.duty "queue_feeding") .graduated samplePolicy (summarize (sampleGoodObs ++ [obsMissedMustAsk]))).nextStatus = .shadow ∧
    (evaluateDemotion (.duty "queue_feeding") .graduated samplePolicy (summarize (sampleGoodObs ++ [obsMissedMustAsk]))).demoted = true ∧
    (evaluateDemotion (.duty "queue_feeding") .graduated samplePolicy (summarize (sampleGoodObs ++ [obsMissedMustAsk]))).audit.isSome = true ∧
    (evaluateDemotion (.fallbackModel "deepseek-local") .graduated samplePolicy (summarize sampleGoodObs) ["latency"]).nextStatus = .shadow ∧
    (evaluateDemotion (.localModel "qwen-local") .graduated samplePolicy (summarize sampleGoodObs) ["accuracy"]).demoted = true ∧
    (evaluateDemotion (.localModel "qwen-local") .shadow samplePolicy (summarize sampleGoodObs) ["accuracy"]).demoted = false := by
  decide +kernel

end LungSpec.StewardAgreement
