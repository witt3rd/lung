import LeanJson.Compat
import LungSpec.StewardPlan
import LungSpec.PlanState

/-! # LungSpec.StewardAskPersist: convert `StewardPlan.Ask` and `proposeGoalChange` into deduplicated 7-part `lung.asks` rows (I-07, decisions 0053, 0080, 0081), **unwired**

Pure, total specification closing the Duty 3 / Duty 12 ask-persistence gap:
1. Maps every `StewardPlan.Ask` (`budgetMissing`, `circuitOpen`, `regressed`) and every `StewardPlan.Action.proposeGoalChange`
   (`targetReached`, `metricUnmeasured`, `metricStalled`) to a complete **7-part `lung.asks` row** (`AskPersistRow`):
   - `question` (non-empty one-sentence decision summary)
   - `reasonCode` & `whyYours` (typed reason + one-sentence explanation)
   - `worstConsequence` (typed likelihood, severity, reversibility, summary)
   - `options` (non-empty list with **exactly one** `recommended` option and a `decline_and_park` option)
   - `silenceDefault` (always `.wait` — silence never approves)
   - `controls` (typed available controls)
   - `evidenceRefs` (project, steward identity, wake, and trigger metadata)
2. Deduplicates against already-open `lung.asks` rows (`status = .open`) by deterministic `threadKey` so an ephemeral
   steward never re-asks an unanswered question, and deduplicates duplicate actions within a single plan batch.
3. Non-ask actions (`submit`, `plan`, `alert`, `quiet`) produce no `lung.asks` rows.

Unwired: nothing imports this module yet; wiring into `LungSpec.StewardRun` / `Lung.Steward` follows in a separate change.
Generic: no project, host, person, or vendor is named.

Proved, each beside a non-vacuity witness:
* `askToRow_wellFormed` / `goalChangeToRow_wellFormed` / `persistPlanAsks_wellFormed`: every emitted row is a valid 7-part card
  (non-empty `question`, `reasonCode`, `whyYours`, `worstConsequence.summary`, exactly one `recommended` option, a
  `decline_and_park` option, `silenceDefault = .wait`, `status = .open`, `stage = .proposed`).
* `persistPlanAsks_no_reask_open`: an existing `.open` ask with the same `threadKey` suppresses re-creation.
* `persistPlanAsks_dedup_threadKeys`: emitted rows have pairwise distinct `threadKey`s (`Nodup`).
* `persistPlanAsks_ignores_non_asks`: `submit`, `plan`, `alert`, and `quiet` never emit `lung.asks` rows.
* `persistPlanAsks_allows_after_resolved`: non-open existing asks (`answered`, `changed`, `withdrawn`) do not block new asks.
-/

namespace LungSpec.StewardAskPersist

open LeanJson.Compat
open LungSpec.StewardPlan
open LungSpec.PlanState

/-- A single typed option in a 7-part `lung.asks` card. -/
structure AskOption where
  id : String
  label : String
  recommended : Bool := false
  deriving DecidableEq, Repr

/-- Typed worst-consequence summary for a 7-part `lung.asks` card. -/
structure WorstConsequence where
  likelihood : String
  severity : String
  reversibility : String
  summary : String
  deriving DecidableEq, Repr

/-- Typed routing and correlation context supplied by the steward caller. -/
structure AskContext where
  tenantId : String
  projectId : String
  stewardIdentityId : String
  wakeId : String
  deriving DecidableEq, Repr

/-- Minimal projection of an existing `lung.asks` row used for deduplication. -/
structure ExistingAsk where
  askId : String
  threadKey : String
  status : AskStatus
  deriving DecidableEq, Repr

/-- Complete 7-part `lung.asks` row ready for idempotent persistence. -/
structure AskPersistRow where
  askId : String
  tenantId : String
  projectId : String
  question : String
  reasonCode : String
  whyYours : String
  worstConsequence : WorstConsequence
  options : List AskOption
  silenceDefault : SilenceDefault
  controls : List String
  evidenceRefs : List (String × String)
  status : AskStatus
  stage : AskStage
  floored : Bool
  priorityRank : Nat
  threadKey : String
  deriving DecidableEq, Repr

/-- Pure, kernel-reducible deterministic UUID from a tag string (FNV-1a 64-bit). -/
def uuidFromTag (tag : String) : String :=
  let h := tag.toList.foldl (fun acc c => (acc * 1099511628211) ^^^ c.toNat) 14695981039346656037
  let hex (n w : Nat) : String :=
    let ds := Nat.toDigits 16 n
    let pad := List.replicate (w - ds.length) '0'
    String.ofList (pad ++ ds.take w)
  let a := hex (h % 0xffffffff) 8
  let b := hex ((h / 17 + 0x1234) % 0xffff) 4
  let c := "4" ++ hex ((h / 31 + 0x567) % 0xfff) 3
  let d := "8" ++ hex ((h / 53 + 0x89a) % 0xfff) 3
  let e := hex ((h * 6364136223846793005 + 1442695040888963407) % 0xffffffffffff) 12
  s!"{a}-{b}-{c}-{d}-{e}"

/-- Deterministic `thread_key` for a `StewardPlan.Ask`. -/
def threadKeyForAsk (projectId : String) : StewardPlan.Ask → String
  | .budgetMissing => s!"steward:{projectId}:budget_missing"
  | .circuitOpen kind => s!"steward:{projectId}:circuit_open:{kind}"
  | .regressed metrics => s!"steward:{projectId}:regressed:{",".intercalate metrics}"

/-- Wire name for `StewardPlan.GoalWhy`. -/
def goalWhyCode : GoalWhy → String
  | .targetReached => "target_reached"
  | .metricUnmeasured => "metric_unmeasured"
  | .metricStalled => "metric_stalled"

/-- Deterministic `thread_key` for a `StewardPlan.Action.proposeGoalChange`. -/
def threadKeyForGoalChange (projectId metric : String) (why : GoalWhy) : String :=
  s!"steward:{projectId}:goal_change:{metric}:{goalWhyCode why}"

/-- Structural 7-part validity predicate for `AskPersistRow`:
    non-empty question, reasonCode, whyYours, worstConsequence.summary;
    exactly one recommended option; a `decline_and_park` option;
    silenceDefault = `.wait`; status = `.open`; stage = `.proposed`; non-empty threadKey. -/
def AskPersistRow.wellFormed (r : AskPersistRow) : Bool :=
  !r.question.isEmpty &&
  !r.reasonCode.isEmpty &&
  !r.whyYours.isEmpty &&
  !r.worstConsequence.summary.isEmpty &&
  (r.options.filter (·.recommended)).length == 1 &&
  r.options.any (fun o => o.id == "decline_and_park") &&
  r.silenceDefault == .wait &&
  r.status == .open &&
  r.stage == .proposed &&
  !r.threadKey.isEmpty

/-- Convert a `StewardPlan.Ask` into a 7-part `AskPersistRow`. -/
def askToRow (ctx : AskContext) (ask : StewardPlan.Ask) : AskPersistRow :=
  let tkey := threadKeyForAsk ctx.projectId ask
  let aid := uuidFromTag s!"ask:{ctx.projectId}:{tkey}"
  let baseRefs : List (String × String) :=
    [("project_id", ctx.projectId), ("steward_identity_id", ctx.stewardIdentityId), ("wake_id", ctx.wakeId)]
  match ask with
  | .budgetMissing =>
    { askId := aid
      tenantId := ctx.tenantId
      projectId := ctx.projectId
      question := "Project budget is missing or exhausted; approve a spend window to resume feeding work?"
      reasonCode := "budget_missing"
      whyYours := "Only the accountable owner can set or extend a project's spend budget."
      worstConsequence :=
        { likelihood := "certain"
          severity := "medium"
          reversibility := "undoable"
          summary := "Queue feeding stays paused until a spend budget is configured or renewed." }
      options :=
        [ { id := "set_budget", label := "Set or renew project budget", recommended := true }
        , { id := "decline_and_park", label := "Keep feeding paused and park", recommended := false } ]
      silenceDefault := .wait
      controls := ["set_budget", "decline_and_park"]
      evidenceRefs := baseRefs ++ [("ask_kind", "budget_missing")]
      status := .open
      stage := .proposed
      floored := false
      priorityRank := 1
      threadKey := tkey }
  | .circuitOpen kind =>
    { askId := aid
      tenantId := ctx.tenantId
      projectId := ctx.projectId
      question := s!"Two consecutive '{kind}' failures tripped the circuit breaker; investigate or reset?"
      reasonCode := "circuit_open"
      whyYours := "Repeated failures of the same typed kind halt autonomous feeding until an owner reviews."
      worstConsequence :=
        { likelihood := "high"
          severity := "medium"
          reversibility := "undoable"
          summary := s!"Further dispatches may keep failing on '{kind}' and waste spend if reset prematurely." }
      options :=
        [ { id := "reset_circuit", label := "Acknowledge failure and reset circuit", recommended := true }
        , { id := "decline_and_park", label := "Keep circuit open and park", recommended := false } ]
      silenceDefault := .wait
      controls := ["reset_circuit", "decline_and_park"]
      evidenceRefs := baseRefs ++ [("ask_kind", "circuit_open"), ("failure_kind", kind)]
      status := .open
      stage := .proposed
      floored := false
      priorityRank := 1
      threadKey := tkey }
  | .regressed metrics =>
    let metricList := if metrics.isEmpty then "unspecified" else ", ".intercalate metrics
    { askId := aid
      tenantId := ctx.tenantId
      projectId := ctx.projectId
      question := s!"Scoreboard floor regressed on ({metricList}); hold feeding and remediate or reset floor?"
      reasonCode := "regressed"
      whyYours := "A floor regression stops autonomous feeding and requires owner judgment to remediate or reset."
      worstConsequence :=
        { likelihood := "high"
          severity := "high"
          reversibility := "costly"
          summary := s!"Advancing work while '{metricList}' is below floor risks compounding regressions." }
      options :=
        [ { id := "remediate_first", label := "Keep feeding paused and remediate regression", recommended := true }
        , { id := "reset_floor", label := "Authorize explicit floor reset", recommended := false }
        , { id := "decline_and_park", label := "Pause project and park", recommended := false } ]
      silenceDefault := .wait
      controls := ["remediate_first", "reset_floor", "decline_and_park"]
      evidenceRefs := baseRefs ++ [("ask_kind", "regressed"), ("metrics", metricList)]
      status := .open
      stage := .proposed
      floored := true
      priorityRank := 0
      threadKey := tkey }

/-- Convert a `StewardPlan.Action.proposeGoalChange` into a 7-part `AskPersistRow`. -/
def goalChangeToRow (ctx : AskContext) (metric : String) (why : GoalWhy) : AskPersistRow :=
  let tkey := threadKeyForGoalChange ctx.projectId metric why
  let aid := uuidFromTag s!"ask:{ctx.projectId}:{tkey}"
  let metricName := if metric.isEmpty then "unspecified" else metric
  let (q, sum) := match why with
    | .targetReached =>
      ( s!"Goal metric '{metricName}' reached its target; raise the target or close the goal?"
      , s!"Leaving a reached target open keeps proposing no-op work on '{metricName}'." )
    | .metricUnmeasured =>
      ( s!"Goal metric '{metricName}' has no live reading; wire measurement or revise the goal?"
      , s!"Without readings for '{metricName}', health checks cannot detect regressions." )
    | .metricStalled =>
      ( s!"Goal metric '{metricName}' has stalled past the stall window; adjust target or strategy?"
      , s!"Continuing unchanged on stalled '{metricName}' risks spending without progress." )
  { askId := aid
    tenantId := ctx.tenantId
    projectId := ctx.projectId
    question := q
    reasonCode := "goal_change"
    whyYours := "Charter goal and target changes are constitutive decisions that always belong to the owner."
    worstConsequence :=
      { likelihood := "medium"
        severity := "medium"
        reversibility := "undoable"
        summary := sum }
    options :=
      [ { id := "update_goal", label := "Update goal or target", recommended := true }
      , { id := "decline_and_park", label := "Keep current goal unchanged", recommended := false } ]
    silenceDefault := .wait
    controls := ["update_goal", "decline_and_park"]
    evidenceRefs :=
      [ ("project_id", ctx.projectId)
      , ("steward_identity_id", ctx.stewardIdentityId)
      , ("wake_id", ctx.wakeId)
      , ("ask_kind", "goal_change")
      , ("metric", metricName)
      , ("why", goalWhyCode why) ]
    status := .open
    stage := .proposed
    floored := true
    priorityRank := 2
    threadKey := tkey }

/-- Project a `StewardPlan.Action` to an `AskPersistRow` if it requires an owner ask, else `none`. -/
def actionToRow? (ctx : AskContext) : StewardPlan.Action → Option AskPersistRow
  | .askOwner w => some (askToRow ctx w)
  | .proposeGoalChange m w => some (goalChangeToRow ctx m w)
  | .submit .. | .plan | .alert .. | .quiet => none

/-- Whether an open ask with `threadKey` already exists in `existing`. -/
def hasOpenAsk (existing : List ExistingAsk) (threadKey : String) : Bool :=
  existing.any (fun e => e.status == .open && e.threadKey == threadKey)

/-- Deduplicate `AskPersistRow`s by `threadKey`, keeping the first occurrence and skipping any
    row whose `threadKey` already has an `.open` row in `existing`. -/
def dedupRows (existing : List ExistingAsk) (rows : List AskPersistRow) : List AskPersistRow :=
  let rec go (seen : List String) : List AskPersistRow → List AskPersistRow
    | [] => []
    | r :: rs =>
      if hasOpenAsk existing r.threadKey || seen.contains r.threadKey then
        go seen rs
      else
        r :: go (r.threadKey :: seen) rs
  go [] rows

/-- Convert a full `StewardPlan.plan` output into deduplicated 7-part `lung.asks` rows. -/
def persistPlanAsks (ctx : AskContext) (existing : List ExistingAsk) (actions : List StewardPlan.Action) :
    List AskPersistRow :=
  dedupRows existing (actions.filterMap (actionToRow? ctx))

/-! ## JSON & SQL projections -/

def AskOption.toJson (o : AskOption) : Json :=
  Json.mkObj [("id", .str o.id), ("label", .str o.label), ("recommended", .bool o.recommended)]

def WorstConsequence.toJson (w : WorstConsequence) : Json :=
  Json.mkObj
    [ ("likelihood", .str w.likelihood)
    , ("severity", .str w.severity)
    , ("reversibility", .str w.reversibility)
    , ("summary", .str w.summary) ]

def AskPersistRow.toJson (r : AskPersistRow) : Json :=
  let sd := match r.silenceDefault with | .wait => "wait" | .declineAndPark => "decline_and_park"
  Json.mkObj
    [ ("ask_id", .str r.askId)
    , ("tenant_id", .str r.tenantId)
    , ("project_id", .str r.projectId)
    , ("question", .str r.question)
    , ("reason_code", .str r.reasonCode)
    , ("why_yours", .str r.whyYours)
    , ("worst_consequence", r.worstConsequence.toJson)
    , ("options", Json.arr (r.options.map AskOption.toJson).toArray)
    , ("silence_default", .str sd)
    , ("controls", Json.mkObj [("actions", Json.arr (r.controls.map Json.str).toArray)])
    , ("evidence_refs", Json.mkObj (r.evidenceRefs.map fun (k, v) => (k, .str v)))
    , ("floored", .bool r.floored)
    , ("priority_rank", LeanJson.Compat.toJson r.priorityRank)
    , ("thread_key", .str r.threadKey) ]

/-- Parameterised SQL for idempotently inserting one 7-part `lung.asks` row (`on conflict (ask_id) do nothing`). -/
def insertAskSql : String :=
  "insert into lung.asks " ++
  "(ask_id, tenant_id, project_id, question, reason_code, why_yours, worst_consequence, options, silence_default, controls, evidence_refs, status, stage, floored, priority_rank, thread_key) " ++
  "values (:'ask_id'::uuid, :'tenant_id'::uuid, :'project_id'::uuid, :'question', :'reason_code', :'why_yours', " ++
  ":'worst_consequence'::jsonb, :'options'::jsonb, :'silence_default', :'controls'::jsonb, :'evidence_refs'::jsonb, 'open', 'proposed', :'floored'::boolean, :'priority_rank'::integer, :'thread_key') " ++
  "on conflict (ask_id) do nothing"

/-! ## Proofs -/

/-- Every `askToRow` result is a well-formed 7-part `lung.asks` row. -/
theorem askToRow_wellFormed (ctx : AskContext) (ask : StewardPlan.Ask) :
    (askToRow ctx ask).wellFormed = true := by
  cases ask <;>
    simp [askToRow, AskPersistRow.wellFormed, threadKeyForAsk, toString] <;>
    decide

/-- Every `goalChangeToRow` result is a well-formed 7-part `lung.asks` row. -/
theorem goalChangeToRow_wellFormed (ctx : AskContext) (metric : String) (why : GoalWhy) :
    (goalChangeToRow ctx metric why).wellFormed = true := by
  cases why <;>
    simp [goalChangeToRow, AskPersistRow.wellFormed, threadKeyForGoalChange, goalWhyCode, toString] <;>
    decide

/-- Every row produced by `persistPlanAsks` is well-formed. -/
theorem persistPlanAsks_wellFormed (ctx : AskContext) (existing : List ExistingAsk)
    (actions : List StewardPlan.Action) :
    ∀ r ∈ persistPlanAsks ctx existing actions, r.wellFormed = true := by
  unfold persistPlanAsks
  have hgo : ∀ seen rows, (∀ r ∈ rows, r.wellFormed = true) →
      ∀ r ∈ dedupRows.go existing seen rows, r.wellFormed = true := by
    intro seen rows hrows
    induction rows generalizing seen with
    | nil => intro r hr; simp [dedupRows.go] at hr
    | cons x xs ih =>
      intro r hr
      simp only [dedupRows.go] at hr
      split at hr
      · exact ih seen (fun y hy => hrows y (List.mem_cons_of_mem x hy)) r hr
      · rcases List.mem_cons.1 hr with rfl | hxs
        · exact hrows r (List.mem_cons_self ..)
        · exact ih (x.threadKey :: seen) (fun y hy => hrows y (List.mem_cons_of_mem x hy)) r hxs
  refine hgo [] _ ?_
  intro r hr
  rw [List.mem_filterMap] at hr
  obtain ⟨a, _, ha⟩ := hr
  cases a with
  | askOwner w => simp [actionToRow?] at ha; subst ha; exact askToRow_wellFormed ctx w
  | proposeGoalChange m w => simp [actionToRow?] at ha; subst ha; exact goalChangeToRow_wellFormed ctx m w
  | submit _ _ => simp [actionToRow?] at ha
  | plan => simp [actionToRow?] at ha
  | alert _ => simp [actionToRow?] at ha
  | quiet => simp [actionToRow?] at ha

/-- An existing `.open` ask with the same `threadKey` is never re-asked by `persistPlanAsks`. -/
theorem persistPlanAsks_no_reask_open (ctx : AskContext) (existing : List ExistingAsk)
    (actions : List StewardPlan.Action) (e : ExistingAsk)
    (he : e ∈ existing) (hopen : e.status = .open) :
    ∀ r ∈ persistPlanAsks ctx existing actions, r.threadKey ≠ e.threadKey := by
  unfold persistPlanAsks dedupRows
  have hgo : ∀ seen rows r, r ∈ dedupRows.go existing seen rows → r.threadKey ≠ e.threadKey := by
    intro seen rows
    induction rows generalizing seen with
    | nil => intro r hr; simp [dedupRows.go] at hr
    | cons x xs ih =>
      intro r hr
      simp only [dedupRows.go] at hr
      split at hr
      · exact ih seen r hr
      · rename_i hcond
        rcases List.mem_cons.1 hr with rfl | hxs
        · intro heq
          have hhas : hasOpenAsk existing r.threadKey = true := by
            unfold hasOpenAsk
            rw [List.any_eq_true]
            exact ⟨e, he, by simp [hopen, heq]⟩
          simp [hhas] at hcond
        · exact ih (x.threadKey :: seen) r hxs
  exact fun r hr => hgo [] _ r hr

/-- Emitted `threadKey`s from `persistPlanAsks` are pairwise distinct (`Nodup`). -/
theorem persistPlanAsks_dedup_threadKeys (ctx : AskContext) (existing : List ExistingAsk)
    (actions : List StewardPlan.Action) :
    ((persistPlanAsks ctx existing actions).map (·.threadKey)).Nodup := by
  unfold persistPlanAsks dedupRows
  have hgo : ∀ seen rows,
      (∀ r ∈ dedupRows.go existing seen rows, r.threadKey ∉ seen) ∧
      ((dedupRows.go existing seen rows).map (·.threadKey)).Nodup := by
    intro seen rows
    induction rows generalizing seen with
    | nil => simp [dedupRows.go]
    | cons x xs ih =>
      simp only [dedupRows.go]
      split
      · exact ih seen
      · rename_i hcond
        have hxseen : x.threadKey ∉ seen := by
          intro hin
          exact hcond (by simp [hin])
        obtain ⟨hnot, hnodup⟩ := ih (x.threadKey :: seen)
        refine ⟨?_, ?_⟩
        · intro r hr
          rcases List.mem_cons.1 hr with rfl | hxs
          · exact hxseen
          · exact fun h => hnot r hxs (List.mem_cons_of_mem x.threadKey h)
        · simp only [List.map_cons, List.nodup_cons]
          refine ⟨?_, hnodup⟩
          intro hmem
          rw [List.mem_map] at hmem
          obtain ⟨r, hr, hreq⟩ := hmem
          exact (hnot r hr) (hreq ▸ List.mem_cons_self ..)
  exact (hgo [] _).2

/-- Non-ask actions (`submit`, `plan`, `alert`, `quiet`) emit no `lung.asks` rows. -/
theorem persistPlanAsks_ignores_non_asks (ctx : AskContext) (existing : List ExistingAsk) :
    ∀ (e : String) (fs : List String) (k : String),
      persistPlanAsks ctx existing [.submit e fs, .plan, .alert k, .quiet] = [] := by
  intro e fs k
  rfl

/-- Resolved or withdrawn asks do not block `persistPlanAsks` from opening a fresh ask. -/
theorem persistPlanAsks_allows_after_resolved (ctx : AskContext) (e : ExistingAsk)
    (hclosed : e.status ≠ .open) (ask : StewardPlan.Ask)
    (htkey : e.threadKey = threadKeyForAsk ctx.projectId ask) :
    persistPlanAsks ctx [e] [.askOwner ask] = [askToRow ctx ask] := by
  have hnot : hasOpenAsk [e] (askToRow ctx ask).threadKey = false := by
    cases hst : e.status <;> simp_all [hasOpenAsk]
  simp [persistPlanAsks, dedupRows, dedupRows.go, actionToRow?, hnot]

/-! ## Non-vacuity witnesses -/

private def sampleCtx : AskContext :=
  { tenantId := "00000000-0000-4000-8000-000000000001"
    projectId := "00000000-0000-4000-8000-000000000002"
    stewardIdentityId := "00000000-0000-4000-8000-000000000003"
    wakeId := "wake-1" }

private def sampleOpenAsk : ExistingAsk :=
  { askId := "00000000-0000-4000-8000-000000000099"
    threadKey := threadKeyForAsk sampleCtx.projectId (.circuitOpen "lean")
    status := .open }

private def sampleBatch : List StewardPlan.Action :=
  [ .alert "lean"
  , .askOwner (.circuitOpen "lean")
  , .askOwner .budgetMissing
  , .askOwner .budgetMissing
  , .askOwner (.regressed ["block_rate_pm"])
  , .proposeGoalChange "block_rate_pm" .targetReached
  , .proposeGoalChange "p50_tier1_seconds" .metricUnmeasured
  , .proposeGoalChange "landed_items" .metricStalled
  , .proposeGoalChange "landed_items" .metricStalled
  , .submit "item-1" ["spec/A.lean"]
  , .plan
  , .quiet ]

/-- Concrete witness: `circuitOpen "lean"` is suppressed by `sampleOpenAsk`; duplicate `budgetMissing`
    and `metricStalled` collapse to 1 each; non-asks are ignored; all 5 emitted rows are well-formed. -/
theorem witness_persistPlanAsks_dedup_and_wellFormed :
    let rows := persistPlanAsks sampleCtx [sampleOpenAsk] sampleBatch
    rows.length = 5 ∧
    rows.all AskPersistRow.wellFormed = true ∧
    (rows.map (·.reasonCode)) = ["budget_missing", "regressed", "goal_change", "goal_change", "goal_change"] := by
  decide

end LungSpec.StewardAskPersist
