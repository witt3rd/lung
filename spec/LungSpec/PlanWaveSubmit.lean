module

public import LeanJson.Compat
public import LungSpec.StewardPlanSubmit

/-! # LungSpec.PlanWaveSubmit: direct-DB `plan_wave` submission & outcome `body.plan` contract (I-25)

STATUS: unwired (branch by abstraction, decision 0081; `impl/Lung/WorkMain.lean` wires it in a follow-up change).

Pure, total specification for `lung-work` handling a `task_kind = "plan_wave"` item without
a git commit or `land-direct` round-trip:

1. **Task-kind predicate (`planWaveTaskKind`, `isPlanWaveTaskKind`)**:
   - Identifies `taskKind = some "plan_wave"` (exact match, no heuristics).
2. **Plan file resolution & fail-closed decoding (`resolvePlanFilePath`, `decodePlanSubmitInput`, `parseAndBuildSubmitCall`)**:
   - Resolves the worktree plan path (`docs/plans/<baseTaskId>.json` or explicit `item.files`),
     decodes the JSON plan object with claimed-item fallbacks (`initiative_id`, `initiative_slug`,
     `project_id`, `project`), and validates it via `StewardPlanSubmit.buildPlanSubmitCall`
     with `actor := "plan_wave"`.
   - Fails closed on non-object JSON, missing/non-array `items`, invalid `recommended_status`,
     empty/duplicate item slugs, empty item titles, or empty/self dependencies.
3. **Outcome `body.plan` attachment (`attachPlan`, `planOfReport`, `attachPlanOpt`)**:
   - Attaches the submitted plan JSON object at `"plan"` on the worker's report object (which
     `StewardRun.extractOutcomePlanInfo` reads from `body.plan`), preserving all other keys.
4. **Direct-DB submission disposition (`planWaveFailReport`, `decidePlanWaveEnd`)**:
   - When the orchestrator did not land, never submits and passes the report through unchanged.
   - When the orchestrator landed in `directPlanSubmit` mode, requires both a valid plan and
     a successful `public.lung_steward_submit_plan` result; on any error, fails closed with a
     `blocked` (`runFailed`) report and `landed = null`; on success, attaches `body.plan`.

Generic: no host, project, person, or vendor is named; everything is data.
Every conditional theorem has a concrete non-vacuity `example` witness beside it. -/

@[expose] public section

namespace LungSpec.PlanWaveSubmit

open LeanJson.Compat
open LungSpec.DeliverableMarks (trimAsciiStr)
open LungSpec.StewardPlanSubmit

private instance {ε α : Type} [DecidableEq ε] [DecidableEq α] : DecidableEq (Except ε α) := fun a b =>
  match a, b with
  | .error x, .error y => if h : x = y then isTrue (by rw [h]) else isFalse (by intro e; cases e; exact h rfl)
  | .ok x, .ok y => if h : x = y then isTrue (by rw [h]) else isFalse (by intro e; cases e; exact h rfl)
  | .error _, .ok _ => isFalse (by intro e; cases e)
  | .ok _, .error _ => isFalse (by intro e; cases e)

/-! ## Task-Kind & Plan Path -/

/-- Canonical `task_kind` value for DB-only planning waves. -/
def planWaveTaskKind : String := "plan_wave"

/-- Whether `taskKind` selects DB-only `plan_wave` submission. -/
def isPlanWaveTaskKind (taskKind : Option String) : Bool :=
  taskKind == some planWaveTaskKind

theorem isPlanWaveTaskKind_planWave :
    isPlanWaveTaskKind (some "plan_wave") = true := rfl

theorem isPlanWaveTaskKind_none :
    isPlanWaveTaskKind none = false := rfl

theorem isPlanWaveTaskKind_other (s : String) (h : s ≠ "plan_wave") :
    isPlanWaveTaskKind (some s) = false := by
  simp [isPlanWaveTaskKind, planWaveTaskKind, h]

example : isPlanWaveTaskKind (some "impl") = false :=
  isPlanWaveTaskKind_other "impl" (by decide)

/-- Strip trailing `"-retry"` suffix from a planning task id. -/
def basePlanTaskId (taskId : String) : String :=
  if taskId.endsWith "-retry" then (taskId.dropEnd 6).toString else taskId

/-- Default repository-relative path where a planning task writes its JSON plan. -/
def planFilePath (taskId : String) : String :=
  s!"docs/plans/{basePlanTaskId taskId}.json"

/-- Resolve the worktree-relative plan path from an optional `files` field, falling back to `planFilePath taskId`. -/
def resolvePlanFilePath (taskId : String) (itemFiles : Option String) : String :=
  match itemFiles with
  | some f =>
    let t := trimAsciiStr f
    if t.isEmpty then planFilePath taskId else t
  | none => planFilePath taskId

theorem resolvePlanFilePath_none (taskId : String) :
    resolvePlanFilePath taskId none = planFilePath taskId := rfl

theorem resolvePlanFilePath_some_nonempty (taskId f : String) (h : (trimAsciiStr f).isEmpty = false) :
    resolvePlanFilePath taskId (some f) = trimAsciiStr f := by
  simp [resolvePlanFilePath, h]

example : resolvePlanFilePath "plan-I-25-0" (some " docs/plans/custom.json ") = "docs/plans/custom.json" := rfl

example : resolvePlanFilePath "plan-I-25-0" (some "   ") = planFilePath "plan-I-25-0" := rfl

/-! ## Plan JSON Decoding & Validation -/

/-- Typed refusals when decoding or submitting a `plan_wave` plan. -/
inductive PlanWaveRefusal where
  | invalidJson (detail : String)
  | notObject
  | missingItemsArray
  | invalidItem (index : Nat) (detail : String)
  | invalidRecommendedStatus (raw : String)
  | submitValidation (refusal : SubmitRefusal)
  | dbSubmitFailed (detail : String)
  deriving DecidableEq, Repr

/-- Human-readable refusal message. -/
def PlanWaveRefusal.message : PlanWaveRefusal → String
  | .invalidJson d => s!"plan_wave invalid JSON: {d}"
  | .notObject => "plan_wave plan must be a JSON object"
  | .missingItemsArray => "plan_wave plan must have an 'items' array"
  | .invalidItem idx d => s!"plan_wave item[{idx}] invalid: {d}"
  | .invalidRecommendedStatus s => s!"plan_wave invalid recommended_status '{s}'"
  | .submitValidation r => r.message
  | .dbSubmitFailed d => s!"plan_wave DB submit failed: {d}"

def optTrimStr (j : Json) (k : String) : String :=
  match j.getObjValAs? String k with
  | .ok s => trimAsciiStr s
  | .error _ => ""

def optStrOr (j : Json) (k fallback : String) : String :=
  let v := optTrimStr j k
  if v.isEmpty then trimAsciiStr fallback else v

def decodeStringListField (j : Json) (k : String) (idx : Nat) : Except PlanWaveRefusal (List String) :=
  match j.getObjVal? k with
  | .error _ => .ok []
  | .ok (.arr xs) =>
    let rec go (i : Nat) : List Json → Except PlanWaveRefusal (List String)
      | [] => .ok []
      | el :: rest =>
        match el with
        | .str s => do
          let tail ← go (i + 1) rest
          .ok (s :: tail)
        | _ => .error (.invalidItem idx s!"'{k}' entry {i} must be a string")
    go 0 xs.toList
  | .ok _ => .error (.invalidItem idx s!"'{k}' must be an array")

def decodePlanItem (idx : Nat) (j : Json) : Except PlanWaveRefusal PlanItemInput := do
  match j with
  | .obj _ => pure ()
  | _ => .error (.invalidItem idx "must be a JSON object")
  let slug ← match j.getObjValAs? String "slug" with
    | .ok s => pure s
    | .error _ => .error (.invalidItem idx "missing string 'slug'")
  let title ← match j.getObjValAs? String "title" with
    | .ok s => pure s
    | .error _ => .error (.invalidItem idx "missing string 'title'")
  let files ← decodeStringListField j "files" idx
  let deps ← decodeStringListField j "deps" idx
  let priority := match j.getObjValAs? Nat "priority" with | .ok n => n | .error _ => 0
  let initiativeSlug := optTrimStr j "initiative_slug"
  let deliverableId ← (itemTarget j).mapError (.invalidItem idx)
  pure { slug, title, files, deps, priority, initiativeSlug, deliverableId }

def decodePlanItems (idx : Nat) : List Json → Except PlanWaveRefusal (List PlanItemInput)
  | [] => .ok []
  | j :: rest => do
    let it ← decodePlanItem idx j
    let tail ← decodePlanItems (idx + 1) rest
    .ok (it :: tail)

def decodeRecStatusField (j : Json) : Except PlanWaveRefusal (Option RecommendedStatus) :=
  match j.getObjVal? "recommended_status" with
  | .error _ => .ok none
  | .ok .null => .ok none
  | .ok (.str s) =>
    let t := trimAsciiStr s
    if t.isEmpty then .ok none
    else match RecommendedStatus.ofString? t with
      | some st => .ok (some st)
      | none => .error (.invalidRecommendedStatus t)
  | .ok other => .error (.invalidRecommendedStatus other.compress)

/-- Decode a `Json` plan document into `StewardPlanSubmit.PlanSubmitInput`, applying
    claimed-item fallbacks for `initiative_id`, `initiative_slug`, `project_id`, and `project`. -/
def decodePlanSubmitInput (defaultInitId defaultInitSlug defaultProjectId defaultProjectSlug : String)
    (j : Json) : Except PlanWaveRefusal PlanSubmitInput :=
  match j with
  | .obj _ =>
    match j.getObjVal? "items" with
    | .ok (.arr xs) =>
      match decodePlanItems 0 xs.toList with
      | .error e => .error e
      | .ok items =>
        match decodeRecStatusField j with
        | .error e => .error e
        | .ok recommendedStatus =>
          .ok {
            initiativeId := optStrOr j "initiative_id" defaultInitId
            initiativeSlug := optStrOr j "initiative_slug" defaultInitSlug
            projectId := optStrOr j "project_id" defaultProjectId
            projectSlug := optStrOr j "project" defaultProjectSlug
            recommendedStatus := recommendedStatus
            reason := optTrimStr j "reason"
            items := items
            actor := "plan_wave"
          }
    | _ => .error .missingItemsArray
  | _ => .error .notObject

/-- Decode and validate a `Json` plan document into a `StewardPlanSubmit.PlanSubmitCall`. -/
def buildSubmitCall (defaultInitId defaultInitSlug defaultProjectId defaultProjectSlug : String)
    (j : Json) : Except PlanWaveRefusal PlanSubmitCall :=
  match decodePlanSubmitInput defaultInitId defaultInitSlug defaultProjectId defaultProjectSlug j with
  | .error e => .error e
  | .ok inp =>
    match buildPlanSubmitCall inp with
    | .ok call => .ok call
    | .error r => .error (.submitValidation r)

/-- Parse raw JSON text and build a validated `PlanSubmitCall`, returning both the parsed `Json`
    (for `body.plan`) and the validated call (for `public.lung_steward_submit_plan`). -/
def parseAndBuildSubmitCall (defaultInitId defaultInitSlug defaultProjectId defaultProjectSlug raw : String) :
    Except PlanWaveRefusal (Json × PlanSubmitCall) :=
  match Json.parse raw with
  | .error e => .error (.invalidJson e)
  | .ok j =>
    match buildSubmitCall defaultInitId defaultInitSlug defaultProjectId defaultProjectSlug j with
    | .error e => .error e
    | .ok call => .ok (j, call)

theorem decodePlanSubmitInput_requires_obj (d1 d2 d3 d4 : String) (j : Json)
    (h : match j with | .obj _ => False | _ => True) :
    decodePlanSubmitInput d1 d2 d3 d4 j = .error .notObject := by
  cases j <;> simp [decodePlanSubmitInput] at h ⊢

example : decodePlanSubmitInput "i1" "" "" "" (Json.arr #[]) = .error .notObject := rfl

private theorem decodePlanSubmitInput_actor (d1 d2 d3 d4 : String) (j : Json) (inp : PlanSubmitInput)
    (h : decodePlanSubmitInput d1 d2 d3 d4 j = .ok inp) :
    inp.actor = "plan_wave" := by
  unfold decodePlanSubmitInput at h
  cases j with
  | obj m =>
    cases h1 : (Json.obj m).getObjVal? "items" with
    | error _ => simp [h1] at h
    | ok v =>
      cases v with
      | arr xs =>
        cases h2 : decodePlanItems 0 xs.toList with
        | error _ => simp [h1, h2] at h
        | ok items =>
          cases h3 : decodeRecStatusField (Json.obj m) with
          | error _ => simp [h1, h2, h3] at h
          | ok rs =>
            simp only [h1, h2, h3, Except.ok.injEq] at h
            subst h
            rfl
      | null => simp [h1] at h
      | bool _ => simp [h1] at h
      | num _ => simp [h1] at h
      | str _ => simp [h1] at h
      | obj _ => simp [h1] at h
  | null => simp at h
  | bool _ => simp at h
  | num _ => simp at h
  | str _ => simp at h
  | arr _ => simp at h

theorem buildSubmitCall_actor (d1 d2 d3 d4 : String) (j : Json) (c : PlanSubmitCall)
    (h : buildSubmitCall d1 d2 d3 d4 j = .ok c) :
    c.actor = "plan_wave" := by
  unfold buildSubmitCall at h
  cases hd : decodePlanSubmitInput d1 d2 d3 d4 j with
  | error e => simp [hd] at h
  | ok inp =>
    simp only [hd] at h
    have ha := decodePlanSubmitInput_actor d1 d2 d3 d4 j inp hd
    cases hb : buildPlanSubmitCall inp with
    | error e => simp [hb] at h
    | ok call =>
      simp only [hb, Except.ok.injEq] at h
      subst h
      unfold buildPlanSubmitCall at hb
      dsimp only at hb
      split at hb
      · simp at hb
      · cases hv : validateItems [] inp.items with
        | error _ => simp [hv, bind, Except.bind] at hb
        | ok items =>
          simp only [hv, bind, Except.bind, Except.ok.injEq] at hb
          subst hb
          rw [ha]
          rfl

example :
    (match buildSubmitCall "init-1" "" "proj-1" ""
      (Json.mkObj [("items", Json.arr #[Json.mkObj [("slug", .str "s1"), ("title", .str "T1"), ("files", Json.arr #[.str "a.lean"]), ("deps", Json.arr #[])]])]) with
    | .ok call => call.actor == "plan_wave" && call.items.length == 1
    | .error _ => false) = true := rfl

/-! ## Outcome `body.plan` Attachment -/

/-- Attach `"plan"` to a report JSON object (for `body.plan` in `lung.outcomes`).
    Non-object reports are returned unchanged. -/
def attachPlan (report : Json) (plan : Json) : Json :=
  match report with
  | .obj m => .obj (m.insert "plan" plan)
  | other => other

/-- Read `"plan"` from a report JSON object when it is a JSON object (matching `StewardRun.extractOutcomePlanInfo`). -/
def planOfReport (report : Json) : Option Json :=
  match report.getObjVal? "plan" with
  | .ok pj@(.obj _) => some pj
  | _ => none

/-- Attach an optional plan JSON to an optional report JSON. -/
def attachPlanOpt (report : Option Json) (plan : Option Json) : Option Json :=
  match report, plan with
  | some r, some p => some (attachPlan r p)
  | _, _ => report

theorem attachPlan_obj (m : SMap Json) (plan : Json) :
    (attachPlan (.obj m) plan).getObjVal? "plan" = .ok plan :=
  Json.getObjVal?_obj _ _ _ (SMap.get?_insert m "plan" plan)

theorem planOfReport_attachPlan (m pm : SMap Json) :
    planOfReport (attachPlan (.obj m) (.obj pm)) = some (.obj pm) := by
  simp [planOfReport, attachPlan_obj]

theorem attachPlan_nonobj (x plan : Json) (hx : match x with | .obj _ => False | _ => True) :
    attachPlan x plan = x := by
  cases x <;> simp [attachPlan] at hx ⊢

example :
    let rep := Json.mkObj [("outcome", .str "done"), ("landed", .str "plan_wave")]
    let pl := Json.mkObj [("initiative_id", .str "i1"), ("items", Json.arr #[])]
    planOfReport (attachPlan rep pl) = some pl := rfl

/-! ## Direct-DB Submission Disposition -/

/-- Build a fail-closed `blocked` (`runFailed`) report when a landed `plan_wave` fails
    plan validation or `public.lung_steward_submit_plan`. Preserves `spent`/`rounds`/`calls`
    if present, and forces `landed = null`. -/
def planWaveFailReport (report : Json) (reason : String) : Json :=
  let base := match report with
    | .obj m => m
    | _ => ∅
  let outcomeObj := Json.mkObj [
    ("outcome", .str "blocked"),
    ("kind", .str "runFailed"),
    ("reason", .str reason)
  ]
  .obj ((base.insert "outcome" outcomeObj).insert "landed" .null)

/-- Outcome of handling direct-DB submission for a `plan_wave` run. -/
inductive PlanWaveDisposition where
  /-- Orchestrator did not land; report passed through unchanged without DB submission. -/
  | notLanded (report : Json)
  /-- Plan validated and submitted to `public.lung_steward_submit_plan`; `body.plan` attached. -/
  | submitted (report : Json) (result : PlanSubmitResult)
  /-- Plan missing/invalid or DB RPC failed; failed closed with `blocked(runFailed)` and `landed = null`. -/
  | failedClosed (report : Json) (refusal : PlanWaveRefusal)

/-- Extract the report JSON produced by `PlanWaveDisposition`. -/
def PlanWaveDisposition.report : PlanWaveDisposition → Json
  | .notLanded r => r
  | .submitted r _ => r
  | .failedClosed r _ => r

/-- Pure decision for `plan_wave` post-orchestration in `lung-work`:
    - If `landed = false`, never submits and keeps `report` unchanged.
    - If `landed = true`, requires `submitRes = .ok (planJson, res)` and attaches `planJson` as `body.plan`;
      any `.error refusal` fails closed with `planWaveFailReport`. -/
def decidePlanWaveEnd (landed : Bool) (report : Json)
    (submitRes : Except PlanWaveRefusal (Json × PlanSubmitResult)) : PlanWaveDisposition :=
  if !landed then
    .notLanded report
  else
    match submitRes with
    | .ok (planJson, res) => .submitted (attachPlan report planJson) res
    | .error refusal => .failedClosed (planWaveFailReport report refusal.message) refusal

theorem decidePlanWaveEnd_not_landed (report : Json)
    (submitRes : Except PlanWaveRefusal (Json × PlanSubmitResult)) :
    decidePlanWaveEnd false report submitRes = .notLanded report := rfl

theorem decidePlanWaveEnd_refusal_blocks (report : Json) (refusal : PlanWaveRefusal) :
    let d := decidePlanWaveEnd true report (.error refusal)
    d = .failedClosed (planWaveFailReport report refusal.message) refusal ∧
    d.report.getObjVal? "landed" = .ok Json.null := by
  refine ⟨rfl, ?_⟩
  dsimp only [decidePlanWaveEnd, PlanWaveDisposition.report, planWaveFailReport]
  exact Json.getObjVal?_obj _ _ _ (SMap.get?_insert _ "landed" Json.null)

theorem decidePlanWaveEnd_ok_attaches_plan (m pm : SMap Json) (res : PlanSubmitResult) :
    let d := decidePlanWaveEnd true (.obj m) (.ok (.obj pm, res))
    d = .submitted (attachPlan (.obj m) (.obj pm)) res ∧
    planOfReport d.report = some (.obj pm) := by
  refine ⟨rfl, ?_⟩
  exact planOfReport_attachPlan m pm

example :
    let rep := Json.mkObj [("landed", .str "plan_wave"), ("spent", toJson (10 : Nat))]
    let res : PlanSubmitResult := {
      actor := "plan_wave", projectId := "p1", initiativeId := "i1", initiativeSlug := "I-25",
      itemsSubmitted := 1, itemsInserted := 1, depsInserted := 0, recommendedStatus := none
    }
    let pl := Json.mkObj [("items", Json.arr #[])]
    (decidePlanWaveEnd true rep (.ok (pl, res))).report.getObjVal? "plan" = .ok pl ∧
    (decidePlanWaveEnd true rep (.error .missingItemsArray)).report.getObjVal? "landed" = .ok Json.null :=
  ⟨rfl, rfl⟩

end LungSpec.PlanWaveSubmit
