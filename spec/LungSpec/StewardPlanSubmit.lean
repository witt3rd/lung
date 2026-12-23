module

public import LeanJson.Compat
public import LungSpec.DeliverableMarks

/-! # LungSpec.StewardPlanSubmit: SQL & JSON boundary contract for `public.lung_steward_submit_plan` (I-24, migration 0054)

Shared by the worker and steward. Migration 0078 preserves optional item targets.

Pure, total SQL & JSON boundary specification for calling `public.lung_steward_submit_plan`
(`pool/migrations/0054_direct_db_plan_submit.json`) via parameterised `psql` (`-v` bindings,
never spliced into SQL):

1. **Typed call request (`PlanSubmitInput`, `PlanSubmitCall`) & fail-closed validation (`buildPlanSubmitCall`)**:
   - Reuses `LungSpec.DeliverableMarks.trimAsciiStr` and `LungSpec.StewardPlan.RecommendedStatus`.
   - Enforces migration 0054 Pass 1 invariants before any SQL call:
     - at least one of `initiativeId` or `initiativeSlug` is non-empty after trimming;
     - every item has a non-empty trimmed `slug` and `title`;
     - item `slug`s are pairwise distinct (no duplicates);
     - every dependency slug is non-empty after trimming and not equal to the item's own `slug`.
   - Normalizes `actor` to `"plan_wave"` when blank, matching `coalesce(nullif(btrim(coalesce(p_actor, '')), ''), 'plan_wave')`.
2. **Parameterised SQL & `-v` bindings (`submitPlanSql`, `submitPlanVars`)**:
   - Emits `select public.lung_steward_submit_plan(:'plan_json'::jsonb, :'actor')::text`
     with exact named `-v` bindings (`plan_json`, `actor`).
3. **JSON response decoder (`PlanSubmitResult`, `decodePlanSubmitResultJson`, `decodePlanSubmitResult`)**:
   - Decodes the JSONB return value of `public.lung_steward_submit_plan` (`ok`, `actor`,
     `project_id`, `initiative_id`, `initiative_slug`, `items_submitted`, `items_inserted`,
     `deps_inserted`, `recommended_status`), failing closed on malformed JSON, `ok != true`,
     missing/empty required fields, or invalid `recommended_status`.

Generic: no host, project, person, or vendor is named; everything is data.
Every conditional theorem has a concrete non-vacuity `example` witness beside it. -/

@[expose] public section

namespace LungSpec.StewardPlanSubmit

open LeanJson.Compat
open LungSpec.DeliverableMarks (trimAsciiStr)

private instance {ε α : Type} [DecidableEq ε] [DecidableEq α] : DecidableEq (Except ε α) := fun a b =>
  match a, b with
  | .error x, .error y => if h : x = y then isTrue (by rw [h]) else isFalse (by intro e; cases e; exact h rfl)
  | .ok x, .ok y => if h : x = y then isTrue (by rw [h]) else isFalse (by intro e; cases e; exact h rfl)
  | .error _, .ok _ => isFalse (by intro e; cases e)
  | .ok _, .error _ => isFalse (by intro e; cases e)

/-! ## Request, Validated Call & Refusals -/

/-- Typed recommendation when a planning worker returns `items = []` instead of a new item wave. -/
inductive RecommendedStatus where
  | completed
  | waitingExternal
  deriving DecidableEq, Repr

/-- Stable wire string for `RecommendedStatus`. -/
def RecommendedStatus.toCode : RecommendedStatus → String
  | .completed => "completed"
  | .waitingExternal => "waiting_external"

/-- Parse `RecommendedStatus` from its wire string (`"completed"` | `"waiting_external"`). -/
def RecommendedStatus.ofString? : String → Option RecommendedStatus
  | "completed" => some .completed
  | "waiting_external" => some .waitingExternal
  | _ => none

/-- Story 2.2.2, docs/mission-reconciliation.md, “Which deliverable does the item serve?”
    The DB projects the criteria matching the explicit ID within this item's initiative.
    Only an unbound assignment may use the legacy instruction. Never trim the payload. -/
def dispatchCriterion (matchesForTarget : Option (List Json)) : Option String :=
  match matchesForTarget with
  | none => some "implemented cleanly, zero warnings, Tier 1 green"
  | some [.str s] => if (trimAsciiStr s).isEmpty then none else some s
  | some _ => none

/-- A bound instruction is the unique matching string, verbatim, or is refused. -/
theorem bound_criterion_exact (xs : List Json) (s : String) :
    dispatchCriterion (some xs) = some s ↔ xs = [.str s] ∧ (trimAsciiStr s).isEmpty = false := by
  cases xs with
  | nil => simp [dispatchCriterion]
  | cons x xs =>
    cases xs with
    | cons => simp [dispatchCriterion]
    | nil => cases x <;> simp [dispatchCriterion] <;> grind

example : dispatchCriterion (some [.str "  ready!\n"]) = some "  ready!\n" := by decide +kernel
example : dispatchCriterion (some [.str "x", .str "x"]) = none := rfl
example : dispatchCriterion (some []) = none := rfl

/-- Missing is unbound. An explicit invalid target must not become unbound. -/
def itemTarget (j : Json) : Except String (Option String) :=
  match j.getObjVal? "deliverable_id" with
  | .error _ => .ok none
  | .ok (.str id) => if (trimAsciiStr id).isEmpty then .error "empty deliverable_id" else .ok (some id)
  | .ok _ => .error "deliverable_id must be a string"

/-- Caller-supplied item entry for `public.lung_steward_submit_plan`. -/
structure PlanItemInput where
  slug : String
  title : String
  files : List String := []
  deps : List String := []
  priority : Nat := 0
  initiativeSlug : String := ""
  deliverableId : Option String := none
  deriving DecidableEq, Repr

/-- Caller-supplied plan payload and actor for `public.lung_steward_submit_plan`. -/
structure PlanSubmitInput where
  initiativeId : String := ""
  initiativeSlug : String := ""
  projectId : String := ""
  projectSlug : String := ""
  recommendedStatus : Option RecommendedStatus := none
  reason : String := ""
  items : List PlanItemInput := []
  actor : String := "plan_wave"
  deriving DecidableEq, Repr

/-- Validated item entry ready for `public.lung_steward_submit_plan`. -/
structure ValidPlanItem where
  slug : String
  title : String
  files : List String
  deps : List String
  priority : Nat
  initiativeSlug : String
  deliverableId : Option String := none
  deriving DecidableEq, Repr

/-- Validated arguments for `public.lung_steward_submit_plan`. -/
structure PlanSubmitCall where
  initiativeId : String
  initiativeSlug : String
  projectId : String
  projectSlug : String
  recommendedStatus : Option RecommendedStatus
  reason : String
  items : List ValidPlanItem
  actor : String
  deriving DecidableEq, Repr

/-- Typed refusals when validating a `PlanSubmitInput` or decoding the SQL JSONB result. -/
inductive SubmitRefusal where
  | missingInitiativeTarget
  | emptyItemSlug
  | duplicateItemSlug (slug : String)
  | emptyItemTitle (slug : String)
  | emptyDepSlug (slug : String)
  | selfDependency (slug : String)
  | invalidJson (detail : String)
  | notOk
  | missingField (field : String)
  | invalidRecommendedStatus (raw : String)
  deriving DecidableEq, Repr

/-- Human-readable refusal message. -/
def SubmitRefusal.message : SubmitRefusal → String
  | .missingInitiativeTarget => "bad_request: initiative_id or initiative_slug is required"
  | .emptyItemSlug => "bad_request: planned item slug must be non-empty"
  | .duplicateItemSlug s => s!"bad_request: plan contains duplicate item slug {s}"
  | .emptyItemTitle s => s!"bad_request: planned item {s} title must be non-empty"
  | .emptyDepSlug s => s!"bad_request: planned item {s} contains empty dep slug"
  | .selfDependency s => s!"bad_request: planned item {s} cannot depend on itself"
  | .invalidJson d => s!"invalid JSON from lung_steward_submit_plan: {d}"
  | .notOk => "lung_steward_submit_plan returned ok = false"
  | .missingField f => s!"missing or invalid field '{f}' in lung_steward_submit_plan result"
  | .invalidRecommendedStatus s => s!"invalid recommended_status '{s}' in lung_steward_submit_plan result"

def validateDeps (slug : String) : List String → Except SubmitRefusal (List String)
  | [] => .ok []
  | d :: ds =>
    let dt := trimAsciiStr d
    if dt.isEmpty then
      .error (.emptyDepSlug slug)
    else if dt == slug then
      .error (.selfDependency slug)
    else do
      let rest ← validateDeps slug ds
      .ok (dt :: rest)

def validateItems (seen : List String) : List PlanItemInput → Except SubmitRefusal (List ValidPlanItem)
  | [] => .ok []
  | it :: rest =>
    let slug := trimAsciiStr it.slug
    if slug.isEmpty then
      .error .emptyItemSlug
    else if seen.contains slug then
      .error (.duplicateItemSlug slug)
    else
      let title := trimAsciiStr it.title
      if title.isEmpty then
        .error (.emptyItemTitle slug)
      else do
        let deps ← validateDeps slug it.deps
        let files := (it.files.map trimAsciiStr).filter (fun f => !f.isEmpty)
        let itemInitSlug := trimAsciiStr it.initiativeSlug
        let validIt : ValidPlanItem := {
          slug := slug
          title := title
          files := files
          deps := deps
          priority := it.priority
          initiativeSlug := itemInitSlug
          deliverableId := it.deliverableId
        }
        let tail ← validateItems (slug :: seen) rest
        .ok (validIt :: tail)

/-- Fail-closed constructor for `PlanSubmitCall`, matching migration 0054 Pass 1 validation. -/
def buildPlanSubmitCall (inp : PlanSubmitInput) : Except SubmitRefusal PlanSubmitCall :=
  let initId := trimAsciiStr inp.initiativeId
  let initSlug := trimAsciiStr inp.initiativeSlug
  if initId.isEmpty && initSlug.isEmpty then
    .error .missingInitiativeTarget
  else do
    let items ← validateItems [] inp.items
    let actorTrim := trimAsciiStr inp.actor
    let actor := if actorTrim.isEmpty then "plan_wave" else actorTrim
    .ok {
      initiativeId := initId
      initiativeSlug := initSlug
      projectId := trimAsciiStr inp.projectId
      projectSlug := trimAsciiStr inp.projectSlug
      recommendedStatus := inp.recommendedStatus
      reason := trimAsciiStr inp.reason
      items := items
      actor := actor
    }

/-! ## JSON Encoding, Parameterised SQL & `-v` Bindings -/

/-- Encode a `ValidPlanItem` as `Json` matching `public.lung_steward_submit_plan`'s item schema. -/
def ValidPlanItem.toJson (it : ValidPlanItem) : Json :=
  let base : List (String × Json) := [
    ("slug", .str it.slug),
    ("title", .str it.title),
    ("priority", LeanJson.Compat.toJson it.priority),
    ("files", Json.arr (it.files.map Json.str).toArray),
    ("deps", Json.arr (it.deps.map Json.str).toArray)
  ]
  let extra := if it.initiativeSlug.isEmpty then [] else [("initiative_slug", .str it.initiativeSlug)]
  let target := it.deliverableId.toList.map fun id => ("deliverable_id", Json.str id)
  Json.mkObj (base ++ extra ++ target)

/-- Encode a `PlanSubmitCall` as the `p_plan` JSONB object for `public.lung_steward_submit_plan`. -/
def PlanSubmitCall.toPlanJson (c : PlanSubmitCall) : Json :=
  let optField (k v : String) : List (String × Json) :=
    if v.isEmpty then [] else [(k, .str v)]
  let recField : List (String × Json) :=
    match c.recommendedStatus with
    | none => []
    | some st => [("recommended_status", .str st.toCode)]
  Json.mkObj (
    optField "initiative_id" c.initiativeId ++
    optField "initiative_slug" c.initiativeSlug ++
    optField "project_id" c.projectId ++
    optField "project" c.projectSlug ++
    recField ++
    optField "reason" c.reason ++
    [("items", Json.arr (c.items.map ValidPlanItem.toJson).toArray)]
  )

/-- Parameterised `psql` query calling `public.lung_steward_submit_plan` from migration 0054.
    All values are passed via `-v` bindings (never spliced into SQL text). -/
def submitPlanSql : String :=
  "select public.lung_steward_submit_plan(:'plan_json'::jsonb, :'actor')::text " ++
  "where not jsonb_path_exists(:'plan_json'::jsonb, '$.items[*].deliverable_id') " ++
  "or exists (select from pg_attribute where attrelid='lung.items'::regclass and attname='deliverable_id' and not attisdropped)"

/-- Named `psql -v` bindings for `submitPlanSql`. -/
def submitPlanVars (c : PlanSubmitCall) : List (String × String) :=
  [
    ("plan_json", c.toPlanJson.compress),
    ("actor", c.actor)
  ]

/-! ## JSON Result Decoder -/

/-- Decoded JSONB return payload of `public.lung_steward_submit_plan`. -/
structure PlanSubmitResult where
  actor : String
  projectId : String
  initiativeId : String
  initiativeSlug : String
  itemsSubmitted : Nat
  itemsInserted : Nat
  depsInserted : Nat
  recommendedStatus : Option RecommendedStatus
  completed : Bool := false
  deriving DecidableEq, Repr

def reqNonEmptyStr (j : Json) (field : String) : Except SubmitRefusal String :=
  match j.getObjValAs? String field with
  | .ok s =>
    let t := trimAsciiStr s
    if t.isEmpty then .error (.missingField field) else .ok t
  | .error _ => .error (.missingField field)

def reqNat (j : Json) (field : String) : Except SubmitRefusal Nat :=
  match j.getObjValAs? Nat field with
  | .ok n => .ok n
  | .error _ => .error (.missingField field)

def optRecommendedStatus (j : Json) : Except SubmitRefusal (Option RecommendedStatus) :=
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

/-- Decode the JSONB result of `public.lung_steward_submit_plan`, failing closed on
    malformed JSON, `ok != true`, missing/empty required fields, or invalid `recommended_status`. -/
def decodePlanSubmitResultJson (j : Json) : Except SubmitRefusal PlanSubmitResult := do
  let ok ← match j.getObjValAs? Bool "ok" with
    | .ok true => pure true
    | .ok false => .error .notOk
    | .error _ => .error (.missingField "ok")
  let _ := ok
  let actor ← reqNonEmptyStr j "actor"
  let projectId ← reqNonEmptyStr j "project_id"
  let initiativeId ← reqNonEmptyStr j "initiative_id"
  let initiativeSlug ← reqNonEmptyStr j "initiative_slug"
  let itemsSubmitted ← reqNat j "items_submitted"
  let itemsInserted ← reqNat j "items_inserted"
  let depsInserted ← reqNat j "deps_inserted"
  let recommendedStatus ← optRecommendedStatus j
  pure {
    actor, projectId, initiativeId, initiativeSlug,
    itemsSubmitted, itemsInserted, depsInserted, recommendedStatus
    completed := (j.getObjValAs? Bool "completed").toOption.getD false
  }

/-- Parse raw `psql` stdout text and decode the `PlanSubmitResult`. -/
def decodePlanSubmitResult (raw : String) : Except SubmitRefusal PlanSubmitResult := do
  let j ← match Json.parse raw with
    | .ok v => pure v
    | .error e => .error (.invalidJson e)
  decodePlanSubmitResultJson j

/-! ## Proved Theorems & Non-Vacuity Witnesses -/

/-- Missing both `initiativeId` and `initiativeSlug` (after trimming) is always refused. -/
theorem buildPlanSubmitCall_requires_initiative (inp : PlanSubmitInput)
    (hid : (trimAsciiStr inp.initiativeId).isEmpty = true)
    (hslug : (trimAsciiStr inp.initiativeSlug).isEmpty = true) :
    buildPlanSubmitCall inp = .error .missingInitiativeTarget := by
  simp [buildPlanSubmitCall, hid, hslug]

example :
    buildPlanSubmitCall { initiativeId := "  ", initiativeSlug := "	" } =
      .error .missingInitiativeTarget := rfl

/-- `submitPlanVars` always binds the exact 2 named `psql -v` parameters expected by `submitPlanSql`. -/
theorem submitPlanVars_keys (c : PlanSubmitCall) :
    (submitPlanVars c).map Prod.fst = ["plan_json", "actor"] := rfl

private theorem validateDeps_sound (slug : String) (ds out : List String)
    (hok : validateDeps slug ds = .ok out) :
    ∀ d ∈ out, d ≠ "" ∧ d ≠ slug := by
  induction ds generalizing out with
  | nil =>
    simp [validateDeps] at hok
    subst hok
    intro d hd
    cases hd
  | cons d ds ih =>
    unfold validateDeps at hok
    simp only [] at hok
    split at hok
    · simp at hok
    · split at hok
      · simp at hok
      · cases hrest : validateDeps slug ds with
        | error e => simp [hrest, bind, Except.bind] at hok
        | ok rest =>
          simp [hrest, bind, Except.bind] at hok
          subst hok
          intro x hx
          rcases List.mem_cons.1 hx with rfl | hx'
          · refine ⟨?_, ?_⟩
            · simp_all [String.isEmpty]
            · simp_all [beq_iff_eq]
          · exact ih rest hrest x hx'

private theorem validateItems_sound (seen : List String) (xs : List PlanItemInput) (out : List ValidPlanItem)
    (hok : validateItems seen xs = .ok out) :
    (∀ s ∈ seen, ∀ it ∈ out, it.slug ≠ s) ∧
    (out.map (·.slug)).Nodup ∧
    (∀ it ∈ out, it.slug ≠ "" ∧ it.title ≠ "" ∧ ∀ d ∈ it.deps, d ≠ "" ∧ d ≠ it.slug) := by
  induction xs generalizing seen out with
  | nil =>
    simp [validateItems] at hok
    subst hok
    exact ⟨fun _ _ _ h => by simp at h, List.nodup_nil, fun _ h => by simp at h⟩
  | cons it rest ih =>
    unfold validateItems at hok
    simp only [] at hok
    split at hok
    · simp at hok
    · split at hok
      · simp at hok
      · split at hok
        · simp at hok
        · cases hdeps : validateDeps (trimAsciiStr it.slug) it.deps with
          | error e => simp [hdeps, bind, Except.bind] at hok
          | ok deps =>
            simp only [hdeps, bind, Except.bind] at hok
            cases htail : validateItems (trimAsciiStr it.slug :: seen) rest with
            | error e => simp [htail] at hok
            | ok tail =>
              simp only [htail, Except.ok.injEq] at hok
              subst hok
              obtain ⟨hseen, hnodup, hitems⟩ := ih (trimAsciiStr it.slug :: seen) tail htail
              refine ⟨?_, ?_, ?_⟩
              · intro s hs x hx
                rcases List.mem_cons.1 hx with rfl | hx'
                · intro heq
                  subst heq
                  simp_all
                · exact hseen s (List.mem_cons_of_mem _ hs) x hx'
              · simp only [List.map_cons, List.nodup_cons]
                refine ⟨?_, hnodup⟩
                intro hmem
                rw [List.mem_map] at hmem
                obtain ⟨y, hy, hySlug⟩ := hmem
                exact hseen (trimAsciiStr it.slug) (List.mem_cons_self ..) y hy hySlug
              · intro x hx
                rcases List.mem_cons.1 hx with rfl | hx'
                · refine ⟨?_, ?_, validateDeps_sound _ _ _ hdeps⟩
                  · simp_all [String.isEmpty]
                  · simp_all [String.isEmpty]
                · exact hitems x hx'

/-- A validated `PlanSubmitCall` always has a non-empty initiative target, a non-empty `actor`,
    unique non-empty item slugs, non-empty item titles, and non-empty non-self dependencies. -/
theorem buildPlanSubmitCall_sound (inp : PlanSubmitInput) (c : PlanSubmitCall)
    (hok : buildPlanSubmitCall inp = .ok c) :
    (c.initiativeId ≠ "" ∨ c.initiativeSlug ≠ "") ∧
    c.actor ≠ "" ∧
    (c.items.map (·.slug)).Nodup ∧
    (∀ it ∈ c.items, it.slug ≠ "" ∧ it.title ≠ "" ∧ ∀ d ∈ it.deps, d ≠ "" ∧ d ≠ it.slug) := by
  unfold buildPlanSubmitCall at hok
  simp only [] at hok
  split at hok
  · simp at hok
  · rename_i hne
    cases hitems : validateItems [] inp.items with
    | error e => simp [hitems, bind, Except.bind] at hok
    | ok items =>
      simp only [hitems, bind, Except.bind, Except.ok.injEq] at hok
      subst hok
      obtain ⟨_, hnodup, hvalid⟩ := validateItems_sound [] inp.items items hitems
      refine ⟨?_, ?_, hnodup, hvalid⟩
      · simp only [Bool.and_eq_true] at hne
        by_cases h1 : (trimAsciiStr inp.initiativeId).isEmpty = true
        · have h2 : (trimAsciiStr inp.initiativeSlug).isEmpty = false := by
            cases h2' : (trimAsciiStr inp.initiativeSlug).isEmpty <;> simp_all
          exact Or.inr (by simp_all [String.isEmpty])
        · exact Or.inl (by simp_all [String.isEmpty])
      · dsimp only
        split
        · exact by decide
        · simp_all [String.isEmpty]

example :
    ∃ c, buildPlanSubmitCall {
      initiativeSlug := " I-24 "
      items := [
        { slug := " a ", title := " Item A ", files := [" spec/A.lean ", ""], priority := 0 },
        { slug := " b ", title := " Item B ", deps := [" a "], priority := 1 }
      ]
      actor := "   "
    } = .ok c ∧
    c.initiativeSlug = "I-24" ∧
    c.actor = "plan_wave" ∧
    c.items.length = 2 :=
  ⟨_, rfl, rfl, rfl, rfl⟩

/-- `decodePlanSubmitResultJson` fails closed when `ok` is `false`. -/
theorem decodePlanSubmitResultJson_not_ok :
    decodePlanSubmitResultJson
      (Json.mkObj [("ok", .bool false)]) = .error .notOk := rfl

/-- `decodePlanSubmitResultJson` fails closed when `recommended_status` is unrecognized. -/
theorem decodePlanSubmitResultJson_refuses_invalid_status :
    decodePlanSubmitResultJson
      (Json.mkObj [
        ("ok", .bool true),
        ("actor", .str "plan_wave"),
        ("project_id", .str "p1"),
        ("initiative_id", .str "i1"),
        ("initiative_slug", .str "I-24"),
        ("items_submitted", toJson (1 : Nat)),
        ("items_inserted", toJson (1 : Nat)),
        ("deps_inserted", toJson (0 : Nat)),
        ("recommended_status", .str "bogus")
      ]) = .error (.invalidRecommendedStatus "bogus") := rfl

/-- `decodePlanSubmitResultJson` fails closed when `initiative_id` is empty/whitespace. -/
theorem decodePlanSubmitResultJson_empty_initiative_id :
    decodePlanSubmitResultJson
      (Json.mkObj [
        ("ok", .bool true),
        ("actor", .str "plan_wave"),
        ("project_id", .str "p1"),
        ("initiative_id", .str "   "),
        ("initiative_slug", .str "I-24"),
        ("items_submitted", toJson (1 : Nat)),
        ("items_inserted", toJson (1 : Nat)),
        ("deps_inserted", toJson (0 : Nat)),
        ("recommended_status", .null)
      ]) = .error (.missingField "initiative_id") := rfl

/-- Non-vacuity witness for `decodePlanSubmitResultJson` on valid `public.lung_steward_submit_plan` payloads. -/
theorem witness_decodePlanSubmitResultJson_ok :
    decodePlanSubmitResultJson
      (Json.mkObj [
        ("ok", .bool true),
        ("actor", .str "plan_wave"),
        ("project_id", .str "p1"),
        ("initiative_id", .str "i1"),
        ("initiative_slug", .str "I-24"),
        ("items_submitted", toJson (2 : Nat)),
        ("items_inserted", toJson (2 : Nat)),
        ("deps_inserted", toJson (1 : Nat)),
        ("recommended_status", .null)
      ]) = .ok {
        actor := "plan_wave"
        projectId := "p1"
        initiativeId := "i1"
        initiativeSlug := "I-24"
        itemsSubmitted := 2
        itemsInserted := 2
        depsInserted := 1
        recommendedStatus := none
      } ∧
    decodePlanSubmitResultJson
      (Json.mkObj [
        ("ok", .bool true),
        ("actor", .str "plan_wave"),
        ("project_id", .str "p1"),
        ("initiative_id", .str "i1"),
        ("initiative_slug", .str "I-24"),
        ("items_submitted", toJson (0 : Nat)),
        ("items_inserted", toJson (0 : Nat)),
        ("deps_inserted", toJson (0 : Nat)),
        ("recommended_status", .str "completed")
      ]) = .ok {
        actor := "plan_wave"
        projectId := "p1"
        initiativeId := "i1"
        initiativeSlug := "I-24"
        itemsSubmitted := 0
        itemsInserted := 0
        depsInserted := 0
        recommendedStatus := some .completed
      } := ⟨rfl, rfl⟩

end LungSpec.StewardPlanSubmit
