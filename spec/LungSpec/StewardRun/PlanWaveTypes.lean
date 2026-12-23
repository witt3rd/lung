module

public import LeanJson.Compat
public import LungSpec.StewardPlanSubmit

/-! # LungSpec.StewardRun.PlanWaveTypes: PlanWave & CommitMeta types and JSON/commit decoders

Pure, total data types and decoders extracted from `LungSpec.StewardRun` (I-27, part 1 of `PlanWave` split):
- Types: `PlannedItem`, `PlanAssessment`, `PlanWaveDoc`, `CommitMeta`.
- Plan JSON decoders & renderers: `decodePlannedItem`, `decodePlanAssessment`,
  `renderPlanAssessmentMd`, `decodePlanWaveJson`, `decodePlanWave`,
  `extractOutcomePlanInfo`, `extractLandedSha`, `stewardProjectSlug`, `planWaveToSubmitCall`.
- Commit metadata & doc-path helpers: `parseCommitMeta`, `isDocPath`, `docsFromFiles`.

Uses `LungSpec.StewardPlanSubmit.RecommendedStatus` (already a line-1 `module`); downstream
`PlanWave` / `StewardRun` bridges to `StewardPlan.PlannerOutcome`, `WorkDeliverable`,
`InitiativeMeta`, and `ItemMeta` when those modules are wired.
Generic: no host, project, person, or vendor is named; everything is data. -/

@[expose] public section

namespace LungSpec.StewardRun.PlanWave

open LeanJson.Compat

def strOr (j : Json) (k d : String) : String :=
  match j.getObjVal? k with | .ok (.str s) => s | _ => d

def natOr (j : Json) (k : String) (d : Nat) : Nat :=
  match j.getObjVal? k with | .ok v => v.getNat?.toOption.getD d | _ => d

def decodeStringArr (j : Json) (k : String) : List String :=
  match j.getObjVal? k with
  | .ok (.arr xs) => xs.toList.filterMap fun v => v.getStr?.toOption
  | _ => []

/-- Story 2.2.1: recover the paths encoded by `StewardRun.encodePoolBody`.
    `file:` is the queue key namespace, not a delimiter in the path itself. -/
def fileOfKey (key : String) : Option String :=
  (key.dropPrefix? "file:").map String.Slice.copy

theorem fileOfKey_exact (k p : String) : fileOfKey k = some p ↔ k = "file:" ++ p := by
  constructor
  · intro h
    obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.mp h
    exact String.eq_append_of_dropPrefix?_string_eq_some hs
  · rintro rfl
    unfold fileOfKey
    cases he : ("file:" ++ p).dropPrefix? "file:" with
    | none =>
      rw [String.dropPrefix?_eq_dropPrefix?_toSlice, String.Slice.dropPrefix?_eq_none_iff] at he
      have h : ("file:" ++ p).startsWith "file:" := by simp [String.startsWith_string_iff]
      simp [h] at he
    | some s =>
      have h := String.eq_append_of_dropPrefix?_string_eq_some he
      simp at h
      simp [h]

/-- Keep legacy file arrays. Current envelopes use a display string for
    `files` and a lossless array for `keys`; never split display text. -/
def snapshotFiles (body : Json) : List String :=
  (decodeStringArr body "keys").filterMap fileOfKey ++ decodeStringArr body "files"

theorem snapshotFiles_exact (body : Json) (p : String) :
    p ∈ snapshotFiles body ↔ "file:" ++ p ∈ decodeStringArr body "keys" ∨
      p ∈ decodeStringArr body "files" := by
  simp [snapshotFiles, List.mem_filterMap, fileOfKey_exact]

example : "a,b.lean" ∈ snapshotFiles (Json.mkObj [("files", "a,b.lean"),
    ("keys", Json.arr #["chain:x", "file:a,b.lean"])]) := by
  rw [snapshotFiles_exact]; decide +kernel
example : snapshotFiles (Json.mkObj [("files", Json.arr #["old.lean"])]) = ["old.lean"] := by decide +kernel

def hasDupStrings : List String → Bool
  | [] => false
  | x :: xs => xs.contains x || hasDupStrings xs

/-- One planned work item in a typed JSON plan wave file written by an offline planning worker. -/
structure PlannedItem where
  slug : String
  title : String
  files : List String := []
  deps : List String := []
  priority : Nat := 0
  initiativeSlug : String := ""
  deliverableId : Option String := none
  deriving DecidableEq, Repr

/-- Concise human-readable verbal assessment included in a plan wave document. -/
structure PlanAssessment where
  currentState : String := ""
  rationale : String := ""
  priorities : String := ""
  risks : String := ""
  deriving DecidableEq, Repr

/-- Typed JSON plan wave document written to `docs/plans/<taskId>.json` (or `body.plan` in outcome) by a planning task. -/
structure PlanWaveDoc where
  initiativeId : String := ""
  initiativeSlug : String := ""
  assessment : Option PlanAssessment := none
  narrativeMd : String := ""
  recommendedStatus : Option StewardPlanSubmit.RecommendedStatus := none
  reason : String := ""
  items : List PlannedItem
  deriving DecidableEq, Repr

/-- Decode one `PlannedItem` from JSON, failing closed on missing/empty `slug` or `title` or self-dependency. -/
def decodePlannedItem (j : Json) : Except String PlannedItem := do
  let slug ← j.getObjValAs? String "slug"
  if slug.isEmpty then throw "planned item slug must be non-empty"
  let title ← j.getObjValAs? String "title"
  if title.isEmpty then throw s!"planned item '{slug}' title must be non-empty"
  let files := decodeStringArr j "files"
  let deps := decodeStringArr j "deps"
  if deps.contains slug then throw s!"planned item '{slug}' cannot depend on itself"
  let priority := natOr j "priority" 0
  let initiativeSlug := strOr j "initiative_slug" ""
  let deliverableId ← StewardPlanSubmit.itemTarget j
  pure { slug, title, files, deps, priority, initiativeSlug, deliverableId }

/-- Decode an optional `PlanAssessment` from `assessment` object. -/
def decodePlanAssessment (j : Json) : Option PlanAssessment :=
  match j.getObjVal? "assessment" with
  | .ok aj@(.obj _) =>
    let currentState := strOr aj "current_state" ""
    let rationale := strOr aj "rationale" ""
    let priorities := strOr aj "priorities" ""
    let risks := strOr aj "risks" ""
    if currentState.isEmpty && rationale.isEmpty && priorities.isEmpty && risks.isEmpty then none
    else some { currentState, rationale, priorities, risks }
  | _ => none

/-- Render a `PlanWaveDoc`'s verbal assessment as concise Markdown (empty if none supplied). -/
def renderPlanAssessmentMd (doc : PlanWaveDoc) : String :=
  if !doc.narrativeMd.isEmpty then doc.narrativeMd
  else match doc.assessment with
    | none => ""
    | some a =>
      let header := if doc.initiativeSlug.isEmpty then "### Steward Assessment" else s!"### Steward Assessment ({doc.initiativeSlug})"
      let parts := [
        if a.currentState.isEmpty then none else some s!"**Current state:** {a.currentState}",
        if a.rationale.isEmpty then none else some s!"**Rationale:** {a.rationale}",
        if a.priorities.isEmpty then none else some s!"**Priorities:** {a.priorities}",
        if a.risks.isEmpty then none else some s!"**Risks:** {a.risks}"
      ].filterMap id
      if parts.isEmpty then "" else "\n".intercalate (header :: parts)

/-- Decode a `PlanWaveDoc` from JSON, failing closed on invalid items, duplicate item slugs, or unknown `recommended_status`. -/
def decodePlanWaveJson (j : Json) : Except String PlanWaveDoc := do
  let initiativeId := strOr j "initiative_id" ""
  let initiativeSlug := strOr j "initiative_slug" ""
  let assessment := decodePlanAssessment j
  let narrativeMd :=
    let nm := strOr j "narrative_md" ""
    if !nm.isEmpty then nm else strOr j "assessment_md" ""
  let recommendedStatus ← match (j.getObjValAs? String "recommended_status").toOption with
    | none => pure none
    | some raw =>
      if raw.isEmpty then pure none
      else match StewardPlanSubmit.RecommendedStatus.ofString? raw with
        | some st => pure (some st)
        | none => throw s!"plan wave has invalid recommended_status '{raw}'"
  let reason := strOr j "reason" ""
  let arr ← match j.getObjVal? "items" with
    | .ok (.arr xs) => pure xs
    | _ => throw "plan wave must have an 'items' array"
  let items ← arr.toList.mapM decodePlannedItem
  if hasDupStrings (items.map (·.slug)) then
    throw "plan wave contains duplicate item slugs"
  pure { initiativeId, initiativeSlug, assessment, narrativeMd, recommendedStatus, reason, items }

/-- Decision 0080 §2, incident 7867: only an explicit inline plan in the
    database outcome requests import. A direct submission already wrote the
    items. Absence is neither an empty plan nor permission to consult Git. -/
def inlinePlan (rows : List Json) (msgId : Nat) : Option Json := do
  let row ← rows.find? fun j => (j.getObjValAs? Nat "msg_id").toOption == some msgId
  let body ← (row.getObjVal? "body").toOption
  (body.getObjVal? "plan").toOption

/-- No synthetic submission, even when the outcome reports a landing. -/
theorem inlinePlan_import_iff (rows : List Json) (msgId : Nat) :
    ((inlinePlan rows msgId).map decodePlanWaveJson).isSome = (inlinePlan rows msgId).isSome := by
  cases inlinePlan rows msgId <;> rfl

example : (inlinePlan [Json.mkObj [("msg_id", toJson 1), ("body", Json.mkObj
    [("landedSha", .str "abc1234")])]] 1).isSome = false := by decide +kernel
example : (inlinePlan [Json.mkObj [("msg_id", toJson 1), ("body", Json.mkObj
    [("plan", Json.mkObj [("items", .arr #[])])])]] 1).isSome = true := by decide +kernel

/-- Decode a `PlanWaveDoc` from raw JSON text. -/
def decodePlanWave (raw : String) : Except String PlanWaveDoc :=
  Json.parse raw >>= decodePlanWaveJson

/-- Extract optional inline `body.plan` and `landedSha` (or `sha`) for `msgId` from `lung.outcomes` JSON lines. -/
def extractOutcomePlanInfo (outcomeJsons : List Json) (msgId : Nat) : Option Json × Option String :=
  match outcomeJsons.find? (fun j => (j.getObjValAs? Nat "msg_id").toOption == some msgId) with
  | none => (none, none)
  | some j =>
    match j.getObjVal? "body" with
    | .ok b =>
      let planOpt := match b.getObjVal? "plan" with
        | .ok pj@(.obj _) => some pj
        | _ => none
      let shaOpt := match b.getObjValAs? String "landedSha" with
        | .ok s => if s.isEmpty then none else some s
        | .error _ =>
          match b.getObjValAs? String "sha" with
          | .ok s => if s.isEmpty then none else some s
          | .error _ => none
      (planOpt, shaOpt)
    | .error _ => (none, none)

/-- Extract optional `body.landedSha` for `msgId` from `lung.outcomes` JSON lines. -/
def extractLandedSha (outcomeJsons : List Json) (msgId : Nat) : Option String :=
  match outcomeJsons.find? (fun j => (j.getObjValAs? Nat "msg_id").toOption == some msgId) with
  | none => none
  | some j =>
    match j.getObjVal? "body" with
    | .ok b =>
      match b.getObjValAs? String "landedSha" with
      | .ok s => if s.isEmpty then none else some s
      | .error _ => none
    | .error _ => none

/-- Git commit metadata inspected for a landed deliverable. -/
structure CommitMeta where
  summary : String
  filesChanged : List String := []
  deriving DecidableEq, Repr

/-- Parse `git show -s --format=%s` and `git diff-tree --name-only` outputs into `CommitMeta`.
Returns `none` when `sumExit != 0` or the trimmed summary is empty; ignores `filesOut` when `filesExit != 0`. -/
def parseCommitMeta (sumExit : UInt32) (sumStdout : String)
    (filesExit : UInt32) (filesStdout : String) : Option CommitMeta :=
  if sumExit != 0 then none
  else
    let summary := sumStdout.trimAscii.toString
    if summary.isEmpty then none
    else
      let filesChanged :=
        if filesExit == 0 then
          (filesStdout.splitOn "\n").filterMap fun s =>
            let t := s.trimAscii.toString
            if t.isEmpty then none else some t
        else []
      some { summary, filesChanged }

/-- Whether a repository-relative path is a documentation file (`docs/...` or `*.md`). -/
def isDocPath (path : String) : Bool :=
  path.startsWith "docs/" || path.endsWith ".md"

/-- Filter changed files to documentation paths (`docs/...` or `*.md`). -/
def docsFromFiles (files : List String) : List String :=
  files.filter isDocPath

/-- Project slug extracted from a steward identity (`steward:<project>` -> `<project>`, else `lung`). -/
def stewardProjectSlug (steward : String) : String :=
  if steward.startsWith "steward:" then (steward.drop 8).toString else "lung"

/-- Build a validated `StewardPlanSubmit.PlanSubmitCall` from a decoded `PlanWaveDoc`. -/
def planWaveToSubmitCall (projectId steward defaultInitId : String) (doc : PlanWaveDoc) :
    Except StewardPlanSubmit.SubmitRefusal StewardPlanSubmit.PlanSubmitCall :=
  let initId := if doc.initiativeId.isEmpty then defaultInitId else doc.initiativeId
  let items : List StewardPlanSubmit.PlanItemInput := doc.items.map fun it =>
    { slug := it.slug
      title := it.title
      files := it.files
      deps := it.deps
      priority := it.priority
      initiativeSlug := it.initiativeSlug
      deliverableId := it.deliverableId }
  StewardPlanSubmit.buildPlanSubmitCall {
    initiativeId := initId
    initiativeSlug := doc.initiativeSlug
    projectId := projectId
    projectSlug := stewardProjectSlug steward
    recommendedStatus := doc.recommendedStatus
    reason := doc.reason
    items := items
    actor := "plan_wave"
  }

end LungSpec.StewardRun.PlanWave
end
