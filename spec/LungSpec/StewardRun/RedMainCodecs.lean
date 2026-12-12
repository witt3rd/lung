import LeanJson.Compat
import LungSpec.StewardRedMain
import LungSpec.StewardAskPersist
import LungSpec.WorkItem
import LungSpec.StewardRun.Sql
import LungSpec.StewardRun.PlanWaveTypes

/-! # LungSpec.StewardRun.RedMainCodecs: Duty 4/9 wake codecs, `redMainAskToRow`, pool-body codecs, and seam proofs

Pure, total codecs and seam proofs extracted from `LungSpec.StewardRun` (I-27):
- Wake markers & predicates: `redMainWakeKind`, `keptPatchWakeKind`, `isRedMainWake`, `isKeptPatchWake`
- Context & wake decoders: `RedMainWakeContext`, `decodeRedMainWake`, `decodeKeptPatchWake`
- Action & ask encoders: `redMainAskReasonCode`, `encodeRedMainAction`, `redMainAskToRow`
- Pool-body codecs: `encodeFixItemPoolBody`, `encodeRescueItemPoolBody`
- Seam proofs: `decode_encodeFixItemPoolBody`, `decode_encodeRescueItemPoolBody`,
  `redMainAskToRow_wellFormed`

Does not import `LungSpec.StewardRun` (avoids import cycles before downstream wiring).
Note: awaits line-1 `module` opt-in once its upstream dependencies (`StewardRedMain`,
`StewardAskPersist`, `WorkItem`, `StewardRun.Sql`) become `module`s.
Generic: no host, project, person, or vendor is named; everything is data. -/

namespace LungSpec.StewardRun.RedMain

open LeanJson.Compat
open LungSpec.StewardRun.PlanWave (strOr natOr decodeStringArr stewardProjectSlug)

/-- Wake kind marker for a Duty 4 red-main wake. -/
def redMainWakeKind : String := "red_main_wake"

/-- Wake kind marker for a Duty 9 kept-patch rescue wake. -/
def keptPatchWakeKind : String := "kept_patch_wake"

/-- Whether a wake JSON object is a `red_main_wake`. -/
def isRedMainWake (j : Json) : Bool :=
  strOr j "kind" "" == redMainWakeKind || strOr j "wake_kind" "" == redMainWakeKind

/-- Whether a wake JSON object is a `kept_patch_wake`. -/
def isKeptPatchWake (j : Json) : Bool :=
  strOr j "kind" "" == keptPatchWakeKind || strOr j "wake_kind" "" == keptPatchWakeKind

private def boolOr (j : Json) (k : String) (d : Bool) : Bool :=
  match j.getObjVal? k with | .ok (.bool b) => b | _ => d

private def parseRedMainSource : String → Except String StewardRedMain.RedMainSource
  | "tier1_main" | "tier1Main" => .ok .tier1Main
  | "release_candidate" | "releaseCandidate" | "rc" => .ok .releaseCandidate
  | other => .error s!"unknown red_main source: {other}"

private def parsePatchRefusalKind : String → Except String StewardRedMain.PatchRefusalKind
  | "unable_to_review" | "unableToReview" => .ok .unableToReview
  | "land_refused_protected" | "landRefusedProtected" => .ok .landRefusedProtected
  | "land_refused_other" | "landRefusedOther" => .ok .landRefusedOther
  | "fuse_stopped" | "fuseStopped" => .ok .fuseStopped
  | "other" => .ok .other
  | other => .error s!"unknown refusal_kind: {other}"

/-- Routing & policy envelope decoded alongside `RedMainEvent` / `KeptPatch`. -/
structure RedMainWakeContext where
  wakeId            : String
  projectId         : String
  tenantId          : String
  steward           : String
  stewardIdentityId : String
  ownerInbox        : String
  recipient         : String
  poolQueue         : String
  policy            : StewardRedMain.Policy
  deriving DecidableEq, Repr

private def decodeRedMainContext (j : Json) (defaultEventId : String) : Except String RedMainWakeContext := do
  let steward ← j.getObjValAs? String "steward"
  if steward.isEmpty then throw "steward must be non-empty"
  let projectId ← j.getObjValAs? String "project_id"
  if projectId.isEmpty then throw "project_id must be non-empty"
  let tenantId := strOr j "tenant_id" (uuidFromTag "tenant:default")
  let stewardIdentityId := strOr j "steward_identity_id" (uuidFromTag s!"steward:{projectId}:{steward}")
  let ownerInbox := strOr j "owner_inbox" "inbox_owner"
  let recipient := strOr j "recipient" "owner"
  let poolQueue := strOr j "pool_queue" "pool"
  let recorderId := strOr j "recorder_id" steward
  let protectedPaths := decodeStringArr j "protected_paths"
  let discardRequested := boolOr j "discard_requested" false
  let wakeId := strOr j "wake_id" defaultEventId
  if wakeId.isEmpty then throw "wake_id must be non-empty"
  pure {
    wakeId
    projectId
    tenantId
    steward
    stewardIdentityId
    ownerInbox
    recipient
    poolQueue
    policy := {
      stewardId := steward
      recorderId := recorderId
      protectedPaths := protectedPaths
      discardRequested := discardRequested
    }
  }

/-- Decode a `red_main_wake` JSON object into `(RedMainWakeContext, StewardRedMain.RedMainEvent)`. -/
def decodeRedMainWake (j : Json) : Except String (RedMainWakeContext × StewardRedMain.RedMainEvent) := do
  let eventId ← j.getObjValAs? String "event_id"
  if eventId.isEmpty then throw "red_main_wake: event_id must be non-empty"
  let srcRaw := strOr j "source" "tier1_main"
  let source ← parseRedMainSource srcRaw
  let offendingSha := strOr j "offending_sha" ""
  let actingAgent ← j.getObjValAs? String "acting_agent"
  if actingAgent.isEmpty then throw "red_main_wake: acting_agent must be non-empty"
  let decisionId ← j.getObjValAs? String "decision_id"
  if decisionId.isEmpty then throw "red_main_wake: decision_id must be non-empty"
  let touchedPaths := decodeStringArr j "touched_paths"
  let alreadyReverted := boolOr j "already_reverted" false
  let fixAlreadyQueued := boolOr j "fix_already_queued" false
  let riskRank := natOr j "risk_rank" 1
  let createdAt := natOr j "created_at" 0
  let ctx ← decodeRedMainContext j s!"red-main:{eventId}"
  let ev : StewardRedMain.RedMainEvent := {
    eventId
    source
    offendingSha
    actingAgent
    decisionId
    touchedPaths
    alreadyReverted
    fixAlreadyQueued
    riskRank
    createdAt
  }
  pure (ctx, ev)

/-- Decode a `kept_patch_wake` JSON object into `(RedMainWakeContext, StewardRedMain.KeptPatch)`. -/
def decodeKeptPatchWake (j : Json) : Except String (RedMainWakeContext × StewardRedMain.KeptPatch) := do
  let itemId ← j.getObjValAs? String "item_id"
  if itemId.isEmpty then throw "kept_patch_wake: item_id must be non-empty"
  let patchDir := strOr j "patch_dir" s!"kept/{itemId}/"
  let touchedPaths := decodeStringArr j "touched_paths"
  let nonEmpty := boolOr j "non_empty" true
  let refusalRaw := strOr j "refusal_kind" "other"
  let refusalKind ← parsePatchRefusalKind refusalRaw
  let alreadyRescued := boolOr j "already_rescued" false
  let alreadyLanded := boolOr j "already_landed" false
  let ctx ← decodeRedMainContext j s!"kept-patch:{itemId}"
  let kp : StewardRedMain.KeptPatch := {
    itemId
    patchDir
    touchedPaths
    nonEmpty
    refusalKind
    alreadyRescued
    alreadyLanded
  }
  pure (ctx, kp)

/-- Convert a `StewardRedMain.AskReason` to its stable snake_case wire code. -/
def redMainAskReasonCode : StewardRedMain.AskReason → String
  | .protectedPath => "protected_path"
  | .invalidOrOutsidePath => "invalid_or_outside_path"
  | .unmergedDiscard => "unmerged_discard"
  | .selfOutcomeConflict => "self_outcome_conflict"

/-- Encode a `StewardRedMain.Action` as JSON (used for shadow proposals and structured output). -/
def encodeRedMainAction : StewardRedMain.Action → Json
  | .gitRevert sha =>
    Json.mkObj [("action", .str "git_revert"), ("sha", .str sha)]
  | .submitFixItem sha paths =>
    Json.mkObj [("action", .str "submit_fix_item"), ("offending_sha", .str sha), ("paths", Json.arr (paths.map Json.str).toArray)]
  | .submitRescueItem itemId patchDir paths =>
    Json.mkObj [("action", .str "submit_rescue_item"), ("item_id", .str itemId), ("patch_dir", .str patchDir), ("paths", Json.arr (paths.map Json.str).toArray)]
  | .emitOutcome fact =>
    Json.mkObj [("action", .str "emit_outcome"), ("fact", fact.toJson)]
  | .askOwner reason ref paths =>
    Json.mkObj [("action", .str "ask_owner"), ("reason", .str (redMainAskReasonCode reason)), ("ref", .str ref), ("paths", Json.arr (paths.map Json.str).toArray)]
  | .noop =>
    Json.mkObj [("action", .str "noop")]

/-- Build a 7-part `lung.asks` row for a `StewardRedMain.AskReason` escalation. -/
def redMainAskToRow (ctx : RedMainWakeContext) (reason : StewardRedMain.AskReason)
    (ref : String) (paths : List String) : StewardAskPersist.AskPersistRow :=
  let rcode := redMainAskReasonCode reason
  let tkey := s!"steward:{ctx.projectId}:red_main:{rcode}:{ref}"
  let aid := uuidFromTag s!"ask:{ctx.projectId}:{tkey}"
  let pathList := if paths.isEmpty then "unspecified" else ", ".intercalate paths
  let (q, why, sev, rev, sum) := match reason with
    | .protectedPath =>
      ( s!"Commit/patch '{ref}' touches protected path(s) ({pathList}); authorize manual revert or override?"
      , "Protected paths cannot be auto-reverted or auto-rescued without accountable human authorization."
      , "high", "hard"
      , s!"Auto-reverting or rescuing protected paths ({pathList}) could weaken repository gates." )
    | .invalidOrOutsidePath =>
      ( s!"Commit/patch '{ref}' has invalid or outside-repository path(s) ({pathList}); review manually?"
      , "Paths outside the repository root or empty commit refs fail closed to owner review."
      , "high", "hard"
      , s!"Operating on invalid or escaping path(s) ({pathList}) risks corrupting state outside the workspace." )
    | .unmergedDiscard =>
      ( s!"Kept patch '{ref}' contains non-empty unmerged work ({pathList}); confirm discard or rescue?"
      , "Discarding non-empty unmerged work is unrecoverable (`floor-unrecoverable`) and belongs to the owner."
      , "high", "irreversible"
      , s!"Discarding '{ref}' permanently loses unmerged work in {pathList}." )
    | .selfOutcomeConflict =>
      ( s!"Outcome recorder '{ctx.policy.recorderId}' matches acting agent on '{ref}'; supply independent recorder?"
      , "Self-recorded outcomes violate `recorder_id <> acting_agent` independence."
      , "medium", "undoable"
      , s!"Recording a self-outcome for '{ref}' would corrupt adaptive learning signals." )
  { askId := aid
    tenantId := ctx.tenantId
    projectId := ctx.projectId
    question := q
    reasonCode := rcode
    whyYours := why
    worstConsequence := { likelihood := "high", severity := sev, reversibility := rev, summary := sum }
    options :=
      [ { id := "review_and_act", label := "Review and resolve manually", recommended := true }
      , { id := "decline_and_park", label := "Keep parked and hold", recommended := false } ]
    silenceDefault := .wait
    controls := ["review_and_act", "decline_and_park"]
    evidenceRefs :=
      [ ("project_id", ctx.projectId)
      , ("steward_identity_id", ctx.stewardIdentityId)
      , ("wake_id", ctx.wakeId)
      , ("ask_kind", rcode)
      , ("ref", ref) ]
    status := .open
    stage := .proposed
    floored := true
    priorityRank := 0
    threadKey := tkey }

/-- Encode a fix-item pool body for `StewardRedMain.Action.submitFixItem`, accepted by `WorkItem.decode`. -/
def encodeFixItemPoolBody (ctx : RedMainWakeContext) (offendingSha : String) (paths : List String) : Json :=
  let projSlug := stewardProjectSlug ctx.steward
  let filesStr := if paths.isEmpty then "discover" else ",".intercalate paths
  let title := s!"Fix red main caused by {offendingSha}"
  let intent := s!"Diagnose and fix the regression introduced by {offendingSha} (reverted on main; touched: {filesStr})."
  Json.mkObj [
    ("project", .str projSlug),
    ("project_id", .str ctx.projectId),
    ("item_id", .str (uuidFromTag s!"fix:{ctx.projectId}:{offendingSha}")),
    ("title", .str title),
    ("intent", .str intent),
    ("done_when", .str "implemented cleanly, zero warnings, Tier 1 green"),
    ("files", .str filesStr),
    ("keys", Json.arr (paths.map fun f => Json.str s!"file:{f}").toArray),
    ("deps", Json.arr #[]),
    ("priority", toJson 0),
    ("reply_to", .str ctx.steward),
    ("class", .str "impl"),
    ("needs", Json.arr #[.str "lean"]),
    ("retries", toJson 1),
    ("task_kind", .str "red_main_fix"),
    ("offending_sha", .str offendingSha)
  ]

/-- Encode a kept-patch rescue pool body for `StewardRedMain.Action.submitRescueItem`, accepted by `WorkItem.decode`. -/
def encodeRescueItemPoolBody (ctx : RedMainWakeContext) (itemId patchDir : String) (paths : List String) : Json :=
  let projSlug := stewardProjectSlug ctx.steward
  let filesStr := if paths.isEmpty then "discover" else ",".intercalate paths
  let title := s!"Rescue kept patch for {itemId}"
  let intent := s!"Apply and land preserved patch at '{patchDir}change.patch' for item '{itemId}' (touched: {filesStr})."
  Json.mkObj [
    ("project", .str projSlug),
    ("project_id", .str ctx.projectId),
    ("item_id", .str (uuidFromTag s!"rescue:{ctx.projectId}:{itemId}")),
    ("title", .str title),
    ("intent", .str intent),
    ("done_when", .str "implemented cleanly, zero warnings, Tier 1 green"),
    ("files", .str filesStr),
    ("keys", Json.arr (paths.map fun f => Json.str s!"file:{f}").toArray),
    ("deps", Json.arr #[]),
    ("priority", toJson 0),
    ("reply_to", .str ctx.steward),
    ("class", .str "impl"),
    ("needs", Json.arr #[.str "lean"]),
    ("retries", toJson 1),
    ("task_kind", .str "kept_patch_rescue"),
    ("patch_dir", .str patchDir)
  ]

private theorem lookup_insertEntry_ne {α : Type} {k k' : String} {v : α} (hne : k ≠ k') :
    ∀ l : List (String × α), SMap.lookup k (SMap.insertEntry k' v l) = SMap.lookup k l
  | [] => by simp +decide [SMap.insertEntry, SMap.lookup, hne]
  | (k'', v'') :: t => by
    unfold SMap.insertEntry
    split
    · simp [SMap.lookup, hne]
    · split
      · rename_i heq; subst heq; simp [SMap.lookup, hne]
      · by_cases h1 : k = k''
        · subst h1; simp [SMap.lookup]
        · simp [SMap.lookup, h1, lookup_insertEntry_ne hne t]

private theorem pool_raw_mem (l : List (String × Json)) (nd : (l.map Prod.fst).Nodup) (k : String) (v : Json) (mem : (k, v) ∈ l) :
    WorkItem.raw (Json.mkObj l) k = some v := by
  have hp : l.Pairwise (fun a b => ¬ compare a.1 b.1 = .eq) := by
    have := List.pairwise_map.mp nd
    exact this.imp fun hne heq => hne (Std.LawfulEqCmp.eq_of_compare heq)
  unfold WorkItem.raw
  rw [WorkItem.mkObj_get l k v hp mem]
  rfl

private theorem pool_raw_none (l : List (String × Json)) (k : String) (absent : k ∉ l.map Prod.fst) :
    WorkItem.raw (Json.mkObj l) k = none := by
  have go : ∀ (m : SMap Json) (rest : List (String × Json)),
      (∀ p ∈ rest, p.1 ≠ k) →
      (rest.foldl (fun acc p => acc.insert p.1 p.2) m).get? k = m.get? k := by
    intro m rest hne
    induction rest generalizing m with
    | nil => rfl
    | cons p t ih =>
      rw [List.foldl_cons, ih _ (fun q hq => hne q (List.mem_cons_of_mem _ hq))]
      exact lookup_insertEntry_ne (Ne.symm (hne p (List.mem_cons_self ..))) m.entries
  have h1 : (SMap.ofList l).get? k = none := by
    rw [SMap.ofList, go SMap.empty l (fun p hp heq => absent (List.mem_map.2 ⟨p, hp, heq⟩))]
    rfl
  unfold WorkItem.raw Json.mkObj Json.getObjVal?
  simp only [h1]
  rfl

/-- Seam proof: `encodeFixItemPoolBody` and `encodeRescueItemPoolBody` always produce JSON objects accepted by `WorkItem.decode`. -/
theorem decode_encodeFixItemPoolBody (ctx : RedMainWakeContext) (offendingSha : String) (paths : List String)
    (hproj : WorkItem.validProject (stewardProjectSlug ctx.steward) = true) :
    WorkItem.decode (encodeFixItemPoolBody ctx offendingSha paths) =
      .ok { intent := s!"Diagnose and fix the regression introduced by {offendingSha} (reverted on main; touched: {if paths.isEmpty then "discover" else ",".intercalate paths})."
          , doneWhen := "implemented cleanly, zero warnings, Tier 1 green"
          , files := some (if paths.isEmpty then "discover" else ",".intercalate paths)
          , project := stewardProjectSlug ctx.steward
          , mock := none
          , routeClass := none
          , routeReasoning := none
          , taskKind := some "red_main_fix" } := by
  unfold encodeFixItemPoolBody
  dsimp only
  let projSlug := stewardProjectSlug ctx.steward
  let filesStr := if paths.isEmpty then "discover" else ",".intercalate paths
  let title := s!"Fix red main caused by {offendingSha}"
  let intent := s!"Diagnose and fix the regression introduced by {offendingSha} (reverted on main; touched: {filesStr})."
  let members : List (String × Json) := [
    ("project", .str projSlug),
    ("project_id", .str ctx.projectId),
    ("item_id", .str (uuidFromTag s!"fix:{ctx.projectId}:{offendingSha}")),
    ("title", .str title),
    ("intent", .str intent),
    ("done_when", .str "implemented cleanly, zero warnings, Tier 1 green"),
    ("files", .str filesStr),
    ("keys", Json.arr (paths.map fun f => Json.str s!"file:{f}").toArray),
    ("deps", Json.arr #[]),
    ("priority", toJson 0),
    ("reply_to", .str ctx.steward),
    ("class", .str "impl"),
    ("needs", Json.arr #[.str "lean"]),
    ("retries", toJson 1),
    ("task_kind", .str "red_main_fix"),
    ("offending_sha", .str offendingSha)
  ]
  have hkeys_eq : members.map Prod.fst =
      ["project", "project_id", "item_id", "title", "intent", "done_when", "files", "keys", "deps", "priority", "reply_to", "class", "needs", "retries", "task_kind", "offending_sha"] := rfl
  have hnd : (members.map Prod.fst).Nodup := by rw [hkeys_eq]; decide
  have h_intent := pool_raw_mem members hnd "intent" (.str intent) (by simp [members])
  have h_done := pool_raw_mem members hnd "done_when" (.str "implemented cleanly, zero warnings, Tier 1 green") (by simp [members])
  have h_proj := pool_raw_mem members hnd "project" (.str projSlug) (by simp [members])
  have h_files := pool_raw_mem members hnd "files" (.str filesStr) (by simp [members])
  have h_mock := pool_raw_none members "mock" (by rw [hkeys_eq]; decide)
  have h_rc := pool_raw_none members "route_class" (by rw [hkeys_eq]; decide)
  have h_rr := pool_raw_none members "route_reasoning" (by rw [hkeys_eq]; decide)
  have h_tk := pool_raw_mem members hnd "task_kind" (.str "red_main_fix") (by simp [members])
  change WorkItem.decode (Json.mkObj members) = _
  have hobj : WorkItem.decode (Json.mkObj members) = WorkItem.decodeFields (WorkItem.raw (Json.mkObj members)) := rfl
  rw [hobj]
  unfold WorkItem.decodeFields
  rw [h_intent, h_done, h_proj, h_files, h_mock, h_rc, h_rr, h_tk]
  simp only [WorkItem.reqStr, WorkItem.reqProject, WorkItem.optStr, projSlug, filesStr, hproj]
  rfl

theorem decode_encodeRescueItemPoolBody (ctx : RedMainWakeContext) (itemId patchDir : String) (paths : List String)
    (hproj : WorkItem.validProject (stewardProjectSlug ctx.steward) = true) :
    WorkItem.decode (encodeRescueItemPoolBody ctx itemId patchDir paths) =
      .ok { intent := s!"Apply and land preserved patch at '{patchDir}change.patch' for item '{itemId}' (touched: {if paths.isEmpty then "discover" else ",".intercalate paths})."
          , doneWhen := "implemented cleanly, zero warnings, Tier 1 green"
          , files := some (if paths.isEmpty then "discover" else ",".intercalate paths)
          , project := stewardProjectSlug ctx.steward
          , mock := none
          , routeClass := none
          , routeReasoning := none
          , taskKind := some "kept_patch_rescue" } := by
  unfold encodeRescueItemPoolBody
  dsimp only
  let projSlug := stewardProjectSlug ctx.steward
  let filesStr := if paths.isEmpty then "discover" else ",".intercalate paths
  let title := s!"Rescue kept patch for {itemId}"
  let intent := s!"Apply and land preserved patch at '{patchDir}change.patch' for item '{itemId}' (touched: {filesStr})."
  let members : List (String × Json) := [
    ("project", .str projSlug),
    ("project_id", .str ctx.projectId),
    ("item_id", .str (uuidFromTag s!"rescue:{ctx.projectId}:{itemId}")),
    ("title", .str title),
    ("intent", .str intent),
    ("done_when", .str "implemented cleanly, zero warnings, Tier 1 green"),
    ("files", .str filesStr),
    ("keys", Json.arr (paths.map fun f => Json.str s!"file:{f}").toArray),
    ("deps", Json.arr #[]),
    ("priority", toJson 0),
    ("reply_to", .str ctx.steward),
    ("class", .str "impl"),
    ("needs", Json.arr #[.str "lean"]),
    ("retries", toJson 1),
    ("task_kind", .str "kept_patch_rescue"),
    ("patch_dir", .str patchDir)
  ]
  have hkeys_eq : members.map Prod.fst =
      ["project", "project_id", "item_id", "title", "intent", "done_when", "files", "keys", "deps", "priority", "reply_to", "class", "needs", "retries", "task_kind", "patch_dir"] := rfl
  have hnd : (members.map Prod.fst).Nodup := by rw [hkeys_eq]; decide
  have h_intent := pool_raw_mem members hnd "intent" (.str intent) (by simp [members])
  have h_done := pool_raw_mem members hnd "done_when" (.str "implemented cleanly, zero warnings, Tier 1 green") (by simp [members])
  have h_proj := pool_raw_mem members hnd "project" (.str projSlug) (by simp [members])
  have h_files := pool_raw_mem members hnd "files" (.str filesStr) (by simp [members])
  have h_mock := pool_raw_none members "mock" (by rw [hkeys_eq]; decide)
  have h_rc := pool_raw_none members "route_class" (by rw [hkeys_eq]; decide)
  have h_rr := pool_raw_none members "route_reasoning" (by rw [hkeys_eq]; decide)
  have h_tk := pool_raw_mem members hnd "task_kind" (.str "kept_patch_rescue") (by simp [members])
  change WorkItem.decode (Json.mkObj members) = _
  have hobj : WorkItem.decode (Json.mkObj members) = WorkItem.decodeFields (WorkItem.raw (Json.mkObj members)) := rfl
  rw [hobj]
  unfold WorkItem.decodeFields
  rw [h_intent, h_done, h_proj, h_files, h_mock, h_rc, h_rr, h_tk]
  simp only [WorkItem.reqStr, WorkItem.reqProject, WorkItem.optStr, projSlug, filesStr, hproj]
  rfl

/-- Every `redMainAskToRow` result is a well-formed 7-part `lung.asks` row. -/
theorem redMainAskToRow_wellFormed (ctx : RedMainWakeContext) (reason : StewardRedMain.AskReason)
    (ref : String) (paths : List String) :
    (redMainAskToRow ctx reason ref paths).wellFormed = true := by
  cases reason <;>
    simp [redMainAskToRow, StewardAskPersist.AskPersistRow.wellFormed, redMainAskReasonCode, toString] <;>
    decide

/-- Non-vacuity witness for `decode_encodeFixItemPoolBody` and `decode_encodeRescueItemPoolBody`: `stewardProjectSlug "steward:proj"` satisfies `WorkItem.validProject`, so both pool-body encoders decode to `.ok`. -/
example :
    WorkItem.validProject (stewardProjectSlug "steward:proj") = true ∧
    (WorkItem.decode (encodeFixItemPoolBody
      { wakeId := "w-1", projectId := "p-1", tenantId := "t-1", steward := "steward:proj",
        stewardIdentityId := "id-1", ownerInbox := "inbox_owner", recipient := "owner",
        poolQueue := "pool",
        policy := { stewardId := "steward:proj", recorderId := "ci", protectedPaths := [], discardRequested := false } }
      "abc123" ["spec/A.lean"])).toOption.isSome = true ∧
    (WorkItem.decode (encodeRescueItemPoolBody
      { wakeId := "w-1", projectId := "p-1", tenantId := "t-1", steward := "steward:proj",
        stewardIdentityId := "id-1", ownerInbox := "inbox_owner", recipient := "owner",
        poolQueue := "pool",
        policy := { stewardId := "steward:proj", recorderId := "ci", protectedPaths := [], discardRequested := false } }
      "item-1" "kept/item-1/" ["spec/A.lean"])).toOption.isSome = true := by
  decide +kernel


end LungSpec.StewardRun.RedMain

