import LeanJson.Compat
import LungSpec.QueueCli
import LungSpec.StewardWakes
import LungSpec.StewardShadow
import LungSpec.StewardAskPersist
import LungSpec.StewardHygieneWake
import LungSpec.StewardRun.Sql
import LungSpec.StewardRun.PlanWaveTypes

/-! # LungSpec.StewardRun.Hygiene: Duty 10 (`hygiene_wake`) execution and non-vacuity witnesses

Pure decoders, effectful handlers, theorems, and non-vacuity witnesses extracted from `LungSpec.StewardRun` (I-27):
- Decoders: `decodeWorktreeCandidateOpt`, `decodeRepoCacheCandidateOpt`
- Effect encoder: `encodeHygieneEffect`
- Execution state & port slice: `HygieneWakeStats`, `HygienePorts`
- Sequential effect runner: `performHygieneEffects`
- Wake handler: `runHygieneWake`
- Theorems & non-vacuity witnesses: `runHygieneWake_duplicate_no_side_effects`,
  `performHygieneEffects_shadow_never_mutates`, `HygieneSeen`, `traceHygienePorts`,
  and `#guard` witness covering shadow dry-run, duplicate idempotency, live `floor_credential`
  escalation, and live worktree prune + host timestamp update.

Does not import `LungSpec.StewardRun` (avoids import cycles before downstream wiring).
Note: awaits line-1 `module` opt-in once its upstream dependencies (`StewardWakes`, `StewardShadow`,
`StewardAskPersist`, `StewardHygieneWake`, `StewardRun.Sql`) become `module`s.
Generic: no host, project, person, or vendor is named; everything is data. -/

namespace LungSpec.StewardRun.Hygiene

open LeanJson.Compat
open LungSpec.StewardWakes
open LungSpec.StewardShadow
open LungSpec.StewardRun (uuidFromTag)
open LungSpec.StewardRun.PlanWave (strOr decodeStringArr stewardProjectSlug)

private def boolOr (j : Json) (k : String) (d : Bool) : Bool :=
  match j.getObjVal? k with | .ok (.bool b) => b | _ => d

private def decodeObjArray {α : Type} (j : Json) (k : String) (f : Json → Option α) : List α :=
  match j.getObjVal? k with
  | .ok (.arr xs) => xs.toList.filterMap f
  | _ => []

/-- Minimal port capabilities required by Duty 10 (`hygiene_wake`). -/
structure HygienePorts (m : Type → Type) where
  querySeenWakes     : String → m (Except QueueCli.Err (List String))
  queryAsks          : String → m (Except QueueCli.Err (List String))
  writeProposal      : ShadowProposal → m (Except String Unit)
  writeAsk           : StewardAskPersist.AskPersistRow → m (Except QueueCli.Err Unit)
  writeReport        : StewardReportRow → m (Except String Unit)
  listHygieneScopes  : m (Option (List ScopeSweep.Scope))
  listHygieneScratch : String → List String → m (Option (List ScratchSweep.Candidate))
  execHygieneEffect  : StewardHygieneWake.HygieneEffect → m (Except String Unit)
  nowMs              : m Nat
  out                : String → m Unit
  errLine            : String → m Unit
  decodeAskRow       : String → Option StewardAskPersist.ExistingAsk
  formatIso          : Nat → String

/-- Decode a `StewardHygieneWake.WorktreeCandidate` from JSON. -/
def decodeWorktreeCandidateOpt (j : Json) : Option StewardHygieneWake.WorktreeCandidate := do
  let path ← (j.getObjValAs? String "path").toOption
  let branch := strOr j "branch" ""
  let mergedIntoMain := boolOr j "merged_into_main" false
  let hasUncommittedChanges := boolOr j "has_uncommitted_changes" true
  let hasActiveWorker := boolOr j "has_active_worker" false
  let safePath := boolOr j "safe_path" false
  pure { path, branch, mergedIntoMain, hasUncommittedChanges, hasActiveWorker, safePath }

/-- Decode a `StewardHygieneWake.RepoCacheCandidate` from JSON. -/
def decodeRepoCacheCandidateOpt (j : Json) : Option StewardHygieneWake.RepoCacheCandidate := do
  let repoId ← (j.getObjValAs? String "repo_id").toOption
  let path ← (j.getObjValAs? String "path").toOption
  let archived := boolOr j "archived" false
  let hasActiveWorker := boolOr j "has_active_worker" false
  let lastUsedSec := (j.getObjValAs? Nat "last_used_sec").toOption
  let safePath := boolOr j "safe_path" false
  pure { repoId, path, archived, hasActiveWorker, lastUsedSec, safePath }

/-- Encode a `StewardHygieneWake.HygieneEffect` as JSON (used for shadow proposals, reports, and stdout). -/
def encodeHygieneEffect : StewardHygieneWake.HygieneEffect → Json
  | .say line =>
    Json.mkObj [("effect", .str "say"), ("line", .str line)]
  | .logDryRun sum =>
    Json.mkObj [
      ("effect", .str "log_dry_run"),
      ("host_id", .str sum.hostId),
      ("would_stop_scopes", Json.arr (sum.wouldStopScopes.map Json.str).toArray),
      ("would_remove_scratch", Json.arr (sum.wouldRemoveScratch.map Json.str).toArray),
      ("would_prune_worktrees", Json.arr (sum.wouldPruneWorktrees.map Json.str).toArray),
      ("would_prune_repo_caches", Json.arr (sum.wouldPruneRepoCaches.map Json.str).toArray)
    ]
  | .stopScope unit =>
    Json.mkObj [("effect", .str "stop_scope"), ("unit", .str unit)]
  | .removeScratch path =>
    Json.mkObj [("effect", .str "remove_scratch"), ("path", .str path)]
  | .pruneWorktree path =>
    Json.mkObj [("effect", .str "prune_worktree"), ("path", .str path)]
  | .pruneRepoCache path =>
    Json.mkObj [("effect", .str "prune_repo_cache"), ("path", .str path)]
  | .updateHostProfileTimestamp hostId atSec =>
    Json.mkObj [("effect", .str "update_host_profile_timestamp"), ("host_id", .str hostId), ("at_sec", toJson atSec)]
  | .askOwner row =>
    Json.mkObj [
      ("effect", .str "ask_owner"),
      ("ask_id", .str row.askId),
      ("reason_code", .str row.reasonCode),
      ("thread_key", .str row.threadKey),
      ("floored", toJson row.floored)
    ]

/-- Accumulated execution counts for Duty 10 (`StewardHygieneWake`). -/
structure HygieneWakeStats where
  proposalsWritten  : Nat := 0
  says              : Nat := 0
  dryRuns           : Nat := 0
  scopesStopped     : Nat := 0
  scratchRemoved    : Nat := 0
  worktreesPruned   : Nat := 0
  repoCachesPruned  : Nat := 0
  timestampsUpdated : Nat := 0
  asksWritten       : Nat := 0
  deriving DecidableEq, Repr

/-- Execute `StewardHygieneWake.HygieneEffect`s sequentially via `HygienePorts m`
    (idempotent; shadow mode writes proposals only and never mutates host/repo/asks). -/
def performHygieneEffects {m : Type → Type} [Monad m] (p : HygienePorts m)
    (askCtx : StewardAskPersist.AskContext) (nowIso : String) (mode : StewardWakes.Mode)
    (existingAsks : List StewardAskPersist.ExistingAsk) (factsJson : Json) (idx : Nat)
    (st : HygieneWakeStats) : List StewardHygieneWake.HygieneEffect → m (Except (String × Nat) HygieneWakeStats)
  | [] => pure (.ok st)
  | eff :: rest => do
    match mode with
    | .shadow =>
      let prop : ShadowProposal := {
        proposalId := uuidFromTag s!"proposal:{askCtx.projectId}:{askCtx.wakeId}:hygiene:{idx}"
        projectId := askCtx.projectId
        stewardIdentityId := askCtx.stewardIdentityId
        wakeId := askCtx.wakeId
        wakeKind := .outcomeWake
        actionKind := match eff with
          | .askOwner _ => .askOwner
          | .say _ | .logDryRun _ => .quiet
          | _ => .alert
        proposedAction := encodeHygieneEffect eff
        planFacts := factsJson
        queueFacts := Json.mkObj [("hygiene_wake", .bool true)]
        proposedAt := nowIso
      }
      match ← p.writeProposal prop with
      | .ok () =>
        let dryInc := match eff with | .logDryRun _ => 1 | _ => 0
        let sayInc := match eff with | .say _ => 1 | _ => 0
        performHygieneEffects p askCtx nowIso mode existingAsks factsJson (idx + 1)
          { st with
            proposalsWritten := st.proposalsWritten + 1
            dryRuns := st.dryRuns + dryInc
            says := st.says + sayInc } rest
      | .error msg => pure (.error (s!"lung-steward: writeProposal: {msg}", QueueCli.exitRefused))
    | .live =>
      match eff with
      | .say _ =>
        performHygieneEffects p askCtx nowIso mode existingAsks factsJson (idx + 1)
          { st with says := st.says + 1 } rest
      | .logDryRun _ =>
        performHygieneEffects p askCtx nowIso mode existingAsks factsJson (idx + 1)
          { st with dryRuns := st.dryRuns + 1 } rest
      | .stopScope _ =>
        match ← p.execHygieneEffect eff with
        | .error msg => pure (.error (s!"lung-steward: execHygieneEffect: {msg}", QueueCli.exitRefused))
        | .ok () =>
          performHygieneEffects p askCtx nowIso mode existingAsks factsJson (idx + 1)
            { st with scopesStopped := st.scopesStopped + 1 } rest
      | .removeScratch _ =>
        match ← p.execHygieneEffect eff with
        | .error msg => pure (.error (s!"lung-steward: execHygieneEffect: {msg}", QueueCli.exitRefused))
        | .ok () =>
          performHygieneEffects p askCtx nowIso mode existingAsks factsJson (idx + 1)
            { st with scratchRemoved := st.scratchRemoved + 1 } rest
      | .pruneWorktree _ =>
        match ← p.execHygieneEffect eff with
        | .error msg => pure (.error (s!"lung-steward: execHygieneEffect: {msg}", QueueCli.exitRefused))
        | .ok () =>
          performHygieneEffects p askCtx nowIso mode existingAsks factsJson (idx + 1)
            { st with worktreesPruned := st.worktreesPruned + 1 } rest
      | .pruneRepoCache _ =>
        match ← p.execHygieneEffect eff with
        | .error msg => pure (.error (s!"lung-steward: execHygieneEffect: {msg}", QueueCli.exitRefused))
        | .ok () =>
          performHygieneEffects p askCtx nowIso mode existingAsks factsJson (idx + 1)
            { st with repoCachesPruned := st.repoCachesPruned + 1 } rest
      | .updateHostProfileTimestamp .. =>
        match ← p.execHygieneEffect eff with
        | .error msg => pure (.error (s!"lung-steward: execHygieneEffect: {msg}", QueueCli.exitRefused))
        | .ok () =>
          performHygieneEffects p askCtx nowIso mode existingAsks factsJson (idx + 1)
            { st with timestampsUpdated := st.timestampsUpdated + 1 } rest
      | .askOwner row =>
        if StewardAskPersist.hasOpenAsk existingAsks row.threadKey then
          performHygieneEffects p askCtx nowIso mode existingAsks factsJson (idx + 1) st rest
        else
          match ← p.writeAsk row with
          | .error e => pure (.error (e.message, e.exit))
          | .ok () =>
            let existing' := { askId := row.askId, threadKey := row.threadKey, status := .open } :: existingAsks
            performHygieneEffects p askCtx nowIso mode existing' factsJson (idx + 1)
              { st with asksWritten := st.asksWritten + 1 } rest

/-- Handle a Duty 10 `hygiene_wake` via `StewardHygieneWake.stepHygieneWake`. -/
def runHygieneWake {m : Type → Type} [Monad m] (p : HygienePorts m) (j : Json)
    (mode : StewardWakes.Mode := .live) : m Nat := do
  let w ← match StewardHygieneWake.decodeWake? j with
    | some w => pure w
    | none => do p.errLine "lung-steward: invalid hygiene_wake"; return QueueCli.exitRefused
  let wakeId := strOr j "wake_id" w.idempotencyKey
  if wakeId.isEmpty then
    p.errLine "lung-steward: wake_id must be non-empty"
    return QueueCli.exitRefused
  let seenWakes ← match ← p.querySeenWakes w.projectId with
    | .ok ls => pure ls
    | .error e => do p.errLine e.message; return e.exit
  let duplicate := seenWakes.contains wakeId
  let modeStr := match mode with | .shadow => "shadow" | .live => "live"
  if duplicate then
    let outJson := Json.mkObj [
      ("mode", .str modeStr),
      ("kind", .str StewardHygieneWake.hygieneWakeKind),
      ("wake_id", .str wakeId),
      ("project_id", .str w.projectId),
      ("host_id", .str w.hostId),
      ("duplicate", toJson true),
      ("effects", Json.arr #[]),
      ("proposals_written", toJson 0),
      ("says", toJson 0),
      ("dry_runs", toJson 0),
      ("scopes_stopped", toJson 0),
      ("scratch_removed", toJson 0),
      ("worktrees_pruned", toJson 0),
      ("repo_caches_pruned", toJson 0),
      ("timestamps_updated", toJson 0),
      ("asks_written", toJson 0)
    ]
    p.out outJson.compress
    return QueueCli.exitOk
  let tenantId := strOr j "tenant_id" (uuidFromTag "tenant:default")
  let stewardIdentityId := strOr j "steward_identity_id" (uuidFromTag s!"steward:{w.projectId}:{w.steward}")
  let askCtx : StewardAskPersist.AskContext := {
    tenantId := tenantId
    projectId := w.projectId
    stewardIdentityId := stewardIdentityId
    wakeId := wakeId
  }
  let askLines ← match ← p.queryAsks w.projectId with
    | .ok ls => pure ls
    | .error e => do p.errLine e.message; return e.exit
  let existingAsks := askLines.filterMap p.decodeAskRow
  let includesCredentialAction := boolOr j "includes_credential_action" false
  let scopeSlice := (j.getObjValAs? String "scope_slice").toOption
  let orphanScopeGraceS := (j.getObjValAs? Nat "orphan_scope_grace_s").toOption
  let claimedScopes := decodeStringArr j "claimed_scopes"
  let scratchRoot := (j.getObjValAs? String "scratch_root").toOption
  let scratchGraceS := (j.getObjValAs? Nat "scratch_grace_s").toOption
  let claimedScratch := decodeStringArr j "claimed_scratch"
  let repoCacheGraceS := (j.getObjValAs? Nat "repo_cache_grace_s").toOption
  let worktrees := decodeObjArray j "worktrees" decodeWorktreeCandidateOpt
  let repoCaches := decodeObjArray j "repo_caches" decodeRepoCacheCandidateOpt
  let listedScopes ←
    if includesCredentialAction then pure none
    else match scopeSlice with
      | some _ => p.listHygieneScopes
      | none => pure none
  let scratchCandidates ←
    if includesCredentialAction then pure none
    else match scratchRoot with
      | some root => p.listHygieneScratch root claimedScratch
      | none => pure none
  let inp : StewardHygieneWake.HygieneInputs := {
    mode := mode
    askCtx := askCtx
    existingAsks := existingAsks
    scopeSlice := scopeSlice
    orphanScopeGraceS := orphanScopeGraceS
    claimedScopes := claimedScopes
    listedScopes := listedScopes
    scratchRoot := scratchRoot
    scratchGraceS := scratchGraceS
    claimedScratch := claimedScratch
    scratchCandidates := scratchCandidates
    worktrees := worktrees
    repoCaches := repoCaches
    repoCacheGraceS := repoCacheGraceS
    includesCredentialAction := includesCredentialAction
  }
  let nowSec := (← p.nowMs) / 1000
  let nowIso := p.formatIso nowSec
  let effs := StewardHygieneWake.stepHygieneWake w inp
  let factsJson := Json.mkObj [
    ("kind", .str StewardHygieneWake.hygieneWakeKind),
    ("host_id", .str w.hostId),
    ("includes_credential_action", toJson includesCredentialAction),
    ("worktree_count", toJson worktrees.length),
    ("repo_cache_count", toJson repoCaches.length)
  ]
  let st ← match ← performHygieneEffects p askCtx nowIso mode existingAsks factsJson 0 {} effs with
    | .error (msg, code) => do p.errLine msg; return code
    | .ok res => pure res
  let reportBody := Json.mkObj [
    ("kind", .str StewardHygieneWake.hygieneWakeKind),
    ("wake_id", .str wakeId),
    ("project_id", .str w.projectId),
    ("host_id", .str w.hostId),
    ("effects", Json.arr (effs.map encodeHygieneEffect).toArray)
  ]
  if mode == .live then
    let rep : StewardReportRow := {
      reportId := uuidFromTag s!"report:{w.projectId}:{wakeId}"
      projectId := w.projectId
      stewardIdentityId := stewardIdentityId
      recipient := strOr j "recipient" (stewardProjectSlug w.steward)
      reportBody := reportBody
      summaryText := s!"{StewardHygieneWake.hygieneWakeKind} {w.hostId}: {effs.length} effect(s)"
      narrativeMd := ""
      cursorOutcomeAtUs := 0
      cursorOutcomeMsgId := 0
      reportedAt := nowIso
    }
    match ← p.writeReport rep with
    | .ok () => pure ()
    | .error msg => do p.errLine s!"lung-steward: writeReport: {msg}"; return QueueCli.exitRefused
  let outJson := Json.mkObj [
    ("mode", .str modeStr),
    ("kind", .str StewardHygieneWake.hygieneWakeKind),
    ("wake_id", .str wakeId),
    ("project_id", .str w.projectId),
    ("host_id", .str w.hostId),
    ("duplicate", toJson false),
    ("effects", Json.arr (effs.map encodeHygieneEffect).toArray),
    ("proposals_written", toJson st.proposalsWritten),
    ("says", toJson st.says),
    ("dry_runs", toJson st.dryRuns),
    ("scopes_stopped", toJson st.scopesStopped),
    ("scratch_removed", toJson st.scratchRemoved),
    ("worktrees_pruned", toJson st.worktreesPruned),
    ("repo_caches_pruned", toJson st.repoCachesPruned),
    ("timestamps_updated", toJson st.timestampsUpdated),
    ("asks_written", toJson st.asksWritten)
  ]
  p.out outJson.compress
  pure QueueCli.exitOk

/-! ## Duty 10 theorems & non-vacuity witnesses -/

/-- Trace events recorded by `traceHygienePorts` for Duty 10 theorems and non-vacuity witnesses. -/
inductive HygieneSeen where
  | querySeenWakes
  | queryAsks
  | writeProposal (kind : ActionKind)
  | writeAsk (threadKey reasonCode : String)
  | writeReport (recipient : String)
  | listHygieneScopes
  | listHygieneScratch (root : String)
  | execHygieneEffect (eff : StewardHygieneWake.HygieneEffect)
  | out (t : String)
  | errLine (t : String)
  deriving DecidableEq, Repr

/-- Pure `StateM` port implementation for Duty 10 theorems and non-vacuity witnesses. -/
def traceHygienePorts (seenRes : Except QueueCli.Err (List String) := .ok [])
    (asksRes : Except QueueCli.Err (List String) := .ok [])
    (hygieneScopesRes : Option (List ScopeSweep.Scope) := none)
    (hygieneScratchRes : Option (List ScratchSweep.Candidate) := none) :
    HygienePorts (StateM (List HygieneSeen)) where
  querySeenWakes _ := do modify (· ++ [.querySeenWakes]); pure seenRes
  queryAsks _ := do modify (· ++ [.queryAsks]); pure asksRes
  writeProposal prop := do modify (· ++ [.writeProposal prop.actionKind]); pure (.ok ())
  writeAsk a := do modify (· ++ [.writeAsk a.threadKey a.reasonCode]); pure (.ok ())
  writeReport r := do modify (· ++ [.writeReport r.recipient]); pure (.ok ())
  listHygieneScopes := do modify (· ++ [.listHygieneScopes]); pure hygieneScopesRes
  listHygieneScratch root _ := do modify (· ++ [.listHygieneScratch root]); pure hygieneScratchRes
  execHygieneEffect eff := do modify (· ++ [.execHygieneEffect eff]); pure (.ok ())
  nowMs := pure 1700000000000
  out t := modify (· ++ [.out t])
  errLine t := modify (· ++ [.errLine t])
  decodeAskRow _ := none
  formatIso secs := toString secs

/-- `runHygieneWake` deduplicates on `wakeId ∈ seenWakes` without listing scopes/scratch,
    executing hygiene effects, or persisting asks. -/
theorem runHygieneWake_duplicate_no_side_effects (j : Json) (w : StewardHygieneWake.HygieneWake)
    (hdec : StewardHygieneWake.decodeWake? j = some w)
    (hnonempty : (strOr j "wake_id" w.idempotencyKey).isEmpty = false)
    (mode : StewardWakes.Mode) :
    let wakeId := strOr j "wake_id" w.idempotencyKey
    let res := (runHygieneWake (traceHygienePorts (seenRes := .ok [wakeId])) j mode).run []
    res.1 = QueueCli.exitOk ∧
    HygieneSeen.listHygieneScopes ∉ res.2 ∧
    (∀ r, HygieneSeen.listHygieneScratch r ∉ res.2) ∧
    (∀ eff, HygieneSeen.execHygieneEffect eff ∉ res.2) ∧
    (∀ a b, HygieneSeen.writeAsk a b ∉ res.2) := by
  simp [runHygieneWake, hdec, hnonempty, traceHygienePorts, StateT.run, bind, StateT.bind, pure, StateT.pure,
    modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet]

/-- `performHygieneEffects` in `.shadow` mode never executes host/repo mutations or persists `lung.asks` rows. -/
theorem performHygieneEffects_shadow_never_mutates
    (p : HygienePorts (StateM (List HygieneSeen)))
    (askCtx : StewardAskPersist.AskContext) (nowIso : String)
    (existingAsks : List StewardAskPersist.ExistingAsk)
    (factsJson : Json) (idx : Nat) (st : HygieneWakeStats)
    (effs : List StewardHygieneWake.HygieneEffect)
    (hp_prop : ∀ prop, p.writeProposal prop =
      (do modify (· ++ [.writeProposal prop.actionKind]); pure (.ok ()))) :
    let res := (performHygieneEffects p askCtx nowIso .shadow existingAsks factsJson idx st effs).run []
    (∀ eff, HygieneSeen.execHygieneEffect eff ∉ res.2) ∧
    (∀ a b, HygieneSeen.writeAsk a b ∉ res.2) := by
  have hgen : ∀ idx st trace,
      let res := (performHygieneEffects p askCtx nowIso .shadow existingAsks factsJson idx st effs).run trace
      (∀ eff, HygieneSeen.execHygieneEffect eff ∉ trace → HygieneSeen.execHygieneEffect eff ∉ res.2) ∧
      (∀ a b, HygieneSeen.writeAsk a b ∉ trace → HygieneSeen.writeAsk a b ∉ res.2) := by
    induction effs with
    | nil =>
      intro idx st trace
      simp [performHygieneEffects, StateT.run, pure, StateT.pure]
    | cons eff rest ih =>
      intro idx st trace
      simp only [performHygieneEffects, hp_prop, StateT.run, bind, StateT.bind, pure, StateT.pure,
        modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet]
      let ak := match eff with
        | .askOwner _ => ActionKind.askOwner
        | .say _ | .logDryRun _ => .quiet
        | _ => .alert
      let dryInc := match eff with | .logDryRun _ => 1 | _ => 0
      let sayInc := match eff with | .say _ => 1 | _ => 0
      have ih' := ih (idx + 1)
        { st with
          proposalsWritten := st.proposalsWritten + 1
          dryRuns := st.dryRuns + dryInc
          says := st.says + sayInc }
        (trace ++ [.writeProposal ak])
      refine ⟨fun e h => ih'.1 e (by simp [h]),
              fun a b h => ih'.2 a b (by simp [h])⟩
  have h0 := hgen idx st []
  exact ⟨fun e => h0.1 e (by simp), fun a b => h0.2 a b (by simp)⟩

/- Non-vacuity witness: `runHygieneWake` handles `hygiene_wake` across
   shadow dry-run, duplicate `wake_id` idempotency, live `floor_credential` escalation,
   and live worktree prune + host timestamp update. -/
#guard
  let hygieneShadowJ := Json.mkObj [
    ("kind", .str "hygiene_wake"),
    ("steward", .str "steward:lung"),
    ("project_id", .str "00000000-0000-7000-8000-000000000001"),
    ("host_id", .str "host-a"),
    ("wake_id", .str "hyg-1"),
    ("trigger_kind", .str "scheduled_slot"),
    ("period", toJson (60 : Nat)),
    ("slot", toJson (1 : Nat)),
    ("at_sec", toJson (100 : Nat)),
    ("worktrees", Json.arr #[
      Json.mkObj [("path", .str "/wt/old"), ("branch", .str "agent/old"), ("merged_into_main", .bool true), ("has_uncommitted_changes", .bool false), ("has_active_worker", .bool false), ("safe_path", .bool true)]
    ])
  ]
  let hygieneCredJ := Json.mkObj [
    ("kind", .str "hygiene_wake"),
    ("steward", .str "steward:lung"),
    ("project_id", .str "00000000-0000-7000-8000-000000000001"),
    ("host_id", .str "host-a"),
    ("wake_id", .str "hyg-cred"),
    ("trigger_kind", .str "scheduled_slot"),
    ("period", toJson (60 : Nat)),
    ("slot", toJson (2 : Nat)),
    ("at_sec", toJson (100 : Nat)),
    ("includes_credential_action", .bool true)
  ]
  let rHygShadow := (runHygieneWake traceHygienePorts hygieneShadowJ .shadow).run []
  let rHygDup := (runHygieneWake (traceHygienePorts (seenRes := .ok ["hyg-1"])) hygieneShadowJ .live).run []
  let rHygCred := (runHygieneWake traceHygienePorts hygieneCredJ .live).run []
  let rHygLive := (runHygieneWake traceHygienePorts hygieneShadowJ .live).run []
  rHygShadow.1 == QueueCli.exitOk &&
  rHygShadow.2.contains (HygieneSeen.writeProposal .quiet) &&
  !(rHygShadow.2.any fun s => match s with | .execHygieneEffect _ => true | .writeAsk _ _ => true | _ => false) &&
  rHygDup.1 == QueueCli.exitOk &&
  !(rHygDup.2.any fun s => match s with | .execHygieneEffect _ => true | .writeAsk _ _ => true | _ => false) &&
  rHygCred.1 == QueueCli.exitOk &&
  rHygCred.2.contains (HygieneSeen.writeAsk "steward:00000000-0000-7000-8000-000000000001:hygiene_floor_credential:host-a:hyg-cred" "floor_credential") &&
  !(rHygCred.2.any fun s => match s with | .execHygieneEffect _ => true | _ => false) &&
  rHygLive.1 == QueueCli.exitOk &&
  rHygLive.2.contains (HygieneSeen.execHygieneEffect (.pruneWorktree "/wt/old")) &&
  rHygLive.2.contains (HygieneSeen.execHygieneEffect (.updateHostProfileTimestamp "host-a" 100))

end LungSpec.StewardRun.Hygiene
