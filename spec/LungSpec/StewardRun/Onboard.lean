import LeanJson.Compat
import LungSpec.QueueCli
import LungSpec.StewardWakes
import LungSpec.StewardShadow
import LungSpec.StewardAskPersist
import LungSpec.StewardOnboardWake
import LungSpec.StewardRun.Sql
import LungSpec.StewardRun.PlanWaveTypes

/-! # LungSpec.StewardRun.Onboard: Duty 8 (`onboard_request`) execution, duplicate-idempotency theorem, and non-vacuity witnesses

Pure effectful handler, encoder, theorem, and non-vacuity witnesses extracted from `LungSpec.StewardRun` (I-27):
- Minimal port capability slice: `OnboardPorts` (avoiding import cycles with `LungSpec.StewardRun`)
- Effect encoder: `encodeOnboardEffect`
- Execution state: `OnboardWakeStats`
- Sequential effect runner: `performOnboardEffects`
- Wake handler: `runOnboardWake`
- Trace harness & proofs: `OnboardSeen`, `traceOnboardPorts`,
  `runOnboardWake_duplicate_no_side_effects`, `performOnboardEffects_shadow_never_mutates`,
  and `#guard` witness covering shadow `logDryRun`, duplicate idempotency, live `applyOnboardSql` +
  `applyAdditiveMigration`, `floor_credential` escalation, and inline-secret refusal.

Does not import `LungSpec.StewardRun` (avoids import cycles before downstream wiring).
Note: awaits line-1 `module` opt-in once its upstream dependencies (`StewardWakes`, `StewardShadow`,
`StewardAskPersist`, `StewardOnboardWake`, `StewardRun.Sql`) become `module`s.
Generic: no host, project, person, or vendor is named; everything is data. -/

namespace LungSpec.StewardRun.Onboard

open LeanJson.Compat
open LungSpec.StewardWakes
open LungSpec.StewardShadow
open LungSpec.StewardRun (uuidFromTag)
open LungSpec.StewardRun.PlanWave (strOr natOr stewardProjectSlug)

private def boolOr (j : Json) (k : String) (d : Bool) : Bool :=
  match j.getObjVal? k with | .ok (.bool b) => b | _ => d

/-- Minimal port capabilities required by Duty 8 (`onboard_request`). -/
structure OnboardPorts (m : Type → Type) where
  querySeenWakes    : String → m (Except QueueCli.Err (List String))
  queryAsks         : String → m (Except QueueCli.Err (List String))
  writeProposal     : ShadowProposal → m (Except String Unit)
  writeAsk          : StewardAskPersist.AskPersistRow → m (Except QueueCli.Err Unit)
  writeReport       : StewardReportRow → m (Except String Unit)
  loadOnboardInputs : StewardWakes.Mode → StewardAskPersist.AskContext → List StewardAskPersist.ExistingAsk →
                        String → Option String → Bool → Bool → m StewardOnboardWake.OnboardInputs
  execOnboardEffect : StewardOnboardWake.OnboardEffect → m (Except String Unit)
  nowMs             : m Nat
  out               : String → m Unit
  errLine           : String → m Unit
  decodeAskRow      : String → Option StewardAskPersist.ExistingAsk
  formatIso         : Nat → String

/-- Encode a `StewardOnboardWake.OnboardEffect` as JSON (used for shadow proposals, reports, and stdout). -/
def encodeOnboardEffect : StewardOnboardWake.OnboardEffect → Json
  | .logDryRun sum =>
    Json.mkObj [
      ("effect", .str "log_dry_run"),
      ("project_slug", .str sum.projectSlug),
      ("action", .str sum.action.toName),
      ("project_id", .str sum.projectId),
      ("wake_key", .str sum.wakeKey),
      ("additive_migration_count", toJson sum.additiveMigrationCount),
      ("non_additive_migration_count", toJson sum.nonAdditiveMigrationCount)
    ]
  | .applyOnboardSql plan =>
    Json.mkObj [
      ("effect", .str "apply_onboard_sql"),
      ("project_id", .str plan.keys.projectId),
      ("wake_key", .str plan.keys.wakeKey),
      ("migration_count", toJson plan.migrations.length)
    ]
  | .applyAdditiveMigration ver name checksum =>
    Json.mkObj [
      ("effect", .str "apply_additive_migration"),
      ("version", toJson ver),
      ("name", .str name),
      ("checksum", .str checksum)
    ]
  | .applyDeactivateSql slug _ =>
    Json.mkObj [
      ("effect", .str "apply_deactivate_sql"),
      ("project_slug", .str slug)
    ]
  | .askOwner row =>
    Json.mkObj [
      ("effect", .str "ask_owner"),
      ("ask_id", .str row.askId),
      ("reason_code", .str row.reasonCode),
      ("thread_key", .str row.threadKey),
      ("floored", toJson row.floored)
    ]
  | .refuse reason =>
    Json.mkObj [
      ("effect", .str "refuse"),
      ("reason", .str reason)
    ]

/-- Accumulated execution counts for Duty 8 (`StewardOnboardWake`). -/
structure OnboardWakeStats where
  proposalsWritten     : Nat := 0
  dryRuns              : Nat := 0
  onboardSqlApplied    : Nat := 0
  migrationsApplied    : Nat := 0
  deactivationsApplied : Nat := 0
  asksWritten          : Nat := 0
  refusals             : Nat := 0
  deriving DecidableEq, Repr

/-- Execute `StewardOnboardWake.OnboardEffect`s sequentially via `OnboardPorts m`
    (idempotent; shadow mode writes proposals only and never mutates DB or asks). -/
def performOnboardEffects {m : Type → Type} [Monad m] (p : OnboardPorts m)
    (askCtx : StewardAskPersist.AskContext) (nowIso : String) (mode : StewardWakes.Mode)
    (existingAsks : List StewardAskPersist.ExistingAsk) (factsJson : Json) (idx : Nat)
    (st : OnboardWakeStats) : List StewardOnboardWake.OnboardEffect → m (Except (String × Nat) OnboardWakeStats)
  | [] => pure (.ok st)
  | eff :: rest => do
    match mode with
    | .shadow =>
      let prop : ShadowProposal := {
        proposalId := uuidFromTag s!"proposal:{askCtx.projectId}:{askCtx.wakeId}:onboard:{idx}"
        projectId := askCtx.projectId
        stewardIdentityId := askCtx.stewardIdentityId
        wakeId := askCtx.wakeId
        wakeKind := .outcomeWake
        actionKind := match eff with
          | .askOwner _ => .askOwner
          | _ => .alert
        proposedAction := encodeOnboardEffect eff
        planFacts := factsJson
        queueFacts := Json.mkObj [("onboard_request", .bool true)]
        proposedAt := nowIso
      }
      match ← p.writeProposal prop with
      | .ok () =>
        let dryInc := match eff with | .logDryRun _ => 1 | _ => 0
        let refInc := match eff with | .refuse _ => 1 | _ => 0
        performOnboardEffects p askCtx nowIso mode existingAsks factsJson (idx + 1)
          { st with
            proposalsWritten := st.proposalsWritten + 1
            dryRuns := st.dryRuns + dryInc
            refusals := st.refusals + refInc } rest
      | .error msg => pure (.error (s!"lung-steward: writeProposal: {msg}", QueueCli.exitRefused))
    | .live =>
      match eff with
      | .logDryRun _ =>
        performOnboardEffects p askCtx nowIso mode existingAsks factsJson (idx + 1)
          { st with dryRuns := st.dryRuns + 1 } rest
      | .applyOnboardSql _ =>
        match ← p.execOnboardEffect eff with
        | .error msg => pure (.error (s!"lung-steward: execOnboardEffect: {msg}", QueueCli.exitRefused))
        | .ok () =>
          performOnboardEffects p askCtx nowIso mode existingAsks factsJson (idx + 1)
            { st with onboardSqlApplied := st.onboardSqlApplied + 1 } rest
      | .applyAdditiveMigration .. =>
        match ← p.execOnboardEffect eff with
        | .error msg => pure (.error (s!"lung-steward: execOnboardEffect: {msg}", QueueCli.exitRefused))
        | .ok () =>
          performOnboardEffects p askCtx nowIso mode existingAsks factsJson (idx + 1)
            { st with migrationsApplied := st.migrationsApplied + 1 } rest
      | .applyDeactivateSql .. =>
        match ← p.execOnboardEffect eff with
        | .error msg => pure (.error (s!"lung-steward: execOnboardEffect: {msg}", QueueCli.exitRefused))
        | .ok () =>
          performOnboardEffects p askCtx nowIso mode existingAsks factsJson (idx + 1)
            { st with deactivationsApplied := st.deactivationsApplied + 1 } rest
      | .askOwner row =>
        if StewardAskPersist.hasOpenAsk existingAsks row.threadKey then
          performOnboardEffects p askCtx nowIso mode existingAsks factsJson (idx + 1) st rest
        else
          match ← p.writeAsk row with
          | .error e => pure (.error (e.message, e.exit))
          | .ok () =>
            let existing' := { askId := row.askId, threadKey := row.threadKey, status := .open } :: existingAsks
            performOnboardEffects p askCtx nowIso mode existing' factsJson (idx + 1)
              { st with asksWritten := st.asksWritten + 1 } rest
      | .refuse _ =>
        performOnboardEffects p askCtx nowIso mode existingAsks factsJson (idx + 1)
          { st with refusals := st.refusals + 1 } rest

/-- Handle a Duty 8 `onboard_request` wake via `StewardOnboardWake.stepOnboardWake`. -/
def runOnboardWake {m : Type → Type} [Monad m] (p : OnboardPorts m) (j : Json)
    (mode : StewardWakes.Mode := .live) : m Nat := do
  let w ← match StewardOnboardWake.decodeWake? j with
    | some w => pure w
    | none => do p.errLine "lung-steward: invalid onboard_request"; return QueueCli.exitRefused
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
      ("kind", .str StewardOnboardWake.onboardRequestKind),
      ("wake_id", .str wakeId),
      ("project_id", .str w.projectId),
      ("project_slug", .str w.projectSlug),
      ("duplicate", toJson true),
      ("effects", Json.arr #[]),
      ("proposals_written", toJson 0),
      ("dry_runs", toJson 0),
      ("onboard_sql_applied", toJson 0),
      ("migrations_applied", toJson 0),
      ("deactivations_applied", toJson 0),
      ("asks_written", toJson 0),
      ("refusals", toJson 0)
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
  let requiresProvisioning := boolOr j "requires_provisioning" false
  let isProd := boolOr j "is_prod" false
  let impactCut := natOr j "impact_cut" 1
  let assessedRank := natOr j "assessed_rank" 1
  let delegateMayAnswer := boolOr j "delegate_may_answer" false
  let inp ← match (j.getObjVal? "service_json").toOption with
    | some sj =>
      pure {
        mode := mode
        askCtx := askCtx
        existingAsks := existingAsks
        serviceJson := sj
        localMigrations := []
        appliedMigrations := []
        preflightOk := boolOr j "preflight_ok" true
        preflightError := (j.getObjValAs? String "preflight_error").toOption
        requiresProvisioning := requiresProvisioning
        isProd := isProd
        impactCut := impactCut
        assessedRank := assessedRank
        delegateMayAnswer := delegateMayAnswer
      }
    | none =>
      let servicePath := strOr j "service_path" "service.json"
      let migrationsDir? := (j.getObjValAs? String "migrations_dir").toOption
      let inp0 ← p.loadOnboardInputs mode askCtx existingAsks servicePath migrationsDir? requiresProvisioning isProd
      pure { inp0 with impactCut := impactCut, assessedRank := assessedRank, delegateMayAnswer := delegateMayAnswer }
  let nowSec := (← p.nowMs) / 1000
  let nowIso := p.formatIso nowSec
  let effs := StewardOnboardWake.stepOnboardWake w inp
  let factsJson := Json.mkObj [
    ("kind", .str StewardOnboardWake.onboardRequestKind),
    ("project_slug", .str w.projectSlug),
    ("action", .str w.action.toName),
    ("requires_provisioning", toJson requiresProvisioning),
    ("is_prod", toJson isProd)
  ]
  let st ← match ← performOnboardEffects p askCtx nowIso mode existingAsks factsJson 0 {} effs with
    | .error (msg, code) => do p.errLine msg; return code
    | .ok res => pure res
  let reportBody := Json.mkObj [
    ("kind", .str StewardOnboardWake.onboardRequestKind),
    ("wake_id", .str wakeId),
    ("project_id", .str w.projectId),
    ("project_slug", .str w.projectSlug),
    ("action", .str w.action.toName),
    ("effects", Json.arr (effs.map encodeOnboardEffect).toArray)
  ]
  if mode == .live then
    let rep : StewardReportRow := {
      reportId := uuidFromTag s!"report:{w.projectId}:{wakeId}"
      projectId := w.projectId
      stewardIdentityId := stewardIdentityId
      recipient := strOr j "recipient" (stewardProjectSlug w.steward)
      reportBody := reportBody
      summaryText := s!"{StewardOnboardWake.onboardRequestKind} {w.projectSlug} ({w.action.toName}): {effs.length} effect(s)"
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
    ("kind", .str StewardOnboardWake.onboardRequestKind),
    ("wake_id", .str wakeId),
    ("project_id", .str w.projectId),
    ("project_slug", .str w.projectSlug),
    ("duplicate", toJson false),
    ("effects", Json.arr (effs.map encodeOnboardEffect).toArray),
    ("proposals_written", toJson st.proposalsWritten),
    ("dry_runs", toJson st.dryRuns),
    ("onboard_sql_applied", toJson st.onboardSqlApplied),
    ("migrations_applied", toJson st.migrationsApplied),
    ("deactivations_applied", toJson st.deactivationsApplied),
    ("asks_written", toJson st.asksWritten),
    ("refusals", toJson st.refusals)
  ]
  p.out outJson.compress
  pure (if st.refusals > 0 then QueueCli.exitRefused else QueueCli.exitOk)

/-! ## Duty 8 theorems & non-vacuity witnesses -/

/-- Trace events recorded by `traceOnboardPorts` for Duty 8 theorems and non-vacuity witnesses. -/
inductive OnboardSeen where
  | querySeenWakes
  | queryAsks
  | writeProposal (kind : ActionKind)
  | writeAsk (threadKey reasonCode : String)
  | writeReport (recipient : String)
  | loadOnboardInputs (servicePath : String) (requiresProvisioning isProd : Bool)
  | execOnboardEffect (eff : StewardOnboardWake.OnboardEffect)
  | out (t : String)
  | errLine (t : String)
  deriving DecidableEq, Repr

/-- Pure `StateM` port implementation for Duty 8 theorems and non-vacuity witnesses. -/
def traceOnboardPorts (seenRes : Except QueueCli.Err (List String) := .ok [])
    (asksRes : Except QueueCli.Err (List String) := .ok [])
    (onboardInputsRes : Option StewardOnboardWake.OnboardInputs := none) :
    OnboardPorts (StateM (List OnboardSeen)) where
  querySeenWakes _ := do modify (· ++ [.querySeenWakes]); pure seenRes
  queryAsks _ := do modify (· ++ [.queryAsks]); pure asksRes
  writeProposal prop := do modify (· ++ [.writeProposal prop.actionKind]); pure (.ok ())
  writeAsk a := do modify (· ++ [.writeAsk a.threadKey a.reasonCode]); pure (.ok ())
  writeReport r := do modify (· ++ [.writeReport r.recipient]); pure (.ok ())
  loadOnboardInputs mode askCtx existingAsks servicePath _ requiresProvisioning isProd := do
    modify (· ++ [.loadOnboardInputs servicePath requiresProvisioning isProd])
    pure (onboardInputsRes.getD {
      mode := mode
      askCtx := askCtx
      existingAsks := existingAsks
      serviceJson := .null
      localMigrations := []
      appliedMigrations := []
      preflightOk := false
      requiresProvisioning := requiresProvisioning
      isProd := isProd
    })
  execOnboardEffect eff := do modify (· ++ [.execOnboardEffect eff]); pure (.ok ())
  nowMs := pure 1700000000000
  out t := modify (· ++ [.out t])
  errLine t := modify (· ++ [.errLine t])
  decodeAskRow _ := none
  formatIso secs := toString secs

/-- `runOnboardWake` deduplicates on `wakeId ∈ seenWakes` without loading onboard inputs,
    executing onboard effects, or persisting asks. -/
theorem runOnboardWake_duplicate_no_side_effects (j : Json) (w : StewardOnboardWake.OnboardWake)
    (hdec : StewardOnboardWake.decodeWake? j = some w)
    (hnonempty : (strOr j "wake_id" w.idempotencyKey).isEmpty = false)
    (mode : StewardWakes.Mode) :
    let wakeId := strOr j "wake_id" w.idempotencyKey
    let res := (runOnboardWake (traceOnboardPorts (seenRes := .ok [wakeId])) j mode).run []
    res.1 = QueueCli.exitOk ∧
    (∀ sp rp ip, OnboardSeen.loadOnboardInputs sp rp ip ∉ res.2) ∧
    (∀ eff, OnboardSeen.execOnboardEffect eff ∉ res.2) ∧
    (∀ a b, OnboardSeen.writeAsk a b ∉ res.2) := by
  simp [runOnboardWake, hdec, hnonempty, traceOnboardPorts, StateT.run, bind, StateT.bind, pure, StateT.pure,
    modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet]

/-- `performOnboardEffects` in `.shadow` mode never executes DB/migration mutations or persists `lung.asks` rows. -/
theorem performOnboardEffects_shadow_never_mutates
    (p : OnboardPorts (StateM (List OnboardSeen)))
    (askCtx : StewardAskPersist.AskContext) (nowIso : String)
    (existingAsks : List StewardAskPersist.ExistingAsk)
    (factsJson : Json) (idx : Nat) (st : OnboardWakeStats)
    (effs : List StewardOnboardWake.OnboardEffect)
    (hp_prop : ∀ prop, p.writeProposal prop =
      (do modify (· ++ [.writeProposal prop.actionKind]); pure (.ok ()))) :
    let res := (performOnboardEffects p askCtx nowIso .shadow existingAsks factsJson idx st effs).run []
    (∀ eff, OnboardSeen.execOnboardEffect eff ∉ res.2) ∧
    (∀ a b, OnboardSeen.writeAsk a b ∉ res.2) := by
  have hgen : ∀ idx st trace,
      let res := (performOnboardEffects p askCtx nowIso .shadow existingAsks factsJson idx st effs).run trace
      (∀ eff, OnboardSeen.execOnboardEffect eff ∉ trace → OnboardSeen.execOnboardEffect eff ∉ res.2) ∧
      (∀ a b, OnboardSeen.writeAsk a b ∉ trace → OnboardSeen.writeAsk a b ∉ res.2) := by
    induction effs with
    | nil =>
      intro idx st trace
      simp [performOnboardEffects, StateT.run, pure, StateT.pure]
    | cons eff rest ih =>
      intro idx st trace
      simp only [performOnboardEffects, hp_prop, StateT.run, bind, StateT.bind, pure, StateT.pure,
        modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet]
      let kind : ActionKind := match eff with | .askOwner _ => .askOwner | _ => .alert
      let dryInc := match eff with | .logDryRun _ => 1 | _ => 0
      let refInc := match eff with | .refuse _ => 1 | _ => 0
      have ih' := ih (idx + 1)
        { st with proposalsWritten := st.proposalsWritten + 1, dryRuns := st.dryRuns + dryInc, refusals := st.refusals + refInc }
        (trace ++ [.writeProposal kind])
      refine ⟨fun e h => ih'.1 e (by simp [h]), fun a b h => ih'.2 a b (by simp [h])⟩
  have h0 := hgen idx st []
  exact ⟨fun eff => h0.1 eff (by simp), fun a b => h0.2 a b (by simp)⟩

/- Non-vacuity witness: `runOnboardWake` handles `onboard_request` across:
   1. `.shadow` mode (`logDryRun` proposal only, zero DB/ask mutations),
   2. duplicate `wake_id` idempotency (`exitOk`, zero `loadOnboardInputs` / `execOnboardEffect` / `writeAsk`),
   3. `.live` dev onboard (`applyOnboardSql` + `writeReport`),
   4. `requires_provisioning = true` (`floor_credential` human escalation via `writeAsk`, zero DB mutations), and
   5. inline secret refusal (`exitRefused`, zero DB mutations). -/
#guard
  let validService := ServiceDecl.sampleServiceJson "operational_no_repo" false
  let badSecretService := Json.mkObj [
    ("token", .str ("sk" ++ "-live-12345"))
  ]
  let baseWake (wakeId : String) (svc : Json) (reqProv : Bool) := Json.mkObj [
    ("kind", .str "onboard_request"),
    ("steward", .str "steward:lung"),
    ("project_id", .str "00000000-0000-7000-8000-000000000001"),
    ("wake_id", .str wakeId),
    ("project_slug", .str "svc-a"),
    ("action", .str "onboard"),
    ("at_sec", toJson 1700000000),
    ("requires_provisioning", toJson reqProv),
    ("service_json", svc)
  ]
  let wOk := baseWake "w-onboard-1" validService false
  let wProv := baseWake "w-onboard-2" validService true
  let wBad := baseWake "w-onboard-3" badSecretService false
  let rShadow := (runOnboardWake traceOnboardPorts wOk .shadow).run []
  let rDup := (runOnboardWake (traceOnboardPorts (seenRes := .ok ["w-onboard-1"])) wOk .live).run []
  let rLive := (runOnboardWake traceOnboardPorts wOk .live).run []
  let rProv := (runOnboardWake traceOnboardPorts wProv .live).run []
  let rBad := (runOnboardWake traceOnboardPorts wBad .live).run []
  rShadow.1 == QueueCli.exitOk &&
  rShadow.2.contains (OnboardSeen.writeProposal .alert) &&
  !(rShadow.2.any fun s => match s with | .execOnboardEffect _ => true | .writeAsk _ _ => true | _ => false) &&
  rDup.1 == QueueCli.exitOk &&
  !(rDup.2.any fun s => match s with | .loadOnboardInputs _ _ _ => true | .execOnboardEffect _ => true | .writeAsk _ _ => true | _ => false) &&
  rLive.1 == QueueCli.exitOk &&
  (rLive.2.any fun s => match s with | .execOnboardEffect (.applyOnboardSql _) => true | _ => false) &&
  rLive.2.contains (OnboardSeen.writeReport "lung") &&
  rProv.1 == QueueCli.exitOk &&
  rProv.2.contains (OnboardSeen.writeAsk "steward:00000000-0000-7000-8000-000000000001:onboard_floor_credential:svc-a:w-onboard-2" "floor_credential") &&
  !(rProv.2.any fun s => match s with | .execOnboardEffect _ => true | _ => false) &&
  rBad.1 == QueueCli.exitRefused &&
  !(rBad.2.any fun s => match s with | .execOnboardEffect _ => true | _ => false)

end LungSpec.StewardRun.Onboard
