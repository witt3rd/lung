import LeanJson.Compat
import LungSpec.QueueCli
import LungSpec.StewardWakes
import LungSpec.StewardShadow
import LungSpec.StewardAskPersist
import LungSpec.StewardAllowanceWake
import LungSpec.AllowanceLedger
import LungSpec.AllowanceWire
import LungSpec.ProviderFailover
import LungSpec.StewardRun.Sql
import LungSpec.StewardRun.PlanWaveTypes

/-! # LungSpec.StewardRun.Allowance: Duty 11 (`allowance_low_wake` / `provider_failure_wake`) execution and non-vacuity witnesses

Pure decoders, effectful handlers, theorems, and non-vacuity witnesses extracted from `LungSpec.StewardRun` (I-27):
- Decoders: `decodeRouteEntryOpt`, `decodeAllowanceRoute`, `decodeStrPairs`, `decodeNatPairs`,
  `decodeResetRefs`, `decodeFailurePairs`, `uniqueNonEmpty`, `allowanceIdForRef`, `loadAllowanceLedgers`
- Effect encoder: `encodeAllowanceEffect`
- Execution state & port slice: `AllowanceWakeStats`, `AllowancePorts`
- Sequential effect runner: `performAllowanceActions` (aliased as `performAllowanceEffects`)
- Wake handler: `runAllowanceWake`
- Theorems & non-vacuity witnesses: `runAllowanceWake_duplicate_no_side_effects`,
  `performAllowanceEffects_shadow_never_mutates`, `AllowanceSeen`, `traceAllowancePorts`,
  and `#guard` witness covering shadow `would_switch`, duplicate idempotency, live CAS reserve + drift,
  `floor_cap` escalation, and zero-route fail-closed.

Does not import `LungSpec.StewardRun` (avoids import cycles before downstream wiring).
Note: awaits line-1 `module` opt-in once its upstream dependencies (`StewardWakes`, `StewardShadow`,
`StewardAskPersist`, `StewardAllowanceWake`, `AllowanceLedger`, `AllowanceWire`, `ProviderFailover`,
`StewardRun.Sql`) become `module`s.
Generic: no host, project, person, or vendor is named; everything is data. -/

namespace LungSpec.StewardRun.Allowance

open LeanJson.Compat
open LungSpec.StewardWakes
open LungSpec.StewardShadow
open LungSpec.StewardRun (uuidFromTag)
open LungSpec.StewardRun.PlanWave (strOr natOr stewardProjectSlug)

private def boolOr (j : Json) (k : String) (d : Bool) : Bool :=
  match j.getObjVal? k with | .ok (.bool b) => b | _ => d

/-- Minimal port capabilities required by Duty 11 (`allowance_low_wake` and `provider_failure_wake`). -/
structure AllowancePorts (m : Type → Type) where
  querySeenWakes          : String → m (Except QueueCli.Err (List String))
  queryAsks               : String → m (Except QueueCli.Err (List String))
  writeProposal           : ShadowProposal → m (Except String Unit)
  writeAsk                : StewardAskPersist.AskPersistRow → m (Except QueueCli.Err Unit)
  writeReport             : StewardReportRow → m (Except String Unit)
  readAllowanceLedger     : String → String → m (Except String (Option AllowanceLedger.Ledger))
  appendAllowanceEntryCas : String → Nat → AllowanceLedger.LedgerEntry → m (Except String (Option Nat))
  writeAllowanceShadowLog : String → String → String → AllowanceWire.ShadowLogRecord → m (Except String Unit)
  recordAllowanceDrift    : String → String → String → String → String → Nat → Nat → Nat → m (Except String (Option AllowanceWire.DiscrepancyRecord))
  nowMs                   : m Nat
  out                     : String → m Unit
  errLine                 : String → m Unit
  decodeAskRow            : String → Option StewardAskPersist.ExistingAsk
  formatIso               : Nat → String

/-- Decode a route entry `{provider_ref, model}` (accepting camelCase `providerRef`). -/
def decodeRouteEntryOpt (j : Json) : Option ProviderFailover.RouteEntry := do
  let ref ← match (j.getObjValAs? String "provider_ref").toOption with
    | some s => some s
    | none => (j.getObjValAs? String "providerRef").toOption
  let model ← (j.getObjValAs? String "model").toOption
  if ref.isEmpty || model.isEmpty then none else some { providerRef := ref, model := model }

/-- Decode the ordered failover `route` array from an allowance wake payload. -/
def decodeAllowanceRoute (j : Json) : ProviderFailover.Route :=
  match j.getObjVal? "route" with
  | .ok (.arr xs) => xs.toList.filterMap decodeRouteEntryOpt
  | _ => []

/-- Decode a JSON object field `k` whose values are strings into an association list. -/
def decodeStrPairs (j : Json) (k : String) : List (String × String) :=
  match j.getObjVal? k with
  | .ok (.obj m) => m.toList.filterMap fun (key, v) =>
    match v with
    | .str s => some (key, s)
    | _ => none
  | _ => []

/-- Decode a JSON object field `k` whose values are natural numbers into an association list. -/
def decodeNatPairs (j : Json) (k : String) : List (String × Nat) :=
  match j.getObjVal? k with
  | .ok (.obj m) => m.toList.filterMap fun (key, v) =>
    v.getNat?.toOption.map (key, ·)
  | _ => []

/-- Decode `resets` (either an array of provider refs or an object `{ref: true}`). -/
def decodeResetRefs (j : Json) : List String :=
  match j.getObjVal? "resets" with
  | .ok (.arr xs) => xs.toList.filterMap (·.getStr?.toOption)
  | .ok (.obj m) => m.toList.filterMap fun (k, v) =>
    match v with
    | .bool true => some k
    | _ => none
  | _ => []

/-- Decode `failures` object `{provider_ref: failure_kind}` into typed `ProviderFailover.FailureKind` pairs. -/
def decodeFailurePairs (j : Json) : List (String × ProviderFailover.FailureKind) :=
  match j.getObjVal? "failures" with
  | .ok (.obj m) => m.toList.filterMap fun (k, v) =>
    match v with
    | .str s => (StewardAllowanceWake.decodeFailureKind? s).map (k, ·)
    | _ => none
  | _ => []

/-- Deduplicate a list of strings while dropping empty entries and preserving first-seen order. -/
def uniqueNonEmpty (xs : List String) : List String :=
  xs.foldl (fun acc x => if x.isEmpty || acc.contains x then acc else acc ++ [x]) []

/-- Resolve the `allowance_id` for a `provider_ref`, falling back to `wake.allowanceId` / `j.allowance_id` on `activeRef`. -/
def allowanceIdForRef (w : StewardAllowanceWake.AllowanceWake) (activeRef : String)
    (aidPairs : List (String × String)) (j : Json) (ref : String) : Option String :=
  match aidPairs.lookup ref with
  | some aid => if aid.isEmpty then none else some aid
  | none =>
    match w with
    | .allowanceLow _ _ _ _ _ aid _ =>
      if ref == activeRef && !aid.isEmpty then some aid else none
    | .providerFailure .. =>
      if ref == activeRef then
        match (j.getObjValAs? String "allowance_id").toOption with
        | some aid => if aid.isEmpty then none else some aid
        | none => none
      else none

/-- Load `AllowanceLedger.Ledger` snapshots for each unique `provider_ref` via `AllowancePorts.readAllowanceLedger`. -/
def loadAllowanceLedgers {m : Type → Type} [Monad m] (p : AllowancePorts m)
    (tenantId : String) (w : StewardAllowanceWake.AllowanceWake) (activeRef : String)
    (aidPairs : List (String × String)) (j : Json)
    (acc : List (String × AllowanceLedger.Ledger)) :
    List String → m (Except String (List (String × AllowanceLedger.Ledger)))
  | [] => pure (.ok acc)
  | ref :: rest => do
    match allowanceIdForRef w activeRef aidPairs j ref with
    | none => loadAllowanceLedgers p tenantId w activeRef aidPairs j acc rest
    | some aid =>
      match ← p.readAllowanceLedger tenantId aid with
      | .error msg => pure (.error s!"lung-steward: readAllowanceLedger {aid}: {msg}")
      | .ok none => loadAllowanceLedgers p tenantId w activeRef aidPairs j acc rest
      | .ok (some l) => loadAllowanceLedgers p tenantId w activeRef aidPairs j (acc ++ [(ref, l)]) rest

/-- Encode a `StewardAllowanceWake.WakeEffect` as JSON (used for shadow proposals, reports, and stdout). -/
def encodeAllowanceEffect : StewardAllowanceWake.WakeEffect → Json
  | .logShadow rec =>
    Json.mkObj [
      ("effect", .str "log_shadow"),
      ("would_switch", toJson rec.wouldSwitch),
      ("active_ref", .str rec.activeRef),
      ("chosen_ref", match rec.chosenRef with | some s => .str s | none => .null),
      ("chosen_index", match rec.chosenIndex with | some n => toJson n | none => .null)
    ]
  | .recordDrift d =>
    Json.mkObj [
      ("effect", .str "record_drift"),
      ("item_id", .str d.itemId),
      ("period_id", .str d.periodId),
      ("computed", toJson d.computed),
      ("reported", toJson d.reported),
      ("delta", toJson d.delta)
    ]
  | .reserveLedger ref outcome =>
    let statusStr := match outcome with
      | .reserved _ v => s!"reserved:{v}"
      | .casConflict a e => s!"cas_conflict:{a}:{e}"
      | .declinedInsufficient .. => "declined_insufficient"
      | .declinedRefusal why => s!"declined_refusal:{reprStr why}"
    Json.mkObj [
      ("effect", .str "reserve_ledger"),
      ("provider_ref", .str ref),
      ("status", .str statusStr)
    ]
  | .switchRoute fromE toE idx =>
    Json.mkObj [
      ("effect", .str "switch_route"),
      ("from_ref", .str fromE.providerRef),
      ("from_model", .str fromE.model),
      ("to_ref", .str toE.providerRef),
      ("to_model", .str toE.model),
      ("choice_index", toJson idx)
    ]
  | .askOwner row =>
    Json.mkObj [
      ("effect", .str "ask_owner"),
      ("ask_id", .str row.askId),
      ("reason_code", .str row.reasonCode),
      ("thread_key", .str row.threadKey),
      ("floored", toJson row.floored)
    ]

/-- Accumulated execution counts for Duty 11 (`StewardAllowanceWake`). -/
structure AllowanceWakeStats where
  proposalsWritten  : Nat := 0
  shadowLogsWritten : Nat := 0
  driftsRecorded    : Nat := 0
  reservesCommitted : Nat := 0
  switches          : Nat := 0
  asksWritten       : Nat := 0
  casConflicts      : Nat := 0
  refusals          : Nat := 0
  deriving DecidableEq, Repr

/-- Execute `StewardAllowanceWake.WakeEffect`s sequentially via `AllowancePorts m`
    (idempotent; shadow mode writes shadow logs/proposals only and never mutates ledgers/asks). -/
def performAllowanceActions {m : Type → Type} [Monad m] (p : AllowancePorts m)
    (w : StewardAllowanceWake.AllowanceWake) (inp : StewardAllowanceWake.WakeInputs)
    (driftAllowanceId : Option String) (nowIso : String)
    (existingAsks : List StewardAskPersist.ExistingAsk) (factsJson : Json) (idx : Nat)
    (st : AllowanceWakeStats) : List StewardAllowanceWake.WakeEffect → m (Except (String × Nat) AllowanceWakeStats)
  | [] => pure (.ok st)
  | eff :: rest => do
    match inp.mode with
    | .shadow =>
      match eff with
      | .logShadow rec =>
        match ← p.writeAllowanceShadowLog inp.askCtx.projectId inp.askCtx.stewardIdentityId inp.askCtx.wakeId rec with
        | .error msg => pure (.error (s!"lung-steward: writeAllowanceShadowLog: {msg}", QueueCli.exitRefused))
        | .ok () =>
          performAllowanceActions p w inp driftAllowanceId nowIso existingAsks factsJson (idx + 1)
            { st with shadowLogsWritten := st.shadowLogsWritten + 1, proposalsWritten := st.proposalsWritten + 1 } rest
      | _ =>
        let prop : ShadowProposal := {
          proposalId := uuidFromTag s!"proposal:{inp.askCtx.projectId}:{inp.askCtx.wakeId}:allowance:{idx}"
          projectId := inp.askCtx.projectId
          stewardIdentityId := inp.askCtx.stewardIdentityId
          wakeId := inp.askCtx.wakeId
          wakeKind := .outcomeWake
          actionKind := match eff with
            | .askOwner _ => .askOwner
            | _ => .alert
          proposedAction := encodeAllowanceEffect eff
          planFacts := factsJson
          queueFacts := Json.mkObj [("allowance_wake", .bool true)]
          proposedAt := nowIso
        }
        match ← p.writeProposal prop with
        | .error msg => pure (.error (s!"lung-steward: writeProposal: {msg}", QueueCli.exitRefused))
        | .ok () =>
          performAllowanceActions p w inp driftAllowanceId nowIso existingAsks factsJson (idx + 1)
            { st with proposalsWritten := st.proposalsWritten + 1 } rest
    | .live =>
      match eff with
      | .logShadow rec =>
        match ← p.writeAllowanceShadowLog inp.askCtx.projectId inp.askCtx.stewardIdentityId inp.askCtx.wakeId rec with
        | .error msg => pure (.error (s!"lung-steward: writeAllowanceShadowLog: {msg}", QueueCli.exitRefused))
        | .ok () =>
          performAllowanceActions p w inp driftAllowanceId nowIso existingAsks factsJson (idx + 1)
            { st with shadowLogsWritten := st.shadowLogsWritten + 1 } rest
      | .recordDrift _ =>
        match driftAllowanceId with
        | none =>
          performAllowanceActions p w inp driftAllowanceId nowIso existingAsks factsJson (idx + 1) st rest
        | some aid =>
          match ← p.recordAllowanceDrift inp.askCtx.tenantId aid w.itemId w.host w.periodId w.atSec inp.computedDraw inp.reportedDraw with
          | .error msg => pure (.error (s!"lung-steward: recordAllowanceDrift {aid}: {msg}", QueueCli.exitRefused))
          | .ok _ =>
            performAllowanceActions p w inp driftAllowanceId nowIso existingAsks factsJson (idx + 1)
              { st with driftsRecorded := st.driftsRecorded + 1 } rest
      | .reserveLedger providerRef outcome =>
        match outcome with
        | .reserved l' _ =>
          match l'.entries.getLast? with
          | none => pure (.error ("lung-steward: reserved ledger missing entry", QueueCli.exitRefused))
          | some entry =>
            let expVer := inp.expectedVersions providerRef
            match ← p.appendAllowanceEntryCas inp.askCtx.tenantId expVer entry with
            | .error msg => pure (.error (s!"lung-steward: appendAllowanceEntryCas {providerRef}: {msg}", QueueCli.exitRefused))
            | .ok (some _) =>
              performAllowanceActions p w inp driftAllowanceId nowIso existingAsks factsJson (idx + 1)
                { st with reservesCommitted := st.reservesCommitted + 1 } rest
            | .ok none =>
              let row := StewardAllowanceWake.mkReserveRefusedAsk inp.askCtx w providerRef s!"cas_conflict:db:{expVer}"
              if StewardAskPersist.hasOpenAsk existingAsks row.threadKey then
                performAllowanceActions p w inp driftAllowanceId nowIso existingAsks factsJson (idx + 1)
                  { st with casConflicts := st.casConflicts + 1 } rest
              else
                match ← p.writeAsk row with
                | .error e => pure (.error (e.message, e.exit))
                | .ok () =>
                  let existing' := { askId := row.askId, threadKey := row.threadKey, status := .open } :: existingAsks
                  performAllowanceActions p w inp driftAllowanceId nowIso existing' factsJson (idx + 1)
                    { st with casConflicts := st.casConflicts + 1, asksWritten := st.asksWritten + 1 } rest
        | .casConflict .. =>
          performAllowanceActions p w inp driftAllowanceId nowIso existingAsks factsJson (idx + 1)
            { st with casConflicts := st.casConflicts + 1 } rest
        | .declinedInsufficient .. | .declinedRefusal .. =>
          performAllowanceActions p w inp driftAllowanceId nowIso existingAsks factsJson (idx + 1)
            { st with refusals := st.refusals + 1 } rest
      | .switchRoute .. =>
        performAllowanceActions p w inp driftAllowanceId nowIso existingAsks factsJson (idx + 1)
          { st with switches := st.switches + 1 } rest
      | .askOwner row =>
        if StewardAskPersist.hasOpenAsk existingAsks row.threadKey then
          performAllowanceActions p w inp driftAllowanceId nowIso existingAsks factsJson (idx + 1) st rest
        else
          match ← p.writeAsk row with
          | .error e => pure (.error (e.message, e.exit))
          | .ok () =>
            let existing' := { askId := row.askId, threadKey := row.threadKey, status := .open } :: existingAsks
            performAllowanceActions p w inp driftAllowanceId nowIso existing' factsJson (idx + 1)
              { st with asksWritten := st.asksWritten + 1 } rest

/-- Compatibility alias matching `StewardRun.performAllowanceEffects`. -/
abbrev performAllowanceEffects {m : Type → Type} [Monad m] := @performAllowanceActions m

/-- Handle a Duty 11 `allowance_low_wake` or `provider_failure_wake` via `StewardAllowanceWake.stepAllowanceWake`. -/
def runAllowanceWake {m : Type → Type} [Monad m] (p : AllowancePorts m) (j : Json)
    (mode : StewardWakes.Mode := .live) : m Nat := do
  let w ← match StewardAllowanceWake.decodeWake? j with
    | some w => pure w
    | none => do p.errLine "lung-steward: invalid allowance_low_wake / provider_failure_wake"; return QueueCli.exitRefused
  let wakeKindStr := match w with
    | .allowanceLow .. => StewardAllowanceWake.allowanceLowKind
    | .providerFailure .. => StewardAllowanceWake.providerFailureKind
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
      ("kind", .str wakeKindStr),
      ("wake_id", .str wakeId),
      ("project_id", .str w.projectId),
      ("duplicate", toJson true),
      ("effects", Json.arr #[]),
      ("proposals_written", toJson 0),
      ("shadow_logs_written", toJson 0),
      ("drifts_recorded", toJson 0),
      ("reserves_committed", toJson 0),
      ("switches", toJson 0),
      ("asks_written", toJson 0),
      ("cas_conflicts", toJson 0),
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
  let route := decodeAllowanceRoute j
  let activeRoute : ProviderFailover.RouteEntry :=
    match (j.getObjVal? "active_route").toOption >>= decodeRouteEntryOpt with
    | some ar => ar
    | none => route.head?.getD { providerRef := "", model := "" }
  let aidPairs := decodeStrPairs j "allowance_ids"
  let refsToLoad := uniqueNonEmpty (activeRoute.providerRef :: route.map (·.providerRef))
  let loadedLedgers ← match ← loadAllowanceLedgers p tenantId w activeRoute.providerRef aidPairs j [] refsToLoad with
    | .ok ls => pure ls
    | .error msg => do p.errLine msg; return QueueCli.exitRefused
  let explicitVers := decodeNatPairs j "expected_versions"
  let resetRefs := decodeResetRefs j
  let failurePairs := decodeFailurePairs j
  let inp : StewardAllowanceWake.WakeInputs := {
    mode := mode
    askCtx := askCtx
    activeRoute := activeRoute
    route := route
    ledgers := fun ref => loadedLedgers.lookup ref
    resets := fun ref => resetRefs.contains ref
    failures := fun ref => failurePairs.lookup ref
    expectedVersions := fun ref =>
      match explicitVers.lookup ref with
      | some n => n
      | none =>
        match loadedLedgers.lookup ref with
        | some l => l.version
        | none => 0
    reserveAmount := natOr j "reserve_amount" 0
    computedDraw := natOr j "computed_draw" 0
    reportedDraw := natOr j "reported_draw" 0
    overCapOrUnpriced := boolOr j "over_cap_or_unpriced" false
    ruleMeaningChange := boolOr j "rule_meaning_change" false
    impactCut := natOr j "impact_cut" 1
    assessedRank := natOr j "assessed_rank" 1
    delegateMayAnswer := boolOr j "delegate_may_answer" false
  }
  let askLines ← match ← p.queryAsks w.projectId with
    | .ok ls => pure ls
    | .error e => do p.errLine e.message; return e.exit
  let existingAsks := askLines.filterMap p.decodeAskRow
  let nowSec := (← p.nowMs) / 1000
  let nowIso := p.formatIso nowSec
  let effs := StewardAllowanceWake.stepAllowanceWake w inp
  let driftAid := allowanceIdForRef w activeRoute.providerRef aidPairs j activeRoute.providerRef
  let factsJson := Json.mkObj [
    ("kind", .str wakeKindStr),
    ("item_id", .str w.itemId),
    ("period_id", .str w.periodId),
    ("active_ref", .str activeRoute.providerRef),
    ("route_len", toJson route.length),
    ("over_cap_or_unpriced", toJson inp.overCapOrUnpriced),
    ("rule_meaning_change", toJson inp.ruleMeaningChange)
  ]
  let st ← match ← performAllowanceActions p w inp driftAid nowIso existingAsks factsJson 0 {} effs with
    | .error (msg, code) => do p.errLine msg; return code
    | .ok res => pure res
  let reportBody := Json.mkObj [
    ("kind", .str wakeKindStr),
    ("wake_id", .str wakeId),
    ("project_id", .str w.projectId),
    ("item_id", .str w.itemId),
    ("period_id", .str w.periodId),
    ("effects", Json.arr (effs.map encodeAllowanceEffect).toArray)
  ]
  if mode == .live then
    let rep : StewardReportRow := {
      reportId := uuidFromTag s!"report:{w.projectId}:{wakeId}"
      projectId := w.projectId
      stewardIdentityId := stewardIdentityId
      recipient := strOr j "recipient" (stewardProjectSlug w.steward)
      reportBody := reportBody
      summaryText := s!"{wakeKindStr} {w.itemId}: {effs.length} effect(s)"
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
    ("kind", .str wakeKindStr),
    ("wake_id", .str wakeId),
    ("project_id", .str w.projectId),
    ("duplicate", toJson false),
    ("effects", Json.arr (effs.map encodeAllowanceEffect).toArray),
    ("proposals_written", toJson st.proposalsWritten),
    ("shadow_logs_written", toJson st.shadowLogsWritten),
    ("drifts_recorded", toJson st.driftsRecorded),
    ("reserves_committed", toJson st.reservesCommitted),
    ("switches", toJson st.switches),
    ("asks_written", toJson st.asksWritten),
    ("cas_conflicts", toJson st.casConflicts),
    ("refusals", toJson st.refusals)
  ]
  p.out outJson.compress
  pure QueueCli.exitOk

/-! ## Duty 11 theorems & non-vacuity witnesses -/

/-- Trace events recorded by `traceAllowancePorts` for Duty 11 theorems and non-vacuity witnesses. -/
inductive AllowanceSeen where
  | querySeenWakes
  | queryAsks
  | writeProposal (kind : ActionKind)
  | writeAsk (threadKey reasonCode : String)
  | writeReport (recipient : String)
  | readAllowanceLedger (tenantId allowanceId : String)
  | appendAllowanceEntryCas (tenantId allowanceId : String) (expectedVer nextVer : Nat)
  | writeAllowanceShadowLog (projectId wakeId : String) (wouldSwitch : Bool) (chosenRef : Option String)
  | recordAllowanceDrift (tenantId allowanceId : String) (delta : Nat)
  | out (t : String)
  | errLine (t : String)
  deriving DecidableEq, Repr

/-- Pure `StateM` port implementation for Duty 11 theorems and non-vacuity witnesses. -/
def traceAllowancePorts (seenRes : Except QueueCli.Err (List String) := .ok [])
    (asksRes : Except QueueCli.Err (List String) := .ok [])
    (allowanceLedgerLookup : String → Except String (Option AllowanceLedger.Ledger) := fun _ => .ok none)
    (appendCasRes : Except String (Option Nat) := .ok (some 1))
    (recordDriftRes : Except String (Option AllowanceWire.DiscrepancyRecord) := .ok none) :
    AllowancePorts (StateM (List AllowanceSeen)) where
  querySeenWakes _ := do modify (· ++ [.querySeenWakes]); pure seenRes
  queryAsks _ := do modify (· ++ [.queryAsks]); pure asksRes
  writeProposal prop := do modify (· ++ [.writeProposal prop.actionKind]); pure (.ok ())
  writeAsk a := do modify (· ++ [.writeAsk a.threadKey a.reasonCode]); pure (.ok ())
  writeReport r := do modify (· ++ [.writeReport r.recipient]); pure (.ok ())
  readAllowanceLedger tid aid := do
    modify (· ++ [.readAllowanceLedger tid aid])
    pure (allowanceLedgerLookup aid)
  appendAllowanceEntryCas tid expVer entry := do
    modify (· ++ [.appendAllowanceEntryCas tid entry.allowanceId expVer entry.version])
    pure appendCasRes
  writeAllowanceShadowLog pid _ wid rec := do
    modify (· ++ [.writeAllowanceShadowLog pid wid rec.wouldSwitch rec.chosenRef])
    pure (.ok ())
  recordAllowanceDrift tid aid _ _ _ _ computed reported := do
    modify (· ++ [.recordAllowanceDrift tid aid (reported - computed)])
    pure recordDriftRes
  nowMs := pure 1700000000000
  out t := modify (· ++ [.out t])
  errLine t := modify (· ++ [.errLine t])
  decodeAskRow _ := none
  formatIso secs := toString secs

/-- `runAllowanceWake` deduplicates on `wakeId ∈ seenWakes` without reading allowance ledgers,
    appending CAS entries, logging shadow switches, recording drift, or persisting asks. -/
theorem runAllowanceWake_duplicate_no_side_effects (j : Json) (w : StewardAllowanceWake.AllowanceWake)
    (hdec : StewardAllowanceWake.decodeWake? j = some w)
    (hnonempty : (strOr j "wake_id" w.idempotencyKey).isEmpty = false)
    (mode : StewardWakes.Mode) :
    let wakeId := strOr j "wake_id" w.idempotencyKey
    let res := (runAllowanceWake (traceAllowancePorts (seenRes := .ok [wakeId])) j mode).run []
    res.1 = QueueCli.exitOk ∧
    (∀ a b, AllowanceSeen.readAllowanceLedger a b ∉ res.2) ∧
    (∀ a b c d, AllowanceSeen.appendAllowanceEntryCas a b c d ∉ res.2) ∧
    (∀ a b c d, AllowanceSeen.writeAllowanceShadowLog a b c d ∉ res.2) ∧
    (∀ a b c, AllowanceSeen.recordAllowanceDrift a b c ∉ res.2) ∧
    (∀ a b, AllowanceSeen.writeAsk a b ∉ res.2) := by
  simp [runAllowanceWake, hdec, hnonempty, traceAllowancePorts, StateT.run, bind, StateT.bind, pure, StateT.pure,
    modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet]

/-- `performAllowanceActions` in `.shadow` mode never commits CAS ledger entries, records live drift,
    or persists `lung.asks` rows. -/
theorem performAllowanceActions_shadow_never_mutates
    (p : AllowancePorts (StateM (List AllowanceSeen))) (w : StewardAllowanceWake.AllowanceWake)
    (inp : StewardAllowanceWake.WakeInputs) (driftAid : Option String)
    (nowIso : String) (existingAsks : List StewardAskPersist.ExistingAsk)
    (factsJson : Json) (idx : Nat) (st : AllowanceWakeStats)
    (effs : List StewardAllowanceWake.WakeEffect)
    (hmode : inp.mode = .shadow)
    (hp_log : ∀ pid sid wid rec, p.writeAllowanceShadowLog pid sid wid rec =
      (do modify (· ++ [.writeAllowanceShadowLog pid wid rec.wouldSwitch rec.chosenRef]); pure (.ok ())))
    (hp_prop : ∀ prop, p.writeProposal prop =
      (do modify (· ++ [.writeProposal prop.actionKind]); pure (.ok ()))) :
    let res := (performAllowanceActions p w inp driftAid nowIso existingAsks factsJson idx st effs).run []
    (∀ a b c d, AllowanceSeen.appendAllowanceEntryCas a b c d ∉ res.2) ∧
    (∀ a b c, AllowanceSeen.recordAllowanceDrift a b c ∉ res.2) ∧
    (∀ a b, AllowanceSeen.writeAsk a b ∉ res.2) := by
  have hgen : ∀ idx st trace,
      let res := (performAllowanceActions p w inp driftAid nowIso existingAsks factsJson idx st effs).run trace
      (∀ a b c d, AllowanceSeen.appendAllowanceEntryCas a b c d ∉ trace → AllowanceSeen.appendAllowanceEntryCas a b c d ∉ res.2) ∧
      (∀ a b c, AllowanceSeen.recordAllowanceDrift a b c ∉ trace → AllowanceSeen.recordAllowanceDrift a b c ∉ res.2) ∧
      (∀ a b, AllowanceSeen.writeAsk a b ∉ trace → AllowanceSeen.writeAsk a b ∉ res.2) := by
    induction effs with
    | nil =>
      intro idx st trace
      simp [performAllowanceActions, StateT.run, pure, StateT.pure]
    | cons eff rest ih =>
      intro idx st trace
      cases eff with
      | logShadow rec =>
        simp only [performAllowanceActions, hmode, hp_log, StateT.run, bind, StateT.bind, pure, StateT.pure,
          modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet]
        have ih' := ih (idx + 1) { st with shadowLogsWritten := st.shadowLogsWritten + 1, proposalsWritten := st.proposalsWritten + 1 }
          (trace ++ [.writeAllowanceShadowLog inp.askCtx.projectId inp.askCtx.wakeId rec.wouldSwitch rec.chosenRef])
        refine ⟨fun a b c d h => ih'.1 a b c d (by simp [h]),
                fun a b c h => ih'.2.1 a b c (by simp [h]),
                fun a b h => ih'.2.2 a b (by simp [h])⟩
      | askOwner _ =>
        simp only [performAllowanceActions, hmode, hp_prop, StateT.run, bind, StateT.bind, pure, StateT.pure,
          modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet]
        have ih' := ih (idx + 1) { st with proposalsWritten := st.proposalsWritten + 1 }
          (trace ++ [.writeProposal .askOwner])
        refine ⟨fun a b c d h => ih'.1 a b c d (by simp [h]),
                fun a b c h => ih'.2.1 a b c (by simp [h]),
                fun a b h => ih'.2.2 a b (by simp [h])⟩
      | _ =>
        simp only [performAllowanceActions, hmode, hp_prop, StateT.run, bind, StateT.bind, pure, StateT.pure,
          modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet]
        have ih' := ih (idx + 1) { st with proposalsWritten := st.proposalsWritten + 1 }
          (trace ++ [.writeProposal .alert])
        refine ⟨fun a b c d h => ih'.1 a b c d (by simp [h]),
                fun a b c h => ih'.2.1 a b c (by simp [h]),
                fun a b h => ih'.2.2 a b (by simp [h])⟩
  have h0 := hgen idx st []
  exact ⟨fun a b c d => h0.1 a b c d (by simp),
         fun a b c => h0.2.1 a b c (by simp),
         fun a b => h0.2.2 a b (by simp)⟩

/- Non-vacuity witness: `runAllowanceWake` handles `allowance_low_wake` and `provider_failure_wake`
   (shadow `would_switch` without CAS/asks, duplicate `wake_id` idempotency, live CAS reserve + drift,
   `floor_cap` human escalation, and zero-route fail-closed). -/
#guard
  let primaryAllow : ProviderProfile.Allowance :=
    { id := "allow-primary", unit := .requests, grant := .entitlement 100
      period := .resetAt (some 2000), source := .counted, overage := .refused
      floor := 20, check := [.claim] }
  let fallbackAllow : ProviderProfile.Allowance :=
    { id := "allow-fallback", unit := .requests, grant := .unlimited
      period := .none, source := .counted, overage := .refused
      floor := 0, check := [.claim] }
  let belowFloorPrimary : AllowanceLedger.Ledger :=
    { allowance := primaryAllow, version := 1
      entries :=
        [{ allowanceId := "allow-primary", version := 1, kind := .reserve, unit := .requests
           amount := 85, itemId := "item-0", host := "host-a", periodId := "2026-11"
           atSec := 5, costSource := .none }] }
  let healthyFallback : AllowanceLedger.Ledger :=
    { allowance := fallbackAllow, version := 0, entries := [] }
  let ledgerLookup : String → Except String (Option AllowanceLedger.Ledger)
    | "allow-primary" => .ok (some belowFloorPrimary)
    | "allow-fallback" => .ok (some healthyFallback)
    | _ => .ok none
  let lowJ := Json.mkObj [
    ("kind", .str "allowance_low_wake"),
    ("steward", .str "steward:lung"),
    ("project_id", .str "00000000-0000-7000-8000-000000000001"),
    ("item_id", .str "item-1"),
    ("host", .str "host-a"),
    ("period_id", .str "2026-11"),
    ("allowance_id", .str "allow-primary"),
    ("at_sec", toJson (100 : Nat)),
    ("active_route", Json.mkObj [("provider_ref", .str "prov-primary"), ("model", .str "m-a")]),
    ("route", Json.arr #[
      Json.mkObj [("provider_ref", .str "prov-primary"), ("model", .str "m-a")],
      Json.mkObj [("provider_ref", .str "prov-fallback"), ("model", .str "m-b")]
    ]),
    ("allowance_ids", Json.mkObj [
      ("prov-primary", .str "allow-primary"),
      ("prov-fallback", .str "allow-fallback")
    ]),
    ("reserve_amount", toJson (10 : Nat))
  ]
  let failJ := Json.mkObj [
    ("kind", .str "provider_failure_wake"),
    ("steward", .str "steward:lung"),
    ("project_id", .str "00000000-0000-7000-8000-000000000001"),
    ("item_id", .str "item-1"),
    ("host", .str "host-a"),
    ("period_id", .str "2026-11"),
    ("provider_ref", .str "prov-primary"),
    ("failure_kind", .str "quota"),
    ("at_sec", toJson (100 : Nat)),
    ("active_route", Json.mkObj [("provider_ref", .str "prov-primary"), ("model", .str "m-a")]),
    ("route", Json.arr #[
      Json.mkObj [("provider_ref", .str "prov-primary"), ("model", .str "m-a")],
      Json.mkObj [("provider_ref", .str "prov-fallback"), ("model", .str "m-b")]
    ]),
    ("allowance_ids", Json.mkObj [
      ("prov-primary", .str "allow-primary"),
      ("prov-fallback", .str "allow-fallback")
    ]),
    ("reserve_amount", toJson (10 : Nat)),
    ("computed_draw", toJson (10 : Nat)),
    ("reported_draw", toJson (15 : Nat))
  ]
  let capJ := Json.mkObj [
    ("kind", .str "allowance_low_wake"),
    ("steward", .str "steward:lung"),
    ("project_id", .str "00000000-0000-7000-8000-000000000001"),
    ("item_id", .str "item-1"),
    ("host", .str "host-a"),
    ("period_id", .str "2026-11"),
    ("allowance_id", .str "allow-primary"),
    ("at_sec", toJson (100 : Nat)),
    ("over_cap_or_unpriced", .bool true)
  ]
  let zeroJ := Json.mkObj [
    ("kind", .str "provider_failure_wake"),
    ("steward", .str "steward:lung"),
    ("project_id", .str "00000000-0000-7000-8000-000000000001"),
    ("item_id", .str "item-1"),
    ("host", .str "host-a"),
    ("period_id", .str "2026-11"),
    ("provider_ref", .str "prov-primary"),
    ("failure_kind", .str "quota"),
    ("at_sec", toJson (100 : Nat)),
    ("route", Json.arr #[])
  ]
  let rShadow := (runAllowanceWake (traceAllowancePorts (allowanceLedgerLookup := ledgerLookup)) lowJ .shadow).run []
  let rDup := (runAllowanceWake (traceAllowancePorts (seenRes := .ok ["allowance_low:steward:lung:00000000-0000-7000-8000-000000000001:allow-primary:2026-11:item-1"])
                    (allowanceLedgerLookup := ledgerLookup)) lowJ .live).run []
  let rLive := (runAllowanceWake (traceAllowancePorts (allowanceLedgerLookup := ledgerLookup)) failJ .live).run []
  let rCap := (runAllowanceWake (traceAllowancePorts (allowanceLedgerLookup := ledgerLookup)) capJ .live).run []
  let rZero := (runAllowanceWake (traceAllowancePorts (allowanceLedgerLookup := ledgerLookup)) zeroJ .live).run []
  rShadow.1 == QueueCli.exitOk &&
  rShadow.2.contains (AllowanceSeen.writeAllowanceShadowLog "00000000-0000-7000-8000-000000000001" "allowance_low:steward:lung:00000000-0000-7000-8000-000000000001:allow-primary:2026-11:item-1" true (some "prov-fallback")) &&
  !(rShadow.2.any fun s => match s with | .appendAllowanceEntryCas _ _ _ _ => true | .writeAsk _ _ => true | _ => false) &&
  rDup.1 == QueueCli.exitOk &&
  !(rDup.2.any fun s => match s with | .readAllowanceLedger _ _ => true | .appendAllowanceEntryCas _ _ _ _ => true | .writeAsk _ _ => true | _ => false) &&
  rLive.1 == QueueCli.exitOk &&
  rLive.2.contains (AllowanceSeen.recordAllowanceDrift (uuidFromTag "tenant:default") "allow-primary" 5) &&
  rLive.2.contains (AllowanceSeen.appendAllowanceEntryCas (uuidFromTag "tenant:default") "allow-fallback" 0 1) &&
  rCap.1 == QueueCli.exitOk &&
  rCap.2.contains (AllowanceSeen.writeAsk "steward:00000000-0000-7000-8000-000000000001:allowance_floor_cap:2026-11" "floor_cap") &&
  !(rCap.2.any fun s => match s with | .appendAllowanceEntryCas _ _ _ _ => true | _ => false) &&
  rZero.1 == QueueCli.exitOk &&
  rZero.2.contains (AllowanceSeen.writeAsk "steward:00000000-0000-7000-8000-000000000001:route_exhausted:2026-11" "route_exhausted") &&
  !(rZero.2.any fun s => match s with | .appendAllowanceEntryCas _ _ _ _ => true | _ => false)

end LungSpec.StewardRun.Allowance
