import LeanJson.Compat
import LungSpec.AllowanceWire
import Lung.PoolQueue
/-! # Lung.AllowanceWireDb: thin Postgres I/O port over `LungSpec.AllowanceWire` (I-07, Duty 11, **unwired**)

Thin I/O boundary over `Lung.PoolQueue.Conn` (`psql` subprocess, parameterised `-v` variables, never spliced)
bridging `LungSpec.AllowanceWire` to `lung.allowances`, `lung.allowance_ledger`, and shadow `would_switch` /
discrepancy logging:
* `readLedger`: loads an allowance definition from `lung.allowances` and its append-only entries from
  `lung.allowance_ledger` (ordered by `version asc`) into a `LungSpec.AllowanceLedger.Ledger`.
* `reserve`: runs `LungSpec.AllowanceWire.reserveForChoice` against the loaded ledger and, when accepted,
  appends the `reserve` row to `lung.allowance_ledger` with `expected_version` CAS fencing
  (`unique (allowance_id, version)`). Stale or concurrent races fail closed as `.casConflict`.
* `evalAndLogShadow`: evaluates `LungSpec.AllowanceWire.evalShadow` (never switching `activeRoute`) and
  persists a typed `ShadowLogRecord` into `lung.steward_shadow_proposals` (with `action_kind = 'alert'` /
  `wake_kind = 'wake_hint'` or dedicated `would_switch` payload) so shadow `would_switch` evidence is
  recorded without mutating active routes.
* `recordDiscrepancy`: evaluates `LungSpec.AllowanceWire.discrepancyRecordOf` and, when `reported > computed`,
  appends a `drift` entry to `lung.allowance_ledger` with CAS version fencing.
-/
namespace Lung.AllowanceWireDb
open LeanJson.Compat Lung.PoolQueue LungSpec.AllowanceLedger LungSpec.AllowanceWire
open LungSpec.ProviderProfile (Allowance AllowanceUnit Grant Period RemainingSource Overage CheckPoint)
open LungSpec.ProviderFailover

/-- Typed Postgres port interface for `AllowanceWire` operations. -/
structure Ports (m : Type → Type) where
  readLedger        : String → String → m (Except String (Option Ledger))
  appendLedgerEntry : String → String → Nat → LedgerEntry → m (Except String Nat)
  writeShadowLog    : String → String → String → String → ShadowLogRecord → m (Except String Unit)

private def decodeUnitStr : String → Except String AllowanceUnit
  | "credits" => .ok .credits
  | "requests" => .ok .requests
  | "tokens" => .ok .tokens
  | s =>
    if s.startsWith "money(" && s.endsWith ")" && s.length > 7 then
      let inner := (s.drop 6).dropEnd 1
      .ok (.money inner.toString)
    else
      .error s!"unknown allowance unit: {s}"

private def encodeUnitStr : AllowanceUnit → String
  | .credits => "credits"
  | .requests => "requests"
  | .tokens => "tokens"
  | .money cur => s!"money({cur})"

private def decodeGrantKind (kind : String) (amt : Option Nat) : Except String Grant :=
  match kind, amt with
  | "entitlement", some n => .ok (.entitlement n)
  | "balance", nOpt => .ok (.balance nOpt)
  | "unlimited", _ => .ok .unlimited
  | k, _ => .error s!"invalid grant_kind/grant_amount: {k}"

private def decodePeriodKind (kind param : String) : Except String Period :=
  match kind with
  | "reset_at" => .ok (.resetAt (param.toNat?))
  | "rolling" => .ok (.rolling (param.toNat?.getD 0))
  | "none" => .ok .none
  | k => .error s!"unknown period_kind: {k}"

private def decodeSourceKind : String → Except String RemainingSource
  | "reported" => .ok .reported
  | "counted" => .ok .counted
  | "both_lower" => .ok .bothLower
  | "both_fresh" => .ok .bothFresh
  | k => .error s!"unknown source_kind: {k}"

private def decodeOverageKind (kind : String) (rate : Option Nat) (moneyId : Option String) : Except String Overage :=
  match kind, rate, moneyId with
  | "refused", _, _ => .ok .refused
  | "billed", some r, some mid => .ok (.billed mid r)
  | k, _, _ => .error s!"invalid overage_kind: {k}"

private def decodeCheckPoint : String → Except String CheckPoint
  | "claim" => .ok .claim
  | "call" => .ok .call
  | k => .error s!"unknown check_point: {k}"

private def decodeEntryKind : String → Except String EntryKind
  | "reserve" => .ok .reserve
  | "settle" => .ok .settle
  | "release" => .ok .release
  | "topup" => .ok .topup
  | "snapshot" => .ok .snapshot
  | "drift" => .ok .drift
  | k => .error s!"unknown entry_kind: {k}"

private def encodeEntryKind : EntryKind → String
  | .reserve => "reserve"
  | .settle => "settle"
  | .release => "release"
  | .topup => "topup"
  | .snapshot => "snapshot"
  | .drift => "drift"

private def decodeCostSource : String → Except String CostSource
  | "reported" => .ok .reported
  | "computed" => .ok .computed
  | "none" => .ok .none
  | k => .error s!"unknown cost_source: {k}"

private def encodeCostSource : CostSource → String
  | .reported => "reported"
  | .computed => "computed"
  | .none => "none"

private def decodeAllowanceRow (j : Json) : Except String Allowance := do
  let id ← j.getObjValAs? String "allowance_id"
  let unit ← decodeUnitStr (← j.getObjValAs? String "unit")
  let grantKind ← j.getObjValAs? String "grant_kind"
  let grantAmt := match j.getObjVal? "grant_amount" with
    | .ok .null | .error _ => none
    | .ok v => v.getNat?.toOption
  let grant ← decodeGrantKind grantKind grantAmt
  let periodKind ← j.getObjValAs? String "period_kind"
  let periodParam := match j.getObjValAs? String "period_param" with | .ok s => s | .error _ => ""
  let period ← decodePeriodKind periodKind periodParam
  let source ← decodeSourceKind (← j.getObjValAs? String "source_kind")
  let overageKind ← j.getObjValAs? String "overage_kind"
  let overageRate := match j.getObjVal? "overage_rate_pico" with
    | .ok .null | .error _ => none
    | .ok v => v.getNat?.toOption
  let overageMoney := match j.getObjVal? "overage_money_id" with
    | .ok (.str s) => some s
    | _ => none
  let overage ← decodeOverageKind overageKind overageRate overageMoney
  let floor := match j.getObjValAs? Nat "floor_amount" with | .ok n => n | .error _ => 0
  let checkArr ← match j.getObjVal? "check_points" with
    | .ok (.arr xs) => xs.toList.mapM fun x => match x with | .str s => decodeCheckPoint s | _ => .error "bad check_point"
    | _ => .error "missing check_points"
  pure { id, unit, grant, period, source, overage, floor, check := checkArr }

private def decodeLedgerEntryRow (j : Json) : Except String LedgerEntry := do
  let allowanceId ← j.getObjValAs? String "allowance_id"
  let version ← j.getObjValAs? Nat "version"
  let kind ← decodeEntryKind (← j.getObjValAs? String "entry_kind")
  let unit ← decodeUnitStr (← j.getObjValAs? String "unit")
  let amount ← j.getObjValAs? Nat "amount"
  let costSource ← decodeCostSource (← j.getObjValAs? String "cost_source")
  let itemId ← j.getObjValAs? String "item_id"
  let host ← j.getObjValAs? String "host"
  let periodId ← j.getObjValAs? String "period_id"
  let atSec := match j.getObjValAs? Nat "at_sec" with | .ok n => n | .error _ => 0
  pure { allowanceId, version, kind, unit, amount, itemId, host, periodId, atSec, costSource }

private def selectAllowanceSql : String :=
  "select json_build_object(" ++
  "'allowance_id', allowance_id, 'unit', unit, 'grant_kind', grant_kind, " ++
  "'grant_amount', grant_amount::bigint, 'period_kind', period_kind, 'period_param', period_param, " ++
  "'source_kind', source_kind, 'overage_kind', overage_kind, 'overage_rate_pico', overage_rate_pico::bigint, " ++
  "'overage_money_id', overage_money_id, 'floor_amount', floor_amount::bigint, " ++
  "'check_points', to_json(check_points))::text " ++
  "from lung.allowances where tenant_id = :'tenant_id'::uuid and allowance_id = :'allowance_id'"

private def selectLedgerEntriesSql : String :=
  "select json_build_object(" ++
  "'allowance_id', allowance_id, 'version', version, 'entry_kind', entry_kind, 'unit', unit, " ++
  "'amount', amount::bigint, 'cost_source', cost_source, 'item_id', item_id, 'host', host, " ++
  "'period_id', period_id, 'at_sec', extract(epoch from at)::bigint)::text " ++
  "from lung.allowance_ledger where tenant_id = :'tenant_id'::uuid and allowance_id = :'allowance_id' " ++
  "order by version asc"

private def insertLedgerEntryCasSql : String :=
  "insert into lung.allowance_ledger " ++
  "(tenant_id, allowance_id, version, entry_kind, unit, amount, cost_source, item_id, host, period_id) " ++
  "select :'tenant_id'::uuid, :'allowance_id', :'next_version'::bigint, :'entry_kind', :'unit', " ++
  ":'amount'::numeric, :'cost_source', :'item_id', :'host', :'period_id' " ++
  "where coalesce((select max(version) from lung.allowance_ledger where allowance_id = :'allowance_id'), 0) = :'expected_version'::bigint " ++
  "on conflict (allowance_id, version) do nothing " ++
  "returning version"

private def encodeSkipReason : SkipReason → Json
  | .allowanceBelowFloor => Json.str "allowance_below_floor"
  | .allowanceExhausted => Json.str "allowance_exhausted"
  | .persistentFailure k => Json.mkObj [("persistent_failure", Json.str (reprStr k))]

/-- Encode a `ShadowLogRecord` as a JSON object for Postgres persistence. -/
def encodeShadowLog (r : ShadowLogRecord) : Json :=
  Json.mkObj
    [ ("item_id", .str r.itemId)
    , ("host", .str r.host)
    , ("at_sec", toJson r.atSec)
    , ("active_ref", .str r.activeRef)
    , ("active_model", .str r.activeModel)
    , ("chosen_ref", match r.chosenRef with | some s => .str s | none => .null)
    , ("chosen_model", match r.chosenModel with | some s => .str s | none => .null)
    , ("chosen_index", match r.chosenIndex with | some n => toJson n | none => .null)
    , ("would_switch", toJson r.wouldSwitch)
    , ("skip_reasons", Json.arr (r.skipReasons.map fun (ref, sr) =>
        Json.mkObj [("provider_ref", .str ref), ("reason", encodeSkipReason sr)]).toArray) ]

private def insertShadowLogSql : String :=
  "insert into lung.steward_shadow_proposals " ++
  "(proposal_id, project_id, steward_identity_id, wake_id, wake_kind, action_kind, " ++
  "proposed_action, plan_facts, queue_facts) " ++
  "values (gen_random_uuid(), :'project_id'::uuid, :'steward_identity_id'::uuid, :'wake_id', " ++
  "'wake_hint', 'alert', :'proposed_action'::jsonb, '{}'::jsonb, '{}'::jsonb)"

/-- Read a `LungSpec.AllowanceLedger.Ledger` for `(tenantId, allowanceId)` from Postgres.
Returns `.ok none` when no allowance row exists; fails closed on DB or decode error. -/
def readLedger (c : Conn) (tenantId allowanceId : String) : IO (Except String (Option Ledger)) := do
  match ← run c selectAllowanceSql [("tenant_id", tenantId), ("allowance_id", allowanceId)] with
  | .error e => pure (.error e.message)
  | .ok out =>
    let lines := LungSpec.QueueCli.rows out
    match lines with
    | [] => pure (.ok none)
    | rowStr :: _ =>
      match Json.parse rowStr >>= decodeAllowanceRow with
      | .error msg => pure (.error msg)
      | .ok allow =>
        match ← run c selectLedgerEntriesSql [("tenant_id", tenantId), ("allowance_id", allowanceId)] with
        | .error e => pure (.error e.message)
        | .ok eOut =>
          match (LungSpec.QueueCli.rows eOut).mapM (fun l => Json.parse l >>= decodeLedgerEntryRow) with
          | .error msg => pure (.error msg)
          | .ok entries =>
            let ver := entries.foldl (fun acc e => max acc e.version) 0
            pure (.ok (some { allowance := allow, version := ver, entries := entries }))

/-- Append one `LedgerEntry` to `lung.allowance_ledger` with CAS fencing at `expectedVersion`.
Returns `.ok (some newVer)` on insert, `.ok none` on CAS conflict (stale or race), `.error msg` on DB failure. -/
def appendEntryCas (c : Conn) (tenantId : String) (expectedVersion : Nat) (entry : LedgerEntry) :
    IO (Except String (Option Nat)) := do
  let vars :=
    [ ("tenant_id", tenantId)
    , ("allowance_id", entry.allowanceId)
    , ("expected_version", toString expectedVersion)
    , ("next_version", toString entry.version)
    , ("entry_kind", encodeEntryKind entry.kind)
    , ("unit", encodeUnitStr entry.unit)
    , ("amount", toString entry.amount)
    , ("cost_source", encodeCostSource entry.costSource)
    , ("item_id", entry.itemId)
    , ("host", entry.host)
    , ("period_id", entry.periodId) ]
  match ← run c insertLedgerEntryCasSql vars with
  | .error e => pure (.error e.message)
  | .ok out =>
    match out.trimAscii.toString with
    | "" => pure (.ok none)
    | vStr =>
      match vStr.toNat? with
      | some v => pure (.ok (some v))
      | none => pure (.error s!"unexpected CAS returning version: {vStr}")

/-- Evaluate `LungSpec.AllowanceWire.reserveForChoice` against Postgres `lung.allowance_ledger` and
commit the reservation via CAS (`unique (allowance_id, version)`). -/
def reserve (c : Conn) (tenantId allowanceId itemId host periodId : String) (amount atSec : Nat) :
    IO (Except String WireReserveOutcome) := do
  match ← readLedger c tenantId allowanceId with
  | .error e => pure (.error e)
  | .ok none => pure (.error s!"allowance not found: {allowanceId}")
  | .ok (some l) =>
    let expectedVer := l.version
    match reserveForChoice l expectedVer itemId host periodId amount atSec with
    | .reserved l' _ =>
      match l'.entries.getLast? with
      | none => pure (.error "internal error: reserved ledger has no appended entry")
      | some entry =>
        match ← appendEntryCas c tenantId expectedVer entry with
        | .error e => pure (.error e)
        | .ok (some v) => pure (.ok (.reserved l' v))
        | .ok none => pure (.ok (.casConflict (expectedVer + 1) expectedVer))
    | other => pure (.ok other)

/-- Persist a `ShadowLogRecord` (`would_switch` evidence) into `lung.steward_shadow_proposals`. -/
def writeShadowLog (c : Conn) (projectId stewardIdentityId wakeId : String) (log : ShadowLogRecord) :
    IO (Except String Unit) := do
  let vars :=
    [ ("project_id", projectId)
    , ("steward_identity_id", stewardIdentityId)
    , ("wake_id", wakeId)
    , ("proposed_action", (encodeShadowLog log).compress) ]
  match ← run c insertShadowLogSql vars with
  | .error e => pure (.error e.message)
  | .ok _ => pure (.ok ())

/-- Evaluate `LungSpec.AllowanceWire.evalShadow` (never switching `activeRoute`) and log the
`ShadowLogRecord` (including `wouldSwitch`) to Postgres. -/
def evalAndLogShadow (c : Conn) (projectId stewardIdentityId wakeId itemId host : String) (atSec : Nat)
    (active : RouteEntry) (route : Route) (obs : String → ProviderObs) :
    IO (Except String ShadowResult) := do
  let res := evalShadow itemId host atSec active route obs
  match ← writeShadowLog c projectId stewardIdentityId wakeId res.log with
  | .error e => pure (.error e)
  | .ok () => pure (.ok res)

/-- Check `LungSpec.AllowanceWire.discrepancyRecordOf` and, when `reported > computed`, append a CAS-fenced
`drift` entry to `lung.allowance_ledger`. -/
def recordDiscrepancy (c : Conn) (tenantId allowanceId itemId host periodId : String)
    (atSec computed reported : Nat) : IO (Except String (Option DiscrepancyRecord)) := do
  match discrepancyRecordOf itemId host periodId atSec computed reported with
  | none => pure (.ok none)
  | some rec =>
    match ← readLedger c tenantId allowanceId with
    | .error e => pure (.error e)
    | .ok none => pure (.error s!"allowance not found: {allowanceId}")
    | .ok (some l) =>
      let nextVer := l.version + 1
      let entry : LedgerEntry :=
        { allowanceId := l.allowance.id
        , version := nextVer
        , kind := .drift
        , unit := l.allowance.unit
        , amount := rec.delta
        , itemId := itemId
        , host := host
        , periodId := periodId
        , atSec := atSec
        , costSource := .reported }
      match ← appendEntryCas c tenantId l.version entry with
      | .error e => pure (.error e)
      | .ok (some _) => pure (.ok (some rec))
      | .ok none => pure (.error s!"CAS conflict recording drift for {allowanceId} at version {l.version}")

end Lung.AllowanceWireDb
