import LeanJson.Compat
import LungSpec.AllowanceLedger
import LungSpec.ProviderFailover
import LungSpec.QueueCli

/-! # LungSpec.AllowanceWire: bridge between AllowanceLedger CAS and ProviderFailover.choose (I-07, Duty 11, **unwired**)

`incubating: candidate vbm-allowance` (generic failover-to-CAS-ledger bridge with shadow `would_switch` logging).
Unwired specification module: imported by nothing in `impl/` (branch by abstraction, decision 0081).

Bridges `LungSpec.AllowanceLedger` (CAS version-fenced `reserve`/`settle`/`release` over `ProviderProfile.Allowance`)
and `LungSpec.ProviderFailover.choose` (total, deterministic failover over an ordered `Route`), with:
- Pure derivation of `ProviderFailover.AllowanceState` from an `AllowanceLedger.Ledger` (`allowanceStateOf`).
- Pure shadow failover evaluation (`evalShadow`) producing a typed `ShadowLogRecord` with `wouldSwitch`
  while **never** switching the active route (`shadow_preserves_active_route`).
- CAS-fenced reservation (`reserveForChoice`) enforcing `AllowanceLedger.reserve_respects_floor` and
  `race_at_most_one` at the claim/run boundary.
- Pure discrepancy detection (`detectDiscrepancy`) between computed and provider-reported draws.

Proved, each beside a non-vacuity witness (`decide` / `simp`):
* `allowanceStateOf_unlimited_ok`
* `allowanceStateOf_exhausted_when_zero`
* `allowanceStateOf_belowFloor`
* `allowanceStateOf_eligible_implies_reserve_unit`
* `shadow_preserves_active_route`
* `shadow_no_switch_on_transient`
* `shadow_would_switch_on_persistent`
* `shadow_would_switch_on_below_floor`
* `wire_reserve_admit_bound`
* `wire_reserve_stale_fails_closed`
* `wire_reserve_race_at_most_one`
* `discrepancy_detected_iff`

Generic: no machine, network address, project, vendor, or person is named. -/

namespace LungSpec.AllowanceWire

open LeanJson.Compat
open LungSpec.AllowanceLedger
open LungSpec.ProviderFailover
open LungSpec.ProviderProfile (Allowance AllowanceUnit Grant Period RemainingSource Overage CheckPoint)

/-! ## Bridging AllowanceLedger to ProviderFailover.AllowanceState -/

/-- Derive `ProviderFailover.AllowanceState` from a `Ledger` for `periodId`.
If `periodReset` is `true` and the period has zero spend and positive headroom above `floor`,
returns `.periodReset`; if no grant remains after live reservations, returns `.exhausted`;
if remaining headroom is at or below `floor`, returns `.belowFloor`; otherwise `.ok`. -/
def allowanceStateOf (l : Ledger) (periodId : String) (periodReset : Bool := false) :
    AllowanceState :=
  match grantAvailable l.allowance.grant l.entries periodId with
  | none => if periodReset then .periodReset else .ok
  | some rem =>
    let res := totalReserved l.entries
    if rem ≤ res then
      .exhausted
    else if rem - res ≤ l.allowance.floor then
      .belowFloor
    else if periodReset && spentInPeriod l.entries periodId == 0 then
      .periodReset
    else
      .ok

/-- Build a `ProviderObs` from an optional `Ledger` (fail-closed: missing ledger is `.exhausted`)
and the latest classified `FailureKind`. -/
def obsOfLedger (ml : Option Ledger) (periodId : String) (periodReset : Bool)
    (lastFailure : Option FailureKind) : ProviderObs :=
  match ml with
  | none => { lastFailure := lastFailure, allowance := .exhausted }
  | some l => { lastFailure := lastFailure, allowance := allowanceStateOf l periodId periodReset }

/-- Lookup function `String → ProviderObs` from per-provider ledger, reset, and failure maps. -/
def obsMapOf (ledgers : String → Option Ledger) (periodId : String)
    (resets : String → Bool) (failures : String → Option FailureKind) :
    String → ProviderObs :=
  fun ref => obsOfLedger (ledgers ref) periodId (resets ref) (failures ref)

/-! ## Shadow failover evaluation & would_switch logging -/

/-- Typed shadow failover log record (`would_switch` evidence, never acted on in shadow mode). -/
structure ShadowLogRecord where
  itemId      : String
  host        : String
  atSec       : Nat
  activeRef   : String
  activeModel : String
  chosenRef   : Option String
  chosenModel : Option String
  chosenIndex : Option Nat
  wouldSwitch : Bool
  skipReasons : List (String × SkipReason)
  deriving DecidableEq, Repr

/-- Result of evaluating failover in shadow mode: `activeRoute` is unchanged,
`choice` records what `ProviderFailover.choose` selected, and `log` records `wouldSwitch`. -/
structure ShadowResult where
  activeRoute : RouteEntry
  choice      : FailoverChoice
  log         : ShadowLogRecord
  deriving DecidableEq, Repr

/-- Evaluate `ProviderFailover.choose route obs` in shadow mode against `active`:
never switches `activeRoute`, and sets `wouldSwitch = true` iff `choose` selects a route entry
different from `active` (or at index > 0). -/
def evalShadow (itemId host : String) (atSec : Nat) (active : RouteEntry)
    (route : Route) (obs : String → ProviderObs) : ShadowResult :=
  let ch := ProviderFailover.choose route obs
  let log : ShadowLogRecord :=
    match ch with
    | .use entry idx =>
      { itemId      := itemId
        host        := host
        atSec       := atSec
        activeRef   := active.providerRef
        activeModel := active.model
        chosenRef   := some entry.providerRef
        chosenModel := some entry.model
        chosenIndex := some idx
        wouldSwitch := entry != active
        skipReasons := [] }
    | .exhausted reasons =>
      { itemId      := itemId
        host        := host
        atSec       := atSec
        activeRef   := active.providerRef
        activeModel := active.model
        chosenRef   := none
        chosenModel := none
        chosenIndex := none
        wouldSwitch := false
        skipReasons := reasons }
  { activeRoute := active, choice := ch, log := log }

/-! ## CAS-fenced reservation for a chosen route -/

/-- Typed outcome of attempting a CAS-fenced reservation on the selected provider's ledger. -/
inductive WireReserveOutcome where
  | reserved (ledger : Ledger) (newVersion : Nat)
  | casConflict (actualVersion expectedVersion : Nat)
  | declinedInsufficient (remaining reserved requested floor : Nat)
  | declinedRefusal (why : Refusal)
  deriving DecidableEq, Repr

/-- Attempt a CAS-fenced `AllowanceLedger.reserve` at `expectedVersion`. -/
def reserveForChoice (l : Ledger) (expectedVersion : Nat) (itemId host periodId : String)
    (amount atSec : Nat) : WireReserveOutcome :=
  match AllowanceLedger.reserve l expectedVersion itemId host periodId amount atSec with
  | .ok (l', v) => .reserved l' v
  | .error (.stale actual exp) => .casConflict actual exp
  | .error (.insufficientRemaining rem res req flr) => .declinedInsufficient rem res req flr
  | .error e => .declinedRefusal e

/-! ## Discrepancy detection (reported vs computed) -/

/-- Typed discrepancy record between computed draw and provider-reported draw. -/
structure DiscrepancyRecord where
  itemId   : String
  host     : String
  periodId : String
  atSec    : Nat
  computed : Nat
  reported : Nat
  delta    : Nat
  deriving DecidableEq, Repr

/-- Detect whether a provider-reported draw exceeds our computed draw (`100% discrepancy detection`). -/
def detectDiscrepancy (computed reported : Nat) : Option Nat :=
  if reported > computed then some (reported - computed) else none

/-- Build a `DiscrepancyRecord` when `reported > computed`. -/
def discrepancyRecordOf (itemId host periodId : String) (atSec computed reported : Nat) :
    Option DiscrepancyRecord :=
  match detectDiscrepancy computed reported with
  | none => none
  | some d => some
    { itemId   := itemId
      host     := host
      periodId := periodId
      atSec    := atSec
      computed := computed
      reported := reported
      delta    := d }


/-! ## Postgres Wire Codecs (`lung.allowances`, `lung.allowance_ledger`, `ShadowLogRecord`) -/

/-- Decode an `AllowanceUnit` wire string (`"credits"`, `"requests"`, `"tokens"`, `"money(<cur>)"`). -/
def decodeUnitStr : String → Except String AllowanceUnit
  | "credits" => .ok .credits
  | "requests" => .ok .requests
  | "tokens" => .ok .tokens
  | s =>
    match s.toList with
    | 'm' :: 'o' :: 'n' :: 'e' :: 'y' :: '(' :: rest =>
      match rest.reverse with
      | ')' :: midRev =>
        if midRev.isEmpty then .error s!"unknown allowance unit: {s}"
        else .ok (.money (String.ofList midRev.reverse))
      | _ => .error s!"unknown allowance unit: {s}"
    | _ => .error s!"unknown allowance unit: {s}"

/-- Encode an `AllowanceUnit` to its wire string. -/
def encodeUnitStr : AllowanceUnit → String
  | .credits => "credits"
  | .requests => "requests"
  | .tokens => "tokens"
  | .money cur => "money(" ++ cur ++ ")"

/-- Decode a `Grant` from `(grant_kind, grant_amount)`. -/
def decodeGrantKind (kind : String) (amt : Option Nat) : Except String Grant :=
  match kind, amt with
  | "entitlement", some n => .ok (.entitlement n)
  | "balance", nOpt => .ok (.balance nOpt)
  | "unlimited", _ => .ok .unlimited
  | k, _ => .error s!"invalid grant_kind/grant_amount: {k}"

/-- Decode a `Period` from `(period_kind, period_param)`. -/
def decodePeriodKind (kind param : String) : Except String Period :=
  match kind with
  | "reset_at" => .ok (.resetAt (param.toNat?))
  | "rolling" => .ok (.rolling (param.toNat?.getD 0))
  | "none" => .ok .none
  | k => .error s!"unknown period_kind: {k}"

/-- Decode a `RemainingSource` wire string. -/
def decodeSourceKind : String → Except String RemainingSource
  | "reported" => .ok .reported
  | "counted" => .ok .counted
  | "both_lower" => .ok .bothLower
  | "both_fresh" => .ok .bothFresh
  | k => .error s!"unknown source_kind: {k}"

/-- Decode an `Overage` policy from `(overage_kind, overage_rate_pico, overage_money_id)`. -/
def decodeOverageKind (kind : String) (rate : Option Nat) (moneyId : Option String) : Except String Overage :=
  match kind, rate, moneyId with
  | "refused", _, _ => .ok .refused
  | "billed", some r, some mid => .ok (.billed mid r)
  | k, _, _ => .error s!"invalid overage_kind: {k}"

/-- Decode a `CheckPoint` wire string. -/
def decodeCheckPoint : String → Except String CheckPoint
  | "claim" => .ok .claim
  | "call" => .ok .call
  | k => .error s!"unknown check_point: {k}"

/-- Decode an `EntryKind` wire string. -/
def decodeEntryKind : String → Except String EntryKind
  | "reserve" => .ok .reserve
  | "settle" => .ok .settle
  | "release" => .ok .release
  | "topup" => .ok .topup
  | "snapshot" => .ok .snapshot
  | "drift" => .ok .drift
  | k => .error s!"unknown entry_kind: {k}"

/-- Encode an `EntryKind` to its wire string. -/
def encodeEntryKind : EntryKind → String
  | .reserve => "reserve"
  | .settle => "settle"
  | .release => "release"
  | .topup => "topup"
  | .snapshot => "snapshot"
  | .drift => "drift"

/-- Decode a `CostSource` wire string. -/
def decodeCostSource : String → Except String CostSource
  | "reported" => .ok .reported
  | "computed" => .ok .computed
  | "none" => .ok .none
  | k => .error s!"unknown cost_source: {k}"

/-- Encode a `CostSource` to its wire string. -/
def encodeCostSource : CostSource → String
  | .reported => "reported"
  | .computed => "computed"
  | .none => "none"

/-- Decode an `Allowance` row from a Postgres JSON object (`lung.allowances`). -/
def decodeAllowanceRow (j : Json) : Except String Allowance := do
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

/-- Decode a `LedgerEntry` row from a Postgres JSON object (`lung.allowance_ledger`). -/
def decodeLedgerEntryRow (j : Json) : Except String LedgerEntry := do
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

/-- Encode a `SkipReason` as a JSON value for shadow logging. -/
def encodeSkipReason : SkipReason → Json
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

/-- Build the parameterised `-v` variable bindings for inserting a `LedgerEntry` via CAS. -/
def appendEntryCasVars (tenantId : String) (expectedVersion : Nat) (entry : LedgerEntry) :
    List (String × String) :=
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

/-- Parse the `returning version` stdout from `insertLedgerEntryCasSql`: empty string means CAS conflict (`.ok none`). -/
def parseCasVersionOut (out : String) : Except String (Option Nat) :=
  if out == "" then .ok none
  else if out.trimAscii.isEmpty then .ok none
  else
    let vStr := out.trimAscii.copy
    match vStr.toNat? with
    | some v => .ok (some v)
    | none => .error s!"unexpected CAS returning version: {vStr}"

/-- Fold decoded ledger entries into `(version, entries)` by taking the maximum version. -/
def ledgerOfRows (allow : Allowance) (entries : List LedgerEntry) : Ledger :=
  { allowance := allow
    version := entries.foldl (fun acc e => max acc e.version) 0
    entries := entries }


/-! ## Postgres SQL templates & monadic orchestration (`AllowanceWireDb` boundary) -/

/-- Parameterised `psql` query reading one allowance row from `lung.allowances`. -/
def selectAllowanceSql : String :=
  "select json_build_object(" ++
  "'allowance_id', allowance_id, 'unit', unit, 'grant_kind', grant_kind, " ++
  "'grant_amount', grant_amount::bigint, 'period_kind', period_kind, 'period_param', period_param, " ++
  "'source_kind', source_kind, 'overage_kind', overage_kind, 'overage_rate_pico', overage_rate_pico::bigint, " ++
  "'overage_money_id', overage_money_id, 'floor_amount', floor_amount::bigint, " ++
  "'check_points', to_json(check_points))::text " ++
  "from lung.allowances where tenant_id = :'tenant_id'::uuid and allowance_id = :'allowance_id'"

/-- Parameterised `psql` query reading append-only entries from `lung.allowance_ledger` in version order. -/
def selectLedgerEntriesSql : String :=
  "select json_build_object(" ++
  "'allowance_id', allowance_id, 'version', version, 'entry_kind', entry_kind, 'unit', unit, " ++
  "'amount', amount::bigint, 'cost_source', cost_source, 'item_id', item_id, 'host', host, " ++
  "'period_id', period_id, 'at_sec', extract(epoch from at)::bigint)::text " ++
  "from lung.allowance_ledger where tenant_id = :'tenant_id'::uuid and allowance_id = :'allowance_id' " ++
  "order by version asc"

/-- Parameterised `psql` CAS insert into `lung.allowance_ledger` fenced by `expected_version`. -/
def insertLedgerEntryCasSql : String :=
  "insert into lung.allowance_ledger " ++
  "(tenant_id, allowance_id, version, entry_kind, unit, amount, cost_source, item_id, host, period_id) " ++
  "select :'tenant_id'::uuid, :'allowance_id', :'next_version'::bigint, :'entry_kind', :'unit', " ++
  ":'amount'::numeric, :'cost_source', :'item_id', :'host', :'period_id' " ++
  "where coalesce((select max(version) from lung.allowance_ledger where allowance_id = :'allowance_id'), 0) = :'expected_version'::bigint " ++
  "on conflict (allowance_id, version) do nothing " ++
  "returning version"

/-- Parameterised `psql` insert for shadow `would_switch` evidence in `lung.steward_shadow_proposals`. -/
def insertShadowLogSql : String :=
  "insert into lung.steward_shadow_proposals " ++
  "(proposal_id, project_id, steward_identity_id, wake_id, wake_kind, action_kind, " ++
  "proposed_action, plan_facts, queue_facts) " ++
  "values (gen_random_uuid(), :'project_id'::uuid, :'steward_identity_id'::uuid, :'wake_id', " ++
  "'wake_hint', 'alert', :'proposed_action'::jsonb, '{}'::jsonb, '{}'::jsonb)"

/-- Build `-v` bindings for `insertShadowLogSql`. -/
def writeShadowLogVars (projectId stewardIdentityId wakeId : String) (log : ShadowLogRecord) :
    List (String × String) :=
  [ ("project_id", projectId)
  , ("steward_identity_id", stewardIdentityId)
  , ("wake_id", wakeId)
  , ("proposed_action", (encodeShadowLog log).compress) ]

/-- Build a CAS-fenced `drift` `LedgerEntry` for a `DiscrepancyRecord`. -/
def driftEntryOf (l : Ledger) (itemId host periodId : String) (atSec : Nat)
    (rec : DiscrepancyRecord) : LedgerEntry :=
  { allowanceId := l.allowance.id
  , version := l.version + 1
  , kind := .drift
  , unit := l.allowance.unit
  , amount := rec.delta
  , itemId := itemId
  , host := host
  , periodId := periodId
  , atSec := atSec
  , costSource := .reported }

/-- Monadic orchestration for `readLedger` over a parameterised SQL runner.
Returns `.ok none` when no allowance row exists; fails closed on DB or decode error. -/
def readLedgerM {m : Type → Type} [Monad m]
    (runSql : String → List (String × String) → m (Except String String))
    (tenantId allowanceId : String) : m (Except String (Option Ledger)) := do
  match ← runSql selectAllowanceSql [("tenant_id", tenantId), ("allowance_id", allowanceId)] with
  | .error e => pure (.error e)
  | .ok out =>
    let lines := if out == "" then [] else LungSpec.QueueCli.rows out
    match lines with
    | [] => pure (.ok none)
    | rowStr :: _ =>
      match Json.parse rowStr >>= decodeAllowanceRow with
      | .error msg => pure (.error msg)
      | .ok allow =>
        match ← runSql selectLedgerEntriesSql [("tenant_id", tenantId), ("allowance_id", allowanceId)] with
        | .error e => pure (.error e)
        | .ok eOut =>
          match (LungSpec.QueueCli.rows eOut).mapM (fun l => Json.parse l >>= decodeLedgerEntryRow) with
          | .error msg => pure (.error msg)
          | .ok entries => pure (.ok (some (ledgerOfRows allow entries)))

/-- Monadic orchestration for `appendEntryCas`: appends one `LedgerEntry` via `insertLedgerEntryCasSql`
with CAS fencing at `expectedVersion`. -/
def appendEntryCasM {m : Type → Type} [Monad m]
    (runSql : String → List (String × String) → m (Except String String))
    (tenantId : String) (expectedVersion : Nat) (entry : LedgerEntry) :
    m (Except String (Option Nat)) := do
  match ← runSql insertLedgerEntryCasSql (appendEntryCasVars tenantId expectedVersion entry) with
  | .error e => pure (.error e)
  | .ok out => pure (parseCasVersionOut out)

/-- Monadic orchestration for `reserve`: reads the ledger, evaluates `reserveForChoice`, and when accepted
commits the appended `reserve` entry via CAS fencing (`appendEntryCasM`). -/
def reserveM {m : Type → Type} [Monad m]
    (runSql : String → List (String × String) → m (Except String String))
    (tenantId allowanceId itemId host periodId : String) (amount atSec : Nat) :
    m (Except String WireReserveOutcome) := do
  match ← readLedgerM runSql tenantId allowanceId with
  | .error e => pure (.error e)
  | .ok none => pure (.error s!"allowance not found: {allowanceId}")
  | .ok (some l) =>
    let expectedVer := l.version
    match reserveForChoice l expectedVer itemId host periodId amount atSec with
    | .reserved l' _ =>
      match l'.entries.getLast? with
      | none => pure (.error "internal error: reserved ledger has no appended entry")
      | some entry =>
        match ← appendEntryCasM runSql tenantId expectedVer entry with
        | .error e => pure (.error e)
        | .ok (some v) => pure (.ok (.reserved l' v))
        | .ok none => pure (.ok (.casConflict (expectedVer + 1) expectedVer))
    | other => pure (.ok other)

/-- Monadic orchestration for `writeShadowLog`: persists a `ShadowLogRecord` into `lung.steward_shadow_proposals`. -/
def writeShadowLogM {m : Type → Type} [Monad m]
    (runSql : String → List (String × String) → m (Except String String))
    (projectId stewardIdentityId wakeId : String) (log : ShadowLogRecord) :
    m (Except String Unit) := do
  match ← runSql insertShadowLogSql (writeShadowLogVars projectId stewardIdentityId wakeId log) with
  | .error e => pure (.error e)
  | .ok _ => pure (.ok ())

/-- Monadic orchestration for `evalAndLogShadow`: evaluates `evalShadow` (never switching `activeRoute`)
and persists its `ShadowLogRecord` via `writeShadowLogM`. -/
def evalAndLogShadowM {m : Type → Type} [Monad m]
    (runSql : String → List (String × String) → m (Except String String))
    (projectId stewardIdentityId wakeId itemId host : String) (atSec : Nat)
    (active : RouteEntry) (route : Route) (obs : String → ProviderObs) :
    m (Except String ShadowResult) := do
  let res := evalShadow itemId host atSec active route obs
  match ← writeShadowLogM runSql projectId stewardIdentityId wakeId res.log with
  | .error e => pure (.error e)
  | .ok () => pure (.ok res)

/-- Monadic orchestration for `recordDiscrepancy`: checks `discrepancyRecordOf` and, only when
`reported > computed`, reads the ledger and appends a CAS-fenced `drift` entry. -/
def recordDiscrepancyM {m : Type → Type} [Monad m]
    (runSql : String → List (String × String) → m (Except String String))
    (tenantId allowanceId itemId host periodId : String) (atSec computed reported : Nat) :
    m (Except String (Option DiscrepancyRecord)) := do
  match discrepancyRecordOf itemId host periodId atSec computed reported with
  | none => pure (.ok none)
  | some rec =>
    match ← readLedgerM runSql tenantId allowanceId with
    | .error e => pure (.error e)
    | .ok none => pure (.error s!"allowance not found: {allowanceId}")
    | .ok (some l) =>
      let entry := driftEntryOf l itemId host periodId atSec rec
      match ← appendEntryCasM runSql tenantId l.version entry with
      | .error e => pure (.error e)
      | .ok (some _) => pure (.ok (some rec))
      | .ok none => pure (.error s!"CAS conflict recording drift for {allowanceId} at version {l.version}")

/-! ## Theorems -/

/-- An `.unlimited` grant always yields an eligible `AllowanceState` (`.ok` or `.periodReset`). -/
theorem allowanceStateOf_unlimited_ok (l : Ledger) (periodId : String) (reset : Bool)
    (hunlim : l.allowance.grant = .unlimited) :
    (allowanceStateOf l periodId reset).isEligible = true := by
  unfold allowanceStateOf
  simp [grantAvailable, hunlim]
  cases reset <;> simp [AllowanceState.isEligible]

/-- When `grantAvailable` is `some rem` and `rem ≤ totalReserved l.entries`,
`allowanceStateOf` returns `.exhausted` (ineligible). -/
theorem allowanceStateOf_exhausted_when_zero (l : Ledger) (periodId : String) (reset : Bool)
    (rem : Nat) (hga : grantAvailable l.allowance.grant l.entries periodId = some rem)
    (hle : rem ≤ totalReserved l.entries) :
    allowanceStateOf l periodId reset = .exhausted ∧
    (allowanceStateOf l periodId reset).isEligible = false := by
  simp [allowanceStateOf, hga, hle, AllowanceState.isEligible]

/-- When `grantAvailable` is `some rem`, `totalReserved l.entries < rem`, and
`rem - totalReserved l.entries ≤ l.allowance.floor`, `allowanceStateOf` returns `.belowFloor` (ineligible). -/
theorem allowanceStateOf_belowFloor (l : Ledger) (periodId : String) (reset : Bool)
    (rem : Nat) (hga : grantAvailable l.allowance.grant l.entries periodId = some rem)
    (hlt : totalReserved l.entries < rem)
    (hfl : rem - totalReserved l.entries ≤ l.allowance.floor) :
    allowanceStateOf l periodId reset = .belowFloor ∧
    (allowanceStateOf l periodId reset).isEligible = false := by
  have hnle : ¬ (rem ≤ totalReserved l.entries) := by omega
  simp [allowanceStateOf, hga, hnle, hfl, AllowanceState.isEligible]

/-- If `allowanceStateOf` is eligible on a bounded grant (`some rem`), then at least 1 unit
fits above `floor`: `totalReserved l.entries + l.allowance.floor < rem`. -/
theorem allowanceStateOf_eligible_implies_reserve_unit (l : Ledger) (periodId : String) (reset : Bool)
    (rem : Nat) (hga : grantAvailable l.allowance.grant l.entries periodId = some rem)
    (helig : (allowanceStateOf l periodId reset).isEligible = true) :
    totalReserved l.entries + l.allowance.floor < rem := by
  unfold allowanceStateOf at helig
  rw [hga] at helig
  dsimp only at helig
  by_cases h1 : rem ≤ totalReserved l.entries
  · simp [h1, AllowanceState.isEligible] at helig
  · by_cases h2 : rem - totalReserved l.entries ≤ l.allowance.floor
    · simp [h1, h2, AllowanceState.isEligible] at helig
    · omega

/-- **Shadow safety**: `evalShadow` always preserves `active` as `activeRoute` (never switches). -/
theorem shadow_preserves_active_route (itemId host : String) (atSec : Nat)
    (active : RouteEntry) (route : Route) (obs : String → ProviderObs) :
    (evalShadow itemId host atSec active route obs).activeRoute = active := rfl

/-- **Zero unnecessary primary switches on transient errors**: if `primary` has `none` or
`some .transient` failure and its ledger is eligible, `evalShadow` keeps `primary` with
`wouldSwitch = false`. -/
theorem shadow_no_switch_on_transient (itemId host : String) (atSec : Nat)
    (primary : RouteEntry) (fallbacks : Route) (l : Ledger) (periodId : String) (reset : Bool)
    (obs : String → ProviderObs)
    (hobs : obs primary.providerRef = obsOfLedger (some l) periodId reset (obs primary.providerRef).lastFailure)
    (helig : (allowanceStateOf l periodId reset).isEligible = true)
    (hf : (obs primary.providerRef).lastFailure = none ∨
          (obs primary.providerRef).lastFailure = some .transient) :
    let res := evalShadow itemId host atSec primary (primary :: fallbacks) obs
    res.choice = .use primary 0 ∧ res.log.wouldSwitch = false ∧ res.activeRoute = primary := by
  have ha : (obs primary.providerRef).allowance.isEligible = true := by
    rw [hobs]
    exact helig
  have hch : ProviderFailover.choose (primary :: fallbacks) obs = .use primary 0 :=
    ProviderFailover.choose_stays_primary_transient primary fallbacks obs ha hf
  simp [evalShadow, hch]

/-- **Shadow `would_switch` on persistent primary failure**: if `choose` selects a fallback
`entry ≠ primary` at index `idx`, `evalShadow` logs `wouldSwitch = true` while keeping
`activeRoute = primary`. -/
theorem shadow_would_switch_on_persistent (itemId host : String) (atSec : Nat)
    (primary entry : RouteEntry) (idx : Nat) (route : Route) (obs : String → ProviderObs)
    (hch : ProviderFailover.choose route obs = .use entry idx)
    (hne : entry ≠ primary) :
    let res := evalShadow itemId host atSec primary route obs
    res.activeRoute = primary ∧
    res.log.wouldSwitch = true ∧
    res.log.chosenRef = some entry.providerRef ∧
    res.log.chosenIndex = some idx := by
  simp [evalShadow, hch, hne]

/-- **Shadow `would_switch` when primary ledger is at or below floor**: if the primary's
bounded ledger has `rem - totalReserved ≤ floor` and the fallback `fb` is eligible,
`evalShadow` logs `wouldSwitch = true` to `fb` at index `1` while keeping `activeRoute = primary`. -/
theorem shadow_would_switch_on_below_floor (itemId host : String) (atSec : Nat)
    (primary fb : RouteEntry) (lPrimary : Ledger) (periodId : String) (reset : Bool)
    (rem : Nat) (obs : String → ProviderObs)
    (hne : fb ≠ primary)
    (hpri : obs primary.providerRef = obsOfLedger (some lPrimary) periodId reset (obs primary.providerRef).lastFailure)
    (hga : grantAvailable lPrimary.allowance.grant lPrimary.entries periodId = some rem)
    (hlt : totalReserved lPrimary.entries < rem)
    (hfl : rem - totalReserved lPrimary.entries ≤ lPrimary.allowance.floor)
    (hfbElig : isEligible (obs fb.providerRef) = true) :
    let res := evalShadow itemId host atSec primary [primary, fb] obs
    res.activeRoute = primary ∧
    res.choice = .use fb 1 ∧
    res.log.wouldSwitch = true := by
  have hbf : allowanceStateOf lPrimary periodId reset = .belowFloor :=
    (allowanceStateOf_belowFloor lPrimary periodId reset rem hga hlt hfl).1
  have hpriInelig : isEligible (obs primary.providerRef) = false := by
    rw [hpri]
    simp [obsOfLedger, hbf, isEligible, AllowanceState.isEligible]
  have hch : ProviderFailover.choose [primary, fb] obs = .use fb 1 := by
    change (if isEligible (obs primary.providerRef) then FailoverChoice.use primary 0
            else if isEligible (obs fb.providerRef) then FailoverChoice.use fb 1
            else FailoverChoice.exhausted _) = FailoverChoice.use fb 1
    simp [hpriInelig, hfbElig]
  simp [evalShadow, hch, hne]

/-- **0 over-allowance claims (`admit_bound`)**: an accepted `reserveForChoice` on a bounded grant
satisfies `totalReserved l.entries + amount + l.allowance.floor ≤ rem`. -/
theorem wire_reserve_admit_bound (l l' : Ledger) (v expVer : Nat) (itemId host periodId : String)
    (amount atSec rem : Nat)
    (hga : grantAvailable l.allowance.grant l.entries periodId = some rem)
    (h : reserveForChoice l expVer itemId host periodId amount atSec = .reserved l' v) :
    totalReserved l.entries + amount + l.allowance.floor ≤ rem := by
  unfold reserveForChoice at h
  cases hres : AllowanceLedger.reserve l expVer itemId host periodId amount atSec with
  | error e =>
    rw [hres] at h
    cases e <;> simp at h
  | ok p =>
    rw [hres] at h
    rcases p with ⟨l_res, v_res⟩
    simp only [WireReserveOutcome.reserved.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact AllowanceLedger.reserve_respects_floor l l_res v_res expVer itemId host periodId amount atSec rem hga hres

/-- Stale `expectedVersion` fails closed with `.casConflict`. -/
theorem wire_reserve_stale_fails_closed (l : Ledger) (expVer : Nat) (itemId host periodId : String)
    (amount atSec : Nat) (hne : expVer ≠ l.version) :
    reserveForChoice l expVer itemId host periodId amount atSec = .casConflict l.version expVer := by
  simp [reserveForChoice, AllowanceLedger.cas_stale_reserve l expVer itemId host periodId amount atSec hne]

/-- **CAS race safety**: two concurrent `reserveForChoice` calls at `l.version` yield at most one
`.reserved` winner; the second against `l'` fails closed with `.casConflict (l.version + 1) l.version`. -/
theorem wire_reserve_race_at_most_one (l l' : Ledger) (v : Nat)
    (item1 host1 p1 : String) (amt1 at1 : Nat)
    (item2 host2 p2 : String) (amt2 at2 : Nat)
    (hw : reserveForChoice l l.version item1 host1 p1 amt1 at1 = .reserved l' v) :
    v = l.version + 1 ∧
    reserveForChoice l' l.version item2 host2 p2 amt2 at2 = .casConflict (l.version + 1) l.version := by
  unfold reserveForChoice at hw
  cases hres : AllowanceLedger.reserve l l.version item1 host1 p1 amt1 at1 with
  | error e =>
    rw [hres] at hw
    cases e <;> simp at hw
  | ok p =>
    rw [hres] at hw
    rcases p with ⟨l_res, v_res⟩
    simp only [WireReserveOutcome.reserved.injEq] at hw
    rcases hw with ⟨rfl, rfl⟩
    have ⟨hv, hstale⟩ :=
      AllowanceLedger.race_at_most_one l l_res v_res item1 host1 p1 amt1 at1 item2 host2 p2 amt2 at2 hres
    refine ⟨hv, ?_⟩
    simp [reserveForChoice, hstale]

/-- **100% discrepancy detection**: `detectDiscrepancy computed reported = some delta` iff
`reported > computed ∧ delta = reported - computed`. -/
theorem discrepancy_detected_iff (computed reported delta : Nat) :
    detectDiscrepancy computed reported = some delta ↔
    (reported > computed ∧ delta = reported - computed) := by
  unfold detectDiscrepancy
  by_cases h : reported > computed
  · simp [h, eq_comm]
  · simp [h]


/-- `encodeEntryKind` / `decodeEntryKind` roundtrip is exact. -/
theorem entryKind_roundtrip (k : EntryKind) :
    decodeEntryKind (encodeEntryKind k) = .ok k := by
  cases k <;> rfl

/-- `encodeCostSource` / `decodeCostSource` roundtrip is exact. -/
theorem costSource_roundtrip (c : CostSource) :
    decodeCostSource (encodeCostSource c) = .ok c := by
  cases c <;> rfl

/-- `encodeUnitStr` / `decodeUnitStr` roundtrip is exact for `.credits`, `.requests`, and `.tokens`. -/
theorem unitStr_fixed_roundtrip (u : AllowanceUnit)
    (h : u = .credits ∨ u = .requests ∨ u = .tokens) :
    decodeUnitStr (encodeUnitStr u) = .ok u := by
  rcases h with rfl | rfl | rfl <;> rfl

/-- `parseCasVersionOut` returns `.ok none` on empty/whitespace-only output (CAS conflict). -/
theorem parseCasVersionOut_empty (s : String) (h : s.trimAscii.isEmpty = true) :
    parseCasVersionOut s = .ok none := by
  by_cases hs : s = ""
  · subst hs; rfl
  · simp [parseCasVersionOut, hs, h]

/-- `parseCasVersionOut` returns `.ok (some v)` when trimmed output parses as `v`. -/
theorem parseCasVersionOut_some (s : String) (v : Nat)
    (hns : s ≠ "") (hne : s.trimAscii.isEmpty = false) (hnat : s.trimAscii.copy.toNat? = some v) :
    parseCasVersionOut s = .ok (some v) := by
  simp [parseCasVersionOut, hns, hne, hnat]

/-- `ledgerOfRows` preserves `allow` and `entries`. -/
theorem ledgerOfRows_fields (allow : Allowance) (entries : List LedgerEntry) :
    (ledgerOfRows allow entries).allowance = allow ∧
    (ledgerOfRows allow entries).entries = entries := ⟨rfl, rfl⟩

/-- `encodeUnitStr` / `decodeUnitStr` roundtrip for `.money cur` when `cur` is non-empty. -/
theorem unitStr_money_roundtrip (cur : String) (hne : cur ≠ "") :
    decodeUnitStr (encodeUnitStr (.money cur)) = .ok (.money cur) := by
  have hl : ("money(" ++ cur ++ ")").toList =
      'm' :: 'o' :: 'n' :: 'e' :: 'y' :: '(' :: (cur.toList ++ [')']) := by
    simp [String.toList_append]
  have hne1 : "money(" ++ cur ++ ")" ≠ "credits" := by
    intro h; have := congrArg String.toList h; rw [hl] at this; simp at this
  have hne2 : "money(" ++ cur ++ ")" ≠ "requests" := by
    intro h; have := congrArg String.toList h; rw [hl] at this; simp at this
  have hne3 : "money(" ++ cur ++ ")" ≠ "tokens" := by
    intro h; have := congrArg String.toList h; rw [hl] at this; simp at this
  have hrev : (cur.toList ++ [')']).reverse = ')' :: cur.toList.reverse := by
    simp [List.reverse_append]
  have hempty : cur.toList.reverse.isEmpty = false := by
    cases h : cur.toList.reverse with
    | nil =>
      exfalso
      have h1 : cur.toList = [] := by
        have := congrArg List.reverse h
        simpa using this
      apply hne
      rw [← @String.ofList_toList cur, h1]
    | cons _ _ => rfl
  unfold encodeUnitStr decodeUnitStr
  split
  · contradiction
  · contradiction
  · contradiction
  · rw [hl]
    show (match (cur.toList ++ [')']).reverse with
      | ')' :: midRev =>
        if midRev.isEmpty = true then
          Except.error (toString "unknown allowance unit: " ++ toString ("money(" ++ cur ++ ")"))
        else Except.ok (AllowanceUnit.money (String.ofList midRev.reverse))
      | _ => Except.error (toString "unknown allowance unit: " ++ toString ("money(" ++ cur ++ ")"))) =
      Except.ok (AllowanceUnit.money cur)
    rw [hrev]
    simp [hempty]

/-! ## Non-vacuity witnesses -/

private def samplePrimary : RouteEntry := ⟨"prov-primary", "model-a"⟩
private def sampleFallback : RouteEntry := ⟨"prov-fallback", "model-b"⟩
private def sampleRoute : Route := [samplePrimary, sampleFallback]

private def sampleAllow : ProviderProfile.Allowance :=
  { id := "allow-primary"
    unit := .requests
    grant := .entitlement 1000
    period := .resetAt (some 2000)
    source := .counted
    overage := .refused
    floor := 100
    check := [.claim] }

private def sampleAllowUnlim : ProviderProfile.Allowance :=
  { id := "allow-fallback"
    unit := .money "usd"
    grant := .unlimited
    period := .none
    source := .counted
    overage := .refused
    floor := 0
    check := [.claim] }

private def healthyLedger : Ledger :=
  { allowance := sampleAllow, version := 0, entries := [] }

private def belowFloorLedger : Ledger :=
  { allowance := sampleAllow
    version := 1
    entries :=
      [{ allowanceId := "allow-primary"
         version := 1
         kind := .reserve
         unit := .requests
         amount := 920
         itemId := "item-0"
         host := "host-a"
         periodId := "p-1"
         atSec := 5
         costSource := .none }] }

private def fallbackLedger : Ledger :=
  { allowance := sampleAllowUnlim, version := 0, entries := [] }

private def obsHealthyWire : String → ProviderObs :=
  obsMapOf
    (fun ref => if ref == "prov-primary" then some healthyLedger
                else if ref == "prov-fallback" then some fallbackLedger
                else none)
    "p-1" (fun _ => false) (fun _ => none)

private def obsTransientWire : String → ProviderObs :=
  obsMapOf
    (fun ref => if ref == "prov-primary" then some healthyLedger
                else if ref == "prov-fallback" then some fallbackLedger
                else none)
    "p-1" (fun _ => false)
    (fun ref => if ref == "prov-primary" then some .transient else none)

private def obsPersistentWire : String → ProviderObs :=
  obsMapOf
    (fun ref => if ref == "prov-primary" then some healthyLedger
                else if ref == "prov-fallback" then some fallbackLedger
                else none)
    "p-1" (fun _ => false)
    (fun ref => if ref == "prov-primary" then some .refused else none)

private def obsBelowFloorWire : String → ProviderObs :=
  obsMapOf
    (fun ref => if ref == "prov-primary" then some belowFloorLedger
                else if ref == "prov-fallback" then some fallbackLedger
                else none)
    "p-1" (fun _ => false) (fun _ => none)

example : (allowanceStateOf fallbackLedger "p-1" false).isEligible = true := by decide
example : allowanceStateOf belowFloorLedger "p-1" false = .belowFloor := by decide

-- Transient failure on primary keeps primary and logs `wouldSwitch = false`.
example :
    let res := evalShadow "item-1" "host-a" 10 samplePrimary sampleRoute obsTransientWire
    res.activeRoute == samplePrimary &&
    res.choice == .use samplePrimary 0 &&
    res.log.wouldSwitch == false := by decide

-- Persistent failure on primary logs `wouldSwitch = true` to fallback while preserving `activeRoute`.
example :
    let res := evalShadow "item-1" "host-a" 10 samplePrimary sampleRoute obsPersistentWire
    res.activeRoute == samplePrimary &&
    res.choice == .use sampleFallback 1 &&
    res.log.wouldSwitch == true := by decide

-- Below-floor primary ledger logs `wouldSwitch = true` to fallback while preserving `activeRoute`.
example :
    let res := evalShadow "item-1" "host-a" 10 samplePrimary sampleRoute obsBelowFloorWire
    res.activeRoute == samplePrimary &&
    res.choice == .use sampleFallback 1 &&
    res.log.wouldSwitch == true := by decide

-- CAS reserve succeeds once and conflicts on stale version; over-floor reserve is declined.
example :
    (match reserveForChoice healthyLedger 0 "item-1" "host-a" "p-1" 400 10 with
     | .reserved l1 v1 =>
       v1 == 1 &&
       (reserveForChoice l1 0 "item-2" "host-b" "p-1" 400 11 == .casConflict 1 0) &&
       (reserveForChoice l1 1 "item-2" "host-b" "p-1" 600 12 ==
         .declinedInsufficient 1000 400 600 100)
     | _ => false) = true := by decide

-- Discrepancy detection catches reported > computed and ignores reported <= computed.
example : detectDiscrepancy 100 125 = some 25 := by decide
example : detectDiscrepancy 100 100 = none := by decide


-- Wire codec roundtrips and non-vacuity witnesses.
example : decodeEntryKind (encodeEntryKind .reserve) = .ok .reserve := entryKind_roundtrip .reserve
example : decodeCostSource (encodeCostSource .computed) = .ok .computed := costSource_roundtrip .computed
example : decodeUnitStr (encodeUnitStr .credits) = .ok .credits := unitStr_fixed_roundtrip .credits (Or.inl rfl)
example : decodeUnitStr (encodeUnitStr (.money "usd")) = .ok (.money "usd") :=
  unitStr_money_roundtrip "usd" (by decide)
#guard parseCasVersionOut "  \n" == .ok none
#guard parseCasVersionOut "42\n" == .ok (some 42)
example : (decodeGrantKind "entitlement" (some 500) == .ok (.entitlement 500)) = true := by decide
#guard decodePeriodKind "rolling" "60" == .ok (.rolling 60)
example : (decodePeriodKind "none" "" == .ok .none) = true := by decide
example : (decodeSourceKind "both_lower" == .ok .bothLower) = true := by decide
example : (decodeOverageKind "billed" (some 10) (some "usd") == .ok (.billed "usd" 10)) = true := by decide
example : (decodeCheckPoint "claim" == .ok .claim) = true := by decide
example : (decodeAllowanceRow (Json.mkObj
    [ ("allowance_id", .str "a1")
    , ("unit", .str "credits")
    , ("grant_kind", .str "entitlement")
    , ("grant_amount", toJson (100 : Nat))
    , ("period_kind", .str "none")
    , ("source_kind", .str "counted")
    , ("overage_kind", .str "refused")
    , ("floor_amount", toJson (10 : Nat))
    , ("check_points", Json.arr #[.str "claim"]) ])).isOk = true := by decide
example : (decodeLedgerEntryRow (Json.mkObj
    [ ("allowance_id", .str "a1")
    , ("version", toJson (1 : Nat))
    , ("entry_kind", .str "reserve")
    , ("unit", .str "money(usd)")
    , ("amount", toJson (50 : Nat))
    , ("cost_source", .str "none")
    , ("item_id", .str "item-1")
    , ("host", .str "host-a")
    , ("period_id", .str "p-1")
    , ("at_sec", toJson (100 : Nat)) ])).isOk = true := by decide


/-! ## Port orchestration theorems & non-vacuity witnesses -/

/-- `readLedgerM` propagates SQL errors without decoding. -/
theorem readLedgerM_sql_error (e tenantId allowanceId : String) :
    readLedgerM (m := Id) (fun _ _ => (.error e : Id (Except String String))) tenantId allowanceId =
    .error e := rfl

/-- `readLedgerM` returns `.ok none` without querying `lung.allowance_ledger` when no allowance row exists. -/
theorem readLedgerM_missing_allowance_single_query (tenantId allowanceId : String) :
    (readLedgerM (m := StateM (List String))
      (fun sql _ => do modify (· ++ [sql]); pure (.ok "")) tenantId allowanceId).run [] =
    (.ok none, [selectAllowanceSql]) := by
  simp [readLedgerM, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
    pure, bind, StateT.pure, StateT.bind, StateT.run]

/-- `appendEntryCasM` propagates SQL errors and returns `.ok none` on empty CAS output. -/
theorem appendEntryCasM_cas_conflict_on_empty (tenantId : String) (expectedVersion : Nat)
    (entry : LedgerEntry) :
    appendEntryCasM (m := Id) (fun _ _ => (.ok "" : Id (Except String String)))
      tenantId expectedVersion entry = .ok none := by
  simp [appendEntryCasM, parseCasVersionOut, pure, bind]

/-- `reserveM` returns `.error` without inserting when the allowance is not found. -/
theorem reserveM_missing_allowance_no_insert (tenantId allowanceId itemId host periodId : String)
    (amount atSec : Nat) :
    (reserveM (m := StateM (List String))
      (fun sql _ => do modify (· ++ [sql]); pure (.ok ""))
      tenantId allowanceId itemId host periodId amount atSec).run [] =
    (.error s!"allowance not found: {allowanceId}", [selectAllowanceSql]) := by
  simp [reserveM, readLedgerM, modify, modifyGet, MonadStateOf.modifyGet,
    StateT.modifyGet, pure, bind, StateT.pure, StateT.bind, StateT.run]

/-- `writeShadowLogM` propagates SQL errors and returns `.ok ()` on SQL success. -/
theorem writeShadowLogM_sql_error (e projectId stewardId wakeId : String) (log : ShadowLogRecord) :
    writeShadowLogM (m := Id) (fun _ _ => (.error e : Id (Except String String)))
      projectId stewardId wakeId log = .error e := rfl

/-- `evalAndLogShadowM` preserves `active` as `activeRoute` on every successful shadow log write. -/
theorem evalAndLogShadowM_preserves_active_route
    (projectId stewardId wakeId itemId host : String) (atSec : Nat)
    (active : RouteEntry) (route : Route) (obs : String → ProviderObs) :
    (evalAndLogShadowM (m := Id) (fun _ _ => (.ok "" : Id (Except String String)))
      projectId stewardId wakeId itemId host atSec active route obs).map (·.activeRoute) =
    .ok active := by
  simp [evalAndLogShadowM, writeShadowLogM, evalShadow, pure, bind, Except.map]

/-- `recordDiscrepancyM` performs zero SQL queries when `reported ≤ computed`. -/
theorem recordDiscrepancyM_no_drift_no_sql (tenantId allowanceId itemId host periodId : String)
    (atSec computed reported : Nat) (hle : reported ≤ computed) :
    (recordDiscrepancyM (m := StateM (List String))
      (fun sql _ => do modify (· ++ [sql]); pure (.ok ""))
      tenantId allowanceId itemId host periodId atSec computed reported).run [] =
    (.ok none, []) := by
  have hnone : discrepancyRecordOf itemId host periodId atSec computed reported = none := by
    unfold discrepancyRecordOf detectDiscrepancy
    have hgt : ¬(reported > computed) := Nat.not_lt.mpr hle
    simp [hgt]
  simp [recordDiscrepancyM, hnone, pure, StateT.pure, StateT.run]

/-- `driftEntryOf` constructs a `.drift` entry at `l.version + 1` with `costSource = .reported`. -/
theorem driftEntryOf_fields (l : Ledger) (itemId host periodId : String) (atSec : Nat)
    (rec : DiscrepancyRecord) :
    let e := driftEntryOf l itemId host periodId atSec rec
    e.kind = .drift ∧ e.version = l.version + 1 ∧ e.amount = rec.delta ∧ e.costSource = .reported :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Non-vacuity witness: `recordDiscrepancyM` skips SQL on `reported ≤ computed`, and
`evalAndLogShadowM` logs `wouldSwitch = true` while preserving `activeRoute`. -/
example :
    let rNoDrift : Except String (Option DiscrepancyRecord) × List String :=
      (recordDiscrepancyM (m := StateM (List String))
        (fun sql _ => do modify (· ++ [sql]); pure (.ok ""))
        "t1" "a1" "i1" "h1" "p1" 10 100 100).run []
    let rShadow : Except String ShadowResult × List String :=
      (evalAndLogShadowM (m := StateM (List String))
        (fun sql _ => do modify (· ++ [sql]); pure (.ok ""))
        "proj" "stew" "wake" "i1" "h1" 10 samplePrimary sampleRoute obsPersistentWire).run []
    rNoDrift = (.ok none, []) ∧
    rShadow.2 = [insertShadowLogSql] ∧
    (match rShadow.1 with
     | .ok sr => sr.activeRoute == samplePrimary && sr.log.wouldSwitch
     | .error _ => false) = true := by
  have h1 : (recordDiscrepancyM (m := StateM (List String))
      (fun sql _ => do modify (· ++ [sql]); pure (.ok ""))
      "t1" "a1" "i1" "h1" "p1" 10 100 100).run [] = (.ok none, []) := by
    simp [recordDiscrepancyM, discrepancyRecordOf, detectDiscrepancy, pure, StateT.pure, StateT.run]
  have h2 : (evalAndLogShadowM (m := StateM (List String))
      (fun sql _ => do modify (· ++ [sql]); pure (.ok ""))
      "proj" "stew" "wake" "i1" "h1" 10 samplePrimary sampleRoute obsPersistentWire).run [] =
      (.ok (evalShadow "i1" "h1" 10 samplePrimary sampleRoute obsPersistentWire),
       [insertShadowLogSql]) := by
    simp [evalAndLogShadowM, writeShadowLogM, modify, modifyGet, MonadStateOf.modifyGet,
      StateT.modifyGet, pure, bind, StateT.pure, StateT.bind, StateT.run]
  refine ⟨h1, ?_, ?_⟩
  · exact congrArg Prod.snd h2
  · rw [congrArg Prod.fst h2]
    decide

end LungSpec.AllowanceWire
