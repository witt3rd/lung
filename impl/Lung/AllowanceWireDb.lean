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
          | .ok entries => pure (.ok (some (ledgerOfRows allow entries)))

/-- Append one `LedgerEntry` to `lung.allowance_ledger` with CAS fencing at `expectedVersion`.
Returns `.ok (some newVer)` on insert, `.ok none` on CAS conflict (stale or race), `.error msg` on DB failure. -/
def appendEntryCas (c : Conn) (tenantId : String) (expectedVersion : Nat) (entry : LedgerEntry) :
    IO (Except String (Option Nat)) := do
  match ← run c insertLedgerEntryCasSql (appendEntryCasVars tenantId expectedVersion entry) with
  | .error e => pure (.error e.message)
  | .ok out => pure (parseCasVersionOut out)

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


private def hasSub (s sub : String) : Bool := (s.splitOn sub).length > 1

private def withFakePsql {α : Type}
    (allowOut entriesOut insertOut shadowOut err : String) (code : Nat)
    (act : Conn → String → IO α) : IO α := do
  let dir := s!"{(← IO.getEnv "TMPDIR").getD "/tmp"}/allowance-wire-db-{← IO.monoNanosNow}"
  IO.FS.createDirAll dir
  IO.FS.writeFile s!"{dir}/allow.out" allowOut
  IO.FS.writeFile s!"{dir}/entries.out" entriesOut
  IO.FS.writeFile s!"{dir}/insert.out" insertOut
  IO.FS.writeFile s!"{dir}/shadow.out" shadowOut
  IO.FS.writeFile s!"{dir}/err" err
  let script :=
    s!"#!/bin/sh\n" ++
    s!"printf '%s\\n' \"$@\" >> {dir}/args\n" ++
    s!"sql=$(cat)\n" ++
    s!"printf '%s\\n---\\n' \"$sql\" >> {dir}/sqls\n" ++
    s!"case \"$sql\" in\n" ++
    s!"  *'insert into lung.allowance_ledger'*) cat {dir}/insert.out ;;\n" ++
    s!"  *'insert into lung.steward_shadow_proposals'*) cat {dir}/shadow.out ;;\n" ++
    s!"  *'from lung.allowances'*) cat {dir}/allow.out ;;\n" ++
    s!"  *'from lung.allowance_ledger'*) cat {dir}/entries.out ;;\n" ++
    s!"esac\n" ++
    s!"cat {dir}/err >&2\n" ++
    s!"exit {code}\n"
  IO.FS.writeFile s!"{dir}/psql" script
  let rwx : IO.AccessRight := { read := true, write := true, execution := true }
  IO.setAccessRights s!"{dir}/psql" { user := rwx, group := rwx, other := rwx }
  try act { psql := #[s!"{dir}/psql"] } dir finally IO.FS.removeDirAll dir

private def sampleAllowanceRowJson : String :=
  Json.mkObj
    [ ("allowance_id", .str "allow-primary")
    , ("unit", .str "credits")
    , ("grant_kind", .str "entitlement")
    , ("grant_amount", toJson (100 : Nat))
    , ("period_kind", .str "reset_at")
    , ("period_param", .str "1700000000")
    , ("source_kind", .str "counted")
    , ("overage_kind", .str "refused")
    , ("overage_rate_pico", .null)
    , ("overage_money_id", .null)
    , ("floor_amount", toJson (20 : Nat))
    , ("check_points", Json.arr #[.str "claim", .str "call"]) ] |>.compress

private def sampleEntryRowJson (ver : Nat) (kind : String) (amt : Nat) : String :=
  Json.mkObj
    [ ("allowance_id", .str "allow-primary")
    , ("version", toJson ver)
    , ("entry_kind", .str kind)
    , ("unit", .str "credits")
    , ("amount", toJson amt)
    , ("cost_source", .str "computed")
    , ("item_id", .str "item-1")
    , ("host", .str "host-a")
    , ("period_id", .str "2026-11")
    , ("at_sec", toJson (1700000100 : Nat)) ] |>.compress

/-- Offline conformance suite for `Lung.AllowanceWireDb` over a fake `psql` boundary. -/
def selfTest : IO UInt32 := do
  let badR ← IO.mkRef (0 : Nat)
  let note (m : String) : IO Unit := do
    IO.eprintln s!"[allowance-wire-db] {m}"
    badR.modify (· + 1)

  let tenantId := "00000000-0000-4000-8000-000000000001"
  let projId := "00000000-0000-4000-8000-000000000002"
  let stewardId := "00000000-0000-4000-8000-000000000003"
  let entry1 := sampleEntryRowJson 1 "settle" 15

  -- 1. readLedger: none when no allowance row exists; some Ledger when row + entries exist
  withFakePsql "" "" "" "" "" 0 fun c _ => do
    match ← readLedger c tenantId "allow-missing" with
    | .ok none => pure ()
    | other => note s!"readLedger missing expected none, got {repr other}"

  withFakePsql (sampleAllowanceRowJson ++ "\n") (entry1 ++ "\n") "" "" "" 0 fun c d => do
    match ← readLedger c tenantId "allow-primary" with
    | .ok (some l) =>
      unless l.allowance.id == "allow-primary" && l.version == 1 && l.entries.length == 1 do
        note s!"readLedger decoded unexpected ledger: version={l.version}, entries={l.entries.length}"
      let args ← IO.FS.readFile s!"{d}/args"
      unless hasSub args s!"tenant_id={tenantId}" && hasSub args "allowance_id=allow-primary" do
        note s!"readLedger missing parameterised -v args: {args}"
    | other => note s!"readLedger present failed: {repr other}"

  -- 2. reserve: CAS success returns .reserved with new version 2 and parameterised insert vars
  withFakePsql (sampleAllowanceRowJson ++ "\n") (entry1 ++ "\n") "2\n" "" "" 0 fun c d => do
    match ← reserve c tenantId "allow-primary" "item-2" "host-a" "2026-11" 10 1700000200 with
    | .ok (.reserved l' 2) =>
      unless l'.version == 2 && l'.entries.length == 2 do
        note s!"reserve expected version 2 / 2 entries, got {l'.version} / {l'.entries.length}"
      let args ← IO.FS.readFile s!"{d}/args"
      unless hasSub args "expected_version=1" && hasSub args "next_version=2" &&
             hasSub args "entry_kind=reserve" && hasSub args "amount=10" do
        note s!"reserve missing CAS -v args: {args}"
    | other => note s!"reserve success mismatch: {repr other}"

  -- 3. reserve: empty CAS returning row -> .casConflict 2 1 (fail-closed on race/stale)
  withFakePsql (sampleAllowanceRowJson ++ "\n") (entry1 ++ "\n") "" "" "" 0 fun c _ => do
    match ← reserve c tenantId "allow-primary" "item-2" "host-a" "2026-11" 10 1700000200 with
    | .ok (.casConflict 2 1) => pure ()
    | other => note s!"reserve CAS conflict mismatch: {repr other}"

  -- 4. reserve: floor breach (100 - 15 - 70 = 15 < floor 20) -> .declinedInsufficient without insert
  withFakePsql (sampleAllowanceRowJson ++ "\n") (entry1 ++ "\n") "2\n" "" "" 0 fun c d => do
    match ← reserve c tenantId "allow-primary" "item-2" "host-a" "2026-11" 70 1700000200 with
    | .ok (.declinedInsufficient 85 0 70 20) =>
      let sqls ← IO.FS.readFile s!"{d}/sqls"
      if hasSub sqls "insert into lung.allowance_ledger" then
        note "reserve floor breach unexpectedly attempted insert"
    | other => note s!"reserve floor breach mismatch: {repr other}"

  -- 5. evalAndLogShadow: persistent failure switches shadow choice while preserving activeRoute and logging would_switch=true
  let primary : RouteEntry := { providerRef := "prov-a", model := "model-a" }
  let fallback : RouteEntry := { providerRef := "prov-b", model := "model-b" }
  let obs : String → ProviderObs
    | "prov-a" => { lastFailure := some .quota, allowance := .ok }
    | _ => { lastFailure := none, allowance := .ok }
  withFakePsql "" "" "" "" "" 0 fun c d => do
    match ← evalAndLogShadow c projId stewardId "wake-1" "item-3" "host-a" 1700000300 primary [primary, fallback] obs with
    | .ok res =>
      unless res.activeRoute == primary && res.choice == .use fallback 1 && res.log.wouldSwitch do
        note s!"evalAndLogShadow unexpected result: {repr res}"
      let args ← IO.FS.readFile s!"{d}/args"
      unless hasSub args "\"would_switch\":true" && hasSub args "\"chosen_ref\":\"prov-b\"" do
        note s!"evalAndLogShadow missing would_switch JSON payload: {args}"
    | .error e => note s!"evalAndLogShadow failed: {e}"

  -- 6. recordDiscrepancy: computed >= reported -> none (no DB call); reported > computed -> CAS drift entry
  withFakePsql (sampleAllowanceRowJson ++ "\n") (entry1 ++ "\n") "2\n" "" "" 0 fun c d => do
    match ← recordDiscrepancy c tenantId "allow-primary" "item-4" "host-a" "2026-11" 1700000400 20 15 with
    | .ok none =>
      if ← System.FilePath.pathExists s!"{d}/sqls" then
        note "recordDiscrepancy (no drift) unexpectedly invoked psql"
    | other => note s!"recordDiscrepancy no-drift mismatch: {repr other}"

  withFakePsql (sampleAllowanceRowJson ++ "\n") (entry1 ++ "\n") "2\n" "" "" 0 fun c d => do
    match ← recordDiscrepancy c tenantId "allow-primary" "item-4" "host-a" "2026-11" 1700000400 10 25 with
    | .ok (some rec) =>
      unless rec.delta == 15 do
        note s!"recordDiscrepancy expected delta 15, got {rec.delta}"
      let args ← IO.FS.readFile s!"{d}/args"
      unless hasSub args "entry_kind=drift" && hasSub args "amount=15" && hasSub args "cost_source=reported" do
        note s!"recordDiscrepancy missing drift -v args: {args}"
    | other => note s!"recordDiscrepancy drift mismatch: {repr other}"

  -- 7. DB error (exit 2) fails closed
  withFakePsql "" "" "" "" "connection refused" 2 fun c _ => do
    match ← readLedger c tenantId "allow-primary" with
    | .error _ => pure ()
    | .ok other => note s!"expected DB error on exit 2, got {repr other}"

  let bad ← badR.get
  if bad == 0 then IO.println "allowance-wire-db conformance: ok"; return 0 else return 1

end Lung.AllowanceWireDb
