import LeanJson.Compat
import LungSpec.FlightRecord
import LungSpec.TelemetryShip
import Lung.Http
/-! # `Lung.FlightRead`: thin FlightRecord reader over `LungSpec.FlightRecord` (I-15 S2, decision 0070 V1, V8)

Thin I/O boundary over `Lung.httpRequest` (`substrate/http.c`) that queries typed
`LungSpec.TelemetryEvent.Event` rows for a `(tenant, run)` from an analytical HTTP sink
(ClickHouse `FORMAT JSONEachRow`) and reconstructs the run via `LungSpec.FlightRecord`:
* **Fail-closed configuration & credentials**: `openWith` validates `database` (`isSafeIdent`),
  `passwordEnv` (`isEnvVarName`), non-empty `endpoint`/`user`, positive `timeoutMs`, and reads the
  credential from the named environment variable once, passing it only in `X-ClickHouse-User` /
  `X-ClickHouse-Key` headers (never in `ReadError` values).
* **Parameterized query**: passes `tenant` and `run` as HTTP query parameters (`param_tenant`,
  `param_run`) with `{tenant:String}` / `{run:String}` bindings.
* **Fail-closed decoding & reconstruction**: every returned `JSONEachRow` line must parse and
  decode via `LungSpec.TelemetryEvent.decode`; `FlightRecord.reconstruct` orders by `seq`,
  deduplicates at-least-once redeliveries, refuses `noEvents` / `mixedRuns` / `conflict seq`,
  and `FlightRecord.gaps` names every V1/V8 gap (`missingSeq`, `startedNeverEnded`,
  `failureWithoutReason`, `leaseLapsedWithoutReap`, `endedWithoutOutcome`,
  `claimedWithoutHeartbeat`).
* **Unwired** (`Lung.lean` does not import this module yet; wiring follows in a later slice per
  decision 0081). Decides nothing: all ordering, deduplication, refusal, and gap logic lives in
  `LungSpec.FlightRecord` and `LungSpec.TelemetryEvent`. -/
namespace Lung.FlightRead

open LeanJson.Compat
open LungSpec.TelemetryEvent (Event decode)
open LungSpec.FlightRecord (FlightRecord PhaseSpan Gap Refusal reconstruct gaps dead phasesOf)
open LungSpec.TelemetryShip (isEnvVarName isSafeIdent trimSlash pctEncode authHeadersOf)

/-- Transport seam (`method -> url -> headers -> ctype -> body -> timeoutMs -> IO String`)
so offline conformance suites and live analytical-sink callers exercise the exact same boundary. -/
abbrev Transport := String → String → String → String → String → UInt32 → IO String

/-- The real HTTP/1.1 + TLS transport (`substrate/http.c`). -/
def httpTransport : Transport := fun method url headers ctype body timeoutMs =>
  Lung.httpRequest method url "" headers ctype body timeoutMs

/-- Analytical-sink connection settings (all data, no hardcoded defaults or credentials). -/
structure Config where
  endpoint : String
  database : String
  user : String
  passwordEnv : String
  timeoutMs : UInt32 := 30000
  deriving DecidableEq, Repr

/-- Typed refusals of `FlightRead` (never embeds any secret value). -/
inductive ReadError where
  | badConfig (key : String)
  | unsetEnv (varName : String)
  | transport (msg : String)
  | badRow (rowIndex : Nat) (msg : String)
  | refused (reason : Refusal)
  deriving DecidableEq, Repr

/-- Reconstructed run together with its phase spans and V1/V8 gap summary. -/
structure Report where
  record : FlightRecord
  «phases» : List PhaseSpan
  gaps : List Gap
  complete : Bool
  dead : Bool
  deriving DecidableEq, Repr

/-- Project a `FlightRecord` into a `Report` using `LungSpec.FlightRecord` pure functions. -/
def Report.ofRecord (r : FlightRecord) : Report :=
  let gs := LungSpec.FlightRecord.gaps r
  { record := r
    «phases» := phasesOf r.events
    gaps := gs
    complete := gs.isEmpty
    dead := LungSpec.FlightRecord.dead r.events }

/-- SQL `SELECT` statement for one `(tenant, run)` in `JSONEachRow` format. -/
def selectQuery (database : String) : String :=
  s!"SELECT * FROM {database}.telemetry_events FINAL WHERE tenant = \{tenant:String} AND run = \{run:String} ORDER BY seq ASC FORMAT JSONEachRow"

/-- Analytical-sink HTTP query URL with bound `tenant` and `run` query parameters. -/
def queryUrl (cfg : Config) (tenant run : String) : String :=
  s!"{trimSlash cfg.endpoint}/?database={pctEncode cfg.database}&param_tenant={pctEncode tenant}&param_run={pctEncode run}&query={pctEncode (selectQuery cfg.database)}"

private def decodeRows (body : String) : Except ReadError (List Event) :=
  let lines := (body.splitOn "\n").filter (· != "")
  let rec go (idx : Nat) (ls : List String) (acc : List Event) : Except ReadError (List Event) :=
    match ls with
    | [] => .ok acc.reverse
    | l :: rest =>
      match Json.parse l with
      | .error err => .error (.badRow idx err)
      | .ok j =>
        match decode j with
        | .error r => .error (.badRow idx (reprStr r))
        | .ok ev => go (idx + 1) rest (ev :: acc)
  go 0 lines []

/-- FlightRecord reader handle bound to `Config` and `Transport`. -/
structure Handle where
  cfg : Config
  readEvents : String → String → IO (Except ReadError (List Event))
  reconstructRun : String → String → IO (Except ReadError FlightRecord)
  inspect : String → String → IO (Except ReadError Report)

/-- Construct a `FlightRead.Handle` over `tr` with an already-resolved credential. -/
def mkHandle (tr : Transport) (cfg : Config) (password : String) : Handle where
  cfg := cfg
  readEvents := fun tenant run => do
    let url := queryUrl cfg tenant run
    let hdrs := authHeadersOf "X-ClickHouse-User" "X-ClickHouse-Key" cfg.user password
    try
      let body ← tr "GET" url hdrs "" "" cfg.timeoutMs
      pure (decodeRows body)
    catch e =>
      pure (.error (.transport (toString e)))
  reconstructRun := fun tenant run => do
    let url := queryUrl cfg tenant run
    let hdrs := authHeadersOf "X-ClickHouse-User" "X-ClickHouse-Key" cfg.user password
    try
      let body ← tr "GET" url hdrs "" "" cfg.timeoutMs
      match decodeRows body with
      | .error e => pure (.error e)
      | .ok evs =>
        match reconstruct evs with
        | .error r => pure (.error (.refused r))
        | .ok rec => pure (.ok rec)
    catch e =>
      pure (.error (.transport (toString e)))
  inspect := fun tenant run => do
    let url := queryUrl cfg tenant run
    let hdrs := authHeadersOf "X-ClickHouse-User" "X-ClickHouse-Key" cfg.user password
    try
      let body ← tr "GET" url hdrs "" "" cfg.timeoutMs
      match decodeRows body with
      | .error e => pure (.error e)
      | .ok evs =>
        match reconstruct evs with
        | .error r => pure (.error (.refused r))
        | .ok rec => pure (.ok (Report.ofRecord rec))
    catch e =>
      pure (.error (.transport (toString e)))

/-- Open a `FlightRead.Handle` over `tr`, validating `cfg` and resolving `cfg.passwordEnv` fail-closed. -/
def openWith (tr : Transport) (cfg : Config) : IO (Except ReadError Handle) := do
  if cfg.endpoint.isEmpty then return .error (.badConfig "endpoint")
  if !isSafeIdent cfg.database then return .error (.badConfig "database")
  if cfg.user.isEmpty then return .error (.badConfig "user")
  if !isEnvVarName cfg.passwordEnv then return .error (.badConfig "passwordEnv")
  if cfg.timeoutMs == 0 then return .error (.badConfig "timeoutMs")
  match ← IO.getEnv cfg.passwordEnv with
  | none => pure (.error (.unsetEnv cfg.passwordEnv))
  | some pw =>
    if pw.isEmpty then pure (.error (.unsetEnv cfg.passwordEnv))
    else pure (.ok (mkHandle tr cfg pw))

/-- Open a `FlightRead.Handle` over the real HTTP/TLS substrate (`Lung.httpRequest`). -/
def open? (cfg : Config) : IO (Except ReadError Handle) :=
  openWith httpTransport cfg

private def hasSub (s sub : String) : Bool := (s.splitOn sub).length > 1

private def encodeBody (evs : List Event) : String :=
  String.join (evs.map fun e => e.line ++ "\n")

/-- Offline conformance suite for `Lung.FlightRead` over a mock HTTP analytical sink. -/
def selfTest : IO UInt32 := do
  let badR ← IO.mkRef (0 : Nat)
  let note (m : String) : IO Unit := do
    IO.eprintln s!"[flight-read] {m}"
    badR.modify (· + 1)

  let secret := "s3cr3t-reader-key-42"
  let cfg : Config := {
    endpoint := "http://127.0.0.1:8123/"
    database := "lung_tel"
    user := "lung_reader"
    passwordEnv := "LUNG_TEST_FLIGHT_KEY"
    timeoutMs := 5000
  }

  -- 1. Fail-closed config & credential checks (never leaks secret)
  let trNoop : Transport := fun _ _ _ _ _ _ => pure ""
  match ← openWith trNoop { cfg with database := "bad-db!" } with
  | .error (.badConfig "database") => pure ()
  | .error e => note s!"expected badConfig database, got {repr e}"
  | .ok _ => note "expected badConfig database, got ok"
  match ← openWith trNoop { cfg with passwordEnv := secret } with
  | .error (.badConfig "passwordEnv") => pure ()
  | .error e => note s!"expected badConfig passwordEnv, got {repr e}"
  | .ok _ => note "expected badConfig passwordEnv, got ok"
  match ← openWith trNoop { cfg with passwordEnv := "LUNG_MISSING_FLIGHT_KEY_XYZ" } with
  | .error (.unsetEnv "LUNG_MISSING_FLIGHT_KEY_XYZ") => pure ()
  | .error e => note s!"expected unsetEnv, got {repr e}"
  | .ok _ => note "expected unsetEnv, got ok"

  let reqsR ← IO.mkRef ([] : List String)
  let respR ← IO.mkRef ""
  let tr : Transport := fun method url headers _ctype _body _tmo => do
    if method != "GET" then throw (IO.userError s!"lung:http405:-1:bad method {method}")
    unless hasSub headers "X-ClickHouse-User: lung_reader" && hasSub headers s!"X-ClickHouse-Key: {secret}" do
      throw (IO.userError "lung:http401:-1:unauthorized")
    reqsR.modify (· ++ [url])
    respR.get

  let h := mkHandle tr cfg secret

  -- 2. Out-of-order + redelivered normal landed run -> complete, 7 phases, 0 gaps
  let landed := LungSpec.FlightRecord.landedRun
  let shuffled := landed.reverse ++ [landed.headD (LungSpec.FlightRecord.ev 1 100 .enqueued)]
  respR.set (encodeBody shuffled)
  match ← h.inspect "t0" "r0" with
  | .ok rep =>
    unless rep.complete && !rep.dead && rep.gaps.isEmpty do
      note s!"landedRun expected complete=true dead=false gaps=[], got {repr rep.gaps}"
    unless rep.phases.length == 7 do
      note s!"landedRun expected 7 phases, got {rep.phases.length}"
    unless rep.record.events.map (·.env.seq) == [1, 2, 3, 4, 5, 6, 7, 8, 9] do
      note s!"landedRun seq order mismatch: {rep.record.events.map (·.env.seq)}"
  | .error e => note s!"landedRun inspect failed: {repr e}"

  let urls ← reqsR.get
  match urls.head? with
  | some u =>
    unless hasSub u "database=lung_tel" && hasSub u "param_tenant=t0" && hasSub u "param_run=r0" && hasSub u "FORMAT%20JSONEachRow" do
      note s!"queryUrl missing expected parameters: {u}"
  | none => note "no HTTP request recorded"

  -- 3. V8 orphan vs reaped dead worker
  respR.set (encodeBody LungSpec.FlightRecord.orphanRun)
  match ← h.inspect "t0" "r0" with
  | .ok rep =>
    unless rep.dead && !rep.complete && rep.gaps == [.leaseLapsedWithoutReap] do
      note s!"orphanRun mismatch: dead={rep.dead} complete={rep.complete} gaps={repr rep.gaps}"
  | .error e => note s!"orphanRun inspect failed: {repr e}"

  respR.set (encodeBody LungSpec.FlightRecord.reapedRun)
  match ← h.inspect "t0" "r0" with
  | .ok rep =>
    unless rep.dead && rep.complete && rep.gaps.isEmpty do
      note s!"reapedRun mismatch: dead={rep.dead} complete={rep.complete} gaps={repr rep.gaps}"
  | .error e => note s!"reapedRun inspect failed: {repr e}"

  -- 4. Missing sequence gap
  respR.set (encodeBody LungSpec.FlightRecord.holeRun)
  match ← h.inspect "t0" "r0" with
  | .ok rep =>
    unless !rep.complete && rep.gaps.head? == some (.missingSeq 3) do
      note s!"holeRun expected missingSeq 3, got {repr rep.gaps}"
  | .error e => note s!"holeRun inspect failed: {repr e}"

  -- 5. Refusals: empty, mixedRuns, conflict, bad JSON row, and auth failure
  respR.set ""
  match ← h.inspect "t0" "r0" with
  | .error (.refused .noEvents) => pure ()
  | other => note s!"empty expected refused noEvents, got {repr other}"

  let e1 := LungSpec.FlightRecord.ev 1 100 .enqueued
  let eOtherRun := { LungSpec.FlightRecord.ev 2 200 .leaseBeat with env := { (LungSpec.FlightRecord.ev 2 200 .leaseBeat).env with run := "r1" } }
  respR.set (encodeBody [e1, eOtherRun])
  match ← h.inspect "t0" "r0" with
  | .error (.refused .mixedRuns) => pure ()
  | other => note s!"mixedRuns expected refused mixedRuns, got {repr other}"

  let eConflict := LungSpec.FlightRecord.ev 1 100 .leaseBeat
  respR.set (encodeBody [e1, eConflict])
  match ← h.inspect "t0" "r0" with
  | .error (.refused (.conflict 1)) => pure ()
  | other => note s!"conflict expected refused (conflict 1), got {repr other}"

  respR.set "{not-valid-json}\n"
  match ← h.inspect "t0" "r0" with
  | .error (.badRow 0 _) => pure ()
  | other => note s!"corrupt JSON expected badRow 0, got {repr other}"

  let hBadAuth := mkHandle tr cfg "wrong-key"
  respR.set ""
  match ← hBadAuth.inspect "t0" "r0" with
  | .error (.transport _) => pure ()
  | other => note s!"wrong key expected transport error, got {repr other}"

  let bad ← badR.get
  pure (if bad == 0 then 0 else 1)

end Lung.FlightRead
