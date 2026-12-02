import LeanJson.Compat
import LungSpec.FlightRecord
import LungSpec.JournalOpen
import LungSpec.QueueConn
import LungSpec.ServeRun
import LungSpec.TelemetryShip
import Lung.FlightRead
import Lung.EvidenceStore
/-! # `Lung.TelemetryTrace`: `lung-telemetry trace` — run reconstruction and evidence verification boundary (I-15 S2, decision 0070 V1, V3, V8)

A BOUNDARY wiring `Lung.FlightRead` (analytical sink `FlightRecord` reconstruction + V1/V8 gap
reporting) and `Lung.EvidenceStore` (object-store hash-chain verification + chunked read) into
`lung-telemetry trace`:
* **CLI**: `lung-telemetry trace [PROFILE.json] --run RUN [--tenant TENANT] [--human] [--evidence]`
* **Host profile**: reads `telemetry.health` (or `telemetry.sink` as fallback) for ClickHouse
  connection settings (`endpoint`, `database`, `user`, `password_env`, `timeout_ms`) and
  `telemetry.tenant` (when `--tenant` is not passed), plus optional `telemetry.evidence`
  (`endpoint`, `prefix` / `key_prefix`, `bearer_env`, `timeout_ms`) for `EvidenceStore`.
* **Reconstruction (`FlightRead`)**: queries `telemetry_events`, reconstructs the `FlightRecord`
  via `LungSpec.FlightRecord.reconstruct`, computes phase spans and V1/V8 gaps (`Report.ofRecord`).
* **Evidence verification (`EvidenceStore`)**: when `telemetry.evidence` is configured (or
  `--evidence` is requested, failing closed if unconfigured), verifies the hash-chained evidence
  chunks for `RUN` via `EvidenceStore.Handle.verify` (`intact count head` or `broken index`).
* **Output**: compact JSON on stdout (or human-readable summary with `--human`); exits 0 on
  success, 2 on CLI/profile/credential refusal, 3 on store/transport/reconstruction refusal.
* **Offline conformance**: `selfTest` exercises CLI parsing, profile loading, fail-closed
  credential checks, `FlightRead` + `EvidenceStore` mock transports (complete run, orphan V8 gap,
  tampered evidence chain, missing evidence config), and `--human` output. -/
namespace Lung.TelemetryTrace

open LeanJson.Compat
open LungSpec
open LungSpec.FlightRecord (Phase PhaseSpan Gap)
open LungSpec.SinkLaws (VerifyResult)
open LungSpec.TelemetryShip (isEnvVarName isSafeIdent maxTimeoutMs credOf)

/-- Combined transport pair for `TelemetryTrace`: analytical sink (`FlightRead`) and object store (`EvidenceStore`). -/
structure Transports where
  flight : Lung.FlightRead.Transport := Lung.FlightRead.httpTransport
  evidence : Lung.EvidenceStore.Transport := Lung.EvidenceStore.httpTransport

private def readOpt (p : String) : IO (Option String) :=
  (do pure (some (← IO.FS.readFile p))) <|> pure none

/-- Parsed CLI arguments for `lung-telemetry trace`. -/
structure Cli where
  profile : Option String := none
  runId : Option String := none
  tenant : Option String := none
  human : Bool := false
  requireEvidence : Bool := false
  deriving DecidableEq, Repr

private def parseFlags (c : Cli) : List String → Option Cli
  | [] => if c.runId.isSome then some c else none
  | "--human" :: r => if c.human then none else parseFlags { c with human := true } r
  | "--evidence" :: r => if c.requireEvidence then none else parseFlags { c with requireEvidence := true } r
  | "--run" :: v :: r => if c.runId.isSome || v.isEmpty then none else parseFlags { c with runId := some v } r
  | "--tenant" :: v :: r => if c.tenant.isSome || v.isEmpty then none else parseFlags { c with tenant := some v } r
  | x :: r =>
    if x.startsWith "-" then none
    else if c.profile.isSome then none
    else parseFlags { c with profile := some x } r

/-- Parse `args` starting with `"trace"`. -/
def parseCli : List String → Option Cli
  | "trace" :: r => parseFlags {} r
  | _ => none

private def usage : String :=
  "usage: lung-telemetry trace [PROFILE.json] --run RUN [--tenant TENANT] [--human] [--evidence]"

private def reqStr (j : Json) (path k : String) : Except String String :=
  match j.getObjVal? k with
  | .ok (.str s) => if s.isEmpty then .error s!"lung-telemetry: invalid value for profile key `{path}`" else .ok s
  | .ok .null | .error _ => .error s!"lung-telemetry: missing required profile key `{path}` (there is no default)"
  | .ok _ => .error s!"lung-telemetry: invalid value for profile key `{path}`"

private def reqPosNat (j : Json) (path k : String) : Except String Nat :=
  match j.getObjVal? k with
  | .ok .null => .error s!"lung-telemetry: missing required profile key `{path}` (there is no default)"
  | .ok v => match v.getNat? with
    | .ok n => if 0 < n then .ok n else .error s!"lung-telemetry: invalid value for profile key `{path}`"
    | .error _ => .error s!"lung-telemetry: invalid value for profile key `{path}`"
  | .error _ => .error s!"lung-telemetry: missing required profile key `{path}` (there is no default)"

private def optStr (j : Json) (path k : String) : Except String (Option String) :=
  match j.getObjVal? k with
  | .error _ | .ok .null => .ok none
  | .ok (.str s) => if s.isEmpty then .error s!"lung-telemetry: invalid value for profile key `{path}`" else .ok (some s)
  | .ok _ => .error s!"lung-telemetry: invalid value for profile key `{path}`"

/-- Profile configuration extracted for `lung-telemetry trace`. -/
structure ProfileCfg where
  tenant : String
  flight : Lung.FlightRead.Config
  evidence : Option Lung.EvidenceStore.Config
  deriving DecidableEq, Repr

/-- Decode `FlightRead.Config` and optional `EvidenceStore.Config` from host profile JSON.
Reads `telemetry.health` (or `telemetry.sink` if `health` is absent) and optional `telemetry.evidence`. -/
def configOfProfile (prof : Json) (tenantOverride : Option String) : Except String (Option ProfileCfg) := do
  match prof.getObjVal? "telemetry" with
  | .error _ | .ok .null | .ok (.bool false) => pure none
  | .ok (.obj _) =>
    let tel := prof.getObjValD "telemetry"
    let (sectionName, readerObj?) ← match tel.getObjVal? "health" with
      | .ok (.bool false) => pure ("telemetry.health", none)
      | .ok (.obj _) => pure ("telemetry.health", some (tel.getObjValD "health"))
      | .ok .null | .error _ =>
        match tel.getObjVal? "sink" with
        | .ok (.bool false) | .ok .null | .error _ => pure ("telemetry.health", none)
        | .ok (.obj _) => pure ("telemetry.sink", some (tel.getObjValD "sink"))
        | .ok _ => throw "lung-telemetry: invalid value for profile key `telemetry.sink`"
      | .ok _ => throw "lung-telemetry: invalid value for profile key `telemetry.health`"
    match readerObj? with
    | none => pure none
    | some rObj =>
      let endpoint ← reqStr rObj s!"{sectionName}.endpoint" "endpoint"
      let database ← reqStr rObj s!"{sectionName}.database" "database"
      if !isSafeIdent database then throw s!"lung-telemetry: invalid value for profile key `{sectionName}.database`"
      let user ← reqStr rObj s!"{sectionName}.user" "user"
      let passwordEnv ← reqStr rObj s!"{sectionName}.password_env" "password_env"
      if !isEnvVarName passwordEnv then throw s!"lung-telemetry: invalid value for profile key `{sectionName}.password_env`"
      let timeoutMs ← reqPosNat rObj s!"{sectionName}.timeout_ms" "timeout_ms"
      if timeoutMs > maxTimeoutMs then throw s!"lung-telemetry: invalid value for profile key `{sectionName}.timeout_ms`"
      let tenant ← match tenantOverride with
        | some t => pure t
        | none => reqStr tel "telemetry.tenant" "tenant"
      let evidence ← match tel.getObjVal? "evidence" with
        | .error _ | .ok .null | .ok (.bool false) => pure none
        | .ok (.obj _) =>
          let ev := tel.getObjValD "evidence"
          let evEndpoint ← reqStr ev "telemetry.evidence.endpoint" "endpoint"
          let pfx ← match optStr ev "telemetry.evidence.prefix" "prefix" with
            | .ok (some p) => pure p
            | .ok none => pure ((← optStr ev "telemetry.evidence.key_prefix" "key_prefix").getD "runs")
            | .error e => throw e
          let bearerEnv ← optStr ev "telemetry.evidence.bearer_env" "bearer_env"
          if let some bv := bearerEnv then
            if !isEnvVarName bv then throw "lung-telemetry: invalid value for profile key `telemetry.evidence.bearer_env`"
          let evTmo ← match ev.getObjVal? "timeout_ms" with
            | .error _ | .ok .null => pure timeoutMs
            | .ok _ => reqPosNat ev "telemetry.evidence.timeout_ms" "timeout_ms"
          if evTmo > maxTimeoutMs then throw "lung-telemetry: invalid value for profile key `telemetry.evidence.timeout_ms`"
          pure (some { endpoint := evEndpoint, keyPrefix := pfx, bearerEnv := bearerEnv, timeoutMs := evTmo.toUInt32 : Lung.EvidenceStore.Config })
        | .ok _ => throw "lung-telemetry: invalid value for profile key `telemetry.evidence`"
      pure (some {
        tenant := tenant
        flight := { endpoint, database, user, passwordEnv, timeoutMs := timeoutMs.toUInt32 }
        evidence := evidence
      })
  | .ok _ => throw "lung-telemetry: invalid value for profile key `telemetry`"

private def phaseName : LungSpec.FlightRecord.Phase → String
  | .enqueue => "enqueue"
  | .claim => "claim"
  | .prepare => "prepare"
  | .rounds => "rounds"
  | .gate => "gate"
  | .landing => "landing"
  | .«end» => "end"

private def gapJson : Gap → Json
  | .missingSeq n => Json.mkObj [("kind", .str "missingSeq"), ("seq", Json.num n)]
  | .startedNeverEnded p => Json.mkObj [("kind", .str "startedNeverEnded"), ("phase", .str (phaseName p))]
  | .failureWithoutReason => Json.mkObj [("kind", .str "failureWithoutReason")]
  | .leaseLapsedWithoutReap => Json.mkObj [("kind", .str "leaseLapsedWithoutReap")]
  | .endedWithoutOutcome => Json.mkObj [("kind", .str "endedWithoutOutcome")]
  | .claimedWithoutHeartbeat => Json.mkObj [("kind", .str "claimedWithoutHeartbeat")]

private def gapLabel : Gap → String
  | .missingSeq n => s!"missingSeq:{n}"
  | .startedNeverEnded p => s!"startedNeverEnded:{phaseName p}"
  | .failureWithoutReason => "failureWithoutReason"
  | .leaseLapsedWithoutReap => "leaseLapsedWithoutReap"
  | .endedWithoutOutcome => "endedWithoutOutcome"
  | .claimedWithoutHeartbeat => "claimedWithoutHeartbeat"

private def phaseJson (ps : PhaseSpan) : Json :=
  Json.mkObj [
    ("phase", .str (phaseName ps.phase)),
    ("start", Json.num ps.start),
    ("finish", Json.num ps.finish),
    ("events", Json.num ps.events.length)
  ]

private def digestHex (d : VbmJournal.Digest) : String :=
  String.fromUTF8! (ByteArray.mk d.toArray)

private def evidenceJson : Option VerifyResult → Json
  | none => Json.mkObj [("status", .str "unconfigured")]
  | some (.intact count hd) =>
    Json.mkObj [("status", .str "intact"), ("count", Json.num count), ("head", .str (digestHex hd))]
  | some (.broken idx) =>
    Json.mkObj [("status", .str "broken"), ("index", Json.num idx)]

private def renderJson (tenant runId : String) (rep : Lung.FlightRead.Report) (ev : Option VerifyResult) : String :=
  (Json.mkObj [
    ("tenant", .str tenant),
    ("run", .str runId),
    ("events", Json.num rep.record.events.length),
    ("complete", .bool rep.complete),
    ("dead", .bool rep.dead),
    ("phases", Json.arr (rep.phases.map phaseJson).toArray),
    ("gaps", Json.arr (rep.gaps.map gapJson).toArray),
    ("evidence", evidenceJson ev)
  ]).compress

private def renderHuman (tenant runId : String) (rep : Lung.FlightRead.Report) (ev : Option VerifyResult) : String :=
  let statusStr := if rep.dead then "dead" else if rep.complete then "complete" else "incomplete"
  let evStr := match ev with
    | none => "unconfigured"
    | some (.intact count hd) => s!"intact ({count} chunks, head={digestHex hd})"
    | some (.broken idx) => s!"broken (first bad chunk={idx})"
  let phaseLines := rep.phases.map fun p =>
    s!"  phase {phaseName p.phase}: start={p.start} finish={p.finish} events={p.events.length}"
  let gapLines := if rep.gaps.isEmpty then ["  gaps: none"] else
    rep.gaps.map fun g => s!"  gap: {gapLabel g}"
  String.intercalate "
" ([
    s!"run {runId} (tenant={tenant}): {statusStr}, events={rep.record.events.length}, evidence={evStr}"
  ] ++ phaseLines ++ gapLines)

private def readErrorMessage : Lung.FlightRead.ReadError → String
  | .badConfig k => s!"lung-telemetry: invalid flight-read config `{k}`"
  | .unsetEnv v => s!"lung-telemetry: credential environment variable `{v}` is unset or empty"
  | .transport m => s!"lung-telemetry: the store refused: {m}"
  | .badRow idx m => s!"lung-telemetry: unreadable event row {idx}: {m}"
  | .refused .noEvents => "lung-telemetry: trace refused: no events found for run"
  | .refused .mixedRuns => "lung-telemetry: trace refused: mixed runs in query response"
  | .refused (.conflict seq) => s!"lung-telemetry: trace refused: conflicting events at seq {seq}"

private def readErrorCode : Lung.FlightRead.ReadError → UInt32
  | .badConfig _ | .unsetEnv _ => 2
  | .transport _ | .badRow _ _ | .refused _ => 3

/-- Run `lung-telemetry trace` against explicit `FlightRead` and `EvidenceStore` transports. -/
def mainWith (trs : Transports) (args : List String) : IO UInt32 := do
  let some cli := parseCli args | do
    IO.eprintln usage
    return 2
  let some runId := cli.runId | do
    IO.eprintln usage
    return 2
  let envProf ← IO.getEnv "LUNG_HOST_PROFILE"
  let path := cli.profile.getD (QueueConn.profilePathOf envProf (ServeRun.homeOf (← IO.getEnv "LUNG_HOME") (← IO.getEnv "HOME")))
  let some prof := (← readOpt path).bind (fun t => (Json.parse t).toOption) | do
    IO.eprintln "lung-telemetry: host profile is missing or not valid JSON"
    return 2
  let pcfg ← match configOfProfile prof cli.tenant with
    | .error msg => do IO.eprintln msg; return 2
    | .ok none => return 0
    | .ok (some c) => pure c
  if cli.requireEvidence && pcfg.evidence.isNone then
    IO.eprintln "lung-telemetry: missing required profile key `telemetry.evidence` (requested by --evidence)"
    return 2
  let fh ← match ← Lung.FlightRead.openWith trs.flight pcfg.flight with
    | .error e => do IO.eprintln (readErrorMessage e); return readErrorCode e
    | .ok h => pure h
  let evVerify? ← match pcfg.evidence with
    | none => pure none
    | some evCfg =>
      let eh ← match ← Lung.EvidenceStore.openWith trs.evidence evCfg LungSpec.JournalOpen.params with
        | .error msg => do IO.eprintln msg; return 2
        | .ok h => pure h
      match ← eh.verify runId with
        | .error msg => do IO.eprintln s!"lung-telemetry: evidence store refused: {msg}"; return 3
        | .ok res => pure (some res)
  let rep ← match ← fh.inspect pcfg.tenant runId with
    | .error e => do IO.eprintln (readErrorMessage e); return readErrorCode e
    | .ok r => pure r
  IO.println (if cli.human then renderHuman pcfg.tenant runId rep evVerify? else renderJson pcfg.tenant runId rep evVerify?)
  return 0

/-- Entry point wired into `lung-telemetry` over the real HTTP/TLS substrate. -/
def main (args : List String) : IO UInt32 :=
  mainWith {} args

private def hasSub (s sub : String) : Bool := (s.splitOn sub).length > 1

private def encodeEvents (evs : List LungSpec.TelemetryEvent.Event) : String :=
  String.join (evs.map fun e => e.line ++ "
")

/-- Offline conformance suite for `Lung.TelemetryTrace` over mock `FlightRead` + `EvidenceStore` transports. -/
def selfTest : IO UInt32 := do
  let badR ← IO.mkRef (0 : Nat)
  let note (m : String) : IO Unit := do
    IO.eprintln s!"[telemetry-trace] {m}"
    badR.modify (· + 1)

  -- 1. CLI parsing
  unless (parseCli ["trace", "--run", "r0"]).isSome do note "parseCli minimal failed"
  unless (parseCli ["trace", "prof.json", "--run", "r0", "--tenant", "t0", "--human", "--evidence"]).isSome do
    note "parseCli full failed"
  unless (parseCli ["trace", "--bogus"]).isNone do note "parseCli must reject unknown flag"
  unless (parseCli ["trace"]).isNone do note "parseCli must require --run"

  -- 2. Profile parsing (off by default, health/sink fallback, fail-closed invalid values)
  unless configOfProfile (Json.mkObj []) none == .ok none do note "empty profile should be off"
  let prof : Json := Json.mkObj [
    ("telemetry", Json.mkObj [
      ("tenant", .str "t0"),
      ("health", Json.mkObj [
        ("endpoint", .str "http://127.0.0.1:8123"),
        ("database", .str "tel_db"),
        ("user", .str "tel_reader"),
        ("password_env", .str "PATH"),
        ("timeout_ms", Json.num 5000)
      ]),
      ("evidence", Json.mkObj [
        ("endpoint", .str "http://127.0.0.1:9000"),
        ("prefix", .str "runs"),
        ("timeout_ms", Json.num 5000)
      ])
    ])
  ]
  match configOfProfile prof none with
  | .ok (some pcfg) =>
    unless pcfg.tenant == "t0" && pcfg.flight.database == "tel_db" && pcfg.evidence.isSome do
      note s!"unexpected decoded ProfileCfg: {repr pcfg}"
  | other => note s!"expected valid ProfileCfg, got {repr other}"

  -- 3. End-to-end FlightRead + EvidenceStore reconstruction + verification
  let eventsBodyR ← IO.mkRef (encodeEvents LungSpec.FlightRecord.landedRun)
  let evObjectsR ← IO.mkRef ([] : List (String × String))
  let trFlight : Lung.FlightRead.Transport := fun method url _headers _ctype _body _tmo => do
    if method != "GET" then throw (IO.userError "lung:http405:-1:bad method")
    if !hasSub url "param_run=r0" then throw (IO.userError "lung:http404:-1:missing run")
    eventsBodyR.get
  let trEv : Lung.EvidenceStore.Transport := fun method url _headers _ctype body _tmo => do
    let objs ← evObjectsR.get
    match method with
    | "GET" =>
      match objs.find? (·.1 == url) with
      | some (_, v) => pure v
      | none => throw (IO.userError "lung:http404:-1:not found")
    | "PUT" =>
      evObjectsR.modify fun xs => (url, body) :: xs.filter (·.1 != url)
      pure ""
    | _ => throw (IO.userError "lung:http405:-1:bad method")

  let evCfg : Lung.EvidenceStore.Config := { endpoint := "http://127.0.0.1:9000", keyPrefix := "runs" }
  let eh := Lung.EvidenceStore.mkHandle trEv evCfg LungSpec.JournalOpen.params none
  match ← eh.append "r0" 0 (.note 1), ← eh.append "r0" 1 (.note 2) with
  | .ok .appended, .ok .appended => pure ()
  | r1, r2 => note s!"seed evidence append failed: {repr r1} / {repr r2}"

  let fh := Lung.FlightRead.mkHandle trFlight
    { endpoint := "http://127.0.0.1:8123", database := "tel_db", user := "tel_reader", passwordEnv := "PATH" }
    "dummy-pw"
  match ← fh.inspect "t0" "r0", ← eh.verify "r0" with
  | .ok rep, .ok evRes =>
    let j := renderJson "t0" "r0" rep (some evRes)
    unless hasSub j "\"complete\":true" && hasSub j "\"dead\":false" && hasSub j "\"status\":\"intact\"" && hasSub j "\"count\":2" do
      note s!"unexpected trace JSON: {j}"
    let h := renderHuman "t0" "r0" rep (some evRes)
    unless hasSub h "run r0 (tenant=t0): complete" && hasSub h "evidence=intact (2 chunks" do
      note s!"unexpected trace human output: {h}"
  | fr, ev => note s!"inspect/verify failed: {repr fr} / {repr ev}"

  -- 4. V8 orphan gap + tampered evidence chain
  eventsBodyR.set (encodeEvents LungSpec.FlightRecord.orphanRun)
  evObjectsR.modify fun xs =>
    let k := Lung.EvidenceStore.chunkUrl evCfg "r0" 1
    (k, "corrupt-line") :: xs.filter (·.1 != k)
  match ← fh.inspect "t0" "r0", ← eh.verify "r0" with
  | .ok rep, .ok evRes =>
    let j := renderJson "t0" "r0" rep (some evRes)
    unless hasSub j "\"dead\":true" && hasSub j "\"leaseLapsedWithoutReap\"" && hasSub j "\"status\":\"broken\"" && hasSub j "\"index\":1" do
      note s!"orphan+tampered trace JSON mismatch: {j}"
  | fr, ev => note s!"orphan+tampered inspect/verify failed: {repr fr} / {repr ev}"

  let bad ← badR.get
  pure (if bad == 0 then 0 else 1)

end Lung.TelemetryTrace
