import LeanJson.Compat
import LungSpec.FlightRecord
import LungSpec.QueueConn
import LungSpec.ServeRun
import LungSpec.SinkLaws
import LungSpec.TelemetryShip
/-! # LungSpec.TelemetryTraceRead: pure profile decoding and evidence status conversion for `lung-telemetry trace`

Moves the pure `configOfProfile` and `toEvidenceStatus` logic (along with their supporting pure
types `FlightCfg`, `EvidenceCfg`, `ProfileCfg`, `digestHex`, and `toTraceView`) out of
`Lung.TelemetryTrace` into `LungSpec` with theorems and non-vacuity witnesses:

* **Profile decoding (`ProfileCfg.ofProfile`)**: reads `telemetry.health` (or `telemetry.sink` as
  fallback when `health` is absent) and optional `telemetry.evidence` from host profile JSON.
  Absent or `false` `telemetry` or absent/false `health`/`sink` returns `.ok none`. Present
  sections validate all required fields fail-closed (`isSafeIdent`, `isEnvVarName`, `0 < timeoutMs ≤ maxTimeoutMs`).
* **Evidence status (`toEvidenceStatus`)**: maps `Option SinkLaws.VerifyResult` to
  `FlightRecord.EvidenceStatus` (`none ↦ .unconfigured`, `some (.intact n d) ↦ .intact n (digestHex d)`,
  `some (.broken i) ↦ .broken i`).

incubating: none (specific to `lung-telemetry trace`). -/
namespace LungSpec.TelemetryTraceRead

open LeanJson.Compat
open LungSpec.FlightRecord (EvidenceStatus PhaseSpan Gap ReadError TraceCli TraceView parseTraceCli traceUsage renderTraceJson renderTraceHuman refusalMessage)
open LungSpec.SinkLaws (VerifyResult)
open LungSpec.TelemetryShip (isEnvVarName isSafeIdent maxTimeoutMs)

/-- Pure analytical-sink reader settings decoded from `telemetry.health` or `telemetry.sink`. -/
structure FlightCfg where
  endpoint : String
  database : String
  user : String
  passwordEnv : String
  timeoutMs : UInt32 := 30000
  deriving DecidableEq, Repr

/-- Pure object-store evidence settings decoded from `telemetry.evidence`. -/
structure EvidenceCfg where
  endpoint : String
  keyPrefix : String := "runs"
  bearerEnv : Option String := none
  timeoutMs : UInt32 := 30000
  deriving DecidableEq, Repr

/-- Pure profile configuration extracted for `lung-telemetry trace`. -/
structure ProfileCfg where
  tenant : String
  flight : FlightCfg
  evidence : Option EvidenceCfg
  deriving DecidableEq, Repr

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

/-- Decode `FlightCfg` and optional `EvidenceCfg` from host profile JSON.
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
          pure (some { endpoint := evEndpoint, keyPrefix := pfx, bearerEnv := bearerEnv, timeoutMs := evTmo.toUInt32 : EvidenceCfg })
        | .ok _ => throw "lung-telemetry: invalid value for profile key `telemetry.evidence`"
      pure (some {
        tenant := tenant
        flight := { endpoint, database, user, passwordEnv, timeoutMs := timeoutMs.toUInt32 }
        evidence := evidence
      })
  | .ok _ => throw "lung-telemetry: invalid value for profile key `telemetry`"

/-- Convert a `VbmJournal.Digest` to its UTF-8 hex string. -/
def digestHex (d : VbmJournal.Digest) : String :=
  String.fromUTF8! (ByteArray.mk d.toArray)

/-- Convert an optional `SinkLaws.VerifyResult` into a `FlightRecord.EvidenceStatus`. -/
def toEvidenceStatus : Option VerifyResult → EvidenceStatus
  | none => .unconfigured
  | some (.intact count hd) => .intact count (digestHex hd)
  | some (.broken idx) => .broken idx

/-! ### Theorems and witnesses -/

theorem configOfProfile_absent (tenantOverride : Option String) :
    configOfProfile (Json.mkObj []) tenantOverride = .ok none := rfl

theorem configOfProfile_tel_false (tenantOverride : Option String) :
    configOfProfile (Json.mkObj [("telemetry", .bool false)]) tenantOverride = .ok none := rfl

theorem configOfProfile_tel_wrong_type (tenantOverride : Option String) :
    configOfProfile (Json.mkObj [("telemetry", .str "bad")]) tenantOverride =
      .error "lung-telemetry: invalid value for profile key `telemetry`" := rfl

theorem configOfProfile_health_false (tenantOverride : Option String) :
    configOfProfile (Json.mkObj [("telemetry", Json.mkObj [("health", .bool false)])]) tenantOverride = .ok none := rfl

theorem configOfProfile_health_wrong_type (tenantOverride : Option String) :
    configOfProfile (Json.mkObj [("telemetry", Json.mkObj [("health", .str "bad")])]) tenantOverride =
      .error "lung-telemetry: invalid value for profile key `telemetry.health`" := rfl

theorem configOfProfile_sink_wrong_type (tenantOverride : Option String) :
    configOfProfile (Json.mkObj [("telemetry", Json.mkObj [("sink", .str "bad")])]) tenantOverride =
      .error "lung-telemetry: invalid value for profile key `telemetry.sink`" := rfl

theorem toEvidenceStatus_none :
    toEvidenceStatus none = .unconfigured := rfl

theorem toEvidenceStatus_intact (count : Nat) (hd : VbmJournal.Digest) :
    toEvidenceStatus (some (.intact count hd)) = .intact count (digestHex hd) := rfl

theorem toEvidenceStatus_broken (idx : Nat) :
    toEvidenceStatus (some (.broken idx)) = .broken idx := rfl

theorem toEvidenceStatus_broken_injective (i j : Nat)
    (h : toEvidenceStatus (some (.broken i)) = toEvidenceStatus (some (.broken j))) : i = j := by
  simp [toEvidenceStatus] at h
  exact h

/-- Sample valid profile for non-vacuity witnesses. -/
def sampleProfile : Json :=
  Json.mkObj [
    ("telemetry", Json.mkObj [
      ("tenant", .str "t0"),
      ("health", Json.mkObj [
        ("endpoint", .str "http://127.0.0.1:8123"),
        ("database", .str "tel_db"),
        ("user", .str "tel_reader"),
        ("password_env", .str "TEL_CH_PW"),
        ("timeout_ms", Json.num 5000)
      ]),
      ("evidence", Json.mkObj [
        ("endpoint", .str "http://127.0.0.1:9000"),
        ("prefix", .str "runs"),
        ("timeout_ms", Json.num 5000)
      ])
    ])
  ]

#guard (configOfProfile sampleProfile none) == .ok (some {
  tenant := "t0",
  flight := { endpoint := "http://127.0.0.1:8123", database := "tel_db", user := "tel_reader", passwordEnv := "TEL_CH_PW", timeoutMs := 5000 },
  evidence := some { endpoint := "http://127.0.0.1:9000", keyPrefix := "runs", bearerEnv := none, timeoutMs := 5000 }
})

#guard (configOfProfile sampleProfile (some "t1")).map (Option.map (·.tenant)) == .ok (some "t1")

example : toEvidenceStatus none = .unconfigured := rfl
example : toEvidenceStatus (some (.broken 3)) = .broken 3 := rfl
example : toEvidenceStatus (some (.intact 2 [97, 98])) = .intact 2 (digestHex [97, 98]) := rfl

/-! ## Pure CLI orchestration and refusal mapping (`readErrorMessage`, `readErrorCode`, `runM`) -/

/-- Exit code: trace succeeded or `telemetry` / `telemetry.health` is disabled. -/
def exitOk : UInt32 := 0

/-- Exit code: CLI arguments, host profile, credential env var, or `--evidence` requirement refused. -/
def exitRefused : UInt32 := 2

/-- Exit code: store transport error, unreadable row, reconstruction refusal, or evidence store failure. -/
def exitFailed : UInt32 := 3

/-- Message printed when the host profile file is missing or not valid JSON. -/
def missingProfileMsg : String :=
  "lung-telemetry: host profile is missing or not valid JSON"

/-- Message printed when `--evidence` is requested but `telemetry.evidence` is absent. -/
def missingEvidenceMsg : String :=
  "lung-telemetry: missing required profile key `telemetry.evidence` (requested by --evidence)"

/-- Message printed when `EvidenceStore.verify` fails. -/
def evidenceRefusedMsg (msg : String) : String :=
  s!"lung-telemetry: evidence store refused: {msg}"

/-- Human-readable refusal message for a `FlightRecord.ReadError`. -/
def readErrorMessage : ReadError → String
  | .badConfig k => s!"lung-telemetry: invalid flight-read config `{k}`"
  | .unsetEnv v => s!"lung-telemetry: credential environment variable `{v}` is unset or empty"
  | .transport m => s!"lung-telemetry: the store refused: {m}"
  | .badRow idx m => s!"lung-telemetry: unreadable event row {idx}: {m}"
  | .refused r => refusalMessage r

/-- Process exit code for a `FlightRecord.ReadError`: `exitRefused` (2) on config/env, `exitFailed` (3) on store/row/refusal. -/
def readErrorCode : ReadError → UInt32
  | .badConfig _ | .unsetEnv _ => exitRefused
  | .transport _ | .badRow _ _ | .refused _ => exitFailed

/-- Resolve the host profile path from CLI override, `$LUNG_HOST_PROFILE`, `$LUNG_HOME`, and `$HOME`. -/
def profilePath (cli : TraceCli) (envProf lungHome home : Option String) : String :=
  cli.profile.getD (QueueConn.profilePathOf envProf (ServeRun.homeOf lungHome home))

/-- Parse an optional host profile file text as JSON. -/
def parseProfile (text? : Option String) : Option Json :=
  text?.bind (fun t => (Json.parse t).toOption)

/-- Render `lung-telemetry trace` output as human-readable text or compact JSON. -/
def renderOutput (tenant runId : String) (human : Bool) (view : TraceView) (ev : Option VerifyResult) : String :=
  if human then renderTraceHuman tenant runId view (toEvidenceStatus ev)
  else renderTraceJson tenant runId view (toEvidenceStatus ev)

/-- Pure monadic orchestration of `lung-telemetry trace` over effect ports. -/
def runM {m : Type → Type} [Monad m]
    (args : List String)
    (getEnv : String → m (Option String))
    (readFile : String → m (Option String))
    (openFlight : FlightCfg → m (Except ReadError (String → String → m (Except ReadError TraceView))))
    (openEvidence : EvidenceCfg → m (Except String (String → m (Except String VerifyResult))))
    (println : String → m Unit)
    (eprintln : String → m Unit) : m UInt32 := do
  let some cli := parseTraceCli args | do
    eprintln traceUsage
    return exitRefused
  let some runId := cli.runId | do
    eprintln traceUsage
    return exitRefused
  let envProf ← getEnv "LUNG_HOST_PROFILE"
  let lungHome ← getEnv "LUNG_HOME"
  let home ← getEnv "HOME"
  let path := profilePath cli envProf lungHome home
  let some prof := parseProfile (← readFile path) | do
    eprintln missingProfileMsg
    return exitRefused
  let pcfg ← match configOfProfile prof cli.tenant with
    | .error msg => do eprintln msg; return exitRefused
    | .ok none => return exitOk
    | .ok (some c) => pure c
  if cli.requireEvidence && pcfg.evidence.isNone then
    eprintln missingEvidenceMsg
    return exitRefused
  let inspect ← match ← openFlight pcfg.flight with
    | .error e => do eprintln (readErrorMessage e); return readErrorCode e
    | .ok f => pure f
  let evVerify? ← match pcfg.evidence with
    | none => pure none
    | some evCfg =>
      let verify ← match ← openEvidence evCfg with
        | .error msg => do eprintln msg; return exitRefused
        | .ok v => pure v
      match ← verify runId with
        | .error msg => do eprintln (evidenceRefusedMsg msg); return exitFailed
        | .ok res => pure (some res)
  let view ← match ← inspect pcfg.tenant runId with
    | .error e => do eprintln (readErrorMessage e); return readErrorCode e
    | .ok v => pure v
  println (renderOutput pcfg.tenant runId cli.human view evVerify?)
  return exitOk

/-! ### Theorems and non-vacuity witnesses for `readErrorMessage`, `readErrorCode`, and `runM` -/

theorem exit_distinct : exitOk ≠ exitRefused ∧ exitOk ≠ exitFailed ∧ exitRefused ≠ exitFailed := by
  decide

theorem readErrorCode_badConfig (k : String) : readErrorCode (.badConfig k) = exitRefused := rfl
theorem readErrorCode_unsetEnv (v : String) : readErrorCode (.unsetEnv v) = exitRefused := rfl
theorem readErrorCode_transport (m : String) : readErrorCode (.transport m) = exitFailed := rfl
theorem readErrorCode_badRow (idx : Nat) (m : String) : readErrorCode (.badRow idx m) = exitFailed := rfl
theorem readErrorCode_refused (r : FlightRecord.Refusal) : readErrorCode (.refused r) = exitFailed := rfl

theorem readErrorMessage_badConfig (k : String) :
    readErrorMessage (.badConfig k) = s!"lung-telemetry: invalid flight-read config `{k}`" := rfl

theorem readErrorMessage_unsetEnv (v : String) :
    readErrorMessage (.unsetEnv v) = s!"lung-telemetry: credential environment variable `{v}` is unset or empty" := rfl

theorem readErrorMessage_transport (m : String) :
    readErrorMessage (.transport m) = s!"lung-telemetry: the store refused: {m}" := rfl

theorem readErrorMessage_badRow (idx : Nat) (m : String) :
    readErrorMessage (.badRow idx m) = s!"lung-telemetry: unreadable event row {idx}: {m}" := rfl

theorem readErrorMessage_refused (r : FlightRecord.Refusal) :
    readErrorMessage (.refused r) = refusalMessage r := rfl

theorem renderOutput_true (tenant runId : String) (view : TraceView) (ev : Option VerifyResult) :
    renderOutput tenant runId true view ev = renderTraceHuman tenant runId view (toEvidenceStatus ev) := rfl

theorem renderOutput_false (tenant runId : String) (view : TraceView) (ev : Option VerifyResult) :
    renderOutput tenant runId false view ev = renderTraceJson tenant runId view (toEvidenceStatus ev) := rfl

theorem runM_badArgs {m : Type → Type} [Monad m] [LawfulMonad m]
    (args : List String) (h : parseTraceCli args = none)
    (getEnv : String → m (Option String)) (readFile : String → m (Option String))
    (openFlight : FlightCfg → m (Except ReadError (String → String → m (Except ReadError TraceView))))
    (openEvidence : EvidenceCfg → m (Except String (String → m (Except String VerifyResult))))
    (println eprintln : String → m Unit) :
    runM args getEnv readFile openFlight openEvidence println eprintln =
      (do eprintln traceUsage; pure exitRefused) := by
  simp [runM, h]

theorem runM_missingProfile {m : Type → Type} [Monad m] [LawfulMonad m]
    (args : List String) (cli : TraceCli) (runId : String)
    (hCli : parseTraceCli args = some cli) (hRun : cli.runId = some runId)
    (getEnv : String → m (Option String))
    (openFlight : FlightCfg → m (Except ReadError (String → String → m (Except ReadError TraceView))))
    (openEvidence : EvidenceCfg → m (Except String (String → m (Except String VerifyResult))))
    (println eprintln : String → m Unit) :
    runM args getEnv (fun _ => pure none) openFlight openEvidence println eprintln =
      (do
        let _ ← getEnv "LUNG_HOST_PROFILE"
        let _ ← getEnv "LUNG_HOME"
        let _ ← getEnv "HOME"
        eprintln missingProfileMsg
        pure exitRefused) := by
  simp [runM, hCli, hRun, parseProfile]

theorem runM_off {m : Type → Type} [Monad m] [LawfulMonad m]
    (args : List String) (cli : TraceCli) (runId text : String) (prof : Json)
    (hCli : parseTraceCli args = some cli) (hRun : cli.runId = some runId)
    (hParse : parseProfile (some text) = some prof)
    (hOff : configOfProfile prof cli.tenant = .ok none)
    (getEnv : String → m (Option String))
    (openFlight : FlightCfg → m (Except ReadError (String → String → m (Except ReadError TraceView))))
    (openEvidence : EvidenceCfg → m (Except String (String → m (Except String VerifyResult))))
    (println eprintln : String → m Unit) :
    runM args getEnv (fun _ => pure (some text)) openFlight openEvidence println eprintln =
      (do
        let _ ← getEnv "LUNG_HOST_PROFILE"
        let _ ← getEnv "LUNG_HOME"
        let _ ← getEnv "HOME"
        pure exitOk) := by
  simp [runM, hCli, hRun, hParse, hOff]

theorem runM_requireEvidence_missing {m : Type → Type} [Monad m] [LawfulMonad m]
    (args : List String) (cli : TraceCli) (runId text : String) (prof : Json) (pcfg : ProfileCfg)
    (hCli : parseTraceCli args = some cli) (hRun : cli.runId = some runId)
    (hParse : parseProfile (some text) = some prof)
    (hCfg : configOfProfile prof cli.tenant = .ok (some pcfg))
    (hReq : cli.requireEvidence = true) (hNone : pcfg.evidence = none)
    (getEnv : String → m (Option String))
    (openFlight : FlightCfg → m (Except ReadError (String → String → m (Except ReadError TraceView))))
    (openEvidence : EvidenceCfg → m (Except String (String → m (Except String VerifyResult))))
    (println eprintln : String → m Unit) :
    runM args getEnv (fun _ => pure (some text)) openFlight openEvidence println eprintln =
      (do
        let _ ← getEnv "LUNG_HOST_PROFILE"
        let _ ← getEnv "LUNG_HOME"
        let _ ← getEnv "HOME"
        eprintln missingEvidenceMsg
        pure exitRefused) := by
  simp [runM, hCli, hRun, hParse, hCfg, hReq, hNone]

theorem runM_openFlight_err {m : Type → Type} [Monad m] [LawfulMonad m]
    (args : List String) (cli : TraceCli) (runId text : String) (prof : Json) (pcfg : ProfileCfg)
    (e : ReadError)
    (hCli : parseTraceCli args = some cli) (hRun : cli.runId = some runId)
    (hParse : parseProfile (some text) = some prof)
    (hCfg : configOfProfile prof cli.tenant = .ok (some pcfg))
    (hNoReq : cli.requireEvidence = false)
    (getEnv : String → m (Option String))
    (openEvidence : EvidenceCfg → m (Except String (String → m (Except String VerifyResult))))
    (println eprintln : String → m Unit) :
    runM args getEnv (fun _ => pure (some text)) (fun _ => pure (.error e)) openEvidence println eprintln =
      (do
        let _ ← getEnv "LUNG_HOST_PROFILE"
        let _ ← getEnv "LUNG_HOME"
        let _ ← getEnv "HOME"
        eprintln (readErrorMessage e)
        pure (readErrorCode e)) := by
  simp [runM, hCli, hRun, hParse, hCfg, hNoReq]

-- Non-vacuity witnesses for `runM`, `readErrorCode`, and `readErrorMessage`.
example :
    (Id.run (StateT.run
      (runM ["--bad"] (fun _ => pure none) (fun _ => pure none)
        (fun _ => pure (.error (.badConfig "endpoint")))
        (fun _ => pure (.error "unused"))
        (fun s => modify (· ++ [s!"out:{s}"]))
        (fun s => modify (· ++ [s!"err:{s}"]))) []) ==
      (exitRefused, [s!"err:{traceUsage}"])) = true := by decide +kernel

#guard
    (Id.run (StateT.run
      (runM ["trace", "p.json", "--run", "r0"] (fun _ => pure none) (fun _ => pure (some "{\"id\":\"h1\"}"))
        (fun _ => pure (.error (.badConfig "endpoint")))
        (fun _ => pure (.error "unused"))
        (fun s => modify (· ++ [s!"out:{s}"]))
        (fun s => modify (· ++ [s!"err:{s}"]))) []) ==
      (exitOk, []))

example : readErrorCode (.unsetEnv "K") = exitRefused := rfl
example : readErrorCode (.refused .noEvents) = exitFailed := rfl
example : readErrorMessage (.badRow 2 "bad") = "lung-telemetry: unreadable event row 2: bad" := rfl

end LungSpec.TelemetryTraceRead
