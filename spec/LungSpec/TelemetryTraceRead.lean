import LeanJson.Compat
import LungSpec.FlightRecord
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
open LungSpec.FlightRecord (EvidenceStatus PhaseSpan Gap TraceView)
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

end LungSpec.TelemetryTraceRead
