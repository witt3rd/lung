import LeanJson.Compat
import LungSpec.TelemetryEvent
import LungSpec.TelemetryShip
/-! # LungSpec.TelemetryOtlp: mapping `TelemetryEvent.Event` to OTLP/HTTP JSON `logRecords` (decision 0070, 0054 principle 4)

OpenTelemetry (OTLP/HTTP JSON) is an export format at the edge, not lung's internal schema (decision 0070):
* **Profile (`Cfg.ofProfile`)**: reads `telemetry.otlp` (`endpoint`, `service_name`, optional `bearer_env`, `timeout_ms`) from the host profile. Absent or `false` is OFF (`ok none`). No defaults of ours for any field (`docs/limits.md`: `timeout_ms` prevents a hung HTTP connection holding the exporter). `bearer_env`, when present and non-null, is validated with `TelemetryShip.isEnvVarName` (never a raw secret).
* **OTLP/HTTP JSON `ExportLogsServiceRequest` (`exportLogsJson`, `encodeBatch`, `logsUrl`)**:
  - `logsUrl c`: `TelemetryShip.trimSlash c.endpoint ++ "/v1/logs"`.
  - `toLogRecord e`: maps one `TelemetryEvent.Event` to one OTLP `LogRecord` with `timeUnixNano` / `observedTimeUnixNano` (`e.env.at * 1000000` as decimal strings per OTLP ProtoJSON `fixed64`), `severityNumber` & `severityText`, `body` (`e.kind.name`), and typed `attributes` covering all 9 envelope+kind fields and all 18 `TelemetryEvent.Kind` constructors.
  - **Unpriced is never zero (`modelCall_unpriced_omits_cost`)**: when `costPico = none` on `modelCall` or `memoryCall`, `lung.cost_pico` is omitted rather than emitted as `"0"`.
  - **Batch conservation (`logRecords_length`)**: `buildScopeLogs` produces one `LogRecord` per input `TelemetryEvent.Event`, never dropping or duplicating records.

Proved (each with a witness): `ofProfile_absent`, `ofProfile_tel_false`, `ofProfile_otlp_false`, `logsUrl_eq`, `msToNano_eq`, `severity_bounds`, `logRecords_length`, `envelope_attrs_complete`, `modelCall_unpriced_omits_cost`, `modelCall_priced_preserves_cost`.

incubating: none (specific to lung's telemetry). -/
namespace LungSpec.TelemetryOtlp
open LeanJson.Compat

/-- Operator settings under `telemetry.otlp` in the host profile: all data, no default of ours. -/
structure Cfg where
  endpoint : String
  serviceName : String
  bearerEnv : Option String
  timeoutMs : Nat
  deriving DecidableEq, BEq, Repr

/-- Typed refusals of the OTLP profile reader and exporter configuration. -/
inductive Refusal where
  | missing (key : String)
  | badValue (key : String)
  | unsetEnv (varName : String)
  deriving DecidableEq, BEq, Repr

def Refusal.message : Refusal → String
  | .missing k => s!"lung-telemetry: missing required profile key `{k}` (there is no default)"
  | .badValue k => s!"lung-telemetry: invalid value for profile key `{k}`"
  | .unsetEnv v => s!"lung-telemetry: credential environment variable `{v}` (named by `telemetry.otlp.bearer_env`) is unset or empty"

private def reqStr (j : Json) (path k : String) : Except Refusal String :=
  match j.getObjVal? k with
  | .ok (.str s) => if s.isEmpty then .error (.badValue path) else .ok s
  | .ok .null | .error _ => .error (.missing path)
  | .ok _ => .error (.badValue path)

private def optEnvName (j : Json) (path k : String) : Except Refusal (Option String) :=
  match j.getObjVal? k with
  | .error _ | .ok .null => .ok none
  | .ok (.str s) =>
    if s.isEmpty then .error (.badValue path)
    else if !TelemetryShip.isEnvVarName s then .error (.badValue path)
    else .ok (some s)
  | .ok _ => .error (.badValue path)

private def reqPosNat (j : Json) (path k : String) : Except Refusal Nat :=
  match j.getObjVal? k with
  | .ok .null => .error (.missing path)
  | .ok v => match v.getNat? with
    | .ok n => if 0 < n then .ok n else .error (.badValue path)
    | .error _ => .error (.badValue path)
  | .error _ => .error (.missing path)

/-- Read `telemetry.otlp` from the host profile: absent or `false` is OFF (`ok none`). -/
def Cfg.ofProfile (prof : Json) : Except Refusal (Option Cfg) := do
  match prof.getObjVal? "telemetry" with
  | .error _ | .ok .null | .ok (.bool false) => .ok none
  | .ok (.obj _) =>
    let tel := prof.getObjValD "telemetry"
    match tel.getObjVal? "otlp" with
    | .error _ | .ok .null | .ok (.bool false) => .ok none
    | .ok o => do
      let endpoint ← reqStr o "telemetry.otlp.endpoint" "endpoint"
      let serviceName ← reqStr o "telemetry.otlp.service_name" "service_name"
      let bearerEnv ← optEnvName o "telemetry.otlp.bearer_env" "bearer_env"
      let timeoutMs ← reqPosNat o "telemetry.otlp.timeout_ms" "timeout_ms"
      if timeoutMs > TelemetryShip.maxTimeoutMs then throw (.badValue "telemetry.otlp.timeout_ms")
      pure (some { endpoint, serviceName, bearerEnv, timeoutMs })
  | .ok _ => .error (.badValue "telemetry")

theorem ofProfile_absent : Cfg.ofProfile (Json.mkObj []) = .ok none := rfl
theorem ofProfile_tel_false : Cfg.ofProfile (Json.mkObj [("telemetry", Json.bool false)]) = .ok none := rfl
theorem ofProfile_otlp_false : Cfg.ofProfile (Json.mkObj [("telemetry", Json.mkObj [("otlp", Json.bool false)])]) = .ok none := rfl

def sampleProf : Json :=
  Json.mkObj [("telemetry", Json.mkObj [
    ("otlp", Json.mkObj [
      ("endpoint", Json.str "http://127.0.0.1:4318"),
      ("service_name", Json.str "lung-worker"),
      ("bearer_env", Json.str "OTLP_BEARER_TOKEN"),
      ("timeout_ms", Json.num 10000)
    ])
  ])]

#guard (Cfg.ofProfile sampleProf).toOption == some (some ⟨"http://127.0.0.1:4318", "lung-worker", some "OTLP_BEARER_TOKEN", 10000⟩)
#guard (match Cfg.ofProfile (Json.mkObj [("telemetry", Json.mkObj [("otlp", Json.mkObj [
  ("endpoint", Json.str "http://127.0.0.1:4318"),
  ("service_name", Json.str "lung-worker"),
  ("bearer_env", Json.str "not-an-env-var"),
  ("timeout_ms", Json.num 10000)
])])]) with | .error r => some r | .ok _ => none) == some (.badValue "telemetry.otlp.bearer_env")

/-- Build the OTLP/HTTP logs endpoint URL (`<endpoint>/v1/logs`). -/
def logsUrl (c : Cfg) : String :=
  TelemetryShip.trimSlash c.endpoint ++ "/v1/logs"

theorem logsUrl_eq (c : Cfg) :
    logsUrl c = TelemetryShip.trimSlash c.endpoint ++ "/v1/logs" := rfl

#guard logsUrl ⟨"http://127.0.0.1:4318/", "lung-worker", none, 5000⟩ == "http://127.0.0.1:4318/v1/logs"

/-- Build the HTTP `Authorization: Bearer <token>` header line from a resolved credential. -/
def bearerHeader (token : String) : String :=
  "Authorization: Bearer " ++ token

/-- Build the optional HTTP `Authorization` header line from an optional resolved bearer token. -/
def bearerHeaders (bearer : Option String) : String :=
  match bearer with
  | some tok => bearerHeader tok
  | none => ""

theorem bearerHeaders_none : bearerHeaders none = "" := rfl
theorem bearerHeaders_some (tok : String) : bearerHeaders (some tok) = bearerHeader tok := rfl

/-- Resolve the optional `bearer_env` credential from an environment lookup result, never embedding the secret value in a refusal. -/
def resolveBearer (bearerEnv : Option String) (envVal : Option String) : Except Refusal (Option String) :=
  match bearerEnv with
  | none => .ok none
  | some varName =>
    match envVal with
    | some tok =>
      if tok.isEmpty then .error (.unsetEnv varName)
      else .ok (some tok)
    | none => .error (.unsetEnv varName)

theorem resolveBearer_none (envVal : Option String) :
    resolveBearer none envVal = .ok none := rfl

theorem resolveBearer_no_secret (varName : String) (envVal : Option String) (r : Refusal)
    (h : resolveBearer (some varName) envVal = .error r) :
    r = .unsetEnv varName := by
  unfold resolveBearer at h
  cases envVal with
  | none => injection h with h'; exact h'.symm
  | some tok =>
    by_cases ht : tok.isEmpty = true
    · simp [ht] at h; exact h.symm
    · simp [ht] at h

#guard resolveBearer none none == .ok none
#guard resolveBearer (some "OTLP_BEARER_TOKEN") none == .error (.unsetEnv "OTLP_BEARER_TOKEN")
#guard resolveBearer (some "OTLP_BEARER_TOKEN") (some "") == .error (.unsetEnv "OTLP_BEARER_TOKEN")
#guard resolveBearer (some "OTLP_BEARER_TOKEN") (some "secret") == .ok (some "secret")

/-- Open plan for `Lung.SinkOtlp`: resolves `telemetry.otlp` from the host profile and any configured `bearer_env` via `getEnv` without deciding in `impl/`. -/
def openPlanM {m : Type → Type} [Monad m] (prof : Json) (getEnv : String → m (Option String)) :
    m (Except Refusal (Option (Cfg × Option String))) := do
  match Cfg.ofProfile prof with
  | .error r => pure (.error r)
  | .ok none => pure (.ok none)
  | .ok (some cfg) =>
    let envVal ← match cfg.bearerEnv with
      | none => pure none
      | some varName => getEnv varName
    match resolveBearer cfg.bearerEnv envVal with
    | .error r => pure (.error r)
    | .ok bearer => pure (.ok (some (cfg, bearer)))

theorem openPlanM_absent {m : Type → Type} [Monad m] (getEnv : String → m (Option String)) :
    openPlanM (Json.mkObj []) getEnv = pure (.ok none) := rfl

theorem openPlanM_ofProfile_err {m : Type → Type} [Monad m]
    (getEnv : String → m (Option String)) (prof : Json) (r : Refusal)
    (h : Cfg.ofProfile prof = .error r) :
    openPlanM prof getEnv = pure (.error r) := by
  simp [openPlanM, h]

theorem openPlanM_ofProfile_none {m : Type → Type} [Monad m]
    (getEnv : String → m (Option String)) (prof : Json)
    (h : Cfg.ofProfile prof = .ok none) :
    openPlanM prof getEnv = pure (.ok none) := by
  simp [openPlanM, h]

theorem openPlanM_some_none {m : Type → Type} [Monad m] [LawfulMonad m]
    (getEnv : String → m (Option String)) (prof : Json) (cfg : Cfg)
    (h : Cfg.ofProfile prof = .ok (some cfg)) (hb : cfg.bearerEnv = none) :
    openPlanM prof getEnv = pure (.ok (some (cfg, none))) := by
  simp [openPlanM, h, hb, resolveBearer]

theorem openPlanM_some_unset {m : Type → Type} [Monad m] [LawfulMonad m]
    (prof : Json) (cfg : Cfg) (varName : String)
    (h : Cfg.ofProfile prof = .ok (some cfg)) (hb : cfg.bearerEnv = some varName) :
    openPlanM (m := m) prof (fun _ => pure none) = pure (.error (.unsetEnv varName)) := by
  simp [openPlanM, h, hb, resolveBearer]

theorem openPlanM_some_ok {m : Type → Type} [Monad m] [LawfulMonad m]
    (prof : Json) (cfg : Cfg) (varName tok : String)
    (h : Cfg.ofProfile prof = .ok (some cfg)) (hb : cfg.bearerEnv = some varName)
    (ht : tok.isEmpty = false) :
    openPlanM (m := m) prof (fun _ => pure (some tok)) = pure (.ok (some (cfg, some tok))) := by
  have hne : tok ≠ "" := by intro heq; subst heq; simp at ht
  simp [openPlanM, h, hb, resolveBearer, hne]

/-- Open an OTLP sink handle over an abstract monad `m`: resolves `telemetry.otlp` and optional `bearer_env` via `openPlanM` and constructs the handle with `mk`. -/
def openWithM {m : Type → Type} [Monad m] {H : Type}
    (getEnv : String → m (Option String))
    (mk : Cfg → Option String → H)
    (prof : Json) : m (Except Refusal (Option H)) := do
  match ← openPlanM prof getEnv with
  | .error r => pure (.error r)
  | .ok none => pure (.ok none)
  | .ok (some (cfg, bearer)) => pure (.ok (some (mk cfg bearer)))

theorem openWithM_absent {m : Type → Type} [Monad m] [LawfulMonad m] {H : Type}
    (getEnv : String → m (Option String)) (mk : Cfg → Option String → H) :
    openWithM getEnv mk (Json.mkObj []) = pure (.ok none) := by
  simp [openWithM, openPlanM_absent]

theorem openWithM_ofProfile_err {m : Type → Type} [Monad m] [LawfulMonad m] {H : Type}
    (getEnv : String → m (Option String)) (mk : Cfg → Option String → H)
    (prof : Json) (r : Refusal) (h : Cfg.ofProfile prof = .error r) :
    openWithM getEnv mk prof = pure (.error r) := by
  simp [openWithM, openPlanM_ofProfile_err getEnv prof r h]

theorem openWithM_ofProfile_none {m : Type → Type} [Monad m] [LawfulMonad m] {H : Type}
    (getEnv : String → m (Option String)) (mk : Cfg → Option String → H)
    (prof : Json) (h : Cfg.ofProfile prof = .ok none) :
    openWithM getEnv mk prof = pure (.ok none) := by
  simp [openWithM, openPlanM_ofProfile_none getEnv prof h]

theorem openWithM_some_none {m : Type → Type} [Monad m] [LawfulMonad m] {H : Type}
    (getEnv : String → m (Option String)) (mk : Cfg → Option String → H)
    (prof : Json) (cfg : Cfg)
    (h : Cfg.ofProfile prof = .ok (some cfg)) (hb : cfg.bearerEnv = none) :
    openWithM getEnv mk prof = pure (.ok (some (mk cfg none))) := by
  simp [openWithM, openPlanM_some_none getEnv prof cfg h hb]

theorem openWithM_some_unset {m : Type → Type} [Monad m] [LawfulMonad m] {H : Type}
    (mk : Cfg → Option String → H) (prof : Json) (cfg : Cfg) (varName : String)
    (h : Cfg.ofProfile prof = .ok (some cfg)) (hb : cfg.bearerEnv = some varName) :
    openWithM (m := m) (fun _ => pure none) mk prof = pure (.error (.unsetEnv varName)) := by
  simp [openWithM, openPlanM_some_unset prof cfg varName h hb]

theorem openWithM_some_ok {m : Type → Type} [Monad m] [LawfulMonad m] {H : Type}
    (mk : Cfg → Option String → H) (prof : Json) (cfg : Cfg) (varName tok : String)
    (h : Cfg.ofProfile prof = .ok (some cfg)) (hb : cfg.bearerEnv = some varName)
    (ht : tok.isEmpty = false) :
    openWithM (m := m) (fun _ => pure (some tok)) mk prof = pure (.ok (some (mk cfg (some tok)))) := by
  simp [openWithM, openPlanM_some_ok prof cfg varName tok h hb ht]

-- Non-vacuity witnesses for `openPlanM` and `openWithM`
private def sampleProfNoBearer : Json :=
  Json.mkObj [("telemetry", Json.mkObj [
    ("otlp", Json.mkObj [
      ("endpoint", Json.str "http://127.0.0.1:4318"),
      ("service_name", Json.str "lung-worker"),
      ("timeout_ms", Json.num 10000)
    ])
  ])]

example : openWithM (m := Id) (fun _ => none) Prod.mk (Json.mkObj []) = .ok none := rfl
example : openWithM (m := Id) (fun _ => none) Prod.mk sampleProfNoBearer =
    .ok (some (⟨"http://127.0.0.1:4318", "lung-worker", none, 10000⟩, none)) := rfl
example : openWithM (m := Id) (fun _ => none) Prod.mk sampleProf =
    .error (.unsetEnv "OTLP_BEARER_TOKEN") := rfl
example : openWithM (m := Id) (fun _ => some "tok-1") Prod.mk sampleProf =
    .ok (some (⟨"http://127.0.0.1:4318", "lung-worker", some "OTLP_BEARER_TOKEN", 10000⟩, some "tok-1")) := rfl



/-! ## OTLP/HTTP JSON data model (`ExportLogsServiceRequest`) -/

/-- OTLP `AnyValue` subset used for typed telemetry attributes (integers use OTLP ProtoJSON decimal strings). -/
inductive AttrVal where
  | str (v : String)
  | int (v : Int)
  | nat (v : Nat)
  | bool (v : Bool)
  deriving DecidableEq, BEq, Repr

def AttrVal.toJson : AttrVal → Json
  | .str s => Json.mkObj [("stringValue", Json.str s)]
  | .int i => Json.mkObj [("intValue", Json.str (toString i))]
  | .nat n => Json.mkObj [("intValue", Json.str (toString n))]
  | .bool b => Json.mkObj [("boolValue", Json.bool b)]

/-- One OTLP `KeyValue` attribute pair. -/
abbrev Attr := String × AttrVal

def attrToJson (a : Attr) : Json :=
  Json.mkObj [("key", Json.str a.1), ("value", a.2.toJson)]

/-- OTLP `SeverityNumber` and `severityText`. -/
structure Severity where
  number : Nat
  text : String
  deriving DecidableEq, BEq, Repr

def severityOf : TelemetryEvent.Kind → Severity
  | .leaseBeat => ⟨1, "TRACE"⟩
  | .resourceSample .. => ⟨5, "DEBUG"⟩
  | .leaseLapsed | .reaped _ | .blocked _ | .loss .. => ⟨13, "WARN"⟩
  | .infraFailure _ => ⟨17, "ERROR"⟩
  | _ => ⟨9, "INFO"⟩

theorem severity_bounds (k : TelemetryEvent.Kind) :
    1 ≤ (severityOf k).number ∧ (severityOf k).number ≤ 17 := by
  cases k <;> simp [severityOf]

#guard severityOf .leaseBeat == ⟨1, "TRACE"⟩
#guard severityOf (.infraFailure .timedOut) == ⟨17, "ERROR"⟩

/-- Convert epoch milliseconds to epoch nanoseconds. -/
def msToNano (ms : Nat) : Nat := ms * 1000000

theorem msToNano_eq (ms : Nat) : msToNano ms = ms * 1000000 := rfl
#guard msToNano 1700000000000 == 1700000000000000000

/-- Typed OTLP `LogRecord` corresponding to one `TelemetryEvent.Event`. -/
structure LogRecord where
  timeUnixNano : String
  observedTimeUnixNano : String
  severityNumber : Nat
  severityText : String
  body : String
  attributes : List Attr
  deriving DecidableEq, BEq, Repr

def LogRecord.toJson (r : LogRecord) : Json :=
  Json.mkObj [
    ("timeUnixNano", Json.str r.timeUnixNano),
    ("observedTimeUnixNano", Json.str r.observedTimeUnixNano),
    ("severityNumber", (r.severityNumber : Json)),
    ("severityText", Json.str r.severityText),
    ("body", Json.mkObj [("stringValue", Json.str r.body)]),
    ("attributes", Json.arr (r.attributes.map attrToJson).toArray)
  ]

/-- Envelope attributes shared by every `TelemetryEvent.Event`. -/
def envelopeAttrs (e : TelemetryEvent.Event) : List Attr :=
  [ ("lung.version", .nat e.env.version)
  , ("lung.tenant", .str e.env.tenant)
  , ("lung.run", .str e.env.run)
  , ("lung.item", .str e.env.item)
  , ("lung.instance", .str e.env.«instance»)
  , ("lung.image", .str e.env.image)
  , ("lung.commit", .str e.env.commit)
  , ("lung.seq", .nat e.env.seq)
  , ("lung.kind", .str e.kind.name)
  ]

/-- Kind-specific OTLP attributes for all 18 `TelemetryEvent.Kind` constructors. -/
def kindAttrs : TelemetryEvent.Kind → List Attr
  | .enqueued => []
  | .claimed lease => [("lung.lease_s", .nat lease)]
  | .prepared seconds => [("lung.prepared_s", .nat seconds)]
  | .roundStarted n => [("lung.round", .nat n)]
  | .roundEnded n outcome => [("lung.round", .nat n), ("lung.outcome", .str outcome)]
  | .toolCall name ms ex rb =>
    [("lung.tool.name", .str name), ("lung.duration_ms", .nat ms), ("lung.exit_code", .int ex), ("lung.result_bytes", .nat rb)]
  | .modelCall model p c o cost ms =>
    [ ("gen_ai.request.model", .str model)
    , ("gen_ai.usage.input_tokens", .nat p)
    , ("gen_ai.usage.cache_read_tokens", .nat c)
    , ("gen_ai.usage.output_tokens", .nat o)
    , ("lung.duration_ms", .nat ms)
    ] ++ (match cost with | some s => [("lung.cost_pico", .str s)] | none => [])
  | .gateStep name ms ex summary =>
    [("lung.gate.name", .str name), ("lung.duration_ms", .nat ms), ("lung.exit_code", .int ex), ("lung.gate.summary", .str summary)]
  | .leaseBeat => []
  | .leaseLapsed => []
  | .reaped scope => [("lung.reap.scope", .str scope)]
  | .resourceSample mem cpu disk grp =>
    [("lung.memory_bytes", .nat mem), ("lung.cpu_millis", .nat cpu), ("lung.disk_bytes", .nat disk), ("lung.resource_group", .str grp)]
  | .infraFailure r =>
    match r with
    | .exited status => [("lung.infra.reason", .str "exited"), ("lung.exit_code", .int status)]
    | other => [("lung.infra.reason", .str other.name)]
  | .landed sha => [("lung.landed_sha", .str sha)]
  | .blocked kind => [("lung.block_kind", .str kind)]
  | .log stream n text => [("lung.log.stream", .str stream.name), ("lung.log.seq", .nat n), ("lung.log.text", .str text)]
  | .loss count kind => [("lung.loss.count", .nat count), ("lung.loss.kind", .str kind)]
  | .memoryCall op bank out rsn ret recs bytes ms cost =>
    [ ("lung.memory.op", .str op.name)
    , ("lung.memory.scope", .str bank)
    , ("lung.memory.outcome", .str out.name)
    ] ++
    (match rsn with | some r => [("lung.memory.reason", .str r.name)] | none => []) ++
    [ ("lung.memory.retention", .str ret.name)
    , ("lung.memory.count", .nat recs)
    , ("lung.result_bytes", .nat bytes)
    , ("lung.duration_ms", .nat ms)
    ] ++
    (match cost with | some s => [("lung.cost_pico", .str s)] | none => [])

/-- Map one `TelemetryEvent.Event` to one OTLP `LogRecord`. -/
def toLogRecord (e : TelemetryEvent.Event) : LogRecord :=
  let ns := toString (msToNano e.env.«at»)
  let sev := severityOf e.kind
  { timeUnixNano := ns
  , observedTimeUnixNano := ns
  , severityNumber := sev.number
  , severityText := sev.text
  , body := e.kind.name
  , attributes := envelopeAttrs e ++ kindAttrs e.kind
  }

/-- Every `LogRecord` preserves all 9 envelope+kind attribute keys. -/
theorem envelope_attrs_complete (e : TelemetryEvent.Event) :
    ∀ k ∈ ["lung.version", "lung.tenant", "lung.run", "lung.item", "lung.instance", "lung.image", "lung.commit", "lung.seq", "lung.kind"],
      k ∈ (toLogRecord e).attributes.map Prod.fst := by
  intro k hk
  simp only [toLogRecord, envelopeAttrs, List.map_append, List.mem_append, List.map_cons, List.map_nil]
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-- Unpriced `modelCall` never emits a `"lung.cost_pico"` attribute (unpriced is never zero). -/
theorem modelCall_unpriced_omits_cost (m : String) (p c o ms : Nat) :
    "lung.cost_pico" ∉ (kindAttrs (.modelCall m p c o none ms)).map Prod.fst := by
  simp [kindAttrs]

/-- Priced `modelCall` preserves its exact decimal `"lung.cost_pico"` attribute. -/
theorem modelCall_priced_preserves_cost (m : String) (p c o ms : Nat) (s : String) :
    ("lung.cost_pico", .str s) ∈ kindAttrs (.modelCall m p c o (some s) ms) := by
  simp [kindAttrs]

#guard !((kindAttrs (.modelCall "m0" 10 2 5 none 100)).map Prod.fst).contains "lung.cost_pico"
#guard (kindAttrs (.modelCall "m0" 10 2 5 (some "42000") 100)).contains ("lung.cost_pico", .str "42000")

/-- Build the `logRecords` list for a batch of events. -/
def buildLogRecords (evs : List TelemetryEvent.Event) : List LogRecord :=
  evs.map toLogRecord

theorem logRecords_length (evs : List TelemetryEvent.Event) :
    (buildLogRecords evs).length = evs.length := by
  simp [buildLogRecords]

/-- Build an OTLP/HTTP `ExportLogsServiceRequest` JSON payload for a batch of events. -/
def exportLogsJson (serviceName : String) (evs : List TelemetryEvent.Event) : Json :=
  let resAttrs : List Attr := [("service.name", .str serviceName), ("telemetry.sdk.name", .str "lung")]
  let scope := Json.mkObj [("name", Json.str "lung.telemetry"), ("version", Json.str (toString TelemetryEvent.currentVersion))]
  let records := Json.arr ((buildLogRecords evs).map LogRecord.toJson).toArray
  let scopeLog := Json.mkObj [("scope", scope), ("logRecords", records)]
  let resource := Json.mkObj [("attributes", Json.arr (resAttrs.map attrToJson).toArray)]
  let resourceLog := Json.mkObj [("resource", resource), ("scopeLogs", Json.arr #[scopeLog])]
  Json.mkObj [("resourceLogs", Json.arr #[resourceLog])]

/-- Encode a batch of `TelemetryEvent.Event` as a compact OTLP/HTTP JSON request body. -/
def encodeBatch (serviceName : String) (evs : List TelemetryEvent.Event) : String :=
  (exportLogsJson serviceName evs).compress

/-- Request payload prepared for a batch export; returns `none` when `evs` is empty. -/
structure BatchRequest where
  url : String
  headers : String
  body : String
  timeoutMs : UInt32
  deriving DecidableEq, BEq, Repr

/-- Prepare an OTLP/HTTP JSON `POST` request for a batch of events, or `none` if the batch is empty. -/
def prepareBatch (cfg : Cfg) (bearer : Option String) (evs : List TelemetryEvent.Event) : Option BatchRequest :=
  if evs.isEmpty then
    none
  else
    some {
      url := logsUrl cfg
      headers := bearerHeaders bearer
      body := encodeBatch cfg.serviceName evs
      timeoutMs := cfg.timeoutMs.toUInt32
    }

theorem prepareBatch_empty (cfg : Cfg) (bearer : Option String) :
    prepareBatch cfg bearer [] = none := rfl

theorem prepareBatch_nonempty (cfg : Cfg) (bearer : Option String) (e : TelemetryEvent.Event) (es : List TelemetryEvent.Event) :
    prepareBatch cfg bearer (e :: es) = some {
      url := logsUrl cfg
      headers := bearerHeaders bearer
      body := encodeBatch cfg.serviceName (e :: es)
      timeoutMs := cfg.timeoutMs.toUInt32
    } := rfl

/-- Export a batch of `TelemetryEvent.Event` over an abstract HTTP POST effect `postReq`:
empty batches succeed without calling `postReq`; non-empty batches encode OTLP/HTTP JSON via `prepareBatch` and forward `postReq`'s result. -/
def exportBatchM {m : Type → Type} [Monad m]
    (postReq : BatchRequest → m (Except String Unit))
    (cfg : Cfg) (bearer : Option String) (evs : List TelemetryEvent.Event) : m (Except String Unit) :=
  match prepareBatch cfg bearer evs with
  | none => pure (.ok ())
  | some req => postReq req

theorem exportBatchM_empty {m : Type → Type} [Monad m]
    (postReq : BatchRequest → m (Except String Unit))
    (cfg : Cfg) (bearer : Option String) :
    exportBatchM postReq cfg bearer [] = pure (.ok ()) := rfl

theorem exportBatchM_nonempty {m : Type → Type} [Monad m]
    (postReq : BatchRequest → m (Except String Unit))
    (cfg : Cfg) (bearer : Option String) (e : TelemetryEvent.Event) (es : List TelemetryEvent.Event) :
    exportBatchM postReq cfg bearer (e :: es) = postReq {
      url := logsUrl cfg
      headers := bearerHeaders bearer
      body := encodeBatch cfg.serviceName (e :: es)
      timeoutMs := cfg.timeoutMs.toUInt32
    } := rfl

theorem exportBatchM_post_err {m : Type → Type} [Monad m]
    (cfg : Cfg) (bearer : Option String) (e : TelemetryEvent.Event) (es : List TelemetryEvent.Event) (msg : String) :
    exportBatchM (m := m) (fun _ => pure (.error msg)) cfg bearer (e :: es) = pure (.error msg) := rfl

theorem exportBatchM_post_ok {m : Type → Type} [Monad m]
    (cfg : Cfg) (bearer : Option String) (e : TelemetryEvent.Event) (es : List TelemetryEvent.Event) :
    exportBatchM (m := m) (fun _ => pure (.ok ())) cfg bearer (e :: es) = pure (.ok ()) := rfl

/-- Abstract HTTP transport port (`method -> url -> headers -> ctype -> body -> timeoutMs -> m String`). -/
abbrev TransportM (m : Type → Type) := String → String → String → String → String → UInt32 → m String

/-- Post one prepared OTLP `BatchRequest` over a throwing transport `tr`, catching exceptions into `Except String Unit`. -/
def postReqM {m : Type → Type} {ε : Type} [Monad m] [MonadExcept ε m] [ToString ε]
    (tr : TransportM m) (req : BatchRequest) : m (Except String Unit) :=
  tryCatch (do let _ ← tr "POST" req.url req.headers "application/json" req.body req.timeoutMs; pure (.ok ()))
    (fun e => pure (.error (toString e)))

/-- Export a batch of `TelemetryEvent.Event` over a throwing transport `tr` using `postReqM`. -/
def exportBatchWithM {m : Type → Type} {ε : Type} [Monad m] [MonadExcept ε m] [ToString ε]
    (tr : TransportM m) (cfg : Cfg) (bearer : Option String) (evs : List TelemetryEvent.Event) :
    m (Except String Unit) :=
  exportBatchM (postReqM tr) cfg bearer evs

/-- Open an OTLP sink handle over an abstract monad `m` with `MonadExcept`, constructing the handle from `exportBatchWithM tr`. -/
def openWithTransportM {m : Type → Type} {ε : Type} {H : Type} [Monad m] [MonadExcept ε m] [ToString ε]
    (getEnv : String → m (Option String))
    (tr : TransportM m)
    (mk : Cfg → (List TelemetryEvent.Event → m (Except String Unit)) → H)
    (prof : Json) : m (Except Refusal (Option H)) :=
  openWithM getEnv (fun cfg bearer => mk cfg (exportBatchWithM tr cfg bearer)) prof

/-- Lift a `base` environment lookup into `m` and open an OTLP sink handle over `tr`, eliminating wrapper lambdas in `impl/`. -/
def openWithLiftM {m base : Type → Type} {ε : Type} {H : Type}
    [Monad m] [MonadExcept ε m] [MonadLiftT base m] [ToString ε]
    (getEnv : String → base (Option String))
    (tr : TransportM m)
    (mk : Cfg → (List TelemetryEvent.Event → m (Except String Unit)) → H)
    (prof : Json) : m (Except Refusal (Option H)) :=
  openWithTransportM (fun k => liftM (getEnv k)) tr mk prof

theorem postReqM_ok {ε : Type} [ToString ε] (tr : TransportM (Except ε)) (req : BatchRequest) (resp : String)
    (h : tr "POST" req.url req.headers "application/json" req.body req.timeoutMs = .ok resp) :
    postReqM tr req = .ok (.ok ()) := by
  simp [postReqM, tryCatch, MonadExcept.tryCatch, tryCatchThe, MonadExceptOf.tryCatch,
    Except.tryCatch, h, pure, Except.pure, bind, Except.bind]

theorem postReqM_err {ε : Type} [ToString ε] (tr : TransportM (Except ε)) (req : BatchRequest) (e : ε)
    (h : tr "POST" req.url req.headers "application/json" req.body req.timeoutMs = .error e) :
    postReqM tr req = .ok (.error (toString e)) := by
  simp [postReqM, tryCatch, MonadExcept.tryCatch, tryCatchThe, MonadExceptOf.tryCatch,
    Except.tryCatch, h, pure, Except.pure, bind, Except.bind]

theorem exportBatchWithM_empty {m : Type → Type} {ε : Type} [Monad m] [MonadExcept ε m] [ToString ε]
    (tr : TransportM m) (cfg : Cfg) (bearer : Option String) :
    exportBatchWithM tr cfg bearer [] = pure (.ok ()) := rfl

theorem exportBatchWithM_nonempty_ok {ε : Type} [ToString ε]
    (tr : TransportM (Except ε)) (cfg : Cfg) (bearer : Option String)
    (e : TelemetryEvent.Event) (es : List TelemetryEvent.Event) (resp : String)
    (h : tr "POST" (logsUrl cfg) (bearerHeaders bearer) "application/json"
      (encodeBatch cfg.serviceName (e :: es)) cfg.timeoutMs.toUInt32 = .ok resp) :
    exportBatchWithM tr cfg bearer (e :: es) = .ok (.ok ()) := by
  exact postReqM_ok tr ⟨logsUrl cfg, bearerHeaders bearer, encodeBatch cfg.serviceName (e :: es), cfg.timeoutMs.toUInt32⟩ resp h

theorem exportBatchWithM_nonempty_err {ε : Type} [ToString ε]
    (tr : TransportM (Except ε)) (cfg : Cfg) (bearer : Option String)
    (e : TelemetryEvent.Event) (es : List TelemetryEvent.Event) (err : ε)
    (h : tr "POST" (logsUrl cfg) (bearerHeaders bearer) "application/json"
      (encodeBatch cfg.serviceName (e :: es)) cfg.timeoutMs.toUInt32 = .error err) :
    exportBatchWithM tr cfg bearer (e :: es) = .ok (.error (toString err)) := by
  exact postReqM_err tr ⟨logsUrl cfg, bearerHeaders bearer, encodeBatch cfg.serviceName (e :: es), cfg.timeoutMs.toUInt32⟩ err h

theorem openWithTransportM_absent {m : Type → Type} {ε : Type} {H : Type}
    [Monad m] [LawfulMonad m] [MonadExcept ε m] [ToString ε]
    (getEnv : String → m (Option String)) (tr : TransportM m)
    (mk : Cfg → (List TelemetryEvent.Event → m (Except String Unit)) → H) :
    openWithTransportM getEnv tr mk (Json.mkObj []) = pure (.ok none) := by
  simp [openWithTransportM, openWithM_absent]

theorem openWithTransportM_some_ok {m : Type → Type} {ε : Type} {H : Type}
    [Monad m] [LawfulMonad m] [MonadExcept ε m] [ToString ε]
    (tr : TransportM m) (mk : Cfg → (List TelemetryEvent.Event → m (Except String Unit)) → H)
    (prof : Json) (cfg : Cfg) (varName tok : String)
    (h : Cfg.ofProfile prof = .ok (some cfg)) (hb : cfg.bearerEnv = some varName)
    (ht : tok.isEmpty = false) :
    openWithTransportM (m := m) (fun _ => pure (some tok)) tr mk prof =
      pure (.ok (some (mk cfg (exportBatchWithM tr cfg (some tok))))) := by
  simp [openWithTransportM, openWithM_some_ok _ prof cfg varName tok h hb ht]

theorem openWithLiftM_eq {m base : Type → Type} {ε : Type} {H : Type}
    [Monad m] [MonadExcept ε m] [MonadLiftT base m] [ToString ε]
    (getEnv : String → base (Option String)) (tr : TransportM m)
    (mk : Cfg → (List TelemetryEvent.Event → m (Except String Unit)) → H) (prof : Json) :
    openWithLiftM getEnv tr mk prof = openWithTransportM (fun k => liftM (getEnv k)) tr mk prof := rfl

theorem openWithLiftM_absent {m base : Type → Type} {ε : Type} {H : Type}
    [Monad m] [LawfulMonad m] [MonadExcept ε m] [MonadLiftT base m] [ToString ε]
    (getEnv : String → base (Option String)) (tr : TransportM m)
    (mk : Cfg → (List TelemetryEvent.Event → m (Except String Unit)) → H) :
    openWithLiftM getEnv tr mk (Json.mkObj []) = pure (.ok none) :=
  openWithTransportM_absent (fun k => liftM (getEnv k)) tr mk

theorem openWithLiftM_ofProfile_err {m base : Type → Type} {ε : Type} {H : Type}
    [Monad m] [LawfulMonad m] [MonadExcept ε m] [MonadLiftT base m] [ToString ε]
    (getEnv : String → base (Option String)) (tr : TransportM m)
    (mk : Cfg → (List TelemetryEvent.Event → m (Except String Unit)) → H)
    (prof : Json) (r : Refusal) (h : Cfg.ofProfile prof = .error r) :
    openWithLiftM getEnv tr mk prof = pure (.error r) :=
  openWithM_ofProfile_err (fun k => liftM (getEnv k)) _ prof r h

theorem openWithLiftM_some_unset {ε : Type} {H : Type} [ToString ε]
    (tr : TransportM (Except ε))
    (mk : Cfg → (List TelemetryEvent.Event → Except ε (Except String Unit)) → H)
    (prof : Json) (cfg : Cfg) (varName : String)
    (h : Cfg.ofProfile prof = .ok (some cfg)) (hb : cfg.bearerEnv = some varName) :
    openWithLiftM (m := Except ε) (base := Id) (fun _ => none) tr mk prof =
      .ok (.error (.unsetEnv varName)) := by
  have hnone : (fun (_ : String) => liftM (m := Id) (n := Except ε) (none : Id (Option String))) =
      (fun _ => pure none) := by
    funext _; rfl
  rw [openWithLiftM, openWithTransportM, hnone]
  exact openWithM_some_unset _ prof cfg varName h hb

theorem openWithLiftM_some_ok {ε : Type} {H : Type} [ToString ε]
    (tr : TransportM (Except ε))
    (mk : Cfg → (List TelemetryEvent.Event → Except ε (Except String Unit)) → H)
    (prof : Json) (cfg : Cfg) (varName tok : String)
    (h : Cfg.ofProfile prof = .ok (some cfg)) (hb : cfg.bearerEnv = some varName)
    (ht : tok.isEmpty = false) :
    openWithLiftM (m := Except ε) (base := Id) (fun _ => some tok) tr mk prof =
      .ok (.ok (some (mk cfg (exportBatchWithM tr cfg (some tok))))) := by
  have hsome : (fun (_ : String) => liftM (m := Id) (n := Except ε) (some tok : Id (Option String))) =
      (fun _ => pure (some tok)) := by
    funext _; rfl
  rw [openWithLiftM, openWithTransportM, hsome]
  exact openWithM_some_ok _ prof cfg varName tok h hb ht

-- Non-vacuity witnesses for `postReqM`, `exportBatchWithM`, and `openWithTransportM`
example : postReqM (m := Except String) (fun _ _ _ _ _ _ => .ok "")
    ⟨"http://127.0.0.1:4318/v1/logs", "", "{}", 5000⟩ = .ok (.ok ()) :=
  postReqM_ok _ _ "" rfl

example : postReqM (m := Except String) (fun _ _ _ _ _ _ => .error "conn refused")
    ⟨"http://127.0.0.1:4318/v1/logs", "", "{}", 5000⟩ = .ok (.error "conn refused") :=
  postReqM_err _ _ "conn refused" rfl

example : exportBatchWithM (m := Except String) (fun _ _ _ _ _ _ => .ok "")
    ⟨"http://127.0.0.1:4318", "lung-worker", none, 5000⟩ none
    [⟨TelemetryEvent.env0, .enqueued⟩] = .ok (.ok ()) :=
  exportBatchWithM_nonempty_ok _ _ none ⟨TelemetryEvent.env0, .enqueued⟩ [] "" rfl

example : exportBatchWithM (m := Except String) (fun _ _ _ _ _ _ => .error "503")
    ⟨"http://127.0.0.1:4318", "lung-worker", none, 5000⟩ none
    [⟨TelemetryEvent.env0, .enqueued⟩] = .ok (.error "503") :=
  exportBatchWithM_nonempty_err _ _ none ⟨TelemetryEvent.env0, .enqueued⟩ [] "503" rfl

example : openWithTransportM (m := Except String) (fun _ => pure none)
    (fun _ _ _ _ _ _ => .ok "") (fun cfg _ => cfg) (Json.mkObj []) = .ok (.ok none) := rfl

example : openWithLiftM (m := Except String) (base := Id) (fun _ => none)
    (fun _ _ _ _ _ _ => .ok "") (fun cfg _ => cfg) (Json.mkObj []) = .ok (.ok none) := rfl

example : openWithLiftM (m := Except String) (base := Id) (fun _ => none)
    (fun _ _ _ _ _ _ => .ok "") (fun cfg _ => cfg) sampleProf =
    .ok (.error (.unsetEnv "OTLP_BEARER_TOKEN")) :=
  openWithLiftM_some_unset _ _ sampleProf _ "OTLP_BEARER_TOKEN" rfl rfl

example : openWithLiftM (m := Except String) (base := Id) (fun _ => some "tok-1")
    (fun _ _ _ _ _ _ => .ok "") (fun cfg _ => cfg) sampleProf =
    .ok (.ok (some ⟨"http://127.0.0.1:4318", "lung-worker", some "OTLP_BEARER_TOKEN", 10000⟩)) :=
  openWithLiftM_some_ok _ _ sampleProf _ "OTLP_BEARER_TOKEN" "tok-1" rfl rfl rfl

/-! ## Concrete `IO` sink handle & wrappers (`Handle`, `ioMkHandle`, `ioOpenWith`, `ioOpen?`) -/

/-- OTLP HTTP/TLS sink handle: `exportBatch` posts a non-empty batch to `<endpoint>/v1/logs` and returns `.ok ()` on HTTP 2xx or `.error rawSubstrateTag` on failure (never throws). -/
structure Handle where
  cfg : Cfg
  exportBatch : List TelemetryEvent.Event → IO (Except String Unit)

/-- Build the batch-export boundary over `tr` with an already-resolved optional bearer token. -/
def ioMkHandle (tr : TransportM IO) (cfg : Cfg) (bearer : Option String) : Handle :=
  ⟨cfg, exportBatchWithM tr cfg bearer⟩

/-- Open the OTLP sink from a host profile JSON: returns `.ok none` when `telemetry` or `telemetry.otlp` is absent/`false` (feature off by default), `.ok (some handle)` when configured (and any named `bearer_env` is set), or `.error refusal` (never containing a secret value). -/
def ioOpenWith (tr : TransportM IO) (prof : Json) : IO (Except Refusal (Option Handle)) :=
  openWithLiftM IO.getEnv tr Handle.mk prof

/-- Open the OTLP sink over an injected `httpTransport` on the real HTTP/TLS substrate. -/
def ioOpen? (httpTransport : TransportM IO) (prof : Json) : IO (Except Refusal (Option Handle)) :=
  ioOpenWith httpTransport prof

theorem ioMkHandle_eq (tr : TransportM IO) (cfg : Cfg) (bearer : Option String) :
    ioMkHandle tr cfg bearer = ⟨cfg, exportBatchWithM tr cfg bearer⟩ := rfl

theorem ioMkHandle_cfg (tr : TransportM IO) (cfg : Cfg) (bearer : Option String) :
    (ioMkHandle tr cfg bearer).cfg = cfg := rfl

theorem ioMkHandle_exportBatch (tr : TransportM IO) (cfg : Cfg) (bearer : Option String) :
    (ioMkHandle tr cfg bearer).exportBatch = exportBatchWithM tr cfg bearer := rfl

theorem ioOpenWith_eq (tr : TransportM IO) (prof : Json) :
    ioOpenWith tr prof = openWithLiftM IO.getEnv tr Handle.mk prof := rfl

theorem ioOpenWith_absent (tr : TransportM IO) :
    ioOpenWith tr (Json.mkObj []) =
      (do
        let x ← (pure (Except.ok none) : IO (Except Refusal (Option (Cfg × Option String))))
        match x with
        | .error r => pure (.error r)
        | .ok none => pure (.ok none)
        | .ok (some (cfg, bearer)) => pure (.ok (some (Handle.mk cfg (exportBatchWithM tr cfg bearer))))) := rfl

theorem ioOpenWith_ofProfile_err (tr : TransportM IO) (prof : Json) (r : Refusal)
    (h : Cfg.ofProfile prof = .error r) :
    ioOpenWith tr prof =
      (do
        let x ← (pure (Except.error r) : IO (Except Refusal (Option (Cfg × Option String))))
        match x with
        | .error r => pure (.error r)
        | .ok none => pure (.ok none)
        | .ok (some (cfg, bearer)) => pure (.ok (some (Handle.mk cfg (exportBatchWithM tr cfg bearer))))) := by
  simp [ioOpenWith, openWithLiftM, openWithTransportM, openWithM, openPlanM, h]

theorem ioOpen?_eq (httpTransport : TransportM IO) (prof : Json) :
    ioOpen? httpTransport prof = ioOpenWith httpTransport prof := rfl

theorem ioOpen?_absent (httpTransport : TransportM IO) :
    ioOpen? httpTransport (Json.mkObj []) = ioOpenWith httpTransport (Json.mkObj []) := rfl

theorem ioOpen?_ofProfile_err (httpTransport : TransportM IO) (prof : Json) (r : Refusal)
    (h : Cfg.ofProfile prof = .error r) :
    ioOpen? httpTransport prof =
      (do
        let x ← (pure (Except.error r) : IO (Except Refusal (Option (Cfg × Option String))))
        match x with
        | .error r => pure (.error r)
        | .ok none => pure (.ok none)
        | .ok (some (cfg, bearer)) => pure (.ok (some (Handle.mk cfg (exportBatchWithM httpTransport cfg bearer))))) :=
  ioOpenWith_ofProfile_err httpTransport prof r h

-- Non-vacuity witnesses for `ioMkHandle`, `ioOpenWith`, and `ioOpen?`
example (tr : TransportM IO) (cfg : Cfg) :
    (ioMkHandle tr cfg none).cfg = cfg ∧
    ioOpenWith tr (Json.mkObj []) = openWithLiftM IO.getEnv tr Handle.mk (Json.mkObj []) ∧
    ioOpenWith tr (Json.mkObj [("telemetry", Json.bool true)]) =
      (do
        let x ← (pure (Except.error (.badValue "telemetry")) : IO (Except Refusal (Option (Cfg × Option String))))
        match x with
        | .error r => pure (.error r)
        | .ok none => pure (.ok none)
        | .ok (some (cfg, bearer)) => pure (.ok (some (Handle.mk cfg (exportBatchWithM tr cfg bearer))))) ∧
    ioOpen? tr (Json.mkObj []) = ioOpenWith tr (Json.mkObj []) :=
  ⟨ioMkHandle_cfg tr cfg none, ioOpenWith_eq tr (Json.mkObj []),
   ioOpenWith_ofProfile_err tr _ (.badValue "telemetry") rfl,
   ioOpen?_absent tr⟩

-- Non-vacuity witnesses for `exportBatchM`
private def sampleCfg : Cfg := ⟨"http://127.0.0.1:4318", "lung-worker", none, 5000⟩
example : exportBatchM (m := Id) (fun _ => .error "down") sampleCfg none [] = .ok () := rfl
example : exportBatchM (m := Id) (fun _ => .error "down") sampleCfg none [⟨TelemetryEvent.env0, .enqueued⟩] = .error "down" := rfl
example : exportBatchM (m := Id) (fun _ => .ok ()) sampleCfg none [⟨TelemetryEvent.env0, .enqueued⟩] = .ok () := rfl

-- Non-vacuity witnesses across event kinds.
private def sampleEvents : List TelemetryEvent.Event :=
  [ ⟨TelemetryEvent.env0, .enqueued⟩
  , ⟨{ TelemetryEvent.env0 with seq := 2 }, .modelCall "deepseek-v4" 100 50 25 (some "1500000") 320⟩
  , ⟨{ TelemetryEvent.env0 with seq := 3 }, .infraFailure (.exited (-9))⟩
  , ⟨{ TelemetryEvent.env0 with seq := 4 }, .memoryCall .recall "b0" .unavailable (some .timeout) .none 0 0 30000 none⟩
  ]

#guard (buildLogRecords sampleEvents).length == 4
#guard (match (exportLogsJson "lung-worker" sampleEvents).getObjVal? "resourceLogs" with
  | .ok (.arr a) => a.size == 1
  | _ => false) == true

end LungSpec.TelemetryOtlp
