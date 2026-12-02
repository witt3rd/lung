import LeanJson.Compat
import LungSpec.Deployment

/-! # `Lung.DeploymentPort`: thin deployment config loader & validator over `LungSpec.Deployment` (I-15 S1, **unwired**)

Thin I/O boundary over `LungSpec.Deployment` for loading and validating typed port-to-adapter
deployments and verifying that all referenced secret names resolve via an operator `SecretResolver`:
* **Fail-closed JSON decode & spec validation**: `parseAndValidate` and `loadDeployment` parse JSON
  and run `LungSpec.Deployment.decode` + `LungSpec.Deployment.validate` against an `Adapter`
  registry, refusing missing required ports, double bindings, unknown ports, unknown or mismatched
  adapters, missing/undeclared/duplicate config keys, and any `plain` value under a secret key.
* **Registry decode (`decodeRegistry` / `loadRegistry`)**: decodes an `Adapter` registry from JSON
  so deployments and registries are pure operator data.
* **Secret reference verification (`checkSecretRefs`)**: checks that every name in
  `LungSpec.Deployment.secretNames` resolves through an injectable `SecretResolver` seam without
  ever embedding or returning literal secret values.
* **`selfTest`**: offline conformance suite (auto-registered in `lung-check`).

Unwired (`Lung.lean` and `CoreMain.lean` do not import this module yet; wiring follows in a later
slice per decision 0081). Generic: no machine, network address, project, forge, or person is named. -/

namespace Lung.DeploymentPort

open LeanJson.Compat
open LungSpec.Deployment

/-- Typed boundary error for deployment loading, validation, and secret-ref verification. -/
inductive Error where
  | io (msg : String)
  | jsonParse (msg : String)
  | refusal (r : Refusal)
  deriving DecidableEq, Repr

/-- Human-readable message for a `LungSpec.Deployment.Refusal`. -/
def refusalMessage : Refusal → String
  | .missing field => s!"missing required field: {field}"
  | .wrongType field => s!"wrong type for field: {field}"
  | .unknownPort name => s!"unknown port: {name}"
  | .doubleBinding p => s!"port bound more than once: {p.name}"
  | .missingPort p => s!"missing required port: {p.name}"
  | .unknownAdapter p a => s!"unknown adapter `{a}` for port `{p.name}`"
  | .adapterForOtherPort a p => s!"adapter `{a}` is not for port `{p.name}`"
  | .missingKey p k => s!"missing config key `{k}` for port `{p.name}`"
  | .plainSecret p k => s!"plain value forbidden for secret key `{k}` on port `{p.name}`"
  | .undeclaredKey p k => s!"undeclared config key `{k}` for port `{p.name}`"
  | .duplicateKey p k => s!"duplicate config key `{k}` for port `{p.name}`"

/-- Human-readable message for `Lung.DeploymentPort.Error`. -/
def Error.message : Error → String
  | .io msg => s!"io error: {msg}"
  | .jsonParse msg => s!"json parse error: {msg}"
  | .refusal r => refusalMessage r

/-- Injectable file-reader seam (`path -> IO (Except Error String)`). -/
abbrev FileReader := System.FilePath → IO (Except Error String)

/-- Default file reader backed by `IO.FS.readFile`. -/
def ioFileReader : FileReader := fun path => do
  try
    let txt ← IO.FS.readFile path
    pure (.ok txt)
  catch e =>
    pure (.error (.io (toString e)))

/-- Injectable secret-reference resolver (`name -> IO (Except String String)`). -/
abbrev SecretResolver := String → IO (Except String String)

/-- Default secret resolver reading the named environment variable, failing closed if unset or empty. -/
def envSecretResolver : SecretResolver := fun name => do
  if name.trimAscii.toString.isEmpty then
    pure (.error "empty secret reference")
  else
    match ← IO.getEnv name with
    | none => pure (.error s!"unset secret reference: {name}")
    | some v =>
      if v.trimAscii.toString.isEmpty then
        pure (.error s!"empty secret reference: {name}")
      else
        pure (.ok v)

private def decodeConfigKey (j : Json) : Except Error ConfigKey := do
  let name ← match j.getObjValAs? String "name" with
    | .ok s => .ok s
    | .error _ => .error (.refusal (.missing "keys[].name"))
  let secret ← match j.getObjValAs? Bool "secret" with
    | .ok b => .ok b
    | .error _ => .error (.refusal (.wrongType "keys[].secret"))
  pure { name, secret }

private def decodeAdapter (j : Json) : Except Error Adapter := do
  let id ← match j.getObjValAs? String "id" with
    | .ok s => .ok s
    | .error _ => .error (.refusal (.missing "adapter.id"))
  let portName ← match j.getObjValAs? String "port" with
    | .ok s => .ok s
    | .error _ => .error (.refusal (.missing "adapter.port"))
  let port ← match Port.ofName portName with
    | some p => .ok p
    | none => .error (.refusal (.unknownPort portName))
  let contract := (j.getObjValAs? Nat "contract").toOption.getD 1
  let keys ← match j.getObjVal? "keys" with
    | .error _ => .ok []
    | .ok kj =>
      match kj.getArr? with
      | .error _ => .error (.refusal (.wrongType "adapter.keys"))
      | .ok arr => arr.toList.mapM decodeConfigKey
  pure { id, port, contract, keys }

/-- Decode an `Adapter` registry from a JSON array. -/
def decodeRegistry (j : Json) : Except Error (List Adapter) := do
  match j.getArr? with
  | .error _ => .error (.refusal (.wrongType "registry"))
  | .ok arr => arr.toList.mapM decodeAdapter

/-- Parse and decode a `Deployment` from raw JSON text, then validate it against `reg`. -/
def parseAndValidate (reg : List Adapter) (raw : String) : Except Error Deployment := do
  let j ← match Json.parse raw with
    | .ok j => .ok j
    | .error e => .error (.jsonParse e)
  let dep ← match LungSpec.Deployment.decode j with
    | .ok d => .ok d
    | .error r => .error (.refusal r)
  match LungSpec.Deployment.validate reg dep with
  | .ok () => .ok dep
  | .error r => .error (.refusal r)

/-- Load and decode an `Adapter` registry from a JSON file using `reader`. -/
def loadRegistryWith (reader : FileReader) (path : System.FilePath) : IO (Except Error (List Adapter)) := do
  match ← reader path with
  | .error e => pure (.error e)
  | .ok raw =>
    match Json.parse raw with
    | .error e => pure (.error (.jsonParse e))
    | .ok j => pure (decodeRegistry j)

/-- Load and decode an `Adapter` registry from `path` on disk. -/
def loadRegistry (path : System.FilePath) : IO (Except Error (List Adapter)) :=
  loadRegistryWith ioFileReader path

/-- Load, decode, and validate a `Deployment` from `path` using `reader`. -/
def loadDeploymentWith (reader : FileReader) (reg : List Adapter) (path : System.FilePath) :
    IO (Except Error Deployment) := do
  match ← reader path with
  | .error e => pure (.error e)
  | .ok raw => pure (parseAndValidate reg raw)

/-- Load, decode, and validate a `Deployment` from `path` on disk. -/
def loadDeployment (reg : List Adapter) (path : System.FilePath) : IO (Except Error Deployment) :=
  loadDeploymentWith ioFileReader reg path

/-- Verify that every secret name in `LungSpec.Deployment.secretNames d` resolves via `resolve`,
returning the verified secret names without exposing any secret values. -/
def checkSecretRefs (resolve : SecretResolver) (d : Deployment) : IO (Except Error (List String)) := do
  let names := secretNames d
  for name in names do
    match ← resolve name with
    | .error msg => return .error (.io s!"secret `{name}` unavailable: {msg}")
    | .ok v =>
      if v.trimAscii.toString.isEmpty then
        return .error (.io s!"secret `{name}` resolved to empty value")
  pure (.ok names)

/-- Look up the validated binding for `p` in `d`. -/
def bindingFor (d : Deployment) (p : Port) : Option Binding :=
  d.bindings.find? (fun b => decide (b.port = p))

private def mkBindingJson (port adapter : String) (cfg : List (String × Json) := []) : Json :=
  if cfg.isEmpty then
    Json.mkObj [("port", Json.str port), ("adapter", Json.str adapter)]
  else
    Json.mkObj [("port", Json.str port), ("adapter", Json.str adapter), ("config", Json.mkObj cfg)]

private def hasSub (s sub : String) : Bool := (s.splitOn sub).length > 1

/-- Offline conformance suite for `Lung.DeploymentPort`. -/
def selfTest : IO UInt32 := do
  let badR ← IO.mkRef (0 : Nat)
  let note (m : String) : IO Unit := do
    IO.eprintln s!"[deployment-port] {m}"
    badR.modify (· + 1)

  -- 1. Decode an adapter registry from JSON
  let regJson := Json.arr ((Port.all.map fun p =>
    Json.mkObj [("id", Json.str ("local-" ++ p.name)), ("port", Json.str p.name), ("contract", Json.num 1), ("keys", Json.arr #[])]) ++
    [ Json.mkObj [ ("id", Json.str "keyed-model"), ("port", Json.str "model"), ("contract", Json.num 1)
                 , ("keys", Json.arr #[ Json.mkObj [("name", Json.str "endpoint"), ("secret", Json.bool false)]
                                      , Json.mkObj [("name", Json.str "api_key"), ("secret", Json.bool true)] ]) ]
    , Json.mkObj [ ("id", Json.str "file-queue"), ("port", Json.str "queue"), ("contract", Json.num 1)
                 , ("keys", Json.arr #[ Json.mkObj [("name", Json.str "path"), ("secret", Json.bool false)] ]) ] ]).toArray

  let reg ← match decodeRegistry regJson with
    | .ok r => pure r
    | .error e => note s!"decodeRegistry failed: {e.message}"; pure []

  -- 2. Valid 12-required-port deployment JSON with secretRef passes parseAndValidate and checkSecretRefs
  let otherBindings := (required.filter (fun p => p != .queue && p != .model)).map fun p =>
    mkBindingJson p.name ("local-" ++ p.name)
  let validBindings :=
    [ mkBindingJson "queue" "file-queue" [("path", Json.str "/var/tmp/q")]
    , mkBindingJson "model" "keyed-model" [("endpoint", Json.str "http://localhost:8080"), ("api_key", Json.mkObj [("secret", Json.str "MODEL_KEY")])] ] ++
    otherBindings
  let validJson := (Json.mkObj [("id", Json.str "cloud-worker"), ("bindings", Json.arr validBindings.toArray)]).compress

  let mockReader : FileReader := fun path =>
    if path.toString == "valid.json" then pure (.ok validJson)
    else pure (.error (.io s!"not found: {path}"))

  match ← loadDeploymentWith mockReader reg "valid.json" with
  | .error e => note s!"valid loadDeploymentWith failed: {e.message}"
  | .ok dep =>
    unless dep.id == "cloud-worker" && secretNames dep == ["MODEL_KEY"] do
      note s!"unexpected dep id/secrets: {dep.id} {repr (secretNames dep)}"
    match bindingFor dep .model with
    | some b => unless b.adapter == "keyed-model" do note s!"unexpected model adapter: {b.adapter}"
    | none => note "missing model binding"
    let okResolve : SecretResolver := fun n =>
      if n == "MODEL_KEY" then pure (.ok "secret-val-never-logged") else pure (.error "unset")
    match ← checkSecretRefs okResolve dep with
    | .ok names => unless names == ["MODEL_KEY"] do note s!"unexpected verified names: {repr names}"
    | .error e => note s!"checkSecretRefs failed on valid secret: {e.message}"
    let failResolve : SecretResolver := fun _ => pure (.error "unset")
    match ← checkSecretRefs failResolve dep with
    | .error (.io msg) =>
      if hasSub msg "secret-val-never-logged" then note "secret value leaked"
      unless hasSub msg "MODEL_KEY" do note s!"missing secret name in error: {msg}"
    | other => note s!"expected .io error on missing secret, got {repr other}"

  -- 3. Plain secret under a declared secret key is refused
  let plainSecretJson := (Json.mkObj [ ("id", Json.str "bad-secret"), ("bindings", Json.arr
    ([ mkBindingJson "queue" "file-queue" [("path", Json.str "/q")]
     , mkBindingJson "model" "keyed-model" [("endpoint", Json.str "http://localhost:8080"), ("api_key", Json.str "literal-placeholder")] ] ++ otherBindings).toArray) ]).compress
  match parseAndValidate reg plainSecretJson with
  | .error (.refusal (.plainSecret .model "api_key")) => pure ()
  | other => note s!"expected plainSecret refusal, got {repr (other.map (·.id))}"

  -- 4. Missing required port, double binding, unknown port, unknown adapter, adapter for other port
  let missingPortJson := (Json.mkObj [ ("id", Json.str "missing-port"), ("bindings", Json.arr
    ([ mkBindingJson "queue" "file-queue" [("path", Json.str "/q")]
     , mkBindingJson "model" "keyed-model" [("endpoint", Json.str "e"), ("api_key", Json.mkObj [("secret", Json.str "K")])] ] ++
     (otherBindings.filter fun j => (j.getObjValAs? String "port").toOption != some "alert")).toArray) ]).compress
  match parseAndValidate reg missingPortJson with
  | .error (.refusal (.missingPort .alert)) => pure ()
  | other => note s!"expected missingPort .alert, got {repr (other.map (·.id))}"

  let doubleJson := (Json.mkObj [ ("id", Json.str "double"), ("bindings", Json.arr
    (validBindings ++ [mkBindingJson "state" "local-state"]).toArray) ]).compress
  match parseAndValidate reg doubleJson with
  | .error (.refusal (.doubleBinding .state)) => pure ()
  | other => note s!"expected doubleBinding .state, got {repr (other.map (·.id))}"

  let unknownPortJson := (Json.mkObj [ ("id", Json.str "bad-port"), ("bindings", Json.arr
    #[ mkBindingJson "bogus" "local-state" ]) ]).compress
  match parseAndValidate reg unknownPortJson with
  | .error (.refusal (.unknownPort "bogus")) => pure ()
  | other => note s!"expected unknownPort bogus, got {repr (other.map (·.id))}"

  let unknownAdapterJson := (Json.mkObj [ ("id", Json.str "bad-adapter"), ("bindings", Json.arr
    ([ mkBindingJson "queue" "no-such-adapter" [("path", Json.str "/q")]
     , mkBindingJson "model" "keyed-model" [("endpoint", Json.str "e"), ("api_key", Json.mkObj [("secret", Json.str "K")])] ] ++ otherBindings).toArray) ]).compress
  match parseAndValidate reg unknownAdapterJson with
  | .error (.refusal (.unknownAdapter .queue "no-such-adapter")) => pure ()
  | other => note s!"expected unknownAdapter, got {repr (other.map (·.id))}"

  let wrongPortAdapterJson := (Json.mkObj [ ("id", Json.str "wrong-port-adapter"), ("bindings", Json.arr
    ([ mkBindingJson "queue" "local-state"
     , mkBindingJson "model" "keyed-model" [("endpoint", Json.str "e"), ("api_key", Json.mkObj [("secret", Json.str "K")])] ] ++ otherBindings).toArray) ]).compress
  match parseAndValidate reg wrongPortAdapterJson with
  | .error (.refusal (.adapterForOtherPort "local-state" .queue)) => pure ()
  | other => note s!"expected adapterForOtherPort, got {repr (other.map (·.id))}"

  -- 5. Invalid JSON and missing file fail closed without throwing
  match parseAndValidate reg "{not json" with
  | .error (.jsonParse _) => pure ()
  | other => note s!"expected jsonParse error, got {repr (other.map (·.id))}"

  match ← loadDeploymentWith mockReader reg "missing.json" with
  | .error (.io _) => pure ()
  | other => note s!"expected io error on missing file, got {repr (other.map (·.id))}"

  let bad ← badR.get
  if bad == 0 then IO.println "deployment-port conformance: ok"; return 0 else return 1

end Lung.DeploymentPort
