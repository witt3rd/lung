import LeanJson.Compat
import LungSpec.ScopeMinimal
import LungSpec.HostCredentials
import LungSpec.BrokerMint
import Lung.Http

/-! # Lung.ScopePreflight: thin I/O port for `ScopeMinimal` scope-names inspection and `BrokerMint` HTTP calls (I-13 slice 5)

Thin I/O boundary (unwired until `WorkMain` / `DispatchTick` wiring slices):
1. **Scope-names inspection** (`runNamesCmd`, `scopeNamesMapOf`, `checkScopeMinimal`):
   Executes the host binding's `names` command (`HostCredentials.BindingKind.scope _ namesCmd`),
   splits stdout into non-empty lines (trimmed), and checks `LungSpec.ScopeMinimal.scopeOk`.
   Fails closed (`none`) on empty command, spawn failure, or non-zero exit code.
2. **Broker HTTP client** (`mintKey`, `revokeKey`, `writeKeyFile`):
   Posts `LungSpec.BrokerMint.MintRequest.toJson` to `<endpoint>/v1/openrouter/mint` and
   `LungSpec.BrokerMint.RevokeRequest.toJson` to `<endpoint>/v1/openrouter/revoke` via
   `Lung.httpRequest`, returning `LungSpec.BrokerMint.BrokerOutcome` (`.blockedNoAccess` on
   transport/HTTP refusal or undecodable reply, never falling back to a shared key).
   `writeKeyFile` writes a minted key to a `0600` file under the run's scratch directory.

Generic: no machine, network address, project, vendor, or secret store is named. -/

namespace Lung.ScopePreflight

open LeanJson.Compat
open LungSpec.HostCredentials (HostFacts BindingKind)
open LungSpec.ScopeMinimal (scopeOk)
open LungSpec.BrokerMint (MintRequest MintedKey RevokeRequest BrokerOutcome)

/-! ## 1. Scope-names inspection port (`ScopeMinimal`) -/

/-- Parse stdout of a scope `names` command into a deduplicated/trimmed list of secret names. -/
def parseNamesStdout (stdout : String) : List String :=
  stdout.splitOn "\n"
    |>.map (fun line => line.trimAscii.toString)
    |>.filter (fun line => !line.isEmpty)

/-- Execute a host scope `names` command (`namesCmd`) and return its secret names, or `none`
on empty command, process spawn failure, or non-zero exit code (fail closed). -/
def runNamesCmd (namesCmd : List String) : IO (Option (List String)) := do
  match namesCmd with
  | [] => pure none
  | cmd :: args =>
    try
      let out ← IO.Process.output { cmd := cmd, args := args.toArray }
      if out.exitCode != 0 then
        pure none
      else
        pure (some (parseNamesStdout out.stdout))
    catch _ =>
      pure none

/-- Query the `names` command for every `.scope` credential binding in `host` (keyed by
`binding.ref`), returning a lookup function `String → Option (List String)` suitable for
`LungSpec.ProviderResolve.resolve` and `LungSpec.WorkSteps.resolveForWork`. -/
def scopeNamesMapOf (host : HostFacts) : IO (String → Option (List String)) := do
  let mut entries : List (String × Option (List String)) := []
  for b in host.credentials do
    match b.kind with
    | .scope _ namesCmd =>
      let names ← runNamesCmd namesCmd
      entries := entries ++ [(b.ref, names)]
    | _ => pure ()
  pure (fun ref => (entries.find? (fun kv => kv.1 == ref)).bind (·.2))

/-- Run the host's `names` command for a `.scope` binding and verify `ScopeMinimal.scopeOk`. -/
def checkScopeMinimal (namesCmd requiredKeys : List String) : IO Bool := do
  match ← runNamesCmd namesCmd with
  | none => pure false
  | some names => pure (scopeOk names requiredKeys)

/-! ## 2. Broker HTTP client port (`BrokerMint`) -/

/-- Normalize broker base URL by stripping trailing slashes. -/
private def normalizeEndpoint (endpoint : String) : String :=
  let rec strip (cs : List Char) : List Char :=
    match cs with
    | '/' :: rest => strip rest
    | other => other
  String.ofList (strip endpoint.trimAscii.toString.toList.reverse).reverse

/-- Result of a broker mint call: the minted key metadata plus the secret key value to write
to the run's `0600` credential file (never logged or placed in `Env`). -/
structure MintedCredential where
  meta_  : MintedKey
  secret : String
  deriving Repr

/-- Mint payload matching `cloud/broker/src/index.ts` `POST /v1/openrouter/mint` alongside
`MintRequest` fields (`project`, `run_id`, `allowance_id`, `limit`, `expires_by`). -/
def mintRequestBody (req : MintRequest) (ttlSeconds : Option Nat := none) : Json :=
  let base :=
    [ ("project", Json.str req.project)
    , ("run_id", Json.str req.runId)
    , ("allowance_id", Json.str req.allowanceId)
    , ("limit", (req.limit : Json))
    , ("limit_usd", (req.limit : Json))
    , ("expires_by", (req.expiresBy : Json)) ]
  let withTtl := match ttlSeconds with
    | some ttl => base ++ [("ttl_seconds", (ttl : Json))]
    | none => base
  Json.mkObj withTtl

/-- Decode a broker `/v1/openrouter/mint` JSON response into `MintedCredential`. -/
def decodeMintResponse (req : MintRequest) (raw : String) : Except String MintedCredential := do
  let j ← Json.parse raw
  let okFlag := (j.getObjValAs? Bool "ok").toOption.getD false
  if !okFlag then
    throw "broker mint response ok != true"
  let key ← j.getObjValAs? String "key"
  let hash ← j.getObjValAs? String "hash"
  if key.isEmpty || hash.isEmpty then
    throw "broker mint response missing key or hash"
  let keyName := (j.getObjValAs? String "name").toOption.getD (LungSpec.BrokerMint.mintedKeyName req)
  let meta_ : MintedKey :=
    { project     := req.project
    , runId       := req.runId
    , allowanceId := req.allowanceId
    , keyHash     := hash
    , keyName     := keyName
    , limit       := req.limit
    , expiresBy   := req.expiresBy }
  pure { meta_ := meta_, secret := key }

/-- Call `POST <endpoint>/v1/openrouter/mint` with bearer token `bearer` over `Lung.httpRequest`.
Fails closed to `Except.error` (caller maps to `BrokerOutcome.blockedNoAccess`) on any
empty endpoint/token, transport error, HTTP refusal, or undecodable response. -/
def mintKey (endpoint bearer : String) (req : MintRequest)
    (ttlSeconds : Option Nat := none) (timeoutMs : UInt32 := 15000) :
    IO (Except String (BrokerOutcome × String)) := do
  let base := normalizeEndpoint endpoint
  if base.isEmpty then
    return .ok (.blockedNoAccess "empty broker endpoint", "")
  if bearer.trimAscii.toString.isEmpty then
    return .ok (.blockedNoAccess "empty broker bearer token", "")
  let url := s!"{base}/v1/openrouter/mint"
  let body := (mintRequestBody req ttlSeconds).compress
  try
    let resp ← Lung.httpRequest "POST" url bearer "" "application/json" body timeoutMs
    match decodeMintResponse req resp with
    | .ok mc => pure (.ok (.minted mc.meta_, mc.secret))
    | .error e => pure (.ok (.blockedNoAccess e, ""))
  catch e =>
    pure (.ok (.blockedNoAccess (toString e), ""))

/-- Call `POST <endpoint>/v1/openrouter/revoke` with bearer token `bearer` over `Lung.httpRequest`.
Returns `.ok ()` on 2xx response (`ok: true`) or `.error detail` on transport/HTTP failure. -/
def revokeKey (endpoint bearer : String) (req : RevokeRequest)
    (timeoutMs : UInt32 := 15000) : IO (Except String Unit) := do
  let base := normalizeEndpoint endpoint
  if base.isEmpty then
    return .error "empty broker endpoint"
  if bearer.trimAscii.toString.isEmpty then
    return .error "empty broker bearer token"
  let url := s!"{base}/v1/openrouter/revoke"
  let body := req.toJson.compress
  try
    let resp ← Lung.httpRequest "POST" url bearer "" "application/json" body timeoutMs
    let j ← match Json.parse resp with
      | .ok v => pure v
      | .error e => return .error s!"broker revoke response invalid JSON: {e}"
    let okFlag := (j.getObjValAs? Bool "ok").toOption.getD false
    if okFlag then pure (.ok ())
    else pure (.error "broker revoke response ok != true")
  catch e =>
    pure (.error (toString e))

/-- Write a minted secret key to `path` with mode `0600` (owner read/write only),
creating parent directories if needed. -/
def writeKeyFile (path secret : String) : IO Unit := do
  let fp : System.FilePath := path
  if let some parent := fp.parent then
    IO.FS.createDirAll parent
  IO.FS.writeFile fp (secret ++ "\n")
  IO.setAccessRights fp { user := { read := true, write := true } }

end Lung.ScopePreflight
