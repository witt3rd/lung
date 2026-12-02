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
open LungSpec.HostCredentials (HostFacts)
open LungSpec.ScopeMinimal
  (scopeCommandsOf lookupScopeNames namesSpawnArgs? namesFromOutput scopeOkOpt
   keyFilePath keyFileParent? keyFileContents keyFileRights)
open LungSpec.BrokerMint (MintRequest MintedKey RevokeRequest BrokerOutcome)

/-! ## 1. Scope-names inspection port (`ScopeMinimal`) -/

/-- Execute a host scope `names` command (`namesCmd`) and return its secret names, or `none`
on empty command, process spawn failure, or non-zero exit code (fail closed). -/
def runNamesCmd (namesCmd : List String) : IO (Option (List String)) := do
  (namesSpawnArgs? namesCmd).bindM fun sa =>
    (namesFromOutput <$> IO.Process.output sa) <|> pure none

/-- Query the `names` command for every `.scope` credential binding in `host` (keyed by
`binding.ref`), returning a lookup function `String → Option (List String)` suitable for
`LungSpec.ProviderResolve.resolve` and `LungSpec.WorkSteps.resolveForWork`. -/
def scopeNamesMapOf (host : HostFacts) : IO (String → Option (List String)) := do
  let entries ← (scopeCommandsOf host).mapM fun (ref, namesCmd) => do
    pure (ref, ← runNamesCmd namesCmd)
  pure (lookupScopeNames entries)

/-- Run the host's `names` command for a `.scope` binding and verify `ScopeMinimal.scopeOk`. -/
def checkScopeMinimal (namesCmd requiredKeys : List String) : IO Bool := do
  pure (scopeOkOpt (← runNamesCmd namesCmd) requiredKeys)

/-! ## 2. Broker HTTP client port (`BrokerMint`) -/

/-- Call `POST <endpoint>/v1/openrouter/mint` with bearer token `bearer` over `Lung.httpRequest`.
Fails closed to `BrokerOutcome.blockedNoAccess` on any empty endpoint/token, transport error, HTTP refusal, or undecodable response. -/
def mintKey (endpoint bearer : String) (req : MintRequest)
    (ttlSeconds : Option Nat := none) (timeoutMs : UInt32 := 15000) :
    IO (Except String (MintedKey × String)) := do
  match LungSpec.BrokerMint.prepareMint endpoint bearer req ttlSeconds with
  | .error b => pure (LungSpec.BrokerMint.mintResult (b, ""))
  | .ok (url, body) =>
    try
      let resp ← Lung.httpRequest "POST" url bearer "" "application/json" body timeoutMs
      pure (LungSpec.BrokerMint.mintOutcomeOf resp req)
    catch e =>
      pure (.error (toString e))

/-- Call `POST <endpoint>/v1/openrouter/revoke` with bearer token `bearer` over `Lung.httpRequest`.
Returns `.ok ()` on 2xx response (`ok: true`) or `.error detail` on transport/HTTP failure. -/
def revokeKey (endpoint bearer : String) (req : RevokeRequest)
    (timeoutMs : UInt32 := 15000) : IO (Except String Unit) := do
  match LungSpec.BrokerMint.prepareRevoke endpoint bearer req with
  | .error e => pure (.error e)
  | .ok (url, body) =>
    try
      let resp ← Lung.httpRequest "POST" url bearer "" "application/json" body timeoutMs
      pure (LungSpec.BrokerMint.decodeRevokeOutcome resp)
    catch e =>
      pure (.error (toString e))

/-- Write a minted secret key to `path` with mode `0600` (owner read/write only),
creating parent directories if needed. -/
def writeKeyFile (path secret : String) : IO Unit := do
  (keyFileParent? path).forM IO.FS.createDirAll
  let fp := keyFilePath path
  IO.FS.writeFile fp (keyFileContents secret)
  IO.setAccessRights fp keyFileRights

end Lung.ScopePreflight
