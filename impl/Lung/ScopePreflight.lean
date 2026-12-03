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
2. **Broker HTTP client** (`mintKeyWith`/`mintKey`, `revokeKeyWith`/`revokeKey`, `writeKeyFile`):
   Posts `LungSpec.BrokerMint.MintRequest` to `<endpoint>/v1/openrouter/mint` and
   `LungSpec.BrokerMint.RevokeRequest.toJson` to `<endpoint>/v1/openrouter/revoke` via
   an injectable `Transport` seam (defaulting to `httpTransport` over `Lung.httpRequest`),
   failing closed on transport/HTTP refusal or undecodable reply (never falling back to a shared key).
   `writeKeyFile` writes a minted key to a `0600` file under the run's scratch directory.
3. **`selfTest`**: offline conformance suite over a mock `Transport` (auto-registered in `lung-check`).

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

/-- HTTP transport seam (`method -> url -> headers -> ctype -> body -> timeoutMs -> IO String`)
so offline conformance suites and live broker callers exercise the exact same boundary. -/
abbrev Transport := String → String → String → String → String → UInt32 → IO String

/-- The real HTTP/1.1 + TLS transport (`substrate/http.c`). -/
def httpTransport : Transport := fun method url headers ctype body timeoutMs =>
  Lung.httpRequest method url "" headers ctype body timeoutMs

/-- Call `POST <endpoint>/v1/openrouter/mint` with bearer token `bearer` over `tr`.
Fails closed on any empty endpoint/token, transport error, HTTP refusal, or undecodable response. -/
def mintKeyWith (tr : Transport) (endpoint bearer : String) (req : MintRequest)
    (ttlSeconds : Option Nat := none) (timeoutMs : UInt32 := 15000) :
    IO (Except String (MintedKey × String)) := do
  match LungSpec.BrokerMint.prepareMint endpoint bearer req ttlSeconds with
  | .error b => pure (LungSpec.BrokerMint.mintResult (b, ""))
  | .ok (url, body) =>
    try
      let resp ← tr "POST" url s!"Authorization: Bearer {bearer}" "application/json" body timeoutMs
      pure (LungSpec.BrokerMint.mintOutcomeOf resp req)
    catch e =>
      pure (.error (toString e))

/-- Call `POST <endpoint>/v1/openrouter/mint` with bearer token `bearer` over `Lung.httpRequest`.
Fails closed on any empty endpoint/token, transport error, HTTP refusal, or undecodable response. -/
def mintKey (endpoint bearer : String) (req : MintRequest)
    (ttlSeconds : Option Nat := none) (timeoutMs : UInt32 := 15000) :
    IO (Except String (MintedKey × String)) :=
  mintKeyWith httpTransport endpoint bearer req ttlSeconds timeoutMs

/-- Call `POST <endpoint>/v1/openrouter/revoke` with bearer token `bearer` over `tr`.
Returns `.ok ()` on 2xx response (`ok: true`) or `.error detail` on transport/HTTP failure. -/
def revokeKeyWith (tr : Transport) (endpoint bearer : String) (req : RevokeRequest)
    (timeoutMs : UInt32 := 15000) : IO (Except String Unit) := do
  match LungSpec.BrokerMint.prepareRevoke endpoint bearer req with
  | .error e => pure (.error e)
  | .ok (url, body) =>
    try
      let resp ← tr "POST" url s!"Authorization: Bearer {bearer}" "application/json" body timeoutMs
      pure (LungSpec.BrokerMint.decodeRevokeOutcome resp)
    catch e =>
      pure (.error (toString e))

/-- Call `POST <endpoint>/v1/openrouter/revoke` with bearer token `bearer` over `Lung.httpRequest`.
Returns `.ok ()` on 2xx response (`ok: true`) or `.error detail` on transport/HTTP failure. -/
def revokeKey (endpoint bearer : String) (req : RevokeRequest)
    (timeoutMs : UInt32 := 15000) : IO (Except String Unit) :=
  revokeKeyWith httpTransport endpoint bearer req timeoutMs

/-- Write a minted secret key to `path` with mode `0600` (owner read/write only),
creating parent directories if needed. -/
def writeKeyFile (path secret : String) : IO Unit := do
  (keyFileParent? path).forM IO.FS.createDirAll
  let fp := keyFilePath path
  IO.FS.writeFile fp (keyFileContents secret)
  IO.setAccessRights fp keyFileRights

private def hasSub (s sub : String) : Bool := (s.splitOn sub).length > 1

/-- Offline conformance suite for `Lung.ScopePreflight` over a mock HTTP `Transport`. -/
def selfTest : IO UInt32 := do
  let badR ← IO.mkRef (0 : Nat)
  let note (m : String) : IO Unit := do
    IO.eprintln s!"[scope-preflight] {m}"
    badR.modify (· + 1)

  let req : MintRequest :=
    { project := "proj-a"
    , runId := "run-1"
    , allowanceId := "allow-1"
    , unit := .money "USD"
    , limit := 500
    , expiresBy := 1700000000 }

  let callsR ← IO.mkRef (0 : Nat)
  let lastReqR ← IO.mkRef ("", "", "", "", "")
  let nextRespR ← IO.mkRef (Except.ok "{\"ok\":true,\"key\":\"minted-tok-1\",\"hash\":\"hash-99\"}" : Except String String)
  let mockTr : Transport := fun method url headers ctype body _tmo => do
    callsR.modify (· + 1)
    lastReqR.set (method, url, headers, ctype, body)
    match ← nextRespR.get with
    | .ok s => pure s
    | .error err => throw (IO.userError err)

  -- 1. Empty endpoint / bearer fail closed pre-flight without touching Transport
  for (ep, tok, label) in [("", "b", "empty endpoint"), ("   ", "b", "blank endpoint"),
      ("http://127.0.0.1:8787", "", "empty bearer"),
      ("http://127.0.0.1:8787", "   ", "blank bearer")] do
    match ← mintKeyWith mockTr ep tok req with
    | .error _ => pure ()
    | .ok r => note s!"mintKeyWith {label} expected error, got {repr r}"
    let revReq : RevokeRequest :=
      { project := "proj-a", runId := "run-1", keyHash := "hash-99", reason := .completed "landed" }
    match ← revokeKeyWith mockTr ep tok revReq with
    | .error _ => pure ()
    | .ok () => note s!"revokeKeyWith {label} expected error, got ok"

  unless (← callsR.get) == 0 do
    note s!"pre-flight refusals must not invoke Transport (calls={← callsR.get})"

  -- 2. Valid mintKeyWith hits POST <endpoint>/v1/openrouter/mint and decodes MintedKey + secret
  match ← mintKeyWith mockTr "http://127.0.0.1:8787/" "bearer-tok" req (some 120) with
  | .ok (mk, secret) =>
    unless secret == "minted-tok-1" && mk.keyHash == "hash-99" &&
        mk.keyName == "proj-a:run-1" && mk.project == "proj-a" &&
        mk.runId == "run-1" && mk.allowanceId == "allow-1" &&
        mk.limit == 500 && mk.expiresBy == 1700000000 do
      note s!"unexpected minted key: {repr mk}"
    let (m, u, h, ct, b) ← lastReqR.get
    unless m == "POST" && u == "http://127.0.0.1:8787/v1/openrouter/mint" do
      note s!"unexpected mint method/url: {m} {u}"
    unless h == "Authorization: Bearer bearer-tok" && ct == "application/json" do
      note s!"unexpected mint headers/ctype: {h} / {ct}"
    unless hasSub b "\"project\":\"proj-a\"" && hasSub b "\"run_id\":\"run-1\"" &&
        hasSub b "\"allowance_id\":\"allow-1\"" && hasSub b "\"limit\":500" &&
        hasSub b "\"ttl_seconds\":120" do
      note s!"unexpected mint JSON body: {b}"
  | .error e => note s!"valid mintKeyWith failed: {e}"

  -- 3. Transport failure, bad JSON, ok=false, and missing key/hash fail closed
  for (resp, label) in
      [ (Except.error "lung:http502:-1:upstream_unreachable", "transport error")
      , (Except.ok "not-json", "invalid json")
      , (Except.ok "{\"ok\":false}", "ok=false")
      , (Except.ok "{\"ok\":true,\"key\":\"\",\"hash\":\"h\"}", "empty key")
      , (Except.ok "{\"ok\":true,\"key\":\"minted-tok-1\",\"hash\":\"\"}", "empty hash") ] do
    nextRespR.set resp
    match ← mintKeyWith mockTr "http://127.0.0.1:8787" "bearer-tok" req with
    | .error _ => pure ()
    | .ok r => note s!"mintKeyWith {label} expected error, got {repr r}"

  -- 4. Valid revokeKeyWith hits POST <endpoint>/v1/openrouter/revoke and fails closed on refusal/error
  let revReq : RevokeRequest :=
    { project := "proj-a", runId := "run-1", keyHash := "hash-99", reason := .completed "landed" }
  nextRespR.set (.ok "{\"ok\":true}")
  match ← revokeKeyWith mockTr "http://127.0.0.1:8787/" "bearer-tok" revReq with
  | .ok () =>
    let (m, u, h, ct, b) ← lastReqR.get
    unless m == "POST" && u == "http://127.0.0.1:8787/v1/openrouter/revoke" do
      note s!"unexpected revoke method/url: {m} {u}"
    unless h == "Authorization: Bearer bearer-tok" && ct == "application/json" do
      note s!"unexpected revoke headers/ctype: {h} / {ct}"
    unless hasSub b "\"project\":\"proj-a\"" && hasSub b "\"run_id\":\"run-1\"" &&
        hasSub b "\"key_hash\":\"hash-99\"" do
      note s!"unexpected revoke JSON body: {b}"
  | .error e => note s!"valid revokeKeyWith failed: {e}"

  for (resp, label) in
      [ (Except.error "lung:http503:-1:unavailable", "transport error")
      , (Except.ok "not-json", "invalid json")
      , (Except.ok "{\"ok\":false}", "ok=false") ] do
    nextRespR.set resp
    match ← revokeKeyWith mockTr "http://127.0.0.1:8787" "bearer-tok" revReq with
    | .error _ => pure ()
    | .ok () => note s!"revokeKeyWith {label} expected error, got ok"

  -- 5. writeKeyFile writes keyFileContents and creates parent dir with 0600 rights
  let tmpDir ← IO.FS.createTempDir
  try
    let kf := tmpDir / "nested" / "broker.key"
    writeKeyFile kf.toString "minted-tok-1"
    let got ← IO.FS.readFile kf
    unless got == "minted-tok-1\n" do
      note s!"writeKeyFile contents mismatch: {repr got}"
  finally
    IO.FS.removeDirAll tmpDir

  -- 6. ScopeMinimal empty command fails closed
  unless (← runNamesCmd []).isNone do
    note "runNamesCmd [] expected none"
  if ← checkScopeMinimal [] ["OPENROUTER_API_KEY"] then
    note "checkScopeMinimal [] expected false"

  let bad ← badR.get
  if bad == 0 then IO.println "scope-preflight conformance: ok"; return 0 else return 1

end Lung.ScopePreflight
