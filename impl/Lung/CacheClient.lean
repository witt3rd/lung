import LungSpec.CachePort
import Lung.Http
import Lung.Durable
/-! # `Lung.CacheClient`: thin object-store HTTP I/O port over `LungSpec.CachePort` (I-15 S3)

Thin I/O boundary over `Lung.httpRequest` (`substrate/http.c`) implementing content-addressed
artifact caching (`LungSpec.CachePort`) against an HTTP object store (e.g. R2/S3-compatible store):
* **Addressing & validation**: validates `CacheKey.valid` (`!scope.isEmpty && !digest.val.isEmpty`)
  and rejects path-traversal components (`..` in `scope`, `/` or `..` in `digest.val`) with
  `.invalidKey` before any HTTP call.
* **Digest verification**: `digestBytes` computes lower-case hex SHA-256 via `VbmJournal.sha256`
  and `VbmJournal.hexOf` (matching `Lung.sha256Hex`). Both `get` and `put` verify the payload's
  digest against `key.digest`, failing closed with `.digestMismatch`.
* **Idempotent conditional PUT & read-only enforcement**: `put` enforces `cfg.readOnly`
  (`.unauthorized`), verifies the payload digest, sends `PUT` with `If-None-Match: *` and
  `X-Cache-Digest: <digest>`, and resolves HTTP 409/412 races to `.alreadyPresent` (if the stored
  object's digest matches) or `.digestMismatch`.
* **`get` & `existsKey`**: `get` maps HTTP 404 to `.ok none`, verifies SHA-256 on 200, and fails
  closed on transport/401/403/5xx errors; `existsKey` issues `GET` (since `substrate/http.c`
  supports `GET`, `POST`, `PUT`) and maps 200 to `.ok true` and 404 to `.ok false`.
* **`openWith` / `open?`**: resolves optional bearer token from `cfg.bearerEnv` (failing closed on
  unset/empty env var without embedding any secret in error messages).
* **`selfTest`**: offline conformance suite over a stateful mock `Transport` exercising
  `CachePort` (`read_after_put_stored`, `put_idempotent`, `put_refuses_digest_mismatch`,
  `tamper_refused`, `put_preserves_other_keys`, `fail_closed_unreachable`,
  `read_only_refuses_put`, 412 race resolution, invalid key refusal, and bearer auth discipline).

Unwired (`Lung.lean` does not import this module yet; wiring follows in a later slice per
decision 0081). Decides nothing: the key validity, error taxonomy, and port contract live in
`LungSpec.CachePort`. -/
namespace Lung.CacheClient

open LungSpec.CachePort

/-- Transport seam (`method -> url -> headers -> ctype -> body -> timeoutMs -> IO String`)
so offline conformance suites and live object-store callers exercise the exact same boundary. -/
abbrev Transport := String → String → String → String → String → UInt32 → IO String

/-- The real HTTP/1.1 + TLS transport (`substrate/http.c`). -/
def httpTransport : Transport := fun method url headers ctype body timeoutMs =>
  Lung.httpRequest method url "" headers ctype body timeoutMs

/-- Object-store cache configuration (all data, no hardcoded defaults or secrets). -/
structure Config where
  endpoint  : String
  bearerEnv : Option String := none
  readOnly  : Bool := false
  timeoutMs : UInt32 := 30000
  deriving DecidableEq, Repr

private def hasSub (s sub : String) : Bool :=
  (s.splitOn sub).length > 1

private def trimSlashes (s : String) : String :=
  let rec dropLeading : List Char → List Char
    | '/' :: rest => dropLeading rest
    | cs => cs
  let rec dropTrailing (cs : List Char) : List Char :=
    (dropLeading cs.reverse).reverse
  String.ofList (dropTrailing (dropLeading s.toList))

private def trimRightSlash (s : String) : String :=
  let rec dropTrailing : List Char → List Char
    | '/' :: rest => dropTrailing rest
    | cs => cs
  String.ofList (dropTrailing s.toList.reverse).reverse

/-- Validate a `CacheKey` against `CacheKey.valid` and path-traversal segments. -/
def validateKey (key : CacheKey) : Except CacheErr Unit :=
  if !key.valid then
    .error (.invalidKey "empty scope or digest")
  else if hasSub key.scope ".." then
    .error (.invalidKey "scope contains '..'")
  else if hasSub key.digest.val "/" || hasSub key.digest.val ".." then
    .error (.invalidKey "digest contains '/' or '..'")
  else
    .ok ()

/-- Object URL for `(scope, digest)` under `cfg.endpoint`. -/
def objectUrl (cfg : Config) (key : CacheKey) : String :=
  let base := trimRightSlash cfg.endpoint
  let sc := trimSlashes key.scope
  if sc.isEmpty then s!"{base}/{key.digest.val}"
  else s!"{base}/{sc}/{key.digest.val}"

/-- Compute lower-case hex SHA-256 `Digest` of a byte list (using `VbmJournal.sha256`). -/
def digestBytes (bs : List UInt8) : Digest :=
  let hash := VbmJournal.sha256 (ByteArray.mk bs.toArray)
  ⟨String.fromUTF8! (VbmJournal.hexOf hash.toList).toByteArray⟩

private def bearerHeaders (bearer : Option String) (extra : List String := []) : String :=
  let auth := match bearer with
    | some tok => [s!"Authorization: Bearer {tok}"]
    | none => []
  String.intercalate "\n" (auth ++ extra)

private def isNotFoundErr (e : String) : Bool :=
  e.startsWith "lung:http404:"

private def isUnauthorizedErr (e : String) : Bool :=
  e.startsWith "lung:http401:" || e.startsWith "lung:http403:"

private def isRaceErr (e : String) : Bool :=
  e.startsWith "lung:http409:" || e.startsWith "lung:http412:"

private def bytesToText (bs : List UInt8) : String :=
  String.fromUTF8! (ByteArray.mk bs.toArray)

private def textToBytes (s : String) : List UInt8 :=
  s.toUTF8.toList

private def mapHttpErr (key : CacheKey) (msg : String) : CacheErr :=
  if isUnauthorizedErr msg then .unauthorized key.scope
  else .unreachable msg

/-- Construct a `LungSpec.CachePort.CachePort IO` over `tr` with an already-resolved optional bearer token. -/
def mkPort (tr : Transport) (cfg : Config) (bearer : Option String) : CachePort IO where
  get key := do
    match validateKey key with
    | .error e => pure (.error e)
    | .ok () =>
      if cfg.endpoint.isEmpty then
        pure (.error (.unreachable "empty cache endpoint"))
      else
        try
          let body ← tr "GET" (objectUrl cfg key) (bearerHeaders bearer) "" "" cfg.timeoutMs
          let bs := textToBytes body
          let actual := digestBytes bs
          if actual == key.digest then
            pure (.ok (some bs))
          else
            pure (.error (.digestMismatch key.digest actual))
        catch e =>
          let msg := toString e
          if isNotFoundErr msg then pure (.ok none)
          else pure (.error (mapHttpErr key msg))

  put key payload := do
    match validateKey key with
    | .error e => pure (.error e)
    | .ok () =>
      if cfg.endpoint.isEmpty then
        pure (.error (.unreachable "empty cache endpoint"))
      else
        let actual := digestBytes payload
        if actual != key.digest then
          pure (.error (.digestMismatch key.digest actual))
        else if cfg.readOnly then
          pure (.error (.unauthorized key.scope))
        else
          let url := objectUrl cfg key
          -- Fast idempotence check via GET before conditional PUT.
          let checkRes : Except CacheErr (Option (List UInt8)) ←
            try
              let existing ← tr "GET" url (bearerHeaders bearer) "" "" cfg.timeoutMs
              pure (.ok (some (textToBytes existing)))
            catch e =>
              let msg := toString e
              if isNotFoundErr msg then pure (.ok none)
              else pure (.error (mapHttpErr key msg))
          match checkRes with
          | .error e => pure (.error e)
          | .ok (some existing) =>
            let existingDigest := digestBytes existing
            if existingDigest == key.digest then
              pure (.ok .alreadyPresent)
            else
              pure (.error (.digestMismatch key.digest existingDigest))
          | .ok none =>
            let hdrs := bearerHeaders bearer ["If-None-Match: *", s!"X-Cache-Digest: {key.digest.val}"]
            try
              discard <| tr "PUT" url hdrs "application/octet-stream" (bytesToText payload) cfg.timeoutMs
              pure (.ok .stored)
            catch e =>
              let msg := toString e
              if isRaceErr msg then
                try
                  let stored ← tr "GET" url (bearerHeaders bearer) "" "" cfg.timeoutMs
                  let storedDigest := digestBytes (textToBytes stored)
                  if storedDigest == key.digest then
                    pure (.ok .alreadyPresent)
                  else
                    pure (.error (.digestMismatch key.digest storedDigest))
                catch re =>
                  pure (.error (mapHttpErr key (toString re)))
              else
                pure (.error (mapHttpErr key msg))

  existsKey key := do
    match validateKey key with
    | .error e => pure (.error e)
    | .ok () =>
      if cfg.endpoint.isEmpty then
        pure (.error (.unreachable "empty cache endpoint"))
      else
        try
          discard <| tr "GET" (objectUrl cfg key) (bearerHeaders bearer) "" "" cfg.timeoutMs
          pure (.ok true)
        catch e =>
          let msg := toString e
          if isNotFoundErr msg then pure (.ok false)
          else pure (.error (mapHttpErr key msg))

/-- Open a `CachePort IO` over `tr`, resolving `cfg.bearerEnv` if configured (failing closed when
unset/empty without embedding any secret in error messages). -/
def openWith (tr : Transport) (cfg : Config) : IO (Except String (CachePort IO)) := do
  match cfg.bearerEnv with
  | none => pure (.ok (mkPort tr cfg none))
  | some varName =>
    match ← IO.getEnv varName with
    | some tok =>
      if tok.isEmpty then
        pure (.error s!"cache client: bearer env var `{varName}` is empty")
      else
        pure (.ok (mkPort tr cfg (some tok)))
    | none =>
      pure (.error s!"cache client: bearer env var `{varName}` is unset")

/-- Open a `CachePort IO` over the real HTTP/TLS substrate (`Lung.httpRequest`). -/
def open? (cfg : Config) : IO (Except String (CachePort IO)) :=
  openWith httpTransport cfg

private structure MockStore where
  objects : List (String × String) := []
  lastPutHeaders : String := ""
  reachable : Bool := true

private def mockLookup (objs : List (String × String)) (k : String) : Option String :=
  (objs.find? (·.1 == k)).map (·.2)

private def mockUpsert (objs : List (String × String)) (k v : String) : List (String × String) :=
  (k, v) :: objs.filter (·.1 != k)

private def mkMockTransport (ref : IO.Ref MockStore) (requiredBearer : Option String := none) : Transport :=
  fun method url headers _ctype body _tmo => do
    let st ← ref.get
    unless st.reachable do
      throw (IO.userError "lung:transport:-1:connection refused")
    if let some tok := requiredBearer then
      unless hasSub headers s!"Authorization: Bearer {tok}" do
        throw (IO.userError "lung:http401:-1:unauthorized")
    match method with
    | "GET" =>
      match mockLookup st.objects url with
      | some v => pure v
      | none => throw (IO.userError "lung:http404:-1:not found")
    | "PUT" =>
      ref.set { st with lastPutHeaders := headers }
      if hasSub headers "If-None-Match: *" && (mockLookup st.objects url).isSome then
        throw (IO.userError "lung:http412:-1:precondition failed")
      ref.modify fun s => { s with objects := mockUpsert s.objects url body }
      pure ""
    | _ => throw (IO.userError s!"lung:http405:-1:unsupported method {method}")

/-- Offline conformance suite for `Lung.CacheClient` over a mock HTTP object store. -/
def selfTest : IO UInt32 := do
  let badR ← IO.mkRef (0 : Nat)
  let note (m : String) : IO Unit := do
    IO.eprintln s!"[cache-client] {m}"
    badR.modify (· + 1)

  let storeR ← IO.mkRef ({} : MockStore)
  let tr := mkMockTransport storeR (some "tok-cache-1")
  let cfg : Config := { endpoint := "http://127.0.0.1:9000/", bearerEnv := none }
  let port := mkPort tr cfg (some "tok-cache-1")

  let payload1 := textToBytes "lake-artifact-v1"
  let payload2 := textToBytes "lake-artifact-v2"
  let key1 : CacheKey := { scope := "/proj-a/lean-4.35/", digest := digestBytes payload1 }
  let key2 : CacheKey := { scope := "proj-a/lean-4.35", digest := digestBytes payload2 }

  -- 1. digestBytes matches Lung.sha256Hex
  unless key1.digest.val == Lung.sha256Hex "lake-artifact-v1" do
    note s!"digestBytes mismatch with Lung.sha256Hex: {key1.digest.val}"

  -- 2. Miss before put
  match ← port.existsKey key1, ← port.get key1 with
  | .ok false, .ok none => pure ()
  | ex, g => note s!"initial miss unexpected: exists={repr ex}, get={repr g}"

  -- 3. read_after_put_stored & existsKey = true
  match ← port.put key1 payload1 with
  | .ok .stored => pure ()
  | other => note s!"fresh put expected .stored, got {repr other}"

  unless hasSub (← storeR.get).lastPutHeaders "If-None-Match: *" do
    note "expected If-None-Match: * header on PUT"
  unless hasSub (← storeR.get).lastPutHeaders s!"X-Cache-Digest: {key1.digest.val}" do
    note "expected X-Cache-Digest header on PUT"

  match ← port.existsKey key1, ← port.get key1 with
  | .ok true, .ok (some got) =>
    unless got == payload1 do note "read_after_put_stored payload mismatch"
  | ex, g => note s!"read_after_put_stored failed: exists={repr ex}, get={repr g}"

  -- 4. put_idempotent & put_preserves_other_keys
  match ← port.put key1 payload1, ← port.get key2 with
  | .ok .alreadyPresent, .ok none => pure ()
  | p2, g2 => note s!"idempotent/isolation mismatch: put={repr p2}, other={repr g2}"

  -- 5. put_refuses_digest_mismatch (mutates nothing)
  match ← port.put key2 payload1 with
  | .error (.digestMismatch exp act) =>
    unless exp == key2.digest && act == key1.digest do
      note s!"put mismatch digests wrong: exp={exp.val}, act={act.val}"
  | other => note s!"put_refuses_digest_mismatch expected error, got {repr other}"
  match ← port.existsKey key2 with
  | .ok false => pure ()
  | other => note s!"failed put mutated store for key2: {repr other}"

  -- 6. tamper_refused on get
  let url1 := objectUrl cfg key1
  let saved1 := (mockLookup (← storeR.get).objects url1).getD ""
  storeR.modify fun s => { s with objects := mockUpsert s.objects url1 "corrupted-bytes" }
  match ← port.get key1 with
  | .error (.digestMismatch exp _) =>
    unless exp == key1.digest do note "tamper_refused expected key1.digest"
  | other => note s!"tamper_refused expected .digestMismatch, got {repr other}"
  storeR.modify fun s => { s with objects := mockUpsert s.objects url1 saved1 }

  -- 7. 412 race resolution on concurrent PUT
  let url2 := objectUrl cfg key2
  storeR.modify fun s => { s with objects := mockUpsert s.objects url2 "lake-artifact-v2" }
  let raceTr : Transport := fun method url headers ctype body tmo => do
    if method == "GET" && url == url2 then
      -- Simulate initial miss before PUT, then present after 412
      if hasSub headers "Authorization: Bearer tok-cache-1" then
        pure ()
    tr method url headers ctype body tmo
  let raceSeen ← IO.mkRef false
  let raceTr2 : Transport := fun method url headers ctype body tmo => do
    if method == "GET" && url == url2 && !(← raceSeen.get) then
      raceSeen.set true
      throw (IO.userError "lung:http404:-1:not found")
    if method == "PUT" && url == url2 then
      throw (IO.userError "lung:http412:-1:precondition failed")
    raceTr method url headers ctype body tmo
  let racePort := mkPort raceTr2 cfg (some "tok-cache-1")
  match ← racePort.put key2 payload2 with
  | .ok .alreadyPresent => pure ()
  | other => note s!"412 race resolution expected .alreadyPresent, got {repr other}"

  -- 8. read_only_refuses_put
  let roPort := mkPort tr { cfg with readOnly := true } (some "tok-cache-1")
  match ← roPort.put key2 payload2 with
  | .error (.unauthorized sc) =>
    unless sc == key2.scope do note s!"read_only scope mismatch: {sc}"
  | other => note s!"read_only_refuses_put expected .unauthorized, got {repr other}"

  -- 9. fail_closed_unreachable
  storeR.modify fun s => { s with reachable := false }
  match ← port.get key1, ← port.put key1 payload1, ← port.existsKey key1 with
  | .error (.unreachable _), .error (.unreachable _), .error (.unreachable _) => pure ()
  | g, p, ex => note s!"fail_closed_unreachable failed: get={repr g}, put={repr p}, exists={repr ex}"
  storeR.modify fun s => { s with reachable := true }

  -- 10. invalidKey & bearer auth discipline
  let badKey1 : CacheKey := { scope := "", digest := key1.digest }
  let badKey2 : CacheKey := { scope := "proj/../escape", digest := key1.digest }
  let badKey3 : CacheKey := { scope := "proj", digest := ⟨"a/b"⟩ }
  match ← port.get badKey1, ← port.put badKey2 payload1, ← port.existsKey badKey3 with
  | .error (.invalidKey _), .error (.invalidKey _), .error (.invalidKey _) => pure ()
  | a, b, c => note s!"invalidKey checks failed: {repr a}, {repr b}, {repr c}"

  let noAuthPort := mkPort tr cfg none
  match ← noAuthPort.get key1 with
  | .error (.unauthorized _) => pure ()
  | other => note s!"missing bearer expected .unauthorized, got {repr other}"

  match ← openWith tr { cfg with bearerEnv := some "LUNG_MISSING_CACHE_TOK_XYZ" } with
  | .error msg =>
    unless hasSub msg "LUNG_MISSING_CACHE_TOK_XYZ" do note s!"missing env var not named: {msg}"
  | .ok _ => note "expected openWith to fail closed on unset bearerEnv"

  let bad ← badR.get
  pure (if bad == 0 then 0 else 1)

end Lung.CacheClient
