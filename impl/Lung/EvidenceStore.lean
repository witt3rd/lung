import LungSpec.SinkLaws
import Lung.Http
/-! # `Lung.EvidenceStore`: thin object-store HTTP I/O port over `LungSpec.SinkLaws` (I-15 S2)

Thin I/O boundary over `Lung.httpRequest` (`substrate/http.c`) implementing chunked append,
read, count, head, and hash-chain verification for `LungSpec.SinkLaws` against an HTTP
object store (e.g. R2/S3-compatible object prefix):
* Each chunk `i` of `run` is stored as an immutable object at `<endpoint>/<prefix>/<run>/chunks/<i>`
  containing one `VbmJournal.lineOf` line.
* `append`: reads existing chunks up to `index`; refuses gaps (`.gap count`) and mismatches
  (`.conflict`), returns `.already` on identical retry, and writes new chunks with
  `If-None-Match: *` (resolving HTTP 409/412 races to `.already` or `.conflict`).
* `verify`: reads all chunks and runs `LungSpec.SinkLaws.firstBad` and `headOfLines`.
* `openWith` / `open?`: resolves optional bearer token from `bearerEnv` (failing closed on
  unset/empty env var without embedding any secret in error messages).
* `selfTest`: offline conformance suite over a stateful mock `Transport` exercising
  `SinkLaws` (`ordered`, `intact`, `appendOnly`, `idempotent`, `refused`, `tamperEvident`,
  `resumable`, conditional-PUT race, and bearer auth discipline).

Unwired (`Lung.lean` does not import this module yet; wiring follows in a later slice per
decision 0081). Decides nothing: hash-chain verification, head computation, and line encoding
live in `LungSpec.SinkLaws` and `VbmJournal`. -/
namespace Lung.EvidenceStore

open LungSpec.SinkLaws
open VbmJournal (Params Entry Digest Bytes lineOf headFrom)

/-- Transport seam (`method -> url -> headers -> ctype -> body -> timeoutMs -> IO String`)
so offline suites and live object-store callers exercise the exact same boundary. -/
abbrev Transport := String → String → String → String → String → UInt32 → IO String

/-- The real HTTP/1.1 + TLS transport (`substrate/http.c`). -/
def httpTransport : Transport := fun method url headers ctype body timeoutMs =>
  Lung.httpRequest method url "" headers ctype body timeoutMs

/-- Object-store endpoint and prefix configuration (all data, no hardcoded defaults). -/
structure Config where
  endpoint : String
  keyPrefix : String := "runs"
  bearerEnv : Option String := none
  timeoutMs : UInt32 := 30000
  deriving DecidableEq, Repr

private def trimSlash (s : String) : String :=
  match s.toList.reverse with
  | '/' :: rest => String.ofList rest.reverse
  | _ => s

/-- Object URL for chunk `index` of `run`. -/
def chunkUrl (cfg : Config) (run : String) (index : Nat) : String :=
  let base := trimSlash cfg.endpoint
  let pfx := trimSlash cfg.keyPrefix
  if pfx.isEmpty then s!"{base}/{run}/chunks/{index}"
  else s!"{base}/{pfx}/{run}/chunks/{index}"

private def bearerHeaders (bearer : Option String) (extra : List String := []) : String :=
  let auth := match bearer with
    | some tok => [s!"Authorization: Bearer {tok}"]
    | none => []
  String.intercalate "\n" (auth ++ extra)

private def isNotFoundErr (e : String) : Bool :=
  e.startsWith "lung:http404:"

private def isRaceErr (e : String) : Bool :=
  e.startsWith "lung:http409:" || e.startsWith "lung:http412:"

private def bytesToText (bs : Bytes) : String :=
  String.fromUTF8! (ByteArray.mk bs.toArray)

private def textToBytes (s : String) : Bytes :=
  s.toUTF8.toList

private def getChunk? (tr : Transport) (cfg : Config) (bearer : Option String) (run : String) (index : Nat) :
    IO (Except String (Option Bytes)) := do
  try
    let body ← tr "GET" (chunkUrl cfg run index) (bearerHeaders bearer) "" "" cfg.timeoutMs
    pure (.ok (some (textToBytes body)))
  catch e =>
    let msg := toString e
    if isNotFoundErr msg then pure (.ok none)
    else pure (.error msg)

private partial def readAllFrom (tr : Transport) (cfg : Config) (bearer : Option String) (run : String)
    (idx : Nat) (acc : List Bytes) : IO (Except String (List Bytes)) := do
  match ← getChunk? tr cfg bearer run idx with
  | .error e => pure (.error e)
  | .ok none => pure (.ok acc)
  | .ok (some bs) => readAllFrom tr cfg bearer run (idx + 1) (acc ++ [bs])

private partial def readRangeLoop (tr : Transport) (cfg : Config) (bearer : Option String) (run : String)
    (idx rem : Nat) (acc : List Bytes) : IO (Except String (List Bytes)) := do
  match rem with
  | 0 => pure (.ok acc)
  | n + 1 =>
    match ← getChunk? tr cfg bearer run idx with
    | .error e => pure (.error e)
    | .ok none => pure (.ok acc)
    | .ok (some bs) => readRangeLoop tr cfg bearer run (idx + 1) n (acc ++ [bs])

/-- Object-store evidence port handle bound to `Config`, `Params`, and `Transport`. -/
structure Handle where
  cfg : Config
  append : String → Nat → Entry → IO (Except String AppendResult)
  count : String → IO (Except String Nat)
  head : String → IO (Except String Digest)
  read : String → Nat → Nat → IO (Except String (List Bytes))
  verify : String → IO (Except String VerifyResult)

/-- Construct an `EvidenceStore.Handle` over `tr` with an already-resolved optional bearer token. -/
def mkHandle (tr : Transport) (cfg : Config) (params : Params) (bearer : Option String) : Handle where
  cfg := cfg
  append := fun run idx entry => do
    match ← readAllFrom tr cfg bearer run 0 [] with
    | .error e => pure (.error e)
    | .ok chunks =>
      if idx < chunks.length then
        let expected := lineOf params (headOfLines params params.genesis (chunks.take idx)) entry
        pure (.ok (if chunks[idx]? == some expected then .already else .conflict))
      else if idx > chunks.length then
        pure (.ok (.gap chunks.length))
      else
        let prev := headOfLines params params.genesis chunks
        let chunk := lineOf params prev entry
        let hdrs := bearerHeaders bearer ["If-None-Match: *"]
        try
          discard <| tr "PUT" (chunkUrl cfg run idx) hdrs "application/octet-stream" (bytesToText chunk) cfg.timeoutMs
          pure (.ok .appended)
        catch e =>
          let msg := toString e
          if isRaceErr msg then
            match ← getChunk? tr cfg bearer run idx with
            | .error re => pure (.error re)
            | .ok (some stored) => pure (.ok (if stored == chunk then .already else .conflict))
            | .ok none => pure (.error msg)
          else
            pure (.error msg)
  count := fun run => do
    match ← readAllFrom tr cfg bearer run 0 [] with
    | .error e => pure (.error e)
    | .ok chunks => pure (.ok chunks.length)
  head := fun run => do
    match ← readAllFrom tr cfg bearer run 0 [] with
    | .error e => pure (.error e)
    | .ok chunks => pure (.ok (headOfLines params params.genesis chunks))
  read := fun run fromIdx n =>
    readRangeLoop tr cfg bearer run fromIdx n []
  verify := fun run => do
    match ← readAllFrom tr cfg bearer run 0 [] with
    | .error e => pure (.error e)
    | .ok chunks =>
      match firstBad params params.genesis 0 chunks with
      | some j => pure (.ok (.broken j))
      | none => pure (.ok (.intact chunks.length (headOfLines params params.genesis chunks)))

/-- Open an `EvidenceStore.Handle` over `tr`, resolving `cfg.bearerEnv` if configured (failing closed when unset/empty without exposing any secret). -/
def openWith (tr : Transport) (cfg : Config) (params : Params) : IO (Except String Handle) := do
  match cfg.bearerEnv with
  | none => pure (.ok (mkHandle tr cfg params none))
  | some varName =>
    match ← IO.getEnv varName with
    | some tok =>
      if tok.isEmpty then
        pure (.error s!"evidence store: bearer env var `{varName}` is empty")
      else
        pure (.ok (mkHandle tr cfg params (some tok)))
    | none =>
      pure (.error s!"evidence store: bearer env var `{varName}` is unset")

/-- Open an `EvidenceStore.Handle` over the real HTTP/TLS substrate (`Lung.httpRequest`). -/
def open? (cfg : Config) (params : Params) : IO (Except String Handle) :=
  openWith httpTransport cfg params

private def hasSub (s sub : String) : Bool := (s.splitOn sub).length > 1

private structure MockStore where
  objects : List (String × String) := []
  lastPutHeaders : String := ""

private def mockLookup (objs : List (String × String)) (k : String) : Option String :=
  (objs.find? (·.1 == k)).map (·.2)

private def mockUpsert (objs : List (String × String)) (k v : String) : List (String × String) :=
  (k, v) :: objs.filter (·.1 != k)

private def mkMockTransport (ref : IO.Ref MockStore) (requiredBearer : Option String := none) : Transport :=
  fun method url headers _ctype body _tmo => do
    if let some tok := requiredBearer then
      unless hasSub headers s!"Authorization: Bearer {tok}" do
        throw (IO.userError "lung:http401:-1:unauthorized")
    let st ← ref.get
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

/-- Offline conformance suite for `Lung.EvidenceStore` over a mock HTTP object store. -/
def selfTest : IO UInt32 := do
  let badR ← IO.mkRef (0 : Nat)
  let note (m : String) : IO Unit := do
    IO.eprintln s!"[evidence-store] {m}"
    badR.modify (· + 1)

  let storeR ← IO.mkRef ({} : MockStore)
  let tr := mkMockTransport storeR (some "tok-test-99")
  let cfg : Config := { endpoint := "http://127.0.0.1:9000/", keyPrefix := "ev/", bearerEnv := none }
  let h := mkHandle tr cfg PT (some "tok-test-99")

  -- 1. Ordered & intact: replay SinkLaws.sc3
  let mut idxMap : List (String × Nat) := []
  let getIdx (m : List (String × Nat)) (r : String) : Nat := (m.find? (·.1 == r)).map (·.2) |>.getD 0
  let incIdx (m : List (String × Nat)) (r : String) : List (String × Nat) := (r, getIdx m r + 1) :: m.filter (·.1 != r)
  for (r, e) in sc3 do
    let i := getIdx idxMap r
    match ← h.append r i e with
    | .ok .appended => idxMap := incIdx idxMap r
    | other => note s!"sc3 append ({r}, {i}) unexpected: {repr other}"

  match ← h.count "run-a", ← h.count "run-b" with
  | .ok 3, .ok 1 => pure ()
  | ca, cb => note s!"counts want (3, 1), got ({repr ca}, {repr cb})"

  let wantHead := headFrom PT PT.genesis [.note 1, .note 2, .note 3]
  match ← h.verify "run-a", ← h.verify "nobody" with
  | .ok (.intact 3 hd), .ok (.intact 0 hd0) =>
    unless hd == wantHead do note s!"run-a head mismatch"
    unless hd0 == PT.genesis do note s!"nobody head mismatch"
  | va, vn => note s!"verify unexpected: {repr va} / {repr vn}"

  -- 2. Append-only & idempotent
  let beforeRead ← h.read "run-a" 0 2
  match ← h.append "run-a" 3 (.note 4) with
  | .ok .appended => pure ()
  | other => note s!"append idx 3 unexpected: {repr other}"
  let afterRead ← h.read "run-a" 0 2
  match beforeRead, afterRead with
  | .ok b, .ok a => unless b == a do note "appendOnly violated on read 0..2"
  | _, _ => note "read failed during appendOnly check"

  match ← h.append "run-a" 3 (.note 4) with
  | .ok .already => pure ()
  | other => note s!"idempotent retry expected .already, got {repr other}"

  -- 3. Refused: conflict, gap, already at old index
  match ← h.append "run-a" 1 (.note 9), ← h.append "run-a" 5 (.note 9), ← h.append "run-a" 1 (.note 2) with
  | .ok .conflict, .ok (.gap 4), .ok .already => pure ()
  | r1, r2, r3 => note s!"refused mismatch: {repr r1}, {repr r2}, {repr r3}"

  -- 4. Conditional PUT header & 412 race resolution
  unless hasSub (← storeR.get).lastPutHeaders "If-None-Match: *" do
    note "expected If-None-Match: * on PUT"
  let chunk4 := lineOf PT (headFrom PT PT.genesis [.note 1, .note 2, .note 3, .note 4]) (.note 5)
  let raceUrl := chunkUrl cfg "run-a" 4
  storeR.modify fun s => { s with objects := mockUpsert s.objects raceUrl (bytesToText chunk4) }
  let raceTr : Transport := fun method url headers ctype body tmo => do
    if method == "PUT" then throw (IO.userError "lung:http412:-1:precondition failed")
    tr method url headers ctype body tmo
  let hRace := mkHandle raceTr cfg PT (some "tok-test-99")
  match ← hRace.append "run-a" 4 (.note 5), ← hRace.append "run-a" 4 (.note 9) with
  | .ok .already, .ok .conflict => pure ()
  | r1, r2 => note s!"412 race resolution mismatch: {repr r1}, {repr r2}"

  -- 5. Tamper evident (garbage chunk, valid-but-wrong chunk, last chunk)
  let savedChunk1 := (mockLookup (← storeR.get).objects (chunkUrl cfg "run-a" 1)).getD ""
  storeR.modify fun s => { s with objects := mockUpsert s.objects (chunkUrl cfg "run-a" 1) "bad-bytes" }
  match ← h.verify "run-a" with
  | .ok (.broken 1) => pure ()
  | other => note s!"tamper garbage expected broken 1, got {repr other}"

  let forged1 := bytesToText (lineOf PT (headFrom PT PT.genesis [.note 1]) (.note 9))
  storeR.modify fun s => { s with objects := mockUpsert s.objects (chunkUrl cfg "run-a" 1) forged1 }
  match ← h.verify "run-a" with
  | .ok (.broken 2) => pure ()
  | other => note s!"tamper forged chunk 1 expected broken 2, got {repr other}"
  storeR.modify fun s => { s with objects := mockUpsert s.objects (chunkUrl cfg "run-a" 1) savedChunk1 }

  -- 6. Resumable after crash (drop unacknowledged chunks 3 and 4)
  storeR.modify fun s =>
    { s with objects := s.objects.filter fun (k, _) => k != chunkUrl cfg "run-a" 3 && k != chunkUrl cfg "run-a" 4 }
  match ← h.count "run-a", ← h.head "run-a" with
  | .ok 3, .ok hd =>
    unless hd == wantHead do note "crash resume head mismatch"
    match ← h.append "run-a" 3 (.note 5), ← h.verify "run-a" with
    | .ok .appended, .ok (.intact 4 _) => pure ()
    | a3, v4 => note s!"post-crash append/verify failed: {repr a3}, {repr v4}"
  | c, hd => note s!"post-crash count/head failed: {repr c}, {repr hd}"

  -- 7. Fail-closed bearer env check (no secret leaked) & JSONL params check
  match ← openWith tr { cfg with bearerEnv := some "LUNG_MISSING_EVIDENCE_TOK_XYZ" } PT with
  | .error msg =>
    unless hasSub msg "LUNG_MISSING_EVIDENCE_TOK_XYZ" do note s!"missing env var not named in refusal: {msg}"
  | .ok _ => note "expected openWith to fail closed on unset bearerEnv"

  let jsonlStore ← IO.mkRef ({} : MockStore)
  let jp := Params.jsonl ("lung-journal-v1".toUTF8.toList)
  let hj := mkHandle (mkMockTransport jsonlStore) { endpoint := "http://127.0.0.1:9001" } jp none
  match ← hj.append "run-j" 0 (.note 1), ← hj.append "run-j" 1 (.note 2), ← hj.verify "run-j" with
  | .ok .appended, .ok .appended, .ok (.intact 2 _) => pure ()
  | a0, a1, vj => note s!"jsonl params check failed: {repr a0}, {repr a1}, {repr vj}"

  let bad ← badR.get
  pure (if bad == 0 then 0 else 1)

end Lung.EvidenceStore
