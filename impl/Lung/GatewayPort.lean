import LeanJson.Compat
import LungSpec.Gateway

/-! # `Lung.GatewayPort`: thin gateway adapter over `LungSpec.Gateway` (I-15 S4, **unwired**)

Thin I/O boundary over `LungSpec.Gateway` (decision 0038) for inbound channel message
deduplication and outbound reply routing:
* **JSON codecs (`decodeKey`, `encodeKey`, `decodeInbound`, `parseInbound`, `encodeOutbound`)**:
  parses inbound channel payloads and encodes deduplication keys and outbound messages, failing
  closed on malformed JSON, missing fields, wrong types, or empty required identifiers.
* **Seen-key persistence (`SeenStore`, `memSeenStore`, `fileSeenStore`)**: injectable seam for
  storing already-ingested `LungSpec.Gateway.Key` values; missing store file starts empty, corrupt
  store JSON fails closed.
* **Spec-enforced ingestion (`ingestWith`)**: delegates deduplication and addressing construction to
  `LungSpec.Gateway.ingest`—each fresh `(channel, externalId)` becomes one inbox item addressed
  `to := m.to` with `replyTo := some m.sender`, while redeliveries return `.duplicate` without
  invoking the sink or mutating `seen`.
* **Spec-enforced outbound routing (`dispatchOutboundWith`)**: delegates reply resolution to
  `LungSpec.Gateway.outbound`—routes outcome text to the channel of `a.replyTo` (via caller-supplied
  `channelOf` registry), sending nothing when `replyTo` is absent or has no registered channel.
* **`selfTest`**: offline conformance suite (auto-registered in `lung-check`).

Unwired (`Lung.lean` and `CoreMain.lean` do not import this module yet; wiring follows in a later
slice per decision 0081). Generic: no machine, network address, project, forge, or person is named. -/

namespace Lung.GatewayPort

open LeanJson.Compat
open LungSpec.Gateway
open LungSpec.Addressing

/-- Typed boundary error for gateway decoding, seen-key persistence, and channel dispatch. -/
inductive Error where
  | io (msg : String)
  | jsonParse (msg : String)
  | missing (field : String)
  | wrongType (field : String)
  | emptyField (field : String)
  | addressRefusal (r : Refusal)
  | senderFailed (channel : String) (msg : String)
  deriving DecidableEq, Repr

/-- Human-readable message for `LungSpec.Addressing.Refusal`. -/
def refusalMessage : Refusal → String
  | .notObject => "address payload is not a JSON object"
  | .wrongType field => s!"wrong type for address field: {field}"
  | .profileWithTo => "cannot specify both `profile` and `to`"
  | .unknownIdentity id => s!"unknown identity: {id}"

/-- Human-readable message for `Lung.GatewayPort.Error`. -/
def Error.message : Error → String
  | .io msg => s!"io error: {msg}"
  | .jsonParse msg => s!"json parse error: {msg}"
  | .missing field => s!"missing required field: {field}"
  | .wrongType field => s!"wrong type for field: {field}"
  | .emptyField field => s!"empty value for required field: {field}"
  | .addressRefusal r => refusalMessage r
  | .senderFailed ch msg => s!"outbound send failed on channel `{ch}`: {msg}"

private def requireNonEmpty (field raw : String) : Except Error String :=
  let s := raw.trimAscii.toString
  if s.isEmpty then .error (.emptyField field) else .ok s

private def reqString (j : Json) (field : String) : Except Error String :=
  match j.getObjVal? field with
  | .error _ => .error (.missing field)
  | .ok v =>
    match v.getStr? with
    | .ok s => .ok s
    | .error _ => .error (.wrongType field)

private def optNonEmptyString (j : Json) (field : String) : Except Error (Option String) :=
  match j.getObjVal? field with
  | .error _ => .ok none
  | .ok .null => .ok none
  | .ok v =>
    match v.getStr? with
    | .error _ => .error (.wrongType field)
    | .ok s =>
      let trimmed := s.trimAscii.toString
      if trimmed.isEmpty then .error (.emptyField field) else .ok (some trimmed)

/-- Encode a `LungSpec.Gateway.Key` as JSON. -/
def encodeKey (k : Key) : Json :=
  Json.mkObj [("channel", Json.str k.channel), ("external_id", Json.str k.externalId)]

/-- Decode a `LungSpec.Gateway.Key` from JSON (`{"channel", "external_id"}`). -/
def decodeKey (j : Json) : Except Error Key := do
  let ch ← requireNonEmpty "channel" (← reqString j "channel")
  let eid ← requireNonEmpty "external_id" (← reqString j "external_id")
  pure ⟨ch, eid⟩

/-- Decode a `LungSpec.Gateway.Inbound` message from JSON. -/
def decodeInbound (j : Json) : Except Error Inbound := do
  let channel ← requireNonEmpty "channel" (← reqString j "channel")
  let externalId ← requireNonEmpty "external_id" (← reqString j "external_id")
  let sender ← requireNonEmpty "sender" (← reqString j "sender")
  let text ← reqString j "text"
  let to ← optNonEmptyString j "to"
  pure { channel, externalId, sender, text, to }

/-- Parse and decode a `LungSpec.Gateway.Inbound` message from raw JSON text. -/
def parseInbound (raw : String) : Except Error Inbound := do
  let j ← match Json.parse raw with
    | .ok j => .ok j
    | .error e => .error (.jsonParse e)
  decodeInbound j

/-- Encode a `LungSpec.Gateway.Outbound` message as JSON. -/
def encodeOutbound (o : Outbound) : Json :=
  Json.mkObj [
    ("channel", Json.str o.channel),
    ("to_identity", Json.str o.toIdentity),
    ("text", Json.str o.text)
  ]

/-- Injectable persistence seam for deduplication keys already ingested. -/
structure SeenStore where
  load : IO (Except Error (List Key))
  save : List Key → IO (Except Error Unit)

/-- In-memory `SeenStore` backed by an `IO.Ref`. -/
def memSeenStore (ref : IO.Ref (List Key)) : SeenStore where
  load := do pure (.ok (← ref.get))
  save keys := do ref.set keys; pure (.ok ())

/-- JSON file-backed `SeenStore`. Missing file yields `[]`; malformed content fails closed. -/
def fileSeenStore (path : System.FilePath) : SeenStore where
  load := do
    if !(← path.pathExists) then
      return .ok []
    let raw : Except Error String ← try
      let txt ← IO.FS.readFile path
      pure (.ok txt)
    catch e =>
      pure (.error (.io (toString e)))
    match raw with
    | .error e => pure (.error e)
    | .ok txt =>
      match Json.parse txt with
      | .error e => pure (.error (.jsonParse e))
      | .ok j =>
        match j.getArr? with
        | .error _ => pure (.error (.wrongType "seen_keys"))
        | .ok arr => pure (arr.toList.mapM decodeKey)
  save keys := do
    let payload := (Json.arr (keys.map encodeKey).toArray).compress
    try
      if let some parent := path.parent then
        IO.FS.createDirAll parent
      IO.FS.writeFile path payload
      pure (.ok ())
    catch e =>
      pure (.error (.io (toString e)))

/-- Injectable sink for newly accepted inbound items (`Inbound` + spec-derived `Addressing`). -/
abbrev InboundSink := Inbound → Addressing → IO (Except Error Unit)

/-- Injectable sender for resolved `Outbound` channel messages. -/
abbrev OutboundSender := Outbound → IO (Except Error Unit)

/-- Result of ingesting one inbound channel message through `LungSpec.Gateway.ingest`. -/
inductive IngestOutcome where
  | duplicate (key : Key)
  | accepted (key : Key) (addressing : Addressing)
  deriving DecidableEq, Repr

/-- Ingest an inbound message through `LungSpec.Gateway.ingest` against `store` and `sink`.
Redeliveries return `.duplicate` without calling `sink` or modifying `store`. -/
def ingestWith (store : SeenStore) (sink : InboundSink) (m : Inbound) :
    IO (Except Error IngestOutcome) := do
  let seen ← match ← store.load with
    | .ok ks => pure ks
    | .error e => return .error e
  let (res, seen') := LungSpec.Gateway.ingest seen m
  match res with
  | .duplicate => pure (.ok (.duplicate m.key))
  | .item k a =>
    match ← sink m a with
    | .error e => pure (.error e)
    | .ok () =>
      match ← store.save seen' with
      | .error e => pure (.error e)
      | .ok () => pure (.ok (.accepted k a))

/-- Parse raw JSON inbound payload and ingest it via `ingestWith`. -/
def ingestJsonWith (store : SeenStore) (sink : InboundSink) (raw : String) :
    IO (Except Error IngestOutcome) := do
  match parseInbound raw with
  | .error e => pure (.error e)
  | .ok m => ingestWith store sink m

/-- Route an item's outcome through `LungSpec.Gateway.outbound` and send it if a target channel exists. -/
def dispatchOutboundWith (channelOf : String → Option String) (sender : OutboundSender)
    (a : Addressing) (outcomeText : String) : IO (Except Error (Option Outbound)) := do
  match LungSpec.Gateway.outbound channelOf a outcomeText with
  | none => pure (.ok none)
  | some out =>
    match ← sender out with
    | .error e => pure (.error e)
    | .ok () => pure (.ok (some out))

/-- Bound gateway port pairing seen-key storage, inbound sink, channel registry, and outbound sender. -/
structure Gateway where
  store : SeenStore
  sink : InboundSink
  channelOf : String → Option String
  sender : OutboundSender

/-- Ingest a typed `Inbound` message through this gateway. -/
def Gateway.ingest (g : Gateway) (m : Inbound) : IO (Except Error IngestOutcome) :=
  ingestWith g.store g.sink m

/-- Parse and ingest a raw JSON inbound message through this gateway. -/
def Gateway.ingestJson (g : Gateway) (raw : String) : IO (Except Error IngestOutcome) :=
  ingestJsonWith g.store g.sink raw

/-- Dispatch an outcome message for `a` through this gateway. -/
def Gateway.dispatchOutbound (g : Gateway) (a : Addressing) (outcomeText : String) :
    IO (Except Error (Option Outbound)) :=
  dispatchOutboundWith g.channelOf g.sender a outcomeText

/-- Offline conformance suite for `Lung.GatewayPort`. -/
def selfTest : IO UInt32 := do
  let badR ← IO.mkRef (0 : Nat)
  let note (m : String) : IO Unit := do
    IO.eprintln s!"[gateway-port] {m}"
    badR.modify (· + 1)

  -- 1. Inbound JSON decoding & fail-closed validation
  let rawAddressed := (Json.mkObj [
    ("channel", Json.str "chan-a"),
    ("external_id", Json.str "ext-1"),
    ("sender", Json.str "id-sender"),
    ("text", Json.str "hello"),
    ("to", Json.str "id-worker")
  ]).compress
  match parseInbound rawAddressed with
  | .ok m =>
    unless m == ⟨"chan-a", "ext-1", "id-sender", "hello", some "id-worker"⟩ do
      note s!"unexpected decoded inbound: {repr m}"
  | .error e => note s!"parseInbound failed: {e.message}"

  let rawUnaddressed := (Json.mkObj [
    ("channel", Json.str "chan-b"),
    ("external_id", Json.str "ext-2"),
    ("sender", Json.str "id-sender"),
    ("text", Json.str "ping"),
    ("to", Json.null)
  ]).compress
  match parseInbound rawUnaddressed with
  | .ok m =>
    unless m.to == none do
      note s!"expected none for null `to`, got {repr m.to}"
  | .error e => note s!"parseInbound null `to` failed: {e.message}"

  match parseInbound "{bad json" with
  | .error (.jsonParse _) => pure ()
  | other => note s!"expected .jsonParse, got {repr other}"

  match parseInbound (Json.mkObj [("channel", Json.str "chan-a")]).compress with
  | .error (.missing "external_id") => pure ()
  | other => note s!"expected .missing external_id, got {repr other}"

  match parseInbound (Json.mkObj [
      ("channel", Json.str "  "),
      ("external_id", Json.str "ext-1"),
      ("sender", Json.str "id-sender"),
      ("text", Json.str "hi")
    ]).compress with
  | .error (.emptyField "channel") => pure ()
  | other => note s!"expected .emptyField channel, got {repr other}"

  match parseInbound (Json.mkObj [
      ("channel", Json.str "chan-a"),
      ("external_id", Json.str "ext-1"),
      ("sender", Json.str "id-sender"),
      ("text", Json.str "hi"),
      ("to", Json.num 42)
    ]).compress with
  | .error (.wrongType "to") => pure ()
  | other => note s!"expected .wrongType to, got {repr other}"

  -- 2. Inbound deduplication & addressing via Gateway.ingest / ingestJson
  let seenRef ← IO.mkRef ([] : List Key)
  let acceptedRef ← IO.mkRef (#[] : Array (Inbound × Addressing))
  let sentRef ← IO.mkRef (#[] : Array Outbound)

  let gw : Gateway := {
    store := memSeenStore seenRef
    sink := fun m a => do acceptedRef.modify (·.push (m, a)); pure (.ok ())
    channelOf := fun id => if id == "id-sender" then some "chan-a" else none
    sender := fun out => do sentRef.modify (·.push out); pure (.ok ())
  }

  -- First delivery -> accepted, addressed to `m.to` with `replyTo := some m.sender`
  match ← gw.ingestJson rawAddressed with
  | .ok (.accepted k a) =>
    unless k == ⟨"chan-a", "ext-1"⟩ do
      note s!"unexpected accepted key: {repr k}"
    unless a == { to := some "id-worker", replyTo := some "id-sender" } do
      note s!"unexpected addressing: {repr a}"
  | other => note s!"expected .accepted on first delivery, got {repr other}"

  -- Redelivery -> duplicate, sink not called again, seen unchanged
  let seenBeforeDup ← seenRef.get
  match ← gw.ingestJson rawAddressed with
  | .ok (.duplicate k) =>
    unless k == ⟨"chan-a", "ext-1"⟩ do
      note s!"unexpected duplicate key: {repr k}"
  | other => note s!"expected .duplicate on redelivery, got {repr other}"

  let seenAfterDup ← seenRef.get
  unless seenBeforeDup == seenAfterDup do
    note s!"seen keys mutated on duplicate: {repr seenBeforeDup} vs {repr seenAfterDup}"
  unless (← acceptedRef.get).size == 1 do
    note s!"expected sink called once, got {(← acceptedRef.get).size}"

  -- Different channel with same external_id -> distinct key, accepted
  let otherChanMsg : Inbound := ⟨"chan-b", "ext-1", "id-other", "hello2", none⟩
  match ← gw.ingest otherChanMsg with
  | .ok (.accepted k a) =>
    unless k == ⟨"chan-b", "ext-1"⟩ && a == { to := none, replyTo := some "id-other" } do
      note s!"unexpected result for distinct channel: {repr k}, {repr a}"
  | other => note s!"expected .accepted for distinct channel, got {repr other}"
  unless (← acceptedRef.get).size == 2 do
    note s!"expected 2 accepted items, got {(← acceptedRef.get).size}"

  -- 3. Outbound routing & termination
  let itemAddr : Addressing := { to := some "id-worker", replyTo := some "id-sender", thread := some "t-1" }
  match ← gw.dispatchOutbound itemAddr "task complete" with
  | .ok (some out) =>
    unless out == ⟨"chan-a", "id-sender", "task complete"⟩ do
      note s!"unexpected outbound: {repr out}"
  | other => note s!"expected outbound to chan-a, got {repr other}"

  -- No reply_to -> none, sender not called
  match ← gw.dispatchOutbound { to := some "id-worker" } "silent" with
  | .ok none => pure ()
  | other => note s!"expected none without replyTo, got {repr other}"

  -- Unknown reply_to channel -> none
  match ← gw.dispatchOutbound { replyTo := some "id-unregistered" } "lost" with
  | .ok none => pure ()
  | other => note s!"expected none for unregistered identity, got {repr other}"

  -- Outcome produced by Addressing.reply terminates (no further outbound)
  match LungSpec.Addressing.reply itemAddr "task complete" with
  | some (replyAddr, _) =>
    match ← gw.dispatchOutbound replyAddr "loop?" with
    | .ok none => pure ()
    | other => note s!"expected reply termination (none), got {repr other}"
  | none => note "expected Addressing.reply to produce outcome address"

  unless (← sentRef.get).size == 1 do
    note s!"expected 1 outbound send, got {(← sentRef.get).size}"

  -- 4. Outbound sender failure propagates fail-closed
  let failingGw : Gateway := {
    gw with sender := fun out => pure (.error (.senderFailed out.channel "transport down"))
  }
  match ← failingGw.dispatchOutbound itemAddr "retry" with
  | .error (.senderFailed "chan-a" "transport down") => pure ()
  | other => note s!"expected .senderFailed, got {repr other}"

  -- 5. fileSeenStore persistence & fail-closed on corrupt JSON (in private temp dir)
  let tmpDir ← IO.FS.createTempDir
  try
    let storePath := tmpDir / "seen.json"
    let fs := fileSeenStore storePath
    match ← fs.load with
    | .ok [] => pure ()
    | other => note s!"expected empty list for missing store file, got {repr other}"
    match ← fs.save [⟨"chan-a", "ext-1"⟩] with
    | .ok () => pure ()
    | .error e => note s!"fileSeenStore.save failed: {e.message}"
    match ← fs.load with
    | .ok [⟨"chan-a", "ext-1"⟩] => pure ()
    | other => note s!"expected saved key from fileSeenStore, got {repr other}"
    IO.FS.writeFile storePath "{corrupt"
    match ← fs.load with
    | .error (.jsonParse _) => pure ()
    | other => note s!"expected .jsonParse on corrupt store, got {repr other}"
  finally
    IO.FS.removeDirAll tmpDir

  let bad ← badR.get
  if bad == 0 then IO.println "gateway-port conformance: ok"; return 0 else return 1

end Lung.GatewayPort
