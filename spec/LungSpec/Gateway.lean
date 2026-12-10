import LeanJson.Compat
import LungSpec.Addressing
import LungSpec.JsonRead
/-! # LungSpec.Gateway: how an outside channel meets the one inbox (decision 0038, "gateways"; 0029), as a pure spec

STATUS: unwired (nothing imports it; no `impl/` binds it yet). The spec lands first, the wiring after.

A gateway (Telegram, mail, ...) is mostly a boundary: the channel's own protocol is a binding with a conformance suite. This module is the part that is pure, what a gateway MUST do (0038, rule 4):

* `ingest seen m`: a message coming IN becomes exactly ONE inbox item, addressed `to := m.to` (an identity, or none: a nameless worker) with `replyTo := some m.sender`, nothing else. A redelivery of the
  same message (the same channel and external id, the `Key`) is a `duplicate`: no second item and `seen` unchanged. `seen` is the keys already ingested (the caller's data).
* `outbound channelOf a text`: an item's outcome routes OUT through `Addressing.reply` to the channel of its `reply_to` identity (`channelOf` is the registry, data); none when the item has no `reply_to`
  or the identity has no channel.

Proved, each beside a non-vacuity witness: `ingest_once`, `ingest_duplicate_unchanged`, `ingest_adds_key`, `ingest_addressed`, `ingest_distinct`, `outbound_none_without_reply_to`,
`outbound_routes_to_reply_to`, `reply_terminates`.

Not proved: that a channel delivers what it says, that `seen` is the true set of keys already ingested (the caller's data, kept by the binding), and that the channel really sends. -/
namespace LungSpec.Gateway
open LeanJson.Compat LungSpec.Addressing

/-- A message arriving from a channel. -/
structure Inbound where
  /-- The channel it came through. -/
  channel : String
  /-- The channel's own id of the message (what a redelivery repeats). -/
  externalId : String
  /-- Who sent it: the identity a reply goes to. -/
  sender : String
  /-- The message text, carried verbatim. -/
  text : String
  /-- The identity it is addressed to; none: a nameless worker. -/
  to : Option String
  deriving DecidableEq, Repr

/-- What identifies a message across redeliveries. -/
structure Key where
  /-- The channel. -/
  channel : String
  /-- The channel's id of the message. -/
  externalId : String
  deriving DecidableEq, Repr

/-- The key of a message. -/
def Inbound.key (m : Inbound) : Key := ⟨m.channel, m.externalId⟩

/-- What ingesting a message does. -/
inductive Ingest where
  /-- The message was already ingested: no item. -/
  | duplicate
  /-- One new inbox item, with the key of its message and its address. -/
  | item (key : Key) (a : Addressing)
  deriving DecidableEq, Repr

/-- Ingest a message given the keys already seen. -/
def ingest (seen : List Key) (m : Inbound) : Ingest × List Key :=
  if m.key ∈ seen then (.duplicate, seen)
  else (.item m.key { to := m.to, replyTo := some m.sender }, m.key :: seen)

/-- A new message becomes one item, then the same message again is a duplicate. -/
theorem ingest_once (seen : List Key) (m : Inbound) (fresh : m.key ∉ seen) :
    (∃ a, (ingest seen m).1 = .item m.key a) ∧ (ingest (ingest seen m).2 m).1 = .duplicate := by
  simp [ingest, fresh]

/-- Witness: the first delivery is an item, the second a duplicate. -/
example : (∃ a, (ingest [] ⟨"tg", "42", "dt", "hi", none⟩).1 = .item ⟨"tg", "42"⟩ a) ∧
    (ingest (ingest [] ⟨"tg", "42", "dt", "hi", none⟩).2 ⟨"tg", "42", "dt", "hi", none⟩).1 = .duplicate :=
  ingest_once [] _ (by decide)

/-- A duplicate leaves `seen` as it was. -/
theorem ingest_duplicate_unchanged (seen : List Key) (m : Inbound) (h : (ingest seen m).1 = .duplicate) :
    (ingest seen m).2 = seen := by
  unfold ingest at h ⊢
  by_cases hm : m.key ∈ seen <;> simp [hm] at h ⊢

/-- Witness: a seen key is a duplicate and `seen` stays. -/
example : (ingest [⟨"tg", "42"⟩] ⟨"tg", "42", "dt", "hi", none⟩).1 = .duplicate ∧
    (ingest [⟨"tg", "42"⟩] ⟨"tg", "42", "dt", "hi", none⟩).2 = [⟨"tg", "42"⟩] :=
  ⟨rfl, ingest_duplicate_unchanged _ _ rfl⟩

/-- An item's key is in the new `seen`. -/
theorem ingest_adds_key (seen : List Key) (m : Inbound) (k : Key) (a : Addressing) (h : (ingest seen m).1 = .item k a) :
    k ∈ (ingest seen m).2 := by
  unfold ingest at h ⊢
  by_cases hm : m.key ∈ seen <;> simp [hm] at h ⊢
  obtain ⟨rfl, _⟩ := h
  simp

/-- Witness. -/
example : ∃ k a, (ingest [] ⟨"tg", "42", "dt", "hi", none⟩).1 = .item k a ∧ k ∈ (ingest [] ⟨"tg", "42", "dt", "hi", none⟩).2 :=
  ⟨_, _, rfl, by decide⟩

/-- The item is addressed to the message's `to`, replies to its sender, and has nothing else. -/
theorem ingest_addressed (seen : List Key) (m : Inbound) (k : Key) (a : Addressing) (h : (ingest seen m).1 = .item k a) :
    a = { to := m.to, replyTo := some m.sender } := by
  unfold ingest at h
  by_cases hm : m.key ∈ seen <;> simp [hm] at h
  exact h.2.symm

/-- Witness: a message to `cookie` from `dt`, and one to nobody. -/
example : (ingest [] ⟨"tg", "1", "dt", "hi", some "cookie"⟩).1 = .item ⟨"tg", "1"⟩ ⟨some "cookie", none, some "dt", none, none⟩ := rfl

example : (ingest [] ⟨"mail", "9", "ann", "yo", none⟩).1 = .item ⟨"mail", "9"⟩ ⟨none, none, some "ann", none, none⟩ := rfl

/-- Two messages with different keys, neither seen, are both items in either order, and both keys are in `seen` afterwards. -/
theorem ingest_distinct (seen : List Key) (m1 m2 : Inbound) (ne : m1.key ≠ m2.key) (f1 : m1.key ∉ seen) (f2 : m2.key ∉ seen) :
    ((∃ a, (ingest seen m1).1 = .item m1.key a) ∧ (∃ a, (ingest (ingest seen m1).2 m2).1 = .item m2.key a) ∧
      m1.key ∈ (ingest (ingest seen m1).2 m2).2 ∧ m2.key ∈ (ingest (ingest seen m1).2 m2).2) ∧
    ((∃ a, (ingest seen m2).1 = .item m2.key a) ∧ (∃ a, (ingest (ingest seen m2).2 m1).1 = .item m1.key a) ∧
      m1.key ∈ (ingest (ingest seen m2).2 m1).2 ∧ m2.key ∈ (ingest (ingest seen m2).2 m1).2) := by
  have ne' : m2.key ≠ m1.key := fun h => ne h.symm
  simp [ingest, f1, f2, ne, ne']

/-- Witness: two different message ids on one channel. -/
example : ((∃ a, (ingest [] ⟨"tg", "1", "dt", "a", none⟩).1 = .item ⟨"tg", "1"⟩ a) ∧
      (∃ a, (ingest (ingest [] ⟨"tg", "1", "dt", "a", none⟩).2 ⟨"tg", "2", "dt", "b", none⟩).1 = .item ⟨"tg", "2"⟩ a) ∧
      (⟨"tg", "1"⟩ : Key) ∈ (ingest (ingest [] ⟨"tg", "1", "dt", "a", none⟩).2 ⟨"tg", "2", "dt", "b", none⟩).2 ∧
      (⟨"tg", "2"⟩ : Key) ∈ (ingest (ingest [] ⟨"tg", "1", "dt", "a", none⟩).2 ⟨"tg", "2", "dt", "b", none⟩).2) ∧
    ((∃ a, (ingest [] ⟨"tg", "2", "dt", "b", none⟩).1 = .item ⟨"tg", "2"⟩ a) ∧
      (∃ a, (ingest (ingest [] ⟨"tg", "2", "dt", "b", none⟩).2 ⟨"tg", "1", "dt", "a", none⟩).1 = .item ⟨"tg", "1"⟩ a) ∧
      (⟨"tg", "1"⟩ : Key) ∈ (ingest (ingest [] ⟨"tg", "2", "dt", "b", none⟩).2 ⟨"tg", "1", "dt", "a", none⟩).2 ∧
      (⟨"tg", "2"⟩ : Key) ∈ (ingest (ingest [] ⟨"tg", "2", "dt", "b", none⟩).2 ⟨"tg", "1", "dt", "a", none⟩).2) :=
  ingest_distinct [] _ _ (by decide) (by decide) (by decide)

/-- A message going out: the channel and the identity it is for, with the text. -/
structure Outbound where
  /-- The channel to send through. -/
  channel : String
  /-- The identity it is for. -/
  toIdentity : String
  /-- The text, as the outcome. -/
  text : String
  deriving DecidableEq, Repr

/-- The outbound message for an item's outcome: through `Addressing.reply`, to the channel of the `reply_to` identity (`channelOf` is the registry, data). -/
def outbound (channelOf : String → Option String) (a : Addressing) (outcomeText : String) : Option Outbound :=
  match reply a outcomeText with
  | none => none
  | some (b, s) =>
    match b.to with
    | none => none
    | some id => (channelOf id).map fun c => ⟨c, id, s⟩

/-- No `reply_to`, nothing goes out. -/
theorem outbound_none_without_reply_to (channelOf : String → Option String) (a : Addressing) (t : String) (h : a.replyTo = none) :
    outbound channelOf a t = none := by
  simp [outbound, reply, h]

/-- Witness. -/
example : outbound (fun _ => some "tg") {} "done" = none := outbound_none_without_reply_to _ _ _ rfl

/-- With a `reply_to` whose identity has a channel, the text goes to that channel, verbatim, for that identity. -/
theorem outbound_routes_to_reply_to (channelOf : String → Option String) (a : Addressing) (t r c : String)
    (hr : a.replyTo = some r) (hc : channelOf r = some c) : outbound channelOf a t = some ⟨c, r, t⟩ := by
  simp [outbound, reply, hr, hc]

/-- Witness. -/
example : outbound (fun n => if n = "dt" then some "tg" else none) ⟨none, none, some "dt", none, none⟩ "done" = some ⟨"tg", "dt", "done"⟩ :=
  outbound_routes_to_reply_to _ _ _ "dt" "tg" rfl (by decide)

/-- An outcome item produced for an inbound item has no `reply_to`, so nothing more goes out for it: reporting terminates. -/
theorem reply_terminates (seen : List Key) (m : Inbound) (k : Key) (a : Addressing) (h : (ingest seen m).1 = .item k a)
    (t : String) (b : Addressing) (s : String) (hb : reply a t = some (b, s)) (channelOf : String → Option String) (t2 : String) :
    b.replyTo = none ∧ reply b t2 = none ∧ outbound channelOf b t2 = none := by
  have _ := h
  have hn := (reply_does_not_chain a t b s hb).1
  exact ⟨hn, (reply_none_iff b t2).2 hn, outbound_none_without_reply_to channelOf b t2 hn⟩

/-- Witness: a message from `dt` is ingested, its outcome item has no `reply_to`. -/
example : ∃ k a b s, (ingest [] ⟨"tg", "1", "dt", "hi", none⟩).1 = .item k a ∧ reply a "done" = some (b, s) ∧ b.replyTo = none :=
  ⟨_, _, _, _, rfl, rfl, rfl⟩

/-! ## JSON Codecs and Error Formatting -/

/-- Typed error for gateway JSON codecs and boundary operations. -/
inductive CodecError where
  | jsonParse (msg : String)
  | missing (field : String)
  | wrongType (field : String)
  | emptyField (field : String)
  deriving DecidableEq, Repr

/-- Human-readable message for `LungSpec.Addressing.Refusal`. -/
def refusalMessage : Refusal → String
  | .notObject => "address payload is not a JSON object"
  | .wrongType field => s!"wrong type for address field: {field}"
  | .profileWithTo => "cannot specify both `profile` and `to`"
  | .unknownIdentity id => s!"unknown identity: {id}"

/-- Human-readable message for `CodecError`. -/
def CodecError.message : CodecError → String
  | .jsonParse msg => s!"json parse error: {msg}"
  | .missing field => s!"missing required field: {field}"
  | .wrongType field => s!"wrong type for field: {field}"
  | .emptyField field => s!"empty value for required field: {field}"

private def trimStr (raw : String) : String :=
  String.ofList ((raw.toList.dropWhile Char.isWhitespace).reverse.dropWhile Char.isWhitespace).reverse

private def requireNonEmpty (field raw : String) : Except CodecError String :=
  let s := trimStr raw
  if s.isEmpty then .error (.emptyField field) else .ok s

private def reqString (j : Json) (field : String) : Except CodecError String :=
  match j.getObjVal? field with
  | .error _ => .error (.missing field)
  | .ok v =>
    match v.getStr? with
    | .ok s => .ok s
    | .error _ => .error (.wrongType field)

private def optNonEmptyString (j : Json) (field : String) : Except CodecError (Option String) :=
  match j.getObjVal? field with
  | .error _ => .ok none
  | .ok .null => .ok none
  | .ok v =>
    match v.getStr? with
    | .error _ => .error (.wrongType field)
    | .ok s =>
      let trimmed := trimStr s
      if trimmed.isEmpty then .error (.emptyField field) else .ok (some trimmed)

/-- Encode a `Key` as JSON (`{"channel", "external_id"}`). -/
def encodeKey (k : Key) : Json :=
  Json.mkObj [("channel", Json.str k.channel), ("external_id", Json.str k.externalId)]

/-- Decode a `Key` from JSON (`{"channel", "external_id"}`). -/
def decodeKey (j : Json) : Except CodecError Key := do
  let ch ← requireNonEmpty "channel" (← reqString j "channel")
  let eid ← requireNonEmpty "external_id" (← reqString j "external_id")
  pure ⟨ch, eid⟩

/-- Decode an `Inbound` message from JSON. -/
def decodeInbound (j : Json) : Except CodecError Inbound := do
  let channel ← requireNonEmpty "channel" (← reqString j "channel")
  let externalId ← requireNonEmpty "external_id" (← reqString j "external_id")
  let sender ← requireNonEmpty "sender" (← reqString j "sender")
  let text ← reqString j "text"
  let to ← optNonEmptyString j "to"
  pure { channel, externalId, sender, text, to }

/-- Parse and decode an `Inbound` message from raw JSON text. -/
def parseInbound (raw : String) : Except CodecError Inbound := do
  let j ← match Json.parse raw with
    | .ok j => .ok j
    | .error e => .error (.jsonParse e)
  decodeInbound j

/-- Encode an `Outbound` message as JSON. -/
def encodeOutbound (o : Outbound) : Json :=
  Json.mkObj [
    ("channel", Json.str o.channel),
    ("to_identity", Json.str o.toIdentity),
    ("text", Json.str o.text)
  ]

/-! ## Codec Theorems and Non-Vacuity Witnesses -/

private theorem str_append_ne_empty {a b : String} (ha : a ≠ "") : a ++ b ≠ "" := by
  intro h
  have hsz : (a ++ b).utf8ByteSize = 0 := by rw [h]; rfl
  rw [String.utf8ByteSize_append] at hsz
  have ha0 : a.utf8ByteSize = 0 := by omega
  have hae : a = "" := by
    cases a with
    | ofByteArray data hwf =>
      have : data.size = 0 := ha0
      cases data with
      | mk arr =>
        have : arr.size = 0 := this
        have : arr = #[] := Array.eq_empty_of_size_eq_zero this
        subst this
        rfl
  exact ha hae

/-- Every `Refusal` formats to a non-empty human-readable message. -/
theorem refusalMessage_nonempty (r : Refusal) : refusalMessage r ≠ "" := by
  cases r with
  | notObject => decide
  | profileWithTo => decide
  | wrongType field =>
    change "wrong type for address field: " ++ toString field ≠ ""
    exact str_append_ne_empty (by decide)
  | unknownIdentity id =>
    change "unknown identity: " ++ toString id ≠ ""
    exact str_append_ne_empty (by decide)

/-- Every `CodecError` formats to a non-empty human-readable message. -/
theorem codecError_message_nonempty (e : CodecError) : e.message ≠ "" := by
  cases e with
  | jsonParse msg =>
    change "json parse error: " ++ toString msg ≠ ""
    exact str_append_ne_empty (by decide)
  | missing field =>
    change "missing required field: " ++ toString field ≠ ""
    exact str_append_ne_empty (by decide)
  | wrongType field =>
    change "wrong type for field: " ++ toString field ≠ ""
    exact str_append_ne_empty (by decide)
  | emptyField field =>
    change "empty value for required field: " ++ toString field ≠ ""
    exact str_append_ne_empty (by decide)

/-- Round-trip: `decodeKey (encodeKey k) = .ok k` when `channel` and `externalId` are trimmed and non-empty. -/
theorem decodeKey_encodeKey (k : Key)
    (hchTrim : trimStr k.channel = k.channel) (hchNe : k.channel.isEmpty = false)
    (heidTrim : trimStr k.externalId = k.externalId) (heidNe : k.externalId.isEmpty = false) :
    decodeKey (encodeKey k) = .ok k := by
  have hc : (encodeKey k).getObjVal? "channel" = .ok (.str k.channel) := by
    simp +decide [encodeKey, Json.mkObj, SMap.ofList, SMap.insert, SMap.insertEntry, SMap.empty,
      Json.getObjVal?, SMap.get?, SMap.lookup, pure, Except.pure]
  have he : (encodeKey k).getObjVal? "external_id" = .ok (.str k.externalId) := by
    simp +decide [encodeKey, Json.mkObj, SMap.ofList, SMap.insert, SMap.insertEntry, SMap.empty,
      Json.getObjVal?, SMap.get?, SMap.lookup, pure, Except.pure]
  simp only [decodeKey, reqString, hc, he, Json.getStr?, requireNonEmpty,
    bind, Except.bind, pure, Except.pure]
  simp [hchTrim, hchNe, heidTrim, heidNe]

/-- Fail-closed: `decodeKey` refuses a missing `channel` field with `.missing "channel"`. -/
theorem decodeKey_missing_channel (j : Json) (e : String) (h : j.getObjVal? "channel" = .error e) :
    decodeKey j = .error (.missing "channel") := by
  simp [decodeKey, reqString, h, bind, Except.bind]

/-- Fail-closed: `decodeKey` refuses a non-string `channel` field with `.wrongType "channel"`. -/
theorem decodeKey_wrongType_channel (j v : Json) (hv : j.getObjVal? "channel" = .ok v)
    (hnot : ∀ s, v ≠ .str s) :
    decodeKey j = .error (.wrongType "channel") := by
  cases v with
  | str s => exact absurd rfl (hnot s)
  | null | bool _ | num _ | arr _ | obj _ =>
    simp [decodeKey, reqString, hv, Json.getStr?, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]

/-- Fail-closed: `decodeKey` refuses an empty/whitespace-only `channel` field with `.emptyField "channel"`. -/
theorem decodeKey_empty_channel (j : Json) (s : String) (hs : j.getObjVal? "channel" = .ok (.str s))
    (hempty : (trimStr s).isEmpty = true) :
    decodeKey j = .error (.emptyField "channel") := by
  simp [decodeKey, reqString, hs, Json.getStr?, requireNonEmpty, hempty,
    bind, Except.bind, pure, Except.pure]

/-- Fail-closed: `parseInbound` refuses invalid JSON text with `.jsonParse`. -/
theorem parseInbound_bad_json (raw e : String) (h : Json.parse raw = .error e) :
    parseInbound raw = .error (.jsonParse e) := by
  simp [parseInbound, h, bind, Except.bind]

/-- `parseInbound` delegates parsed JSON objects directly to `decodeInbound`. -/
theorem parseInbound_ok_json (raw : String) (j : Json) (h : Json.parse raw = .ok j) :
    parseInbound raw = decodeInbound j := by
  simp [parseInbound, h, bind, Except.bind]

/-- `encodeOutbound` writes `channel`, `to_identity`, and `text` fields cleanly. -/
theorem encodeOutbound_fields (o : Outbound) :
    (encodeOutbound o).getObjVal? "channel" = .ok (.str o.channel) ∧
    (encodeOutbound o).getObjVal? "to_identity" = .ok (.str o.toIdentity) ∧
    (encodeOutbound o).getObjVal? "text" = .ok (.str o.text) := by
  simp +decide [encodeOutbound, Json.mkObj, SMap.ofList, SMap.insert, SMap.insertEntry, SMap.empty,
    Json.getObjVal?, SMap.get?, SMap.lookup, pure, Except.pure]

/-- Fail-closed: `decodeInbound` refuses missing `channel` with `.missing "channel"`. -/
theorem decodeInbound_missing_channel (j : Json) (e : String) (h : j.getObjVal? "channel" = .error e) :
    decodeInbound j = .error (.missing "channel") := by
  simp [decodeInbound, reqString, h, bind, Except.bind]

/-- Fail-closed: `decodeInbound` refuses empty/whitespace-only `sender` when `channel` and `external_id` are valid. -/
theorem decodeInbound_empty_sender (j : Json) (ch eid snd : String)
    (hch : j.getObjVal? "channel" = .ok (.str ch)) (hchNe : (trimStr ch).isEmpty = false)
    (heid : j.getObjVal? "external_id" = .ok (.str eid)) (heidNe : (trimStr eid).isEmpty = false)
    (hsnd : j.getObjVal? "sender" = .ok (.str snd)) (hsndEmpty : (trimStr snd).isEmpty = true) :
    decodeInbound j = .error (.emptyField "sender") := by
  simp [decodeInbound, reqString, hch, heid, hsnd, Json.getStr?, requireNonEmpty, hchNe, heidNe, hsndEmpty,
    bind, Except.bind, pure, Except.pure]

/-- Round-trip: `decodeInbound` decodes an inbound JSON object when required fields are trimmed and non-empty. -/
theorem decodeInbound_fields (m : Inbound)
    (hchTrim : trimStr m.channel = m.channel) (hchNe : m.channel.isEmpty = false)
    (heidTrim : trimStr m.externalId = m.externalId) (heidNe : m.externalId.isEmpty = false)
    (hsndTrim : trimStr m.sender = m.sender) (hsndNe : m.sender.isEmpty = false)
    (hto : ∀ t, m.to = some t → trimStr t = t ∧ t.isEmpty = false) :
    decodeInbound (Json.mkObj ([
      ("channel", .str m.channel),
      ("external_id", .str m.externalId),
      ("sender", .str m.sender),
      ("text", .str m.text)
    ] ++ match m.to with | none => [("to", .null)] | some t => [("to", .str t)])) = .ok m := by
  cases hmt : m.to with
  | none =>
    let l : List (String × Json) := [("channel", .str m.channel), ("external_id", .str m.externalId), ("sender", .str m.sender), ("text", .str m.text), ("to", .null)]
    have hch : (Json.mkObj l).getObjVal? "channel" = .ok (.str m.channel) := Records.mkObj_get l ["channel", "external_id", "sender", "text", "to"] rfl (by decide) (by simp [l])
    have heid : (Json.mkObj l).getObjVal? "external_id" = .ok (.str m.externalId) := Records.mkObj_get l ["channel", "external_id", "sender", "text", "to"] rfl (by decide) (by simp [l])
    have hsnd : (Json.mkObj l).getObjVal? "sender" = .ok (.str m.sender) := Records.mkObj_get l ["channel", "external_id", "sender", "text", "to"] rfl (by decide) (by simp [l])
    have htxt : (Json.mkObj l).getObjVal? "text" = .ok (.str m.text) := Records.mkObj_get l ["channel", "external_id", "sender", "text", "to"] rfl (by decide) (by simp [l])
    have hto0 : (Json.mkObj l).getObjVal? "to" = .ok .null := Records.mkObj_get l ["channel", "external_id", "sender", "text", "to"] rfl (by decide) (by simp [l])
    change decodeInbound (Json.mkObj l) = .ok m
    simp [decodeInbound, reqString, optNonEmptyString, requireNonEmpty, hch, heid, hsnd, htxt, hto0,
      Json.getStr?, hchTrim, hchNe, heidTrim, heidNe, hsndTrim, hsndNe,
      bind, Except.bind, pure, Except.pure]
    cases m; simp at hmt; subst hmt; rfl
  | some t =>
    obtain ⟨htTrim, htNe⟩ := hto t hmt
    let l : List (String × Json) := [("channel", .str m.channel), ("external_id", .str m.externalId), ("sender", .str m.sender), ("text", .str m.text), ("to", .str t)]
    have hch : (Json.mkObj l).getObjVal? "channel" = .ok (.str m.channel) := Records.mkObj_get l ["channel", "external_id", "sender", "text", "to"] rfl (by decide) (by simp [l])
    have heid : (Json.mkObj l).getObjVal? "external_id" = .ok (.str m.externalId) := Records.mkObj_get l ["channel", "external_id", "sender", "text", "to"] rfl (by decide) (by simp [l])
    have hsnd : (Json.mkObj l).getObjVal? "sender" = .ok (.str m.sender) := Records.mkObj_get l ["channel", "external_id", "sender", "text", "to"] rfl (by decide) (by simp [l])
    have htxt : (Json.mkObj l).getObjVal? "text" = .ok (.str m.text) := Records.mkObj_get l ["channel", "external_id", "sender", "text", "to"] rfl (by decide) (by simp [l])
    have hto0 : (Json.mkObj l).getObjVal? "to" = .ok (.str t) := Records.mkObj_get l ["channel", "external_id", "sender", "text", "to"] rfl (by decide) (by simp [l])
    change decodeInbound (Json.mkObj l) = .ok m
    simp [decodeInbound, reqString, optNonEmptyString, requireNonEmpty, hch, heid, hsnd, htxt, hto0,
      Json.getStr?, hchTrim, hchNe, heidTrim, heidNe, hsndTrim, hsndNe, htTrim, htNe,
      bind, Except.bind, pure, Except.pure]
    cases m; simp at hmt; subst hmt; rfl

/-- Witness: `decodeKey` round-trips `encodeKey` on a concrete key. -/
example : decodeKey (encodeKey ⟨"tg", "42"⟩) = .ok ⟨"tg", "42"⟩ :=
  decodeKey_encodeKey ⟨"tg", "42"⟩ rfl rfl rfl rfl

/-- Witness: `decodeKey` refuses missing `channel`, wrong-type `channel`, and blank `channel`. -/
example :
    decodeKey (Json.mkObj [("external_id", .str "42")]) = .error (.missing "channel") ∧
    decodeKey (Json.mkObj [("channel", .num 1), ("external_id", .str "42")]) = .error (.wrongType "channel") ∧
    decodeKey (Json.mkObj [("channel", .str "  "), ("external_id", .str "42")]) = .error (.emptyField "channel") :=
  ⟨rfl, rfl, decodeKey_empty_channel _ "  " rfl rfl⟩

/-- Witness: `decodeInbound` decodes addressed and unaddressed payloads, and fails closed on bad JSON or empty sender. -/
example :
    decodeInbound (Json.mkObj [
      ("channel", .str "tg"),
      ("external_id", .str "42"),
      ("sender", .str "dt"),
      ("text", .str "hi"),
      ("to", .str "cookie")
    ]) = .ok ⟨"tg", "42", "dt", "hi", some "cookie"⟩ ∧
    decodeInbound (Json.mkObj [
      ("channel", .str "tg"),
      ("external_id", .str "43"),
      ("sender", .str "dt"),
      ("text", .str "yo"),
      ("to", .null)
    ]) = .ok ⟨"tg", "43", "dt", "yo", none⟩ ∧
    (∀ e, Json.parse "{bad" = .error e → parseInbound "{bad" = .error (.jsonParse e)) ∧
    decodeInbound (Json.mkObj [
      ("channel", .str "tg"),
      ("external_id", .str "44"),
      ("sender", .str "   "),
      ("text", .str "hi")
    ]) = .error (.emptyField "sender") :=
  ⟨rfl, rfl, fun e h => parseInbound_bad_json "{bad" e h,
    decodeInbound_empty_sender _ "tg" "44" "   " rfl rfl rfl rfl rfl rfl⟩

/-- Witness: `encodeOutbound` encodes all three fields and `refusalMessage` / `CodecError.message` are non-empty. -/
example :
    (encodeOutbound ⟨"tg", "dt", "done"⟩).getObjVal? "channel" = .ok (.str "tg") ∧
    (encodeOutbound ⟨"tg", "dt", "done"⟩).getObjVal? "to_identity" = .ok (.str "dt") ∧
    (encodeOutbound ⟨"tg", "dt", "done"⟩).getObjVal? "text" = .ok (.str "done") ∧
    refusalMessage .notObject ≠ "" ∧
    CodecError.message (.missing "channel") ≠ "" :=
  ⟨rfl, rfl, rfl, refusalMessage_nonempty .notObject, codecError_message_nonempty (.missing "channel")⟩

end LungSpec.Gateway
