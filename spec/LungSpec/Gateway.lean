import LungSpec.Addressing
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
open LungSpec.Addressing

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

end LungSpec.Gateway
