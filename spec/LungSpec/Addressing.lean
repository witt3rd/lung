import LeanJson.Compat
import LungSpec.WorkItem
/-! # LungSpec.Addressing: the address of an inbox item (decision 0029, "The inbox"; 0028), as a pure spec

ONE queue, items addressed by an OPTIONAL identity. Today's pool items (`LungSpec.WorkItem`: `intent`, `done_when`, `files`, `project`, ...) have none of the new fields and stay valid: the new fields are all
optional and live in the SAME JSON object. The five fields (each an optional string; absent and null are none):

* `to`: an identity name; absent: a nameless worker.
* `profile`: needed only when `to` is absent (with `to` it is the identity's, so giving both is the typed refusal `profileWithTo`).
* `reply_to`: an identity name; the item's outcome is ALSO an item addressed there.
* `about`: the id of a running item: a STEER, read by the instance working on that item at its next boundary and NOT claimable as new work meanwhile; once that item has ended it is claimable like any other.
* `thread`: a key; the order within a conversation is a property of the item, not another inbox.

* `decode` reads only those five members of an object (every other key is ignored) or refuses: `notObject`, `wrongType field` (the first field, in the order above, that is neither absent, null nor a string), `profileWithTo`.
  `encode` writes the present fields only.
* `route identityProfile defaultProfile a`: the `Target` (the profile to start, the identity to attach). With `to`, the identity's profile from the lookup the caller passes (data), an unknown identity is
  `unknownIdentity id`; without, the item's `profile`, else `defaultProfile`, the caller's data and never a default of this module. (`route` leaves the combination `to` + `profile` to `decode`, which refuses it.)
* `claimable a running`: false exactly when `about` names an item in `running`.
* `reply a text`: none without `reply_to`; else the outcome item, addressed to `reply_to`, in the same thread, with no `about`, no `reply_to` and no `profile`.

Proved, each beside a non-vacuity witness: `decode_encode`, `decode_empty_object`, `decode_ignores_other_keys`, `decode_refuses_wrong_type`, `decode_refuses_profile_with_to`, `route_identity`,
`route_worker_default`, `route_unknown_identity_refused`, `claimable_iff`, `claimable_no_about`, `steer_ended_claimable`, `reply_none_iff`, `reply_addressed_to_reply_to`, `reply_keeps_thread`,
`reply_does_not_chain`. Also `today_item_decodes_unchanged` (an item as `WorkItem.encode` writes it decodes to the all-none address).

Not proved: that the queue stores the object as written (the pool's contract), and that `running` is the true set of items now worked (the caller's data). -/
namespace LungSpec.Addressing
open LeanJson.Compat

/-- The address of an item: five optional fields. -/
structure Addressing where
  /-- An identity name; none: a nameless worker. -/
  to : Option String := none
  /-- The profile of a nameless worker; with `to` it is the identity's. -/
  profile : Option String := none
  /-- An identity the outcome is also sent to. -/
  replyTo : Option String := none
  /-- The id of a running item this item steers. -/
  about : Option String := none
  /-- A conversation key. -/
  thread : Option String := none
  deriving DecidableEq, Repr

/-- Why an address is refused. -/
inductive Refusal where
  /-- The item is not a JSON object. -/
  | notObject
  /-- The named field is present and is not a string. -/
  | wrongType (field : String)
  /-- A `profile` was given together with `to`. -/
  | profileWithTo
  /-- The identity named by `to` is not in the registry. -/
  | unknownIdentity (id : String)
  deriving DecidableEq, Repr

/-- The five members this module reads. -/
def known : List String := ["to", "profile", "reply_to", "about", "thread"]

/-- The member of an object, or none when absent. -/
def raw (j : Json) (k : String) : Option Json := (j.getObjVal? k).toOption

/-- A member that is neither absent, null nor a string. -/
def bad : Option Json → Bool
  | none => false
  | some Json.null => false
  | some (Json.str _) => false
  | some _ => true

/-- An optional string: absent and null are none, a string is some, the rest is `wrongType`. -/
def optStr (k : String) : Option Json → Except Refusal (Option String)
  | none => .ok none
  | some Json.null => .ok none
  | some (Json.str s) => .ok (some s)
  | some _ => .error (.wrongType k)

/-- The address from a way to look a member up: the only place the five names are spelled. -/
def decodeFields (g : String → Option Json) : Except Refusal Addressing := do
  let to ← optStr "to" (g "to")
  let profile ← optStr "profile" (g "profile")
  let replyTo ← optStr "reply_to" (g "reply_to")
  let about ← optStr "about" (g "about")
  let thread ← optStr "thread" (g "thread")
  if to.isSome && profile.isSome then .error .profileWithTo else pure { to, profile, replyTo, about, thread }

/-- Decode the address of a pool item. -/
def decode (j : Json) : Except Refusal Addressing :=
  match j with
  | Json.obj _ => decodeFields (raw j)
  | _ => .error .notObject

/-- The member for one present field. -/
def member (k : String) : Option String → List (String × Json)
  | none => []
  | some s => [(k, Json.str s)]

/-- The object of the present fields only. -/
def encode (a : Addressing) : Json :=
  Json.mkObj (member "to" a.to ++ member "profile" a.profile ++ member "reply_to" a.replyTo ++ member "about" a.about ++ member "thread" a.thread)

/-- An address `decode` accepts: no `profile` beside a `to`. -/
def Addressing.valid (a : Addressing) : Bool := !(a.to.isSome && a.profile.isSome)

/-- The round trip: an accepted address is decoded back from its encoding. -/
theorem decode_encode (a : Addressing) (hv : a.valid = true) : decode (encode a) = .ok a := by
  obtain ⟨t, p, r, b, h⟩ := a
  cases t <;> cases p <;> cases r <;> cases b <;> cases h <;>
    first
    | (simp [Addressing.valid] at hv; done)
    | simp +decide [decode, encode, decodeFields, raw, member, Json.mkObj, SMap.ofList, SMap.insert, SMap.insertEntry, SMap.empty, Json.getObjVal?, SMap.get?, SMap.lookup, optStr, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw, Except.toOption]

/-- Witness: an address with every field a valid one allows, and the all-none one. -/
example : decode (encode ⟨none, some "worker", some "chief", some "item7", some "t1"⟩) = .ok ⟨none, some "worker", some "chief", some "item7", some "t1"⟩ :=
  decode_encode _ (by decide)

example : decode (encode ⟨some "cookie", none, some "chief", none, some "t1"⟩) = .ok ⟨some "cookie", none, some "chief", none, some "t1"⟩ :=
  decode_encode _ (by decide)

example : decode (encode {}) = .ok {} := decode_encode _ (by decide)

/-- An object holding none of the five members (today's items) decodes to the all-none address. -/
theorem decode_empty_object (m : SMap Json) (none5 : ∀ k ∈ known, raw (Json.obj m) k = none) :
    decode (Json.obj m) = .ok {} := by
  unfold decode decodeFields
  rw [none5 "to" (by simp [known]), none5 "profile" (by simp [known]), none5 "reply_to" (by simp [known]),
    none5 "about" (by simp [known]), none5 "thread" (by simp [known])]
  rfl

/-- Witness: the empty object, and an object with only a null member. -/
example : decode (Json.mkObj []) = .ok {} := rfl

example : decode (Json.mkObj [("to", Json.null), ("thread", Json.null)]) = .ok {} := rfl

example : decode (Json.obj (SMap.empty : SMap Json)) = .ok {} :=
  decode_empty_object _ (by intro k _; rfl)

/-- Today's pool items, as `WorkItem.encode` writes them, decode to the all-none address. -/
theorem today_item_decodes_unchanged (i : WorkItem.Item) : decode (WorkItem.encode i) = .ok {} := by
  simp +decide [WorkItem.encode, WorkItem.build, Json.mkObj, SMap.ofList, SMap.insert, SMap.insertEntry, SMap.empty,
    decode, decodeFields, raw, Json.getObjVal?, SMap.get?, SMap.lookup, optStr, bind, Except.bind, pure, Except.pure,
    throw, throwThe, MonadExceptOf.throw, Except.toOption]

private theorem lookup_insertEntry_ne {α : Type} {k k' : String} {v : α} (hne : k ≠ k') :
    ∀ l : List (String × α), SMap.lookup k (SMap.insertEntry k' v l) = SMap.lookup k l
  | [] => by simp +decide [SMap.insertEntry, SMap.lookup, hne]
  | (k'', v'') :: t => by
    unfold SMap.insertEntry
    split
    · simp [SMap.lookup, hne]
    · split
      · rename_i heq; subst heq; simp [SMap.lookup, hne]
      · by_cases h1 : k = k''
        · subst h1; simp [SMap.lookup]
        · simp [SMap.lookup, h1, lookup_insertEntry_ne hne t]

/-- Adding a member that is none of the five changes nothing. -/
theorem decode_ignores_other_keys (m : SMap Json) (_wf : m.WF) (k : String) (v : Json)
    (unknown : k ∉ known) : decode (Json.obj (m.insert k v)) = decode (Json.obj m) := by
  have same : ∀ a ∈ known, raw (Json.obj (m.insert k v)) a = raw (Json.obj m) a := by
    intro a ha
    have hne : k ≠ a := fun h => unknown (h ▸ ha)
    unfold raw Json.getObjVal?
    have h1 : (m.insert k v).get? a = m.get? a := lookup_insertEntry_ne (Ne.symm hne) m.entries
    simp only [h1]
  unfold decode decodeFields
  rw [same "to" (by simp [known]), same "profile" (by simp [known]), same "reply_to" (by simp [known]),
    same "about" (by simp [known]), same "thread" (by simp [known])]

/-- Witness: the extra key `intent` changes nothing. -/
example : decode (Json.obj ((SMap.empty : SMap Json).insert "intent" (Json.str "x"))) =
    decode (Json.obj (SMap.empty : SMap Json)) :=
  decode_ignores_other_keys _ SMap.wf_empty "intent" _ (by decide)

theorem optStr_ok (k : String) (o : Option Json) (h : bad o = false) : ∃ x, optStr k o = .ok x := by
  rcases o with _ | _ | _ | _ | _ | _ | _ <;> simp [bad, optStr] at h ⊢

theorem optStr_bad (k : String) (o : Option Json) (h : bad o = true) : optStr k o = .error (.wrongType k) := by
  rcases o with _ | _ | _ | _ | _ | _ | _ <;> simp [bad, optStr] at h ⊢

/-- A field of the wrong type is refused, naming it (when no field before it is wrong too). -/
theorem decode_refuses_wrong_type (j : Json) (isObj : ∃ m, j = Json.obj m) (k : String) (hk : k ∈ known)
    (hbad : bad (raw j k) = true)
    (before : ∀ f ∈ known, f ≠ k → bad (raw j f) = false ∨ known.idxOf k < known.idxOf f) :
    decode j = .error (.wrongType k) := by
  obtain ⟨m, rfl⟩ := isObj
  have fine : ∀ f ∈ known, f ≠ k → known.idxOf f < known.idxOf k → bad (raw (Json.obj m) f) = false := by
    intro f hf hne hlt
    rcases before f hf hne with h | h
    · exact h
    · omega
  simp only [known, List.mem_cons, List.not_mem_nil, or_false] at hk
  unfold decode decodeFields
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · rw [optStr_bad _ _ hbad]; rfl
  · obtain ⟨x, hx⟩ := optStr_ok "to" (raw (Json.obj m) "to") (fine "to" (by simp [known]) (by decide) (by decide))
    rw [hx, optStr_bad _ _ hbad]; rfl
  · obtain ⟨x, hx⟩ := optStr_ok "to" (raw (Json.obj m) "to") (fine "to" (by simp [known]) (by decide) (by decide))
    obtain ⟨y, hy⟩ := optStr_ok "profile" (raw (Json.obj m) "profile") (fine "profile" (by simp [known]) (by decide) (by decide))
    rw [hx, hy, optStr_bad _ _ hbad]; rfl
  · obtain ⟨x, hx⟩ := optStr_ok "to" (raw (Json.obj m) "to") (fine "to" (by simp [known]) (by decide) (by decide))
    obtain ⟨y, hy⟩ := optStr_ok "profile" (raw (Json.obj m) "profile") (fine "profile" (by simp [known]) (by decide) (by decide))
    obtain ⟨z, hz⟩ := optStr_ok "reply_to" (raw (Json.obj m) "reply_to") (fine "reply_to" (by simp [known]) (by decide) (by decide))
    rw [hx, hy, hz, optStr_bad _ _ hbad]; rfl
  · obtain ⟨x, hx⟩ := optStr_ok "to" (raw (Json.obj m) "to") (fine "to" (by simp [known]) (by decide) (by decide))
    obtain ⟨y, hy⟩ := optStr_ok "profile" (raw (Json.obj m) "profile") (fine "profile" (by simp [known]) (by decide) (by decide))
    obtain ⟨z, hz⟩ := optStr_ok "reply_to" (raw (Json.obj m) "reply_to") (fine "reply_to" (by simp [known]) (by decide) (by decide))
    obtain ⟨w, hw⟩ := optStr_ok "about" (raw (Json.obj m) "about") (fine "about" (by simp [known]) (by decide) (by decide))
    rw [hx, hy, hz, hw, optStr_bad _ _ hbad]; rfl

/-- Witness: a numeric `about` is refused naming `about`, and so is a boolean `to`. -/
example : decode (Json.mkObj [("about", (7 : Nat)), ("thread", Json.str "t")]) = .error (.wrongType "about") := rfl

example : decode (Json.mkObj [("to", Json.bool true)]) = .error (.wrongType "to") := rfl

/-- A `profile` together with a `to` is refused, whatever the other fields hold when they are strings, null or absent. -/
theorem decode_refuses_profile_with_to (j : Json) (isObj : ∃ m, j = Json.obj m) (t p : String)
    (ht : raw j "to" = some (Json.str t)) (hp : raw j "profile" = some (Json.str p))
    (hr : bad (raw j "reply_to") = false) (ha : bad (raw j "about") = false) (hh : bad (raw j "thread") = false) :
    decode j = .error .profileWithTo := by
  obtain ⟨m, rfl⟩ := isObj
  obtain ⟨x, hx⟩ := optStr_ok "reply_to" (raw (Json.obj m) "reply_to") hr
  obtain ⟨y, hy⟩ := optStr_ok "about" (raw (Json.obj m) "about") ha
  obtain ⟨z, hz⟩ := optStr_ok "thread" (raw (Json.obj m) "thread") hh
  unfold decode decodeFields
  rw [ht, hp, hx, hy, hz]
  rfl

/-- Witness: `to` and `profile` both given. -/
example : decode (Json.mkObj [("to", Json.str "cookie"), ("profile", Json.str "worker")]) = .error .profileWithTo :=
  decode_refuses_profile_with_to _ ⟨_, rfl⟩ "cookie" "worker" rfl rfl rfl rfl rfl

/-- Where an item goes: the profile to start and the identity to attach, if any. -/
structure Target where
  /-- The profile of the instance. -/
  profile : String
  /-- The identity it attaches (its memory), none for a nameless worker. -/
  identity : Option String
  deriving DecidableEq, Repr

/-- The target of an item. `identityProfile` is the registry (data) and `defaultProfile` the caller's own: this module has none. -/
def route (identityProfile : String → Option String) (defaultProfile : String) (a : Addressing) : Except Refusal Target :=
  match a.to with
  | some id =>
    match identityProfile id with
    | some p => .ok ⟨p, some id⟩
    | none => .error (.unknownIdentity id)
  | none => .ok ⟨a.profile.getD defaultProfile, none⟩

/-- With `to`, the target is the identity's profile (from the lookup), attached as that identity; the item's own `profile` plays no part. -/
theorem route_identity (lk : String → Option String) (d : String) (a : Addressing) (id p : String)
    (ht : a.to = some id) (hl : lk id = some p) : route lk d a = .ok ⟨p, some id⟩ := by
  simp [route, ht, hl]

/-- Witness. -/
example : route (fun n => if n = "cookie" then some "being" else none) "worker" ⟨some "cookie", none, none, none, none⟩ = .ok ⟨"being", some "cookie"⟩ :=
  route_identity _ _ _ "cookie" "being" rfl (by decide)

/-- Without `to` and without `profile`, the caller's default, unattached. -/
theorem route_worker_default (lk : String → Option String) (d : String) (a : Addressing)
    (ht : a.to = none) (hp : a.profile = none) : route lk d a = .ok ⟨d, none⟩ := by
  simp [route, ht, hp]

/-- Witness. -/
example : route (fun _ => none) "worker" {} = .ok ⟨"worker", none⟩ := route_worker_default _ _ _ rfl rfl

/-- Without `to`, the item's own `profile`. -/
theorem route_worker_profile (lk : String → Option String) (d : String) (a : Addressing) (p : String)
    (ht : a.to = none) (hp : a.profile = some p) : route lk d a = .ok ⟨p, none⟩ := by
  simp [route, ht, hp]

/-- Witness. -/
example : route (fun _ => none) "worker" ⟨none, some "judge", none, none, none⟩ = .ok ⟨"judge", none⟩ :=
  route_worker_profile _ _ _ "judge" rfl rfl

/-- An identity the registry does not know is refused, naming it. -/
theorem route_unknown_identity_refused (lk : String → Option String) (d : String) (a : Addressing) (id : String)
    (ht : a.to = some id) (hl : lk id = none) : route lk d a = .error (.unknownIdentity id) := by
  simp [route, ht, hl]

/-- Witness. -/
example : route (fun _ => none) "worker" ⟨some "ghost", none, none, none, none⟩ = .error (.unknownIdentity "ghost") :=
  route_unknown_identity_refused _ _ _ "ghost" rfl rfl

/-- Whether a worker may claim the item: a steer (`about` a running item) is read by that item's instance, not claimed. `running` is the ids of the items now being worked. -/
def claimable (a : Addressing) (running : List String) : Bool :=
  match a.about with
  | none => true
  | some r => !decide (r ∈ running)

/-- Not claimable exactly when `about` is an item now running. -/
theorem claimable_iff (a : Addressing) (running : List String) :
    claimable a running = false ↔ ∃ r, a.about = some r ∧ r ∈ running := by
  unfold claimable
  rcases h : a.about with _ | r <;> simp

/-- Witness: a steer of a running item is not claimable, and the same steer with nothing running is. -/
example : claimable ⟨none, none, none, some "i1", none⟩ ["i0", "i1"] = false := (claimable_iff _ _).2 ⟨"i1", rfl, by decide⟩

example : claimable ⟨none, none, none, some "i1", none⟩ [] = true := rfl

/-- An item with no `about` is always claimable. -/
theorem claimable_no_about (a : Addressing) (running : List String) (h : a.about = none) : claimable a running = true := by
  simp [claimable, h]

/-- Witness. -/
example : claimable {} ["i1"] = true := claimable_no_about _ _ rfl

/-- A steer whose item is not running (it has ended) is claimable like any other. -/
theorem steer_ended_claimable (a : Addressing) (running : List String) (r : String) (h : a.about = some r) (ended : r ∉ running) :
    claimable a running = true := by
  simp [claimable, h, ended]

/-- Witness. -/
example : claimable ⟨none, none, none, some "i9", none⟩ ["i1", "i2"] = true := steer_ended_claimable _ _ "i9" rfl (by decide)

/-- The outcome item, when the item asked for a reply: addressed to `reply_to`, in the same thread, with the text. -/
def reply (a : Addressing) (outcomeText : String) : Option (Addressing × String) :=
  match a.replyTo with
  | none => none
  | some r => some ({ to := some r, thread := a.thread }, outcomeText)

/-- There is a reply item exactly when the item has a `reply_to`. -/
theorem reply_none_iff (a : Addressing) (t : String) : reply a t = none ↔ a.replyTo = none := by
  unfold reply
  rcases h : a.replyTo with _ | r <;> simp

/-- Witness: no `reply_to`, no reply; with one, a reply. -/
example : reply {} "done" = none := (reply_none_iff _ _).2 rfl

example : reply ⟨none, some "w", some "chief", none, none⟩ "done" = some (⟨some "chief", none, none, none, none⟩, "done") := rfl

/-- The reply item is addressed to the `reply_to` and carries the text. -/
theorem reply_addressed_to_reply_to (a : Addressing) (t : String) (b : Addressing) (s : String) (h : reply a t = some (b, s)) :
    b.to = a.replyTo ∧ s = t := by
  unfold reply at h
  rcases hr : a.replyTo with _ | r <;> simp [hr] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨rfl, rfl⟩

/-- Witness. -/
example : ∃ b s, reply ⟨none, none, some "chief", none, some "t"⟩ "ok" = some (b, s) ∧ b.to = some "chief" ∧ s = "ok" :=
  ⟨_, _, rfl, rfl, rfl⟩

/-- The reply is in the same thread. -/
theorem reply_keeps_thread (a : Addressing) (t : String) (b : Addressing) (s : String) (h : reply a t = some (b, s)) :
    b.thread = a.thread := by
  unfold reply at h
  rcases hr : a.replyTo with _ | r <;> simp [hr] at h
  obtain ⟨rfl, rfl⟩ := h
  rfl

/-- Witness. -/
example : ∃ b s, reply ⟨none, none, some "chief", none, some "t"⟩ "ok" = some (b, s) ∧ b.thread = some "t" :=
  ⟨_, _, rfl, rfl⟩

/-- A reply never asks for another reply, steers nothing and names no profile, so reporting terminates. -/
theorem reply_does_not_chain (a : Addressing) (t : String) (b : Addressing) (s : String) (h : reply a t = some (b, s)) :
    b.replyTo = none ∧ b.about = none ∧ b.profile = none := by
  unfold reply at h
  rcases hr : a.replyTo with _ | r <;> simp [hr] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨rfl, rfl, rfl⟩

/-- Witness: a reply to a reply-asking item has no `reply_to`, so `reply` of it is none. -/
example : ∃ b s, reply ⟨none, none, some "chief", some "i1", none⟩ "ok" = some (b, s) ∧ b.replyTo = none ∧ reply b "again" = none :=
  ⟨_, _, rfl, rfl, rfl⟩

end LungSpec.Addressing
