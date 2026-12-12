import LeanJson.Compat
import LungSpec.WorkItem
import LungSpec.Addressing
import LungSpec.ToolPorts
/-! # LungSpec.SendTool: the two agent tools of the one inbox, `send` and `outcome` (decision 0029, "Delegation is a tool, not a role"), as a pure spec

STATUS: unwired (nothing imports it; no `impl/` binds it yet). The spec lands first, the wiring after (step 3 of the mesh plan).

What the retired steward and chief had as verbs (delegate, validate, rework, land, steer) is ONE `send` and ONE `outcome`; any instance may call either.

* `send`: puts one item on the one queue. Its arguments are the work (`WorkItem`: `project` (the domain), `intent`, `done_when`, optional `files`) and the address (`Addressing`: optional `to`,
  `profile`, `reply_to`, `about`, `thread`) in ONE JSON object. `decodeSend` feeds that same object to `WorkItem.decode` and to `Addressing.decode` (each ignores the keys that are not its own) and
  decides nothing itself: the required names (`intent`, `done_when`, `project`) are the work item's. `encodeSend` writes the queue item's body: the members of `WorkItem.encode` and of
  `Addressing.encode` in one object.
* `outcome`: reads the recorded outcome of an item by its id. `decodeOutcome`: `item`, a required non-empty string.
* `sendSchema`, `outcomeSchema` are the declarations the model sees (the shape `ToolPorts.declared` reads), `tools` is the set, `toolNames` the names, `dispatch` the one place a name meets its decoder.
* `sentText` and `outcomeText` are what the tool answers the model, built from the typed fields only (never by reading prose).

Refusals are typed: a missing argument and a wrong-typed one carry the argument's NAME (from either decoder); the rest of the work item's refusals (`notObject`, `badProject`) and of the
address's (`profileWithTo`, ...) are carried whole.

Proved, each beside a non-vacuity witness: `decodeSend_encodeSend`, `decodeSend_refuses_missing_intent`, `decodeSend_refuses_missing_done_when`, `decodeSend_refuses_missing_project`,
`decodeSend_carries_addressing`, `encodeSend_disjoint`, `decodeSend_worker_default`, `schemas_required_match`, `dispatch_unknown_refused`, `dispatch_names`, `sentText_carries_id`,
`outcomeText_carries_reason`. Also `tools_names` (the declared set names exactly `toolNames`).

Not proved: that the queue stores the object as written, that the id `send` answers is the queue's, that the recorded outcome is the item's (the handler's data), and that a model sends what its schema says
(the machine refuses what does not decode). -/
namespace LungSpec.SendTool
open LeanJson.Compat

/-- Why a tool call is refused. -/
inductive Refusal where
  /-- The arguments are not a JSON object (`outcome`; for `send` the work item's own `notObject`). -/
  | notObject
  /-- A required argument is absent or null: its name. -/
  | missingArg (name : String)
  /-- An argument is present and of the wrong type: its name. -/
  | wrongTypeArg (name : String)
  /-- An argument that must not be empty is: its name. -/
  | emptyArg (name : String)
  /-- The work item is refused for another reason (`notObject`, `badProject`). -/
  | work (r : WorkItem.Refusal)
  /-- The address is refused for another reason (`profileWithTo`, ...). -/
  | addressing (r : Addressing.Refusal)
  /-- The tool name is not one of `toolNames`. -/
  | unknownTool (name : String)
  deriving DecidableEq, Repr

/-- The arguments of `send`: the work and its address. -/
structure SendArgs where
  /-- The work: project, intent, done_when, files. -/
  item : WorkItem.Item
  /-- Where it goes. -/
  addressing : Addressing.Addressing

/-- The refusal of the work item, as a tool refusal: names kept as names. -/
def ofWork : WorkItem.Refusal → Refusal
  | .missing f => .missingArg f
  | .wrongType f => .wrongTypeArg f
  | r => .work r

/-- The refusal of the address, as a tool refusal. -/
def ofAddressing : Addressing.Refusal → Refusal
  | .wrongType f => .wrongTypeArg f
  | r => .addressing r

/-- **Decode `send`'s arguments**: the one object read by the work item's decoder, then by the address's. -/
def decodeSend (args : Json) : Except Refusal SendArgs :=
  match WorkItem.decode args with
  | .error r => .error (ofWork r)
  | .ok item =>
    match Addressing.decode args with
    | .error r => .error (ofAddressing r)
    | .ok addressing => .ok ⟨item, addressing⟩

/-- The work item's members, as `WorkItem.encode` writes them (`encode_work` says so). -/
def workMembers (i : WorkItem.Item) : List (String × Json) :=
  [("intent", Json.str i.intent), ("done_when", Json.str i.doneWhen), ("files", WorkItem.optJson i.files), ("project", Json.str i.project),
   ("mock", WorkItem.optJson i.mock), ("route_class", WorkItem.optJson i.routeClass), ("route_reasoning", WorkItem.optJson i.routeReasoning),
   ("task_kind", WorkItem.optJson i.taskKind)]

/-- The address's members, as `Addressing.encode` writes them (`encode_addressing` says so). -/
def addrMembers (a : Addressing.Addressing) : List (String × Json) :=
  Addressing.member "to" a.to ++ Addressing.member "profile" a.profile ++ Addressing.member "reply_to" a.replyTo ++
    Addressing.member "about" a.about ++ Addressing.member "thread" a.thread

/-- The work item's encoding is the object of its members. -/
theorem encode_work (i : WorkItem.Item) : WorkItem.encode i = Json.mkObj (workMembers i) := rfl

/-- The address's encoding is the object of its members. -/
theorem encode_addressing (a : Addressing.Addressing) : Addressing.encode a = Json.mkObj (addrMembers a) := rfl

/-- **The queue item's body**: the work item's members and the address's in ONE object (`encodeSend_disjoint`: no key is in both). -/
def encodeSend (s : SendArgs) : Json := Json.mkObj (workMembers s.item ++ addrMembers s.addressing)

/-- The keys of the address's members are among the five names it reads. -/
theorem addr_keys_known (a : Addressing.Addressing) : ∀ k ∈ (addrMembers a).map Prod.fst, k ∈ Addressing.known := by
  obtain ⟨t, p, r, b, h⟩ := a
  cases t <;> cases p <;> cases r <;> cases b <;> cases h <;> simp [addrMembers, Addressing.member, Addressing.known]

/-- The keys of the address's members are all different. -/
theorem addr_keys_nodup (a : Addressing.Addressing) : ((addrMembers a).map Prod.fst).Nodup := by
  obtain ⟨t, p, r, b, h⟩ := a
  cases t <;> cases p <;> cases r <;> cases b <;> cases h <;> simp [addrMembers, Addressing.member]

/-- The keys of the work item's members are the seven names it reads, all different. -/
theorem work_keys (i : WorkItem.Item) : (workMembers i).map Prod.fst = WorkItem.known := rfl

/-- **The two sets of keys do not overlap**: no key of the work item's members is one of the address's, so the merge loses nothing. -/
theorem encodeSend_disjoint (i : WorkItem.Item) (a : Addressing.Addressing) :
    ∀ k, k ∈ (workMembers i).map Prod.fst → k ∉ (addrMembers a).map Prod.fst := by
  intro k hk hk'
  have h2 := addr_keys_known a k hk'
  rw [work_keys] at hk
  have all : ∀ k ∈ Addressing.known, k ∉ WorkItem.known := by decide
  exact all k h2 hk

/-- Keys that differ as strings differ as compared. -/
theorem pairwise_of_nodup (l : List (String × Json)) (h : (l.map Prod.fst).Nodup) :
    l.Pairwise (fun a b => ¬ compare a.1 b.1 = .eq) := by
  have := List.pairwise_map.mp h
  exact this.imp fun hne heq => hne (Std.LawfulEqCmp.eq_of_compare heq)

/-- A member of a list with distinct keys is read back from the object. -/
theorem raw_mem (l : List (String × Json)) (nd : (l.map Prod.fst).Nodup) (k : String) (v : Json) (mem : (k, v) ∈ l) :
    WorkItem.raw (Json.mkObj l) k = some v := by
  unfold WorkItem.raw
  rw [WorkItem.mkObj_get l k v (pairwise_of_nodup l nd) mem]
  rfl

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

/-- A key that is in no member is read as absent. -/
theorem raw_none (l : List (String × Json)) (k : String) (absent : k ∉ l.map Prod.fst) :
    WorkItem.raw (Json.mkObj l) k = none := by
  have go : ∀ (m : SMap Json) (rest : List (String × Json)),
      (∀ p ∈ rest, p.1 ≠ k) →
      (rest.foldl (fun acc p => acc.insert p.1 p.2) m).get? k = m.get? k := by
    intro m rest hne
    induction rest generalizing m with
    | nil => rfl
    | cons p t ih =>
      rw [List.foldl_cons, ih _ (fun q hq => hne q (List.mem_cons_of_mem _ hq))]
      exact lookup_insertEntry_ne (Ne.symm (hne p (List.mem_cons_self ..))) m.entries
  have h1 : (SMap.ofList l).get? k = none := by
    rw [SMap.ofList, go SMap.empty l (fun p hp heq => absent (List.mem_map.2 ⟨p, hp, heq⟩))]
    rfl
  unfold WorkItem.raw Json.mkObj Json.getObjVal?
  simp only [h1]
  rfl

/-- Reading a key of the first part of an object built from two parts. -/
theorem raw_append_left (l1 l2 : List (String × Json)) (nd : ((l1 ++ l2).map Prod.fst).Nodup) (k : String) (hk : k ∉ l2.map Prod.fst) :
    WorkItem.raw (Json.mkObj (l1 ++ l2)) k = WorkItem.raw (Json.mkObj l1) k := by
  have nd1 : (l1.map Prod.fst).Nodup := by
    rw [List.map_append] at nd
    exact (List.nodup_append.mp nd).1
  by_cases h : k ∈ l1.map Prod.fst
  · obtain ⟨⟨k', v⟩, mem, hkv⟩ := List.mem_map.mp h
    simp only at hkv
    subst hkv
    rw [raw_mem _ nd _ v (List.mem_append_left _ mem), raw_mem _ nd1 _ v mem]
  · rw [raw_none l1 k h, raw_none _ k (by simp [List.map_append, h, hk])]

/-- Reading a key of the second part of an object built from two parts. -/
theorem raw_append_right (l1 l2 : List (String × Json)) (nd : ((l1 ++ l2).map Prod.fst).Nodup) (k : String) (hk : k ∉ l1.map Prod.fst) :
    WorkItem.raw (Json.mkObj (l1 ++ l2)) k = WorkItem.raw (Json.mkObj l2) k := by
  have nd2 : (l2.map Prod.fst).Nodup := by
    rw [List.map_append] at nd
    exact (List.nodup_append.mp nd).2.1
  by_cases h : k ∈ l2.map Prod.fst
  · obtain ⟨⟨k', v⟩, mem, hkv⟩ := List.mem_map.mp h
    simp only at hkv
    subst hkv
    rw [raw_mem _ nd _ v (List.mem_append_right _ mem), raw_mem _ nd2 _ v mem]
  · rw [raw_none l2 k h, raw_none _ k (by simp [List.map_append, h, hk])]

/-- The keys of the merged object are all different. -/
theorem merged_nodup (i : WorkItem.Item) (a : Addressing.Addressing) : (((workMembers i) ++ (addrMembers a)).map Prod.fst).Nodup := by
  rw [List.map_append, List.nodup_append]
  refine ⟨by rw [work_keys]; decide, addr_keys_nodup a, ?_⟩
  intro k hk k' hk' heq
  subst heq
  exact encodeSend_disjoint i a k hk hk'

/-- The two decoders read a merged object as they read their own encoding. -/
theorem merged_raw (i : WorkItem.Item) (a : Addressing.Addressing) :
    (∀ k ∈ WorkItem.known, WorkItem.raw (encodeSend ⟨i, a⟩) k = WorkItem.raw (WorkItem.encode i) k) ∧
    (∀ k ∈ Addressing.known, Addressing.raw (encodeSend ⟨i, a⟩) k = Addressing.raw (Addressing.encode a) k) := by
  refine ⟨?_, ?_⟩
  · intro k hk
    have hk1 : k ∈ (workMembers i).map Prod.fst := by rw [work_keys]; exact hk
    exact raw_append_left _ _ (merged_nodup i a) k (encodeSend_disjoint i a k hk1)
  · intro k hk
    have hk2 : k ∉ (workMembers i).map Prod.fst := by
      rw [work_keys]
      have all : ∀ k ∈ Addressing.known, k ∉ WorkItem.known := by decide
      exact all k hk
    exact raw_append_right _ _ (merged_nodup i a) k hk2

theorem work_fields_congr (g g' : String → Option Json) (h : ∀ k ∈ WorkItem.known, g k = g' k) :
    WorkItem.decodeFields g = WorkItem.decodeFields g' := by
  unfold WorkItem.decodeFields
  rw [h "intent" (by simp [WorkItem.known]), h "done_when" (by simp [WorkItem.known]), h "files" (by simp [WorkItem.known]),
    h "project" (by simp [WorkItem.known]), h "mock" (by simp [WorkItem.known]), h "route_class" (by simp [WorkItem.known]),
    h "route_reasoning" (by simp [WorkItem.known]), h "task_kind" (by simp [WorkItem.known])]

theorem addr_fields_congr (g g' : String → Option Json) (h : ∀ k ∈ Addressing.known, g k = g' k) :
    Addressing.decodeFields g = Addressing.decodeFields g' := by
  unfold Addressing.decodeFields
  rw [h "to" (by simp [Addressing.known]), h "profile" (by simp [Addressing.known]), h "reply_to" (by simp [Addressing.known]),
    h "about" (by simp [Addressing.known]), h "thread" (by simp [Addressing.known])]

/-- **The round trip**: an accepted call (a project that is a repository name, an address with no `profile` beside a `to`) is decoded back from its encoding. -/
theorem decodeSend_encodeSend (s : SendArgs) (hp : WorkItem.validProject s.item.project = true) (ha : s.addressing.valid = true) :
    decodeSend (encodeSend s) = .ok s := by
  obtain ⟨i, a⟩ := s
  obtain ⟨hw, hd⟩ := merged_raw i a
  have h1 : WorkItem.decode (encodeSend ⟨i, a⟩) = .ok i := by
    have e : WorkItem.decode (encodeSend ⟨i, a⟩) = WorkItem.decodeFields (WorkItem.raw (encodeSend ⟨i, a⟩)) := rfl
    rw [e, work_fields_congr _ (WorkItem.raw (WorkItem.encode i)) hw]
    exact WorkItem.decode_encode i hp
  have h2 : Addressing.decode (encodeSend ⟨i, a⟩) = .ok a := by
    have e : Addressing.decode (encodeSend ⟨i, a⟩) = Addressing.decodeFields (Addressing.raw (encodeSend ⟨i, a⟩)) := rfl
    rw [e, addr_fields_congr _ (Addressing.raw (Addressing.encode a)) hd]
    exact Addressing.decode_encode a ha
  unfold decodeSend
  rw [h1, h2]

/-- Witness: a call with every field, one with only the required three, and a steer. -/
example : decodeSend (encodeSend ⟨⟨"do it", "it builds", some "a.lean", "lung", none, none, none, none⟩, ⟨none, some "worker", some "chief", none, some "t1"⟩⟩) =
    .ok ⟨⟨"do it", "it builds", some "a.lean", "lung", none, none, none, none⟩, ⟨none, some "worker", some "chief", none, some "t1"⟩⟩ :=
  decodeSend_encodeSend _ (by decide) (by decide)

example : decodeSend (encodeSend ⟨⟨"i", "d", none, "lung", none, none, none, none⟩, {}⟩) = .ok ⟨⟨"i", "d", none, "lung", none, none, none, none⟩, {}⟩ :=
  decodeSend_encodeSend _ (by decide) (by decide)

example : decodeSend (encodeSend ⟨⟨"hold on", "d", none, "lung", none, none, none, none⟩, ⟨some "cookie", none, none, some "item7", none⟩⟩) =
    .ok ⟨⟨"hold on", "d", none, "lung", none, none, none, none⟩, ⟨some "cookie", none, none, some "item7", none⟩⟩ :=
  decodeSend_encodeSend _ (by decide) (by decide)

/-- A call without `intent` is refused naming `intent`, whatever else it holds. -/
theorem decodeSend_refuses_missing_intent (j : Json) (isObj : ∃ m, j = Json.obj m) (absent : WorkItem.raw j "intent" = none) :
    decodeSend j = .error (.missingArg "intent") := by
  unfold decodeSend
  rw [WorkItem.decode_refuses_missing_intent j isObj absent]
  rfl

/-- Witness. -/
example : decodeSend (Json.mkObj [("done_when", "d"), ("project", "lung")]) = .error (.missingArg "intent") :=
  decodeSend_refuses_missing_intent _ ⟨_, rfl⟩ (by decide)

/-- A call with an `intent` and no `done_when` is refused naming `done_when`. -/
theorem decodeSend_refuses_missing_done_when (j : Json) (isObj : ∃ m, j = Json.obj m) (s : String)
    (hi : WorkItem.raw j "intent" = some (Json.str s)) (absent : WorkItem.raw j "done_when" = none) :
    decodeSend j = .error (.missingArg "done_when") := by
  obtain ⟨m, rfl⟩ := isObj
  have : WorkItem.decode (Json.obj m) = .error (.missing "done_when") := by
    unfold WorkItem.decode WorkItem.decodeFields
    rw [hi, absent]
    rfl
  unfold decodeSend
  rw [this]
  rfl

/-- Witness. -/
example : decodeSend (Json.mkObj [("intent", "i"), ("project", "lung")]) = .error (.missingArg "done_when") :=
  decodeSend_refuses_missing_done_when _ ⟨_, rfl⟩ "i" rfl rfl

/-- A call with an `intent` and a `done_when` and no `project` is refused naming `project`. -/
theorem decodeSend_refuses_missing_project (j : Json) (isObj : ∃ m, j = Json.obj m) (s t : String)
    (hi : WorkItem.raw j "intent" = some (Json.str s)) (hd : WorkItem.raw j "done_when" = some (Json.str t))
    (absent : WorkItem.raw j "project" = none) : decodeSend j = .error (.missingArg "project") := by
  obtain ⟨m, rfl⟩ := isObj
  have : WorkItem.decode (Json.obj m) = .error (.missing "project") := by
    unfold WorkItem.decode WorkItem.decodeFields
    rw [hi, hd]
    simp only [WorkItem.reqStr, WorkItem.reqProject, absent]
    rfl
  unfold decodeSend
  rw [this]
  rfl

/-- Witness. -/
example : decodeSend (Json.mkObj [("intent", "i"), ("done_when", "d")]) = .error (.missingArg "project") :=
  decodeSend_refuses_missing_project _ ⟨_, rfl⟩ "i" "d" rfl rfl rfl

/-- **The address of the call is `Addressing.decode` of the same object, and the work is `WorkItem.decode` of it.** -/
theorem decodeSend_carries_addressing (j : Json) (s : SendArgs) (h : decodeSend j = .ok s) :
    Addressing.decode j = .ok s.addressing ∧ WorkItem.decode j = .ok s.item := by
  unfold decodeSend at h
  rcases hw : WorkItem.decode j with r | i <;> rw [hw] at h
  · simp at h
  rcases ha : Addressing.decode j with r | a <;> rw [ha] at h
  · simp at h
  simp only [Except.ok.injEq] at h
  subst h
  exact ⟨rfl, rfl⟩

/-- Witness: the address of a concrete call. -/
example : ∃ s, decodeSend (Json.mkObj [("intent", "i"), ("done_when", "d"), ("project", "lung"), ("to", "cookie"), ("thread", "t")]) = .ok s ∧
    Addressing.decode (Json.mkObj [("intent", "i"), ("done_when", "d"), ("project", "lung"), ("to", "cookie"), ("thread", "t")]) = .ok s.addressing ∧
    s.addressing.to = some "cookie" :=
  ⟨_, rfl, rfl, rfl⟩

/-- Witness: the keys of a call with every address field, one by one. -/
example : (workMembers ⟨"i", "d", none, "lung", none, none, none, none⟩).map Prod.fst = ["intent", "done_when", "files", "project", "mock", "route_class", "route_reasoning", "task_kind"] ∧
    (addrMembers ⟨some "a", none, some "b", some "c", some "d"⟩).map Prod.fst = ["to", "reply_to", "about", "thread"] := ⟨rfl, rfl⟩

/-- A call with none of the five address keys decodes to the all-none address: a nameless worker, today's items. -/
theorem decodeSend_worker_default (m : SMap Json) (none5 : ∀ k ∈ Addressing.known, Addressing.raw (Json.obj m) k = none)
    (i : WorkItem.Item) (hi : WorkItem.decode (Json.obj m) = .ok i) : decodeSend (Json.obj m) = .ok ⟨i, {}⟩ := by
  unfold decodeSend
  rw [hi, Addressing.decode_empty_object m none5]

/-- Witness: today's pool item (as `pool/enqueue` writes it) is a call to a nameless worker. -/
example : decodeSend (WorkItem.encode ⟨"i", "d", some "x", "lung", none, none, none, none⟩) = .ok ⟨⟨"i", "d", some "x", "lung", none, none, none, none⟩, {}⟩ := rfl

example : decodeSend (Json.mkObj [("intent", "i"), ("done_when", "d"), ("project", "lung")]) = .ok ⟨⟨"i", "d", none, "lung", none, none, none, none⟩, {}⟩ := rfl

/-! ### `outcome` -/

/-- The arguments of `outcome`: the id of the item. -/
structure OutcomeArgs where
  /-- The item's id. -/
  item : String
  deriving DecidableEq, Repr

/-- **Decode `outcome`'s arguments**: an object whose `item` is a non-empty string. -/
def decodeOutcome (args : Json) : Except Refusal OutcomeArgs :=
  match args with
  | Json.obj _ =>
    match WorkItem.raw args "item" with
    | none => .error (.missingArg "item")
    | some Json.null => .error (.missingArg "item")
    | some (Json.str s) => if s = "" then .error (.emptyArg "item") else .ok ⟨s⟩
    | some _ => .error (.wrongTypeArg "item")
  | _ => .error .notObject

/-- Witness: the three answers. -/
example : decodeOutcome (Json.mkObj [("item", "i42")]) = .ok ⟨"i42"⟩ := rfl

example : decodeOutcome (Json.mkObj [("item", "")]) = .error (.emptyArg "item") := rfl

example : decodeOutcome (Json.mkObj [("item", (7 : Nat))]) = .error (.wrongTypeArg "item") := rfl

/-! ### The declarations -/

/-- The declaration of `send`, as the provider takes it. -/
def sendFunction : Json := Json.mkObj [
  ("name", "send"),
  ("description", "Put one item on the one queue, for another instance (or a nameless worker) to do; the answer is the new item's id, and you read its outcome later with `outcome`. Say what to do (intent), how it is checked (done_when) and in which project. Optionally address it: to (an identity), profile (a nameless worker's profile; not together with to), reply_to (an identity that also receives the outcome), about (the id of a running item this one steers), thread (a conversation key)."),
  ("parameters", Json.mkObj [("type", "object"),
    ("properties", Json.mkObj [
      ("project", Json.mkObj [("type", "string"), ("description", "The repository the work is about")]),
      ("intent", Json.mkObj [("type", "string"), ("description", "What to do")]),
      ("done_when", Json.mkObj [("type", "string"), ("description", "How the work is checked")]),
      ("files", Json.mkObj [("type", "string"), ("description", "The files the work names; leave out to let the worker discover them")]),
      ("to", Json.mkObj [("type", "string"), ("description", "An identity to send to; leave out for a nameless worker")]),
      ("profile", Json.mkObj [("type", "string"), ("description", "The profile of a nameless worker; not together with to")]),
      ("reply_to", Json.mkObj [("type", "string"), ("description", "An identity the outcome is also sent to")]),
      ("about", Json.mkObj [("type", "string"), ("description", "The id of a running item this one steers")]),
      ("thread", Json.mkObj [("type", "string"), ("description", "A conversation key")])]),
    ("required", Json.arr #["intent", "done_when", "project"])])]

/-- The schema the model sees for `send`. -/
def sendSchema : Json := Json.mkObj [("type", "function"), ("function", sendFunction)]

/-- The declaration of `outcome`, as the provider takes it. -/
def outcomeFunction : Json := Json.mkObj [
  ("name", "outcome"),
  ("description", "Read the recorded outcome of an item you sent, by its id: how it ended, the landed commit when there is one, and the reason."),
  ("parameters", Json.mkObj [("type", "object"),
    ("properties", Json.mkObj [("item", Json.mkObj [("type", "string"), ("description", "The id of the item, as `send` answered it")])]),
    ("required", Json.arr #["item"])])]

/-- The schema the model sees for `outcome`. -/
def outcomeSchema : Json := Json.mkObj [("type", "function"), ("function", outcomeFunction)]

/-- The tool set of both. -/
def tools : Json := Json.arr #[sendSchema, outcomeSchema]

/-- The two tool names. -/
def toolNames : List String := ["send", "outcome"]

/-- The declared set names exactly `toolNames`, in order. -/
theorem tools_names : ToolPorts.portNames tools = toolNames := by decide +kernel

/-- The names a schema lists as required. -/
def requiredOf (schema : Json) : List String :=
  (((schema.getObjVal? "function").toOption.bind fun f => (f.getObjVal? "parameters").toOption.bind fun p =>
      (p.getObjVal? "required").toOption.bind fun r => r.getArr?.toOption).getD #[]).toList.filterMap fun j => j.getStr?.toOption

/-- The three arguments of a valid `send`, and the one of a valid `outcome`. -/
def sendSample : List (String × Json) := [("intent", "x"), ("done_when", "y"), ("project", "lung")]

/-- The sample without the named argument. -/
def without (l : List (String × Json)) (n : String) : Json := Json.mkObj (l.filter fun p => p.1 != n)

theorem sendSchema_required : requiredOf sendSchema = ["intent", "done_when", "project"] := by decide +kernel

theorem outcomeSchema_required : requiredOf outcomeSchema = ["item"] := by decide +kernel

/-- **The schemas' `required` are what the decoders refuse**: each name `sendSchema` requires, absent, is refused naming it; likewise `outcomeSchema`'s. -/
theorem schemas_required_match :
    (∀ n ∈ requiredOf sendSchema, decodeSend (without sendSample n) = .error (.missingArg n)) ∧
    (∀ n ∈ requiredOf outcomeSchema, decodeOutcome (without [("item", "i1")] n) = .error (.missingArg n)) := by
  rw [sendSchema_required, outcomeSchema_required]
  refine ⟨?_, ?_⟩
  · intro n hn
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl <;> rfl
  · intro n hn
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    subst hn
    rfl

/-- Witness: the samples with everything present decode, so the refusals above are not for a sample that is wrong anyway. -/
example : decodeSend (Json.mkObj sendSample) = .ok ⟨⟨"x", "y", none, "lung", none, none, none, none⟩, {}⟩ := rfl

example : decodeOutcome (Json.mkObj [("item", "i1")]) = .ok ⟨"i1"⟩ := rfl

/-! ### The call -/

/-- A decoded call. -/
inductive Call where
  | send (a : SendArgs)
  | outcome (a : OutcomeArgs)

/-- **The one place a tool name meets its decoder**; a name that is not one of `toolNames` is refused. -/
def dispatch (name : String) (args : Json) : Except Refusal Call :=
  if name = "send" then
    match decodeSend args with
    | .ok a => .ok (.send a)
    | .error r => .error r
  else if name = "outcome" then
    match decodeOutcome args with
    | .ok a => .ok (.outcome a)
    | .error r => .error r
  else .error (.unknownTool name)

/-- A name that is not a tool is refused, naming it, whatever the arguments. -/
theorem dispatch_unknown_refused (name : String) (args : Json) (h : name ∉ toolNames) :
    dispatch name args = .error (.unknownTool name) := by
  simp only [toolNames, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  simp [dispatch, h.1, h.2]

/-- Witness. -/
example : dispatch "delegate" (Json.mkObj []) = .error (.unknownTool "delegate") := dispatch_unknown_refused _ _ (by decide)

theorem decodeSend_not_unknown (args : Json) (n : String) : decodeSend args ≠ .error (.unknownTool n) := by
  unfold decodeSend
  rcases WorkItem.decode args with r | i
  · cases r <;> simp [ofWork]
  · rcases Addressing.decode args with r | a
    · cases r <;> simp [ofAddressing]
    · simp

theorem decodeOutcome_not_unknown (args : Json) (n : String) : decodeOutcome args ≠ .error (.unknownTool n) := by
  unfold decodeOutcome
  split <;> (try split) <;> (try split) <;> simp

/-- **`send` and `outcome` dispatch, nothing else**: a name is never refused as unknown exactly when it is in `toolNames`. -/
theorem dispatch_names (name : String) : (∀ args, dispatch name args ≠ .error (.unknownTool name)) ↔ name ∈ toolNames := by
  constructor
  · intro h
    by_cases hn : name ∈ toolNames
    · exact hn
    · exact False.elim (h (Json.mkObj []) (dispatch_unknown_refused name _ hn))
  · intro h args
    simp only [toolNames, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · have := decodeSend_not_unknown args "send"
      simp only [dispatch, ite_true]
      cases hd : decodeSend args <;> simp_all
    · have := decodeOutcome_not_unknown args "outcome"
      simp only [dispatch, ite_true]
      cases hd : decodeOutcome args <;> simp_all

/-- Witness: both names dispatch a good call, to the call of their kind. -/
example : dispatch "send" (Json.mkObj sendSample) = .ok (.send ⟨⟨"x", "y", none, "lung", none, none, none, none⟩, {}⟩) := rfl

example : ∃ a, dispatch "outcome" (Json.mkObj [("item", "i1")]) = .ok (.outcome a) := ⟨_, rfl⟩

/-! ### What the tool answers -/

/-- What `send` answers: the new item's id, verbatim, in a fixed sentence. -/
def sentText (id : String) : String := s!"Sent: the item is on the queue with id {id}. Read its outcome with the outcome tool and this id."

/-- **The id is in the answer, verbatim**: the answer is a fixed prefix, the id, a fixed suffix. -/
theorem sentText_carries_id : ∃ pre post : String, ∀ id, sentText id = pre ++ id ++ post :=
  ⟨"Sent: the item is on the queue with id ", ". Read its outcome with the outcome tool and this id.", fun _ => rfl⟩

/-- Witness: a concrete id. -/
example : sentText "i42" = "Sent: the item is on the queue with id " ++ "i42" ++ ". Read its outcome with the outcome tool and this id." := rfl

/-- A string member of the outcome record, when it is a string. -/
def strField (j : Json) (k : String) : Option String :=
  match WorkItem.raw j k with
  | some (Json.str s) => some s
  | _ => none

/-- **What `outcome` answers** for a recorded outcome (`outcome`: the typed record, with `outcome` the tag word, `landedSha` and `reason` when present) and the item's `kind` word: the tag, the kind,
the landed sha when there is one, and the reason last and verbatim. Built from the typed fields only. -/
def outcomeText (kind : String) (outcome : Json) : String :=
  "outcome: " ++ (strField outcome "outcome").getD "none" ++ ", kind: " ++ kind ++
    (match strField outcome "landedSha" with
      | some s => ", landed: " ++ s
      | none => "") ++
    (match strField outcome "reason" with
      | some r => ", reason: " ++ r
      | none => "")

/-- **The reason is in the answer, verbatim and last**, for every record with a tag and a reason (with or without a landed sha). -/
theorem outcomeText_carries_reason (kind tag reason sha : String) :
    (∃ pre, outcomeText kind (Json.mkObj [("outcome", Json.str tag), ("reason", Json.str reason)]) = pre ++ (", reason: " ++ reason)) ∧
    (∃ pre, outcomeText kind (Json.mkObj [("outcome", Json.str tag), ("landedSha", Json.str sha), ("reason", Json.str reason)]) = pre ++ (", reason: " ++ reason)) := by
  refine ⟨⟨"outcome: " ++ tag ++ ", kind: " ++ kind, ?_⟩, ⟨"outcome: " ++ tag ++ ", kind: " ++ kind ++ ", landed: " ++ sha, ?_⟩⟩ <;>
    simp +decide [outcomeText, strField, WorkItem.raw, Json.mkObj, SMap.ofList, SMap.insert, SMap.insertEntry, SMap.empty,
      Json.getObjVal?, SMap.get?, SMap.lookup, Except.toOption, pure, Except.pure, throw, throwThe, MonadExceptOf.throw,
      String.append_assoc]

/-- Witness: a landed item. -/
example : outcomeText "verified" (Json.mkObj [("outcome", "landed"), ("landedSha", "abc1234"), ("reason", "all green")]) =
    "outcome: landed, kind: verified, landed: abc1234, reason: all green" := rfl

example : outcomeText "noChange" (Json.mkObj [("outcome", "blocked"), ("reason", "nothing to commit")]) =
    "outcome: blocked, kind: noChange, reason: nothing to commit" := rfl

end LungSpec.SendTool
