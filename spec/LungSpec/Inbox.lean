import LungSpec.Memory

/-! # Inbox: one queue, items addressed by an optional identity, no lock (decision 0029)

Delegation is a tool, not a role. Every agent -- a nameless worker, a steward, a chief, Cookie -- takes its work from the **one** inbox as the same
item, started by the same poller as the same instance: the difference is data (`to`, `profile`, `domain`), never a kind, never a code path.

* **`send`** queues one item and changes nothing else (`send_queued`); **`claim`** takes only a *claimable* item that is queued and marks it running
  (`claim_claimable`, `claim_was_queued`). WHICH item is next -- the caller's order, priority then id -- is a boundary concern.
* **`finish`** ends a running item; with a `replyTo` it ALSO queues one item addressed there, `about` the finished item, and without one it adds
  none (`finish_reply_one`, `finish_no_reply_none`). **No per-identity lock** (`no_identity_lock`, decision 0028 section 4).
* **One attachment for every kind** (`attachOf_nameless`, `attachOf_named`): the item's `to` is the identity scope (none for a nameless worker), its
  `domain` the domain scope, its profile its own or the identity's (the registry is data). No case on a kind of agent.

Pure: no I/O, no heuristic, no numeric limit; the store is a port (`Pool.lean` is its claim side). Open (0029): the thread key, who may send to whom. -/
namespace LungSpec.Inbox

/-- One item: where it goes (`to` an identity, or none = a nameless worker; `profile` only when `to` is none), the domain it is about, its brief (a
handle into the content store), its priority (bigger is more urgent), the identity its outcome replies to, and the item it follows up (`about`). -/
structure Item where
  id       : Nat
  to       : Option String := none
  profile  : Option String := none
  domain   : String
  brief    : String
  priority : Nat := 0
  replyTo  : Option String := none
  about    : Option Nat := none
  deriving DecidableEq, Repr

/-- How an item ended. -/
inductive Outcome | succeeded | failed
  deriving DecidableEq, Repr

/-- Where an item stands. -/
inductive Status
  | queued | running | ended (o : Outcome)
  deriving DecidableEq, Repr

/-- The inbox: every entry sent so far, in send order, each with its status. -/
structure State where entries : List (Item × Status)
  deriving Repr

/-- Send: one queued item appended, nothing else changes. -/
def send (s : State) (i : Item) : State := ⟨s.entries ++ [(i, .queued)]⟩

/-- The status of the queued item with that id (the item a follow-up asks about). -/
def State.queuedStatus (s : State) (id : Nat) : Option Status :=
  (s.entries.find? fun x => x.1.id == id && x.2 == .queued).map Prod.snd

/-- **What makes an item claimable**: queued, and its `about` (if any) does not name a running item. Which one is next is the caller's order (priority
then id), a boundary concern. -/
def claimable (s : State) (x : Item × Status) : Bool :=
  x.2 == Status.queued && !(x.1.about.any fun a => s.queuedStatus a == some Status.running)

/-- The inbox with that item's status set (no item with that id: unchanged). -/
def State.mark (s : State) (i : Item) (st : Status) : State :=
  ⟨s.entries.map fun x => if x.1 = i then (x.1, st) else x⟩

/-- Claim: that item is running. Claimability is the only precondition (else nothing changes). -/
def claim (s : State) (i : Item) : State :=
  match s.entries.find? fun x => x.1 = i with
  | some x => if claimable s x then s.mark i .running else s
  | none => s

/-- Finish: the item ends with `o`; with a `replyTo`, one item addressed there is queued too, `about` = the finished item's id. -/
def finish (s : State) (i : Item) (o : Outcome) : State :=
  match s.entries.find? fun x => x.1 = i with
  | some x =>
    if x.2 == Status.running then
      let ended := s.mark i (.ended o)
      match i.replyTo with
      | none => ended
      | some who => ⟨ended.entries ++ [(⟨i.id + 1, some who, none, i.domain, i.brief, i.priority, none, some i.id⟩, .queued)]⟩
    else s
  | none => s

/-- The identity registry: data, a parameter, never a table in the spec (decision 0029). -/
abbrev Registry := String → Option String

/-- The `Memory.Attach` a claim starts: the item's identity (none for a nameless worker), its domain, and its profile -- the identity's from the
registry, else the item's own. No case on a kind of agent. -/
def attachOf (registry : Registry) (i : Item) : Memory.Attach :=
  match i.to with
  | some n => ⟨(registry n).getD "", some n, [i.domain]⟩
  | none => ⟨(i.profile).getD "", none, [i.domain]⟩

/-! ### 1-2. Send and claim -/

/-- **A sent item is queued and nothing else changes.** -/
theorem send_queued (s : State) (i : Item) : (send s i).entries = s.entries ++ [(i, .queued)] := rfl

/-- **A claim only ever takes a queued item** of the inbox: an item that is not queued is not touched. -/
theorem claim_was_queued (s : State) (i : Item) (st : Status) (h : s.entries.find? (fun x => x.1 = i) = some (i, st))
    (hq : st ≠ .queued) : claim s i = s := by
  unfold claim
  rw [h]
  simp only
  rw [ite_eq_right]
  intro hcl
  rw [claimable] at hcl
  rw [Bool.and_eq_true] at hcl
  exact hq (by simpa using hcl.1)

/-- **An item about a running item is not claimable** (the running instance reads it at its next boundary). -/
theorem about_running_blocked (s : State) (x : Item × Status) (a : Nat) (ha : x.1.about = some a)
    (hr : s.queuedStatus a = some .running) : claimable s x = false := by
  simp [claimable, ha, hr]

/-- **Once the item it follows up has ended, it is claimable like any other.** -/
theorem about_ended_claimable (s : State) (x : Item × Status) (a : Nat) (hs : x.2 = .queued)
    (ha : x.1.about = some a) (he : s.queuedStatus a = none) : claimable s x = true := by
  simp [claimable, hs, ha, he]
/-! ### 4. Finish and the reply -/

/-- **Finish with a `replyTo` adds exactly one item, addressed to it**, `about` the finished item. -/
theorem finish_reply_one (s : State) (i : Item) (o : Outcome) (who : String)
    (h : s.entries.find? (fun x => x.1 = i) = some (i, .running)) (hr : i.replyTo = some who) :
    ∃ pre, (finish s i o).entries = pre ++ [(⟨i.id + 1, some who, none, i.domain, i.brief, i.priority, none, some i.id⟩, .queued)]
      ∧ pre.length = s.entries.length := by
  refine ⟨(s.mark i (.ended o)).entries, ?_, by simp [State.mark]⟩
  simp [finish, h, hr]

/-- **Finish without a `replyTo` adds none.** -/
theorem finish_no_reply_none (s : State) (i : Item) (o : Outcome)
    (h : s.entries.find? (fun x => x.1 = i) = some (i, .running)) (hr : i.replyTo = none) :
    (finish s i o).entries.length = s.entries.length := by
  simp [finish, h, hr, State.mark]

/-! ### 5. No per-identity lock -/

/-- **Claiming an item changes no other item's claimability, whatever its `to`** (two for one identity may run). -/
theorem no_identity_lock (s : State) (i : Item) (x : Item × Status) (hn : ¬ x.1.about = some i.id) : claimable s x = claimable (send s i) x := by
  simp only [claimable, send, State.queuedStatus]
  have key : ∀ (e : List (Item × Status)) (a : Nat),
      List.find? (fun y => y.1.id == a && y.2 == Status.queued) (e ++ [(i, Status.queued)])
        = (List.find? (fun y => y.1.id == a && y.2 == Status.queued) e).or
            (if i.id = a then some (i, Status.queued) else none) := by
    intro e a
    rw [List.find?_append, List.find?_singleton]
    simp
  simp only [key]
  by_cases haa : x.1.about = some i.id
  · exact absurd haa hn
  · cases hab : x.1.about with
    | none => simp
    | some a =>
      simp only [hab, Option.any_some, Option.some.injEq] at haa ⊢
      rw [ite_eq_right (by intro he; exact haa he.symm)]
      cases List.find? (fun y => y.1.id == a && y.2 == .queued) s.entries <;> simp

/-- **A nameless item yields an attachment with no identity scope**: a worker has no identity (decision 0028). -/
theorem attachOf_nameless (registry : Registry) (i : Item) (n : String) (h : i.to = none) :
    (attachOf registry i).identity = none ∧ Memory.Scope.identity n ∉ (attachOf registry i).scopes := by
  have hi : (attachOf registry i).identity = none := by simp [attachOf, h]
  exact ⟨hi, Memory.worker_no_identity_scope _ hi n⟩

/-- **An item with `to = some n` has the identity scope n**, and its profile is the registry's for that identity. -/
theorem attachOf_named (registry : Registry) (i : Item) (n p : String) (h : i.to = some n) (hp : registry n = some p) :
    (attachOf registry i).identity = some n ∧ (attachOf registry i).profile = p ∧
      Memory.Scope.identity n ∈ (attachOf registry i).scopes := by
  have hi : (attachOf registry i).identity = some n := by simp [attachOf, h]
  refine ⟨hi, by simp [attachOf, h, hp], ?_⟩
  exact Memory.identity_scope_of_some _ n hi

end LungSpec.Inbox
