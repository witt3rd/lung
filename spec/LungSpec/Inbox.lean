import LungSpec.Memory

/-! # Inbox: one queue, items addressed by an optional identity, no lock (decision 0029)

Delegation is a tool, not a role: every agent takes its work from the **one** inbox as the same item, started by the same poller as the same
instance -- the difference is data (`to`, `profile`, `domain`), never a kind, never a code path. `send` queues one item; `claim` takes a queued,
claimable one (`claim_claimable`, `claim_was_queued`); an item about a running item waits (`about_running_blocked`), one about an ended or unknown
item does not (`about_ended_claimable`, `about_unknown_claimable`); `finish` adds one reply carrying the `fresh` id the boundary allocated; no
identity is locked (`no_identity_lock`); one attachment serves every kind (`attachOf_nameless`, `attachOf_named`, `attachOf_none`).

Pure: no I/O, no heuristic, no numeric limit; the store is a port. Every conditional statement has a witness beside it. -/
namespace LungSpec.Inbox
/-- One item: where it goes (`to` an identity, or none = a nameless worker; `profile` only when `to` is none), its domain, its brief, its priority, the identity its outcome replies to, and the item it follows up. -/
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
inductive Outcome | succeeded | failed deriving DecidableEq, Repr
/-- Where an item stands. -/
inductive Status | queued | running | ended (o : Outcome) deriving DecidableEq, Repr
/-- The inbox: every entry sent so far, in send order, each with its status. -/
structure State where entries : List (Item × Status) deriving Repr
/-- Send: one queued item appended, nothing else changes. -/
def send (s : State) (i : Item) : State := ⟨s.entries ++ [(i, .queued)]⟩
/-- **The status of the item with that id, whatever that status is** (the first entry if an id repeats): a steer must see a *running* item to be held back by it and an *ended* one to be let through. -/
def State.statusOf (s : State) (id : Nat) : Option Status :=
  (s.entries.find? fun x => x.1.id == id).map Prod.snd
/-- **What makes an item claimable**: queued, and its `about` (if any) does not name a running item. Which one is next is the caller's order (priority then id), a boundary concern. -/
def claimable (s : State) (x : Item × Status) : Bool :=
  x.2 == Status.queued && !(x.1.about.any fun a => s.statusOf a == some Status.running)
/-- The inbox with that item's status set (no item with that id: unchanged). -/
def State.mark (s : State) (i : Item) (st : Status) : State :=
  ⟨s.entries.map fun x => if x.1 = i then (x.1, st) else x⟩
/-- Claim: that item is running. Claimability is the only precondition (else nothing changes). -/
def claim (s : State) (i : Item) : State :=
  match s.entries.find? fun x => x.1 = i with
  | some x => if claimable s x then s.mark i .running else s
  | none => s
/-- Finish: the item ends with `o`; with a `replyTo`, one item addressed there is queued too, `about` the finished item's id, carrying the id the boundary allocated (`fresh`, as `Mesh.deliver` takes it). -/
def finish (s : State) (i : Item) (o : Outcome) (fresh : Nat) : State :=
  match s.entries.find? fun x => x.1 = i with
  | some x =>
    if x.2 == Status.running then
      match i.replyTo with
      | none => s.mark i (.ended o)
      | some who =>
        ⟨(s.mark i (.ended o)).entries ++ [(⟨fresh, some who, none, i.domain, i.brief, i.priority, none, some i.id⟩, .queued)]⟩
    else s
  | none => s
/-- The identity registry: data, a parameter, never a table in the spec (decision 0029). -/
abbrev Registry := String → Option String
/-- The `Memory.Attach` a claim starts: the item's identity (none for a nameless worker), its domain, and its profile -- the identity's from the registry, else the item's own; `none` when the item cannot be routed (no empty string stands in for a missing profile). -/
def attachOf (registry : Registry) (i : Item) : Option Memory.Attach :=
  match i.to with
  | some n => (registry n).map fun p => ⟨p, some n, [i.domain]⟩
  | none => (i.profile).map fun p => ⟨p, none, [i.domain]⟩

/-- Marking one item leaves every other id's entry alone: the entry found is the same one, or neither list has it. -/
theorem find_mark : ∀ (l : List (Item × Status)) (i : Item) (st : Status) (a : Nat), a ≠ i.id →
    List.find? (fun y => y.1.id == a) (l.map (fun y => if y.1 = i then (y.1, st) else y))
      = List.find? (fun y => y.1.id == a) l := by
  intro l
  induction l with
  | nil => intro i st a _; rfl
  | cons z zs ih =>
    intro i st a ha
    have hid : ((if z.1 = i then (z.1, st) else z).1.id == a) = (z.1.id == a) := by
      by_cases hz : z.1 = i
      · rw [ite_eq_left hz, hz]
      · rw [ite_eq_right hz]
    have hna : (z.1.id == a) = true → ¬(z.1 = i) := fun h hh => ha (by rw [← beq_iff_eq.1 h]; rw [hh])
    rw [List.map_cons]
    cases h : (z.1.id == a) with
    | true => simp only [ite_eq_right (hna h), h, List.find?_cons]
    | false => simp only [hid, h, List.find?_cons]; exact ih i st a ha

/-- **Claiming an item changes no other item's claimability**, whatever its `to` (the same identity included): two items for one identity may run
at once. The one item that is not "other" is a follow-up about the claimed item itself. -/
theorem no_identity_lock (s : State) (i : Item) (x : Item × Status) (hn : ¬ x.1.about = some i.id) :
    claimable (claim s i) x = claimable s x := by
  have hcases : claim s i = s ∨ claim s i = s.mark i .running := by
    unfold claim
    cases hh : s.entries.find? (fun y => y.1 = i) with
    | none => exact Or.inl rfl
    | some y =>
      by_cases hc : claimable s y = true
      · exact Or.inr (by simp only [hc, ite_true])
      · exact Or.inl (by simp only [hc, Bool.false_eq_true, ite_false])
  obtain ⟨xi, xs⟩ := x
  cases hab : xi.about with
  | none => rcases hcases with hcl | hcl <;> rw [hcl] <;> simp [claimable, hab]
  | some a =>
    have ha : a ≠ i.id := by
      rw [hab] at hn
      intro h
      exact hn (by rw [h])
    have hs : (s.mark i .running).statusOf a = s.statusOf a := by
      unfold State.statusOf State.mark
      rw [find_mark s.entries i .running a ha]
    rcases hcases with hcl | hcl <;> rw [hcl] <;> simp [claimable, hab, Option.any_some, hs]

/-- **A sent item is queued and nothing else changes.** -/
theorem send_queued (s : State) (i : Item) : (send s i).entries = s.entries ++ [(i, .queued)] := rfl
/-- **A claim only ever takes a queued item**: an entry whose status is not `queued` is not touched. -/
theorem claim_was_queued (s : State) (i : Item) (st : Status) (h : s.entries.find? (fun y => y.1 = i) = some (i, st))
    (hq : st ≠ .queued) : claim s i = s := by
  unfold claim
  rw [h]
  simp only [claimable]
  cases hs : st <;> simp_all

/-- **A claim that changes the inbox took a queued, claimable item**: if `claim` is not the identity, the item it took was queued in `s` and
claimable there -- nothing else can make a claim do anything. -/
theorem claim_claimable (s : State) (i : Item) (st : Status) (h : s.entries.find? (fun y => y.1 = i) = some (i, st))
    (hc : claim s i ≠ s) : st = .queued ∧ claimable s (i, st) = true := by
  by_cases hq : claimable s (i, st) = true
  · refine ⟨?_, hq⟩
    rw [show st = Status.queued ↔ ¬(st ≠ Status.queued) from by simp]
    intro hne
    exact hc (claim_was_queued s i st h hne)
  · have hf : claimable s (i, st) = false := by cases hb : claimable s (i, st) <;> simp_all
    refine absurd ?_ hc
    unfold claim
    rw [h]
    simp only [hf, Bool.false_eq_true, ite_false]

/-- **An item about a running item is not claimable** (the running instance reads it at its next boundary). -/
theorem about_running_blocked (s : State) (x : Item × Status) (a : Nat) (hs : x.2 = .queued)
    (ha : x.1.about = some a) (hr : s.statusOf a = some .running) : claimable s x = false := by
  rw [claimable, hs, ha]; simp [hr]
/-- **Once the item it follows up has ended, it is claimable like any other.** -/
theorem about_ended_claimable (s : State) (x : Item × Status) (a : Nat) (o : Outcome) (hs : x.2 = .queued)
    (ha : x.1.about = some a) (he : s.statusOf a = some (.ended o)) : claimable s x = true := by
  rw [claimable, hs, ha]; simp [he]

/-- **An item that follows up an item the inbox does not hold is claimable like any other.** -/
theorem about_unknown_claimable (s : State) (x : Item × Status) (a : Nat) (hs : x.2 = .queued)
    (ha : x.1.about = some a) (hu : s.statusOf a = none) : claimable s x = true := by
  rw [claimable, hs, ha]; simp [hu]
/-- An inbox with a leading entry (id 1) in a given status and a follow-up about it (id 2, queued). -/
def followItem : Item := ⟨2, none, none, "p", "b2", 0, none, some 1⟩
def followUp (st : Status) : State := ⟨[(⟨1, none, none, "p", "b1", 0, none, none⟩, st), (followItem, .queued)]⟩

/-- **The running hypothesis holds and the follow-up cannot be claimed.** -/
theorem about_running_blocked_witness :
    (followUp .running).statusOf 1 = some .running ∧ claimable (followUp .running) (followItem, .queued) = false := by
  decide
/-- **The ended hypothesis holds and the follow-up can be claimed.** -/
theorem about_ended_claimable_witness :
    (followUp (.ended .succeeded)).statusOf 1 = some (.ended .succeeded) ∧
      claimable (followUp (.ended .succeeded)) (followItem, .queued) = true := by
  decide

/-- **The unknown hypothesis holds** (`7` is in no inbox here) **and the item can be claimed.** -/
theorem about_unknown_claimable_witness :
    (followUp .queued).statusOf 7 = none ∧ claimable (followUp .queued) (⟨2, none, none, "p", "b2", 0, none, some 7⟩, .queued) = true := by
  decide
/-- **Finish with a `replyTo` adds exactly one item, addressed to it**, `about` the finished item, carrying the id the boundary allocated. -/
theorem finish_reply_one (s : State) (i : Item) (o : Outcome) (who : String) (fresh : Nat)
    (h : s.entries.find? (fun x => x.1 = i) = some (i, .running)) (hr : i.replyTo = some who) :
    ∃ pre, (finish s i o fresh).entries = pre ++ [(⟨fresh, some who, none, i.domain, i.brief, i.priority, none, some i.id⟩, .queued)]
      ∧ pre.length = s.entries.length :=
  ⟨(s.mark i (.ended o)).entries, by simp [finish, h, hr], by simp [State.mark]⟩

/-- **The reply's id is the one the boundary allocated**, not one derived from the finished item's id. -/
theorem finish_reply_fresh (s : State) (i : Item) (o : Outcome) (who : String) (fresh : Nat)
    (h : s.entries.find? (fun x => x.1 = i) = some (i, .running)) (hr : i.replyTo = some who) :
    (⟨fresh, some who, none, i.domain, i.brief, i.priority, none, some i.id⟩, Status.queued) ∈ (finish s i o fresh).entries := by
  obtain ⟨pre, hp, -⟩ := finish_reply_one s i o who fresh h hr
  rw [hp]; simp

/-- **Finish without a `replyTo` adds none.** -/
theorem finish_no_reply_none (s : State) (i : Item) (o : Outcome) (fresh : Nat)
    (h : s.entries.find? (fun x => x.1 = i) = some (i, .running)) (hr : i.replyTo = none) :
    (finish s i o fresh).entries.length = s.entries.length := by
  simp [finish, h, hr, State.mark]

/-- A running item that replies to an identity (id 4), and one that does not. -/
def replyItem : Item := ⟨4, some "chief", none, "p", "b", 0, some "chief", none⟩
def quietItem : Item := ⟨4, none, some "worker", "p", "b", 0, none, none⟩
/-- **The finish hypotheses hold**: the reply carries the fresh id (9), not `id + 1`, and with no reply nothing is added. -/
theorem finish_witness :
    (⟨9, some "chief", none, "p", "b", 0, none, some 4⟩, Status.queued) ∈ (finish ⟨[(replyItem, .running)]⟩ replyItem .succeeded 9).entries ∧
      (finish ⟨[(quietItem, .running)]⟩ quietItem .failed 11).entries.length = 1 :=
  ⟨finish_reply_fresh _ _ _ _ 9 (by simp) rfl, finish_no_reply_none _ _ _ 11 (by simp) rfl⟩
/-- **A nameless item yields an attachment with no identity scope**, carrying its own profile: a worker has no identity (decision 0028). -/
theorem attachOf_nameless (registry : Registry) (i : Item) (p : String) (h : i.to = none) (hp : i.profile = some p) :
    ∃ a, attachOf registry i = some a ∧ a.identity = none ∧ a.profile = p ∧ ∀ n, Memory.Scope.identity n ∉ a.scopes :=
  ⟨⟨p, none, [i.domain]⟩, by simp [attachOf, h, hp], rfl, rfl, fun n => Memory.worker_no_identity_scope _ rfl n⟩

/-- **An item with `to = some n` is attached to identity n**, with the registry's profile for it. -/
theorem attachOf_named (registry : Registry) (i : Item) (n p : String) (h : i.to = some n) (hp : registry n = some p) :
    ∃ a, attachOf registry i = some a ∧ a.identity = some n ∧ a.profile = p ∧ Memory.Scope.identity n ∈ a.scopes :=
  ⟨⟨p, some n, [i.domain]⟩, by simp [attachOf, h, hp], rfl, rfl, Memory.identity_scope_of_some _ n rfl⟩
/-- **An item that cannot be routed has no attachment**: an identity the registry does not know, or neither identity nor profile. -/
theorem attachOf_none (registry : Registry) (i : Item) (n : String) (h : i.to = some n) (hp : registry n = none) :
    attachOf registry i = none := by simp [attachOf, h, hp]

/-- **An item with neither identity nor profile has no attachment.** -/
theorem attachOf_none_unnamed (registry : Registry) (i : Item) (h : i.to = none) (hp : i.profile = none) :
    attachOf registry i = none := by simp [attachOf, h, hp]

/-- **The named and nameless hypotheses hold** (`some`, with the registry's profile / no identity); **an unroutable one has no attachment.** -/
theorem attachOf_witness :
    (∃ a, attachOf (fun s => if s = "chief" then some "chief-profile" else none)
        ⟨1, some "chief", none, "p", "b", 0, none, none⟩ = some a ∧ a.profile = "chief-profile") ∧
      (∃ a, attachOf (fun _ => none) ⟨1, none, some "worker", "p", "b", 0, none, none⟩ = some a ∧ a.identity = none) ∧
      attachOf (fun _ => none) ⟨1, some "chief", none, "p", "b", 0, none, none⟩ = none :=
  ⟨attachOf_named (fun s => if s = "chief" then some "chief-profile" else none)
      ⟨1, some "chief", none, "p", "b", 0, none, none⟩ "chief" "chief-profile" rfl (ite_eq_left rfl) |>.imp (fun _ h => ⟨h.1, h.2.2.1⟩),
    (attachOf_nameless (fun _ => none) ⟨1, none, some "worker", "p", "b", 0, none, none⟩ "worker" rfl rfl).imp
      (fun _ h => ⟨h.1, h.2.1⟩),
    attachOf_none (fun _ => none) ⟨1, some "chief", none, "p", "b", 0, none, none⟩ "chief" rfl rfl⟩

/-- Two items for one identity. -/
def twoState : State := ⟨[(⟨1, some "chief", none, "p", "a", 0, none, none⟩, .queued), (⟨2, some "chief", none, "p", "b", 0, none, none⟩, .queued)]⟩

/-- **The no-lock hypothesis holds, and so does its conclusion**: claiming item 2 leaves item 1's claimability alone. -/
theorem no_identity_lock_witness :
    claimable (claim twoState ⟨2, some "chief", none, "p", "b", 0, none, none⟩) (twoState.entries.get ⟨0, by decide⟩) =
      claimable twoState (twoState.entries.get ⟨0, by decide⟩) :=
  no_identity_lock _ _ _ (by decide)

/-- **The claim hypothesis holds**: claiming a queued item changes the inbox (it becomes running). -/
theorem claim_witness : (claim twoState ⟨1, some "chief", none, "p", "a", 0, none, none⟩).statusOf 1 = some .running := by
  decide
/-- **The unroutable hypotheses hold** (unknown identity; no identity and no profile) **and there is no attachment.** -/
theorem attachOf_none_witness :
    attachOf (fun _ => none) ⟨1, some "chief", none, "p", "b", 0, none, none⟩ = none ∧
      attachOf (fun _ => none) ⟨1, none, none, "p", "b", 0, none, none⟩ = none :=
  ⟨attachOf_none _ _ "chief" rfl rfl, attachOf_none_unnamed _ _ rfl rfl⟩

end LungSpec.Inbox
