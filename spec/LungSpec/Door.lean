import LungSpec.Provenance
import LungSpec.Wake
/-! # The door: the one way anything reaches an agent's spool (decision 0016 sections 4-5, 9; slice D1, unwired)

Anything that wants an agent's attention (a timer, a GitHub walker, a Telegram bot, another agent, the owner's CLI) calls **one door**, which **only appends**. This module is the door's decisions as total
functions with theorems; the files (a directory of `NNNNNNNN-ID.msg` in M1, a chained log in M2: the backend is a port) are a handler's, and a handler calls these and performs what comes back.

* **The stamp comes from the registry** (`Registry.stamp`): the channel and the right to a kind are a function of the *signer's registration* and the call's kind, never of the payload
  (`stored_prov`, `provenance_ignores_payload`). A signer or a (signer, kind) pair the registry does not hold is refused and **nothing is written** (`door_refuses_unregistered`, `door_refuses_unallowed`).
  The registry is the authority surface: `StopOwnerOnly` (only an owner-channel signer may hold `stop`) is a property of a registry, `defaultRegistry` has it, and a compliant registry cannot store
  a stop that is not the owner's (`stored_stop_is_owner`).
* **An append is one decision** (`append`), in this order: registered and allowed, an event and not a level, small enough, **already there** (a repeat answers the first line's receipt even when the spool is
  full: a retry after a crash must not be told "full"), room under the unread cap, then the line, with the next `seq`.
* **Append-only, idempotent, ordered, bounded** (`door_append_only`, `door_idempotent`, `seq_strict`, `door_bounded`): the spool after an append extends the one before; the same call again is the same state and the
  same receipt; `seq` rises strictly; unread lines never exceed the cap, over it the arrival is refused with a typed reason and an `overflow` level is raised (once: `level_idempotent`).
* **A refusal is not a loss** (`refusal_is_not_loss`): a refused call changes no line and no cursor, and its reply says so (`Reply.isReceipt` is false): a producer that advances its own cursor only on a receipt loses nothing
  (the producer's side is a boundary). `ack_implies_recorded`: a receipt names a line that holds the call's id.
* **Levels** (`setLevel`) are conditions, not lines: setting a set bit is a no-op, the table is a subset of the closed key set and so never longer than it (`levels_bounded`).
* **Dedup is over the last K lines** (`Limits.window`), as 0016 section 4 says: ids are unique in every window of K lines (`door_ids_nodup_window`), and in the whole spool while it holds at most K lines
  (`door_ids_nodup`). A redelivery older than the window is accepted as new by the door and caught by the agent's journal (`intake_idempotent`): two layers.

What is **not** proved: that the files hold what the handler wrote (`rename`, `fsync`, `flock`: the filesystem's), that a producer advances only on a receipt, that a token names its signer (**until the door, the
stamp is only as true as who can write the inbox directory (same uid): identification, not authorization** — with the door, a token file per signer, it is identification still), the clock (`at` is display only and is not here). -/
namespace LungSpec.Door
open LungSpec LungSpec.System LungSpec.Provenance

/-! ## The registry -/

/-- One registered writer: its channel, and the kinds it may write (the whole authority surface). -/
structure Signer where
  name    : String
  channel : Channel
  kinds   : List Kind

abbrev Registry := List Signer

/-- Why a call was refused (typed: the producer sees it and does not advance its cursor). -/
inductive Refusal | notRegistered | kindNotAllowed | notAnEvent | notALevel | unknownLevel | tooLarge | full
  deriving DecidableEq, Repr

/-- The stamp of a call: the signer's registered channel and the call's kind, if the registry allows that signer that kind. The origin is the source's own claim, shown as data. -/
def Registry.stamp (r : Registry) (signer : String) (k : Kind) (origin : String) : Except Refusal Provenance :=
  match r.find? (·.name == signer) with
  | none => .error .notRegistered
  | some s => if k ∈ s.kinds then .ok ⟨signer, s.channel, k, origin⟩ else .error .kindNotAllowed

/-- **The stamp's channel and kind are the registry's and the call's, not the payload's**: when a stamp is given, its signer and kind are the call's and its channel is the registered signer's. -/
theorem stamp_ok (r : Registry) (signer : String) (k : Kind) (origin : String) (pv : Provenance) (h : r.stamp signer k origin = .ok pv) :
    pv.signer = signer ∧ pv.kind = k ∧ pv.origin = origin ∧ ∃ s ∈ r, s.name = signer ∧ s.channel = pv.channel ∧ k ∈ s.kinds := by
  unfold Registry.stamp at h
  cases hf : r.find? (·.name == signer) with
  | none => simp [hf] at h
  | some s =>
    simp only [hf] at h
    by_cases hk : k ∈ s.kinds
    · simp only [hk, ite_true] at h
      cases h
      have hmem := List.mem_of_find?_eq_some hf
      have hn := List.find?_some hf
      exact ⟨rfl, rfl, rfl, s, hmem, by simpa using hn, rfl, hk⟩
    · simp [hk] at h

/-- A registry is compliant when only an owner-channel signer may hold `stop`: a stop from anyone else is not a cancel (`Provenance.stop_needs_owner`), and the door will not file one as a stop. -/
def StopOwnerOnly (r : Registry) : Prop := ∀ s ∈ r, Kind.stop ∈ s.kinds → s.channel = .owner

/-- A level can never be an owner's: the owner channel writes events. -/
def LevelsNotOwner (r : Registry) : Prop := ∀ s ∈ r, s.channel = .owner → ∀ k ∈ s.kinds, k.isLevel = false

/-- The defaults (0016 sections 7 and 16: the owner is the GitHub login `witt3rd` and the Telegram id 264837327, everyone else is an observer; changing any of this is a spec change for the owner to judge).
`owner-cli` the operator's `lung-agent stop`/steer, `steward` and `chief` steering what they commissioned, `member` a finished member's report (a peer), `agent` another agent's message (a peer), `timer` the
tick (a level), `github` and `telegram` strangers (observers), `telegram-owner` the owner's own Telegram id. -/
def defaultRegistry : Registry :=
  [ ⟨"owner-cli", .owner, [.steer, .stop]⟩, ⟨"steward", .owner, [.steer]⟩, ⟨"chief", .owner, [.steer]⟩,
    ⟨"member", .peer, [.report]⟩, ⟨"agent", .peer, [.message]⟩, ⟨"timer", .peer, [.tick, .change]⟩,
    ⟨"github-owner", .owner, [.steer, .stop]⟩, ⟨"github", .observer, [.hook]⟩,
    ⟨"telegram-owner", .owner, [.steer, .stop]⟩, ⟨"telegram", .observer, [.message]⟩ ]

theorem defaultRegistry_stopOwnerOnly : StopOwnerOnly defaultRegistry := by
  intro s hs hk
  simp only [defaultRegistry, List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all

theorem defaultRegistry_levelsNotOwner : LevelsNotOwner defaultRegistry := by
  intro s hs hc k hk
  simp only [defaultRegistry, List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all <;> (rcases hk with rfl | rfl <;> rfl)

-- the defaults, pinned: the timer may not stop anything, a stranger is an observer, the owner's ids are the owner channel
example : (defaultRegistry.stamp "timer" .stop "").isOk = false := by decide
example : (defaultRegistry.stamp "github" .stop "gh:1").isOk = false := by decide
example : (defaultRegistry.stamp "github" .hook "gh:1").toOption.map (·.channel) = some .observer := by decide
example : (defaultRegistry.stamp "telegram" .message "tg:7").toOption.map (·.channel) = some .observer := by decide
example : (defaultRegistry.stamp "telegram-owner" .steer "tg:264837327").toOption.map (·.channel) = some .owner := by decide
example : (defaultRegistry.stamp "stranger" .steer "").isOk = false := by decide

/-! ## The spool and an append -/

/-- A line of an agent's spool: its door-assigned `seq`, the source's own id, the stamp and the payload (a stand-in for its hash and size: the bytes are beside the chain). -/
structure Item where
  seq     : Nat
  id      : String
  prov    : Provenance
  payload : String

/-- A call to the door: who (a name the handler resolved from a token), what, the source's id and origin, the payload. -/
structure Call where
  signer  : String
  kind    : Kind
  id      : String
  origin  : String := ""
  payload : String

/-- A level is keyed by its kind and a key the profile declares. -/
abbrev LevelKey := Kind × String

/-- The door's whole state for one agent: the lines, the next `seq`, how many lines the agent has taken (the cursor, a hint that never leads the journal), and the levels set. -/
structure State where
  items  : List Item := []
  next   : Nat := 0
  cursor : Nat := 0
  levels : List LevelKey := []

/-- Printed limits, like every other: the unread cap, the dedup window (K lines), the largest payload of a kind, the closed set of level keys. -/
structure Limits where
  cap       : Nat
  window    : Nat
  maxSize   : Kind → Nat
  levelKeys : List LevelKey

def State.unread (s : State) : Nat := s.items.length - s.cursor

/-- The newest `K` lines (newest first). -/
def recent (K : Nat) (items : List Item) : List Item := items.reverse.take K

/-- What a call is answered: a receipt (the line's `seq`; a repeat gets the first line's, with `dup`) or a typed refusal. -/
inductive Reply | receipt (seq : Nat) (dup : Bool) | refused (r : Refusal)
  deriving DecidableEq, Repr

def Reply.isReceipt : Reply → Bool
  | .receipt .. => true
  | .refused _ => false

/-- Set a level bit: setting a set bit is a no-op. -/
def addLevel (levels : List LevelKey) (k : LevelKey) : List LevelKey := if k ∈ levels then levels else levels ++ [k]

/-- What the door decides about a call, before anything is written. -/
inductive Verdict | refuse (e : Refusal) | dup (seq : Nat) | full | add (pv : Provenance)

/-- **The decision.** In order: the stamp (registered and allowed), an event and not a level, the size of the kind, a repeat of an id in the last `K` lines (answered with the first line's receipt, even when the spool
is full: a retry after a crash must not be told "full"), room under the unread cap, then the line. It reads the registry, the limits, the lines and the cursor, and nothing of the payload but its size. -/
def verdict (r : Registry) (lim : Limits) (s : State) (c : Call) : Verdict :=
  match r.stamp c.signer c.kind c.origin with
  | .error e => .refuse e
  | .ok pv =>
    if c.kind.isLevel then .refuse .notAnEvent
    else if lim.maxSize c.kind < c.payload.utf8ByteSize then .refuse .tooLarge
    else match (recent lim.window s.items).find? (·.id == c.id) with
      | some it => .dup it.seq
      | none => if lim.cap ≤ s.unread then .full else .add pv

/-- **An append**: perform the verdict. A full spool raises the `overflow` level. -/
def append (r : Registry) (lim : Limits) (s : State) (c : Call) : State × Reply :=
  match verdict r lim s c with
  | .refuse e => (s, .refused e)
  | .dup n => (s, .receipt n true)
  | .full => ({ s with levels := addLevel s.levels (.overflow, "spool") }, .refused .full)
  | .add pv => ({ s with items := s.items ++ [⟨s.next, c.id, pv, c.payload⟩], next := s.next + 1 }, .receipt s.next false)

/-- The agent has taken `n` more lines: the cursor never passes the end. -/
def consume (s : State) (n : Nat) : State := { s with cursor := min (s.cursor + n) s.items.length }

/-- **Append-only**: the spool after any call extends the spool before it. -/
theorem door_append_only (r : Registry) (lim : Limits) (s : State) (c : Call) : s.items <+: (append r lim s c).1.items := by
  unfold append
  split <;> first | exact List.prefix_refl _ | exact List.prefix_append _ _

/-- **A refused call changes no line and no cursor, and says it was refused** (the producer, which advances its own cursor only on a receipt, loses nothing). Only a refusal for a full spool does anything else, and that is the `overflow` level. -/
theorem refusal_is_not_loss (r : Registry) (lim : Limits) (s : State) (c : Call) (e : Refusal) (h : (append r lim s c).2 = .refused e) :
    (append r lim s c).1.items = s.items ∧ (append r lim s c).1.next = s.next ∧ (append r lim s c).1.cursor = s.cursor ∧ (append r lim s c).2.isReceipt = false := by
  revert h
  unfold append
  split <;> simp [Reply.isReceipt]

/-- A refusal other than "full" changes nothing at all. -/
theorem refusal_changes_nothing (r : Registry) (lim : Limits) (s : State) (c : Call) (e : Refusal) (h : (append r lim s c).2 = .refused e) (hf : e ≠ .full) :
    (append r lim s c).1 = s := by
  revert h
  unfold append
  split <;> simp_all
  intro he; exact absurd he.symm hf

/-- **An unregistered signer is refused and nothing is written.** -/
theorem door_refuses_unregistered (r : Registry) (lim : Limits) (s : State) (c : Call) (h : r.find? (·.name == c.signer) = none) :
    append r lim s c = (s, .refused .notRegistered) := by
  simp [append, verdict, Registry.stamp, h]

/-- **A kind a signer is not registered for is refused and nothing is written** (`timer` cannot write a `stop`). -/
theorem door_refuses_unallowed (r : Registry) (lim : Limits) (s : State) (c : Call) (sg : Signer) (h : r.find? (·.name == c.signer) = some sg) (hk : c.kind ∉ sg.kinds) :
    append r lim s c = (s, .refused .kindNotAllowed) := by
  simp [append, verdict, Registry.stamp, h, hk]

/-- **The stamp of a stored line is the registry's.** Every line the door adds carries the stamp the registry gives the call's signer and kind (its channel is the registered signer's), whatever the payload says. -/
theorem stored_prov (r : Registry) (lim : Limits) (s : State) (c : Call) :
    ∀ it ∈ (append r lim s c).1.items, it ∈ s.items ∨ r.stamp c.signer c.kind c.origin = .ok it.prov := by
  intro it hit
  unfold append at hit
  split at hit
  all_goals first | exact Or.inl (by simpa using hit) | skip
  rename_i pv hv
  simp only [List.mem_append, List.mem_singleton] at hit
  rcases hit with h | rfl
  · exact Or.inl h
  · right
    unfold verdict at hv
    cases hs : r.stamp c.signer c.kind c.origin with
    | error e => simp [hs] at hv
    | ok pv' =>
      simp only [hs] at hv
      split at hv <;> try (cases hv; done)
      split at hv <;> try (cases hv; done)
      split at hv <;> try (cases hv; done)
      split at hv <;> cases hv
      rfl

/-- **The payload does not enter the stamp**: two calls that differ only in their payload are given the same stamp (the registry's answer is the same value). Only a payload's size can change the verdict (too large). -/
theorem provenance_ignores_payload (r : Registry) (c : Call) (p : String) :
    r.stamp ({ c with payload := p } : Call).signer ({ c with payload := p } : Call).kind ({ c with payload := p } : Call).origin = r.stamp c.signer c.kind c.origin := rfl

/-- **A compliant registry cannot store a stop that is not the owner's.** -/
theorem stored_stop_is_owner (r : Registry) (hr : StopOwnerOnly r) (lim : Limits) (s : State) (c : Call) (hs : ∀ it ∈ s.items, it.prov.kind = .stop → it.prov.channel = .owner) :
    ∀ it ∈ (append r lim s c).1.items, it.prov.kind = .stop → it.prov.channel = .owner := by
  intro it hit hk
  rcases stored_prov r lim s c it hit with h | h
  · exact hs it h hk
  · obtain ⟨_, hkind, _, sg, hsg, _, hch, hkm⟩ := stamp_ok r c.signer c.kind c.origin it.prov h
    rw [← hch]
    exact hr sg hsg (by rw [← hk, hkind]; exact hkm)

/-! ### The invariant: ordered, bounded, windowed -/

/-- What every state the door can reach satisfies: the cursor is inside the spool; `seq` rises strictly and below `next`; the ids of every window of `K` lines are distinct; the levels are keys the profile declares, each once. -/
structure Wf (lim : Limits) (s : State) : Prop where
  cursor : s.cursor ≤ s.items.length
  seqs   : (s.items.map (·.seq)).Pairwise (· < ·)
  below  : ∀ it ∈ s.items, it.seq < s.next
  window : ((recent lim.window s.items).map (·.id)).Nodup
  keys   : ∀ k ∈ s.levels, k ∈ lim.levelKeys
  lnodup : s.levels.Nodup

theorem Wf.init (lim : Limits) : Wf lim {} := by
  refine ⟨by simp, by simp, by simp, by simp [recent], by simp, by simp⟩

theorem recent_snoc (n : Nat) (l : List Item) (x : Item) : recent (n + 1) (l ++ [x]) = x :: recent n l := by
  simp [recent, List.reverse_append]

/-- The verdict "add" says exactly why: a stamp, an event, small, not already there, room. -/
theorem verdict_add (r : Registry) (lim : Limits) (s : State) (c : Call) (pv : Provenance) (h : verdict r lim s c = .add pv) :
    r.stamp c.signer c.kind c.origin = .ok pv ∧ c.kind.isLevel = false ∧ ¬ lim.maxSize c.kind < c.payload.utf8ByteSize ∧
    (recent lim.window s.items).find? (·.id == c.id) = none ∧ ¬ lim.cap ≤ s.unread := by
  unfold verdict at h
  cases hs : r.stamp c.signer c.kind c.origin with
  | error e => simp [hs] at h
  | ok pv' =>
    simp only [hs] at h
    split at h
    · cases h
    · rename_i hl
      split at h
      · cases h
      · rename_i hb
        split at h
        · cases h
        · rename_i hf
          split at h
          · cases h
          · rename_i hc
            cases h
            exact ⟨rfl, by simpa using hl, hb, hf, hc⟩

theorem verdict_of_parts (r : Registry) (lim : Limits) (s : State) (c : Call) (pv : Provenance)
    (hs : r.stamp c.signer c.kind c.origin = .ok pv) (hl : c.kind.isLevel = false) (hb : ¬ lim.maxSize c.kind < c.payload.utf8ByteSize) (n : Nat) (x : Item)
    (hf : (recent lim.window s.items).find? (·.id == c.id) = some x) (hn : x.seq = n) : verdict r lim s c = .dup n := by
  simp [verdict, hs, hl, hb, hf, hn]

/-- The verdict reads the lines and the cursor only. -/
theorem verdict_congr (r : Registry) (lim : Limits) (s s' : State) (c : Call) (hi : s'.items = s.items) (hc : s'.cursor = s.cursor) : verdict r lim s' c = verdict r lim s c := by
  unfold verdict State.unread
  rw [hi, hc]

theorem addLevel_idem (l : List LevelKey) (k : LevelKey) : addLevel (addLevel l k) k = addLevel l k := by
  unfold addLevel; by_cases h : k ∈ l <;> simp [h]

/-- **Setting a set bit is a no-op.** -/
theorem level_idempotent (l : List LevelKey) (k : LevelKey) (h : k ∈ l) : addLevel l k = l := by simp [addLevel, h]

theorem addLevel_nodup (l : List LevelKey) (k : LevelKey) (h : l.Nodup) : (addLevel l k).Nodup := by
  unfold addLevel; split
  · exact h
  · rename_i hn
    rw [List.nodup_append]
    refine ⟨h, by simp, ?_⟩
    intro a ha b hb hab
    simp only [List.mem_singleton] at hb
    subst hb
    exact hn (hab ▸ ha)

theorem addLevel_keys (l : List LevelKey) (k : LevelKey) (keys : List LevelKey) (hl : ∀ x ∈ l, x ∈ keys) (hk : k ∈ keys) : ∀ x ∈ addLevel l k, x ∈ keys := by
  unfold addLevel; split
  · exact hl
  · intro x hx; simp only [List.mem_append, List.mem_singleton] at hx; rcases hx with h | rfl; exact hl x h; exact hk

/-- **The same call twice is the same state and the same receipt.** (The window must hold at least the last line.) A repeat of an accepted call is answered with its first line's receipt; a repeat of a refused one is refused again and changes nothing more. -/
theorem door_idempotent (r : Registry) (lim : Limits) (hK : 1 ≤ lim.window) (s : State) (c : Call) :
    (append r lim (append r lim s c).1 c).1 = (append r lim s c).1 ∧
    (∀ n d, (append r lim s c).2 = .receipt n d → (append r lim (append r lim s c).1 c).2 = .receipt n true) ∧
    (∀ e, (append r lim s c).2 = .refused e → (append r lim (append r lim s c).1 c).2 = .refused e) := by
  cases hv : verdict r lim s c with
  | refuse e => simp [append, hv]
  | dup n => simp [append, hv]
  | full =>
    have hv' : verdict r lim { s with levels := addLevel s.levels (.overflow, "spool") } c = .full := by
      exact (verdict_congr r lim s _ c rfl rfl).trans hv
    simp [append, hv, hv', addLevel_idem]
  | add pv =>
    obtain ⟨hs, hl, hb, hf, hc⟩ := verdict_add r lim s c pv hv
    obtain ⟨n, hn⟩ : ∃ n, lim.window = n + 1 := ⟨lim.window - 1, by omega⟩
    have hs' : verdict r lim { s with items := s.items ++ [⟨s.next, c.id, pv, c.payload⟩], next := s.next + 1 } c = .dup s.next := by
      apply verdict_of_parts r lim _ c pv hs hl hb s.next ⟨s.next, c.id, pv, c.payload⟩ _ rfl
      simp only [hn, recent_snoc, List.find?_cons_of_pos, beq_self_eq_true]
    simp [append, hv, hs']

/-- **A receipt names a line that holds the call's id.** -/
theorem ack_implies_recorded (r : Registry) (lim : Limits) (s : State) (c : Call) (n : Nat) (d : Bool) (h : (append r lim s c).2 = .receipt n d) :
    ∃ it ∈ (append r lim s c).1.items, it.seq = n ∧ it.id = c.id := by
  revert h
  unfold append
  cases hv : verdict r lim s c with
  | refuse e => simp
  | dup m =>
    intro h
    simp only [Reply.receipt.injEq] at h
    obtain ⟨rfl, _⟩ := h
    unfold verdict at hv
    cases hs : r.stamp c.signer c.kind c.origin with
    | error e => simp [hs] at hv
    | ok pv =>
      simp only [hs] at hv
      split at hv; · cases hv
      split at hv; · cases hv
      split at hv
      · rename_i it hit
        cases hv
        have := List.mem_of_find?_eq_some hit
        have hid := List.find?_some hit
        exact ⟨it, List.mem_reverse.mp (List.mem_of_mem_take this), rfl, by simpa using hid⟩
      · split at hv <;> cases hv
  | full => simp
  | add pv => intro h; simp only [Reply.receipt.injEq] at h; obtain ⟨rfl, _⟩ := h; exact ⟨⟨s.next, c.id, pv, c.payload⟩, by simp, rfl, rfl⟩

/-- **Unread lines never exceed the cap**: if they did not before, they do not after (over the cap the arrival is refused). -/
theorem door_bounded (r : Registry) (lim : Limits) (s : State) (c : Call) (h : s.unread ≤ lim.cap) : (append r lim s c).1.unread ≤ lim.cap := by
  unfold append
  cases hv : verdict r lim s c with
  | refuse e => simpa using h
  | dup n => simpa using h
  | full => simpa [State.unread] using h
  | add pv =>
    obtain ⟨_, _, _, _, hc⟩ := verdict_add r lim s c pv hv
    simp only [State.unread, List.length_append, List.length_singleton] at hc h ⊢
    omega

/-- **The invariant holds after any call** (the limits name the `overflow` level's key). -/
theorem Wf.append {lim : Limits} {s : State} (hov : ((Kind.overflow, "spool") : LevelKey) ∈ lim.levelKeys) (h : Wf lim s) (r : Registry) (c : Call) :
    Wf lim (append r lim s c).1 := by
  unfold LungSpec.Door.append
  cases hv : verdict r lim s c with
  | refuse e => simpa using h
  | dup n => simpa using h
  | full =>
    exact ⟨h.cursor, h.seqs, h.below, h.window, addLevel_keys _ _ _ h.keys hov, addLevel_nodup _ _ h.lnodup⟩
  | add pv =>
    obtain ⟨_, _, _, hf, _⟩ := verdict_add r lim s c pv hv
    refine ⟨?_, ?_, ?_, ?_, h.keys, h.lnodup⟩
    · simpa using Nat.le_succ_of_le h.cursor
    · simp only [List.map_append, List.map_singleton]
      rw [List.pairwise_append]
      exact ⟨h.seqs, by simp, by intro a ha b hb; simp at hb; subst hb; obtain ⟨it, hit, rfl⟩ := List.mem_map.mp ha; exact h.below it hit⟩
    · intro it hit
      simp only [List.mem_append, List.mem_singleton] at hit
      rcases hit with hit | rfl
      · exact Nat.lt_succ_of_lt (h.below it hit)
      · exact Nat.lt_succ_self _
    · cases hw : lim.window with
      | zero => simp [recent]
      | succ n =>
        simp only [hw, recent_snoc, List.map_cons] at hf ⊢
        rw [List.nodup_cons]
        have hsub : (recent n s.items).Sublist (recent (n + 1) s.items) := List.take_sublist_take_left (by omega)
        refine ⟨?_, (h.window.sublist ((hw ▸ hsub).map _))⟩
        intro hmem
        obtain ⟨it, hit, hid⟩ := List.mem_map.mp hmem
        have := List.find?_eq_none.mp hf it (hsub.subset hit)
        simp [hid] at this

/-- **`seq` is strictly increasing in arrival order**, and below `next`. -/
theorem seq_strict {lim : Limits} {s : State} (h : Wf lim s) : (s.items.map (·.seq)).Pairwise (· < ·) := h.seqs

/-- **Ids are unique in every window of `K` lines** (the dedup window), after any call. -/
theorem door_ids_nodup_window {lim : Limits} {s : State} (h : Wf lim s) : ((recent lim.window s.items).map (·.id)).Nodup := h.window

/-- **…and in the whole spool while it holds at most `K` lines.** -/
theorem door_ids_nodup {lim : Limits} {s : State} (h : Wf lim s) (hl : s.items.length ≤ lim.window) : (s.items.map (·.id)).Nodup := by
  have := h.window
  have e : recent lim.window s.items = s.items.reverse := by
    unfold recent; exact List.take_of_length_le (by simpa using hl)
  rw [e, List.map_reverse] at this
  exact (List.reverse_perm _).nodup_iff.mp this

/-- The agent takes lines: the cursor stays inside the spool. -/
theorem Wf.consume {lim : Limits} {s : State} (h : Wf lim s) (n : Nat) : Wf lim (consume s n) := by
  refine ⟨by simpa [LungSpec.Door.consume] using Nat.min_le_right _ _, h.seqs, h.below, h.window, h.keys, h.lnodup⟩

/-! ## Levels -/

/-- **A level call**: the stamp must allow the signer that level kind, the kind must be a level, the key one the profile declares; then the bit is set (a set bit stays, no line is written). -/
def setLevel (r : Registry) (lim : Limits) (s : State) (signer : String) (k : Kind) (key : String) : State × Option Refusal :=
  match r.stamp signer k "" with
  | .error e => (s, some e)
  | .ok _ =>
    if k.isLevel = false then (s, some .notALevel)
    else if (k, key) ∈ lim.levelKeys then ({ s with levels := addLevel s.levels (k, key) }, none)
    else (s, some .unknownLevel)

/-- **The same level call twice is the same state.** -/
theorem setLevel_idempotent (r : Registry) (lim : Limits) (s : State) (signer : String) (k : Kind) (key : String) :
    (setLevel r lim (setLevel r lim s signer k key).1 signer k key).1 = (setLevel r lim s signer k key).1 := by
  unfold setLevel
  cases hs : r.stamp signer k "" with
  | error e => simp
  | ok pv =>
    by_cases h1 : k.isLevel = false
    · simp [h1]
    · by_cases h2 : (k, key) ∈ lim.levelKeys
      · simp [h1, h2, addLevel_idem]
      · simp [h1, h2]

/-- **The level table never leaves the profile's key set**, so it is never longer than it: setting levels cannot grow state without bound. -/
theorem levels_bounded {lim : Limits} {s : State} (h : Wf lim s) : s.levels.length ≤ lim.levelKeys.length :=
  List.Nodup.length_le_of_subset h.lnodup h.keys

theorem Wf.setLevel {lim : Limits} {s : State} (h : Wf lim s) (r : Registry) (signer : String) (k : Kind) (key : String) : Wf lim (setLevel r lim s signer k key).1 := by
  unfold LungSpec.Door.setLevel
  cases hs : r.stamp signer k "" with
  | error e => simpa [hs] using h
  | ok pv =>
    by_cases h1 : k.isLevel = false
    · simpa [h1] using h
    · by_cases h2 : (k, key) ∈ lim.levelKeys
      · simp only [h1, h2, ite_true]
        exact ⟨h.cursor, h.seqs, h.below, h.window, addLevel_keys _ _ _ h.keys h2, addLevel_nodup _ _ h.lnodup⟩
      · simpa [h1, h2] using h

/-- **A level is a bit, not a line**: setting one writes no line. -/
theorem setLevel_writes_no_line (r : Registry) (lim : Limits) (s : State) (signer : String) (k : Kind) (key : String) : (setLevel r lim s signer k key).1.items = s.items := by
  unfold setLevel
  cases hs : r.stamp signer k "" with
  | error e => simp
  | ok pv =>
    by_cases h1 : k.isLevel = false <;> by_cases h2 : (k, key) ∈ lim.levelKeys <;> simp [h1, h2]

/-! ## What the waker is given -/

/-- The waker's view of a line: its stamped kind and channel and its payload (`Wake.Item`): nothing the door did not stamp. -/
def Item.toWake (i : Item) : Wake.Item := ⟨i.prov.kind, i.prov.channel, i.payload⟩

theorem toWake_kind_channel (i : Item) : (i.toWake).kind = i.prov.kind ∧ (i.toWake).channel = i.prov.channel := ⟨rfl, rfl⟩

end LungSpec.Door
