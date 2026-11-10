/-! # Memory: scopes, retain, recall (decision 0028)

Every agent is an ephemeral instance that can run on any host; an **identity** is a name for a memory, and many instances of one identity may run at
once. This module is the contract of that memory as a port (invariant 3): what a scope is, which scopes an instance is attached to, and the laws a
memory must keep. Prospecta is one implementation (a bank per scope); this file names no backend.

* **Retain is monotone** (`retain_keeps`, `retain_has`, `retain_length`): a retained note is never lost, and each retain adds exactly one note.
* **Concurrent writers need no merge** (`retain_comm`): two instances retaining at once leave the same notes whichever lands first.
* **A recall returns only what was retained, in the scopes asked for, and misses nothing eligible** (`eligible_sound`, `eligible_complete`). Ranking,
  the cut to a few hits and the cross-encoder are the port's; this is what a hit can be.
* **A derived (consolidated) note cites at least one note that was retained** (`retainDerived_cites`); its sources stay (`retain_keeps`).
* **Writes are confined to the scopes an instance is attached to** (`write_confined`), and a worker, which has no identity, has no identity scope
  (`worker_no_identity_scope`, `worker_cannot_write_identity`).

There is no orientation field on `Attach`, by construction: what an agent is oriented around is disposition in its `AGENTS.md`, not structure.
Not stated here, and open (decision 0028): recall across several banks, supersession of a note, and linking a lesson to the outcomes it influenced. -/
namespace LungSpec.Memory

/-- Where a note belongs: the class (a profile's general knowledge), a domain (a project, a tool, a system, a person), or an identity. -/
inductive Scope where
  | cls (profile : String)
  | domain (key : String)
  | identity (name : String)
  deriving DecidableEq, Repr

/-- A retained note: where it belongs, where it came from (the item, the journal), and the notes it derives from (none for an experience note). The text is verbatim and is the port's. -/
structure Note where
  id : Nat
  scope : Scope
  source : String
  cites : List Nat
  deriving DecidableEq, Repr

/-- The notes retained so far. -/
structure Bank where
  notes : List Note
  deriving Repr

/-- Retain appends. -/
def Bank.retain (b : Bank) (n : Note) : Bank := { notes := b.notes ++ [n] }

theorem retain_has (b : Bank) (n : Note) : n ∈ (b.retain n).notes := by
  simp [Bank.retain]

/-- **Nothing retained is ever lost.** -/
theorem retain_keeps (b : Bank) (n m : Note) (h : m ∈ b.notes) : m ∈ (b.retain n).notes := by
  simp [Bank.retain, h]

theorem retain_length (b : Bank) (n : Note) : (b.retain n).notes.length = b.notes.length + 1 := by
  simp [Bank.retain]

/-- **Concurrent writers need no merge**: the notes held do not depend on which of two retains lands first. -/
theorem retain_comm (b : Bank) (n m x : Note) :
    x ∈ ((b.retain n).retain m).notes ↔ x ∈ ((b.retain m).retain n).notes := by
  simp [Bank.retain]
  exact or_congr_right or_comm

/-- What a recall may consider: the notes retained in one of the scopes asked for. -/
def Bank.eligible (b : Bank) (ss : List Scope) : List Note :=
  b.notes.filter fun n => decide (n.scope ∈ ss)

/-- **Every hit was retained, in a scope asked for.** -/
theorem eligible_sound (b : Bank) (ss : List Scope) (h : Note) (hh : h ∈ b.eligible ss) :
    h ∈ b.notes ∧ h.scope ∈ ss := by
  simpa [Bank.eligible] using hh

/-- **Nothing eligible is missed.** -/
theorem eligible_complete (b : Bank) (ss : List Scope) (n : Note) (h : n ∈ b.notes) (hs : n.scope ∈ ss) :
    n ∈ b.eligible ss := by
  simp [Bank.eligible, h, hs]

/-- Retaining a DERIVED note (a consolidation): it must cite at least one note, and every note it cites must be retained already. -/
def Bank.retainDerived (b : Bank) (n : Note) : Option Bank :=
  if n.cites ≠ [] ∧ ∀ c ∈ n.cites, ∃ m ∈ b.notes, m.id = c then some (b.retain n) else none

/-- **A derived note cites real, retained notes.** -/
theorem retainDerived_cites (b : Bank) (n : Note) (b' : Bank) (h : b.retainDerived n = some b') :
    n.cites ≠ [] ∧ ∀ c ∈ n.cites, ∃ m ∈ b.notes, m.id = c := by
  unfold Bank.retainDerived at h
  split at h
  · assumption
  · simp at h

/-- What an instance is attached to: its profile (the class), the domains it works in, and an identity if it has one. A worker has none. -/
structure Attach where
  profile : String
  identity : Option String := none
  domains : List String := []

/-- The scopes an instance reads from and writes to. -/
def Attach.scopes (a : Attach) : List Scope :=
  Scope.cls a.profile :: (a.domains.map Scope.domain ++ (a.identity.map Scope.identity).toList)

/-- **A worker, which has no identity, has no identity scope.** -/
theorem worker_no_identity_scope (a : Attach) (h : a.identity = none) (i : String) :
    Scope.identity i ∉ a.scopes := by
  simp [Attach.scopes, h]

/-- An identity-bearing instance has its identity's scope. -/
theorem identity_scope_of_some (a : Attach) (i : String) (h : a.identity = some i) :
    Scope.identity i ∈ a.scopes := by
  simp [Attach.scopes, h]

/-- An instance retains only into a scope it is attached to. -/
def Attach.retain (a : Attach) (b : Bank) (n : Note) : Option Bank :=
  if n.scope ∈ a.scopes then some (b.retain n) else none

/-- **Writes are confined to the attached scopes.** -/
theorem write_confined (a : Attach) (b : Bank) (n : Note) (b' : Bank) (h : a.retain b n = some b') :
    n.scope ∈ a.scopes := by
  unfold Attach.retain at h
  split at h
  · assumption
  · simp at h

/-- **A worker cannot write an identity's memory.** -/
theorem worker_cannot_write_identity (a : Attach) (b : Bank) (n : Note) (i : String)
    (hw : a.identity = none) (hn : n.scope = Scope.identity i) : a.retain b n = none := by
  cases h : a.retain b n with
  | none => rfl
  | some b' =>
    have := write_confined a b n b' h
    rw [hn] at this
    exact absurd this (worker_no_identity_scope a hw i)

end LungSpec.Memory
