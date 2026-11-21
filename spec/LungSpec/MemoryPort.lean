import VbmMemory
import VbmMemoryProofs
import LungSpec.Identity
/-! # LungSpec.MemoryPort: the memory port of decision 0028, restated over `vbm-memory` (the contract an agent relies on, generic over the store)

The scopes, the note, the append-only bank, a recall's eligibility, a derived note and an instance's attachment are `vbm-memory`'s (`VbmMemory.Scope`, `Note`, `Bank`, `Bank.eligible`, `Bank.retainDerived`, `Attach`),
vendored at a signed release (trust ledger T50); this module no longer defines them (it did, as a duplicate: rule of two). What it keeps is lung's PORT on top: a retry is harmless, a write is confined to the
attached scopes, and a recall is the eligible notes the memory system judges relevant. The note's text is not here: the library says the text "belongs to the implementation" and lung keeps it out of line
(`MemoryWire.Record.text`). Pure, unwired: nothing imports it.

* `key n = (scope, source)`: where a note lives and where it came from, the key a retried write repeats (the retain key of the report, section 6; `MemoryWire.sameKey` is its wire form). `retain` appends a note
  unless the bank already holds that key: **idempotent by source**, which the library's `Bank.retain` (always appends) is not; this law is the M2 item (`upstream-m2.md`). `retainAll` folds it; `retainBy` refuses
  a note whose scope is not in the attached list (`attach` is `VbmMemory.Attach.scopes`, moved here from `Identity`).
* `recall b attached relevant`: the eligible notes (`Bank.eligible`) that `relevant` accepts; WHAT IS RELEVANT is the memory system's judgement (a model's, not code's), a PARAMETER, never decided here.
* A consolidated note is `Bank.retainDerived`: accepted only when it cites at least one note and every citation names a held note.

Proved, each beside a non-vacuity witness: `retain_monotone`, `retain_idempotent`, `retainAll_order_free` (membership equivalence for two orders of notes of distinct keys: concurrent writers need no merge),
`retainBy_scoped`, `attach_has_class`, `attach_identity_iff`, `attach_domain_iff`, `attach_nodup`, `attach_worker_has_no_identity`, `attachFor_interchangeable`, `recall_sound`, `recall_complete`, `recall_empty_when_unattached`, `consolidate_cites`, `consolidate_refuses_unsourced`, `worker_cannot_write_identity`.

NOT modelled, open in 0028: supersession, learning from outcomes, recall across several banks in one ranked result, and what a worker may write itself against what it may only propose. Not proved: that
`relevant` is a good judge, that a note's text is verbatim, that a citation names the right thing. Where two held notes share a source the first is kept: the provider's "replace" (`MemoryWire.retainBySource`)
agrees for a retry of the same record and is the open point of the M2 item. -/
namespace LungSpec.MemoryPort
open VbmMemory (Bank Note Scope)
open LungSpec

/-- The key a retried write repeats: the scope the note lives in and the source it came from. -/
def key (n : Note) : Scope × String := (n.scope, n.source)

/-- Whether the bank holds a note of this key. -/
def holds (b : Bank) (k : Scope × String) : Bool := b.notes.any (fun m => decide (key m = k))

/-- Append-only write, idempotent by source: the note is appended unless a note of its key is already held (a retried write is not duplicated). -/
def retain (b : Bank) (n : Note) : Bank :=
  if holds b (key n) then b else b.retain n

/-- Retain each note in turn. -/
def retainAll (b : Bank) (l : List Note) : Bank := l.foldl retain b

/-- A write by an instance attached to these scopes: refused (none) when the note's scope is not attached. -/
def retainBy (attached : List Scope) (b : Bank) (n : Note) : Option Bank :=
  if n.scope ∈ attached then some (retain b n) else none

/-- The retained notes in an attached scope that the memory system judges relevant. -/
def «recall» (b : Bank) (attached : List Scope) (relevant : Note → Bool) : List Note :=
  (b.eligible attached).filter relevant

/-- The scopes an instance is attached to, as `VbmMemory.Attach.scopes` has them: the class, then the domain when given, then the identity when given. -/
def attach (profile : String) (identity : Option String) (domain : Option String) : List Scope :=
  (VbmMemory.Attach.mk profile identity domain.toList).scopes

/-- The profile of a registered identity and the scopes its instance is attached to (its profile's class, the domain, its own identity). -/
def attachFor (r : Identity.Registry) (identityId : String) (domain : Option String) : Except Identity.Refusal (String × List Scope) :=
  match r.find? identityId with
  | none => .error (.unknown identityId)
  | some i => .ok (i.profile, attach i.profile (some i.id) domain)

/-- `attachFor` as an instance asks for it: the instance id is passed and IGNORED (the function does not mention it), which is how "instances of one identity are interchangeable" is stated. -/
def attachForInstance (r : Identity.Registry) (_instance : String) (identityId : String) (domain : Option String) : Except Identity.Refusal (String × List Scope) :=
  attachFor r identityId domain

/-- Every attachment holds the class of the profile. -/
theorem attach_has_class (p : String) (i d : Option String) : Scope.cls p ∈ attach p i d := by
  cases i <;> cases d <;> simp [attach, VbmMemory.Attach.scopes]

example : Scope.cls "coder" ∈ attach "coder" none (some "lung") := attach_has_class _ _ _

/-- An identity scope `n` is present iff the identity given is `n`. -/
theorem attach_identity_iff (p : String) (i d : Option String) (n : String) :
    Scope.identity n ∈ attach p i d ↔ i = some n := by
  cases i <;> cases d <;> simp [attach, VbmMemory.Attach.scopes, eq_comm]

example : Scope.identity "cookie" ∈ attach "being" (some "cookie") none := (attach_identity_iff _ _ _ _).2 rfl

/-- A domain scope `n` is present iff the domain given is `n`. -/
theorem attach_domain_iff (p : String) (i d : Option String) (n : String) :
    Scope.domain n ∈ attach p i d ↔ d = some n := by
  cases i <;> cases d <;> simp [attach, VbmMemory.Attach.scopes, eq_comm]

example : Scope.domain "lung" ∈ attach "coder" none (some "lung") := (attach_domain_iff _ _ _ _).2 rfl

/-- No scope is attached twice. -/
theorem attach_nodup (p : String) (i d : Option String) : (attach p i d).Nodup := by
  cases i <;> cases d <;> simp [attach, VbmMemory.Attach.scopes]

example : (attach "being" (some "cookie") (some "lung")).Nodup := attach_nodup _ _ _

/-- A worker (no identity given) has no identity scope: `VbmMemory.worker_no_identity_scope`. -/
theorem attach_worker_has_no_identity (p : String) (d : Option String) (n : String) : Scope.identity n ∉ attach p none d :=
  VbmMemory.worker_no_identity_scope ⟨p, none, d.toList⟩ rfl n

example : attach "coder" none (some "lung") = [Scope.cls "coder", Scope.domain "lung"] := rfl

/-- Two calls differing only in the instance that asks give the same answer. -/
theorem attachFor_interchangeable (r : Identity.Registry) (a b : String) (id : String) (d : Option String) :
    attachForInstance r a id d = attachForInstance r b id d := rfl

/-- Witness: the answer is not an error, and carries the identity, the class and the domain. -/
example : attachForInstance ⟨[⟨"forge", "coder", [], none⟩]⟩ "i1" "forge" (some "lung") =
    .ok ("coder", [Scope.cls "coder", Scope.domain "lung", Scope.identity "forge"]) := rfl

example : attachForInstance ⟨[]⟩ "i1" "forge" none = .error (.unknown "forge") := rfl

theorem holds_iff (b : Bank) (k : Scope × String) : holds b k = true ↔ ∃ m ∈ b.notes, key m = k := by
  simp [holds]

theorem retain_of_holds (b : Bank) (n : Note) (h : holds b (key n) = true) : retain b n = b := by
  simp [retain, h]

theorem retain_of_not_holds (b : Bank) (n : Note) (h : holds b (key n) = false) : retain b n = b.retain n := by
  simp [retain, h]

theorem holds_retain (b : Bank) (n : Note) (k : Scope × String) :
    holds (retain b n) k = true ↔ holds b k = true ∨ key n = k := by
  by_cases h : holds b (key n) = true
  · rw [retain_of_holds b n h]
    constructor
    · intro h'; exact Or.inl h'
    · rintro (h' | h')
      · exact h'
      · subst h'; exact h
  · have h' : holds b (key n) = false := by simpa using h
    rw [retain_of_not_holds b n h']
    simp only [holds_iff, VbmMemory.Bank.retain, List.mem_append, List.mem_singleton]
    constructor
    · rintro ⟨m, hm | hm, e⟩
      · exact Or.inl ⟨m, hm, e⟩
      · subst hm; exact Or.inr e
    · rintro (⟨m, hm, e⟩ | e)
      · exact ⟨m, Or.inl hm, e⟩
      · exact ⟨n, Or.inr rfl, e⟩

theorem mem_retain (b : Bank) (a n : Note) :
    n ∈ (retain b a).notes ↔ n ∈ b.notes ∨ (n = a ∧ holds b (key a) = false) := by
  by_cases h : holds b (key a) = true
  · rw [retain_of_holds b a h]
    simp [h]
  · have h' : holds b (key a) = false := by simpa using h
    rw [retain_of_not_holds b a h']
    simp [h', VbmMemory.Bank.retain]

/-- A retained note is never lost by a later write. -/
theorem retain_monotone (b : Bank) (n m : Note) (h : m ∈ b.notes) : m ∈ (retain b n).notes :=
  (mem_retain b n m).2 (Or.inl h)

example : (⟨0, .cls "p", "a", []⟩ : Note) ∈ (retain ⟨[⟨0, .cls "p", "a", []⟩]⟩ ⟨1, .cls "p", "b", []⟩).notes := by decide +kernel

/-- Retaining the same note twice is retaining it once. -/
theorem retain_idempotent (b : Bank) (n : Note) : retain (retain b n) n = retain b n :=
  retain_of_holds _ n ((holds_retain b n (key n)).2 (Or.inr rfl))

example : (retain (retain ⟨[]⟩ ⟨0, .cls "p", "a", []⟩) ⟨0, .cls "p", "a", []⟩).notes = [⟨0, .cls "p", "a", []⟩] := by decide +kernel

/-- Attack: a replayed retain whose note carries another id but the same scope and source is the same write, held once. -/
example : (retain (retain ⟨[]⟩ ⟨0, .cls "p", "a", []⟩) ⟨7, .cls "p", "a", []⟩).notes = [⟨0, .cls "p", "a", []⟩] := by decide +kernel

/-- Attack: the same source in another scope is another write. -/
example : (retain (retain ⟨[]⟩ ⟨0, .cls "p", "a", []⟩) ⟨1, .domain "p", "a", []⟩).notes.length = 2 := by decide +kernel

/-- What `retainAll` holds when the keys written are distinct: the old notes, and the notes written whose key was not already there. -/
theorem mem_retainAll (l : List Note) : ∀ (b : Bank) (n : Note), (l.map key).Nodup →
    (n ∈ (retainAll b l).notes ↔ n ∈ b.notes ∨ (n ∈ l ∧ holds b (key n) = false)) := by
  induction l with
  | nil => intro b n _; simp [retainAll]
  | cons a t ih =>
    intro b n hnd
    have hnd2 := List.nodup_cons.1 (show (key a :: t.map key).Nodup by simpa using hnd)
    have e : retainAll b (a :: t) = retainAll (retain b a) t := rfl
    rw [e, ih (retain b a) n hnd2.2, mem_retain]
    have hk : holds (retain b a) (key n) = false ↔ holds b (key n) = false ∧ key a ≠ key n := by
      have := holds_retain b a (key n)
      cases h1 : holds (retain b a) (key n) <;> cases h2 : holds b (key n) <;> simp_all
    rw [hk]
    by_cases hn : n ∈ b.notes
    · simp [hn]
    · by_cases hx : n = a
      · subst hx
        by_cases hq : holds b (key n) = true
        · simp [hq]
        · have hq' : holds b (key n) = false := by simpa using hq
          simp [hq']
      · have hat : n ∈ t → key a ≠ key n := by
          intro hin heq
          exact hnd2.1 (List.mem_map.2 ⟨n, hin, heq.symm⟩)
        by_cases ht : n ∈ t
        · simp [hn, hx, ht, hat ht]
        · simp [hn, hx, ht]

/-- Concurrent writers need no merge: two orders of the same notes of distinct keys give banks with the same members. -/
theorem retainAll_order_free (b : Bank) (l l' : List Note) (hnd : (l.map key).Nodup) (hperm : l.Perm l') (n : Note) :
    n ∈ (retainAll b l).notes ↔ n ∈ (retainAll b l').notes := by
  have hnd' : (l'.map key).Nodup := (hperm.map _).nodup_iff.1 hnd
  rw [mem_retainAll l b n hnd, mem_retainAll l' b n hnd']
  rw [hperm.mem_iff]

/-- Witness: two writers' notes, in either order. -/
example : ∀ n, n ∈ (retainAll ⟨[]⟩ [⟨0, .cls "p", "a", []⟩, ⟨1, .cls "p", "b", []⟩]).notes ↔
    n ∈ (retainAll ⟨[]⟩ [⟨1, .cls "p", "b", []⟩, ⟨0, .cls "p", "a", []⟩]).notes :=
  retainAll_order_free ⟨[]⟩ _ _ (by decide +kernel) (List.Perm.swap _ _ _)

/-- An accepted write is in an attached scope. -/
theorem retainBy_scoped (attached : List Scope) (b b' : Bank) (n : Note) (h : retainBy attached b n = some b') : n.scope ∈ attached := by
  unfold retainBy at h
  by_cases hs : n.scope ∈ attached
  · exact hs
  · simp [hs] at h

example : (retainBy [Scope.cls "p"] ⟨[]⟩ ⟨0, .cls "p", "a", []⟩).map (·.notes) = some [⟨0, .cls "p", "a", []⟩] := by decide +kernel

example : (retainBy [Scope.cls "p"] ⟨[]⟩ ⟨0, .domain "d", "a", []⟩).isSome = false := by decide +kernel

/-- Every recalled note is retained, in an attached scope and relevant (`VbmMemory.eligible_sound`). -/
theorem recall_sound (b : Bank) (attached : List Scope) (relevant : Note → Bool) (n : Note) (h : n ∈ «recall» b attached relevant) :
    n ∈ b.notes ∧ n.scope ∈ attached ∧ relevant n = true := by
  have h' := List.mem_filter.1 h
  have := VbmMemory.eligible_sound b attached n h'.1
  exact ⟨this.1, this.2, h'.2⟩

example : ⟨0, .cls "p", "a", []⟩ ∈ «recall» ⟨[⟨0, .cls "p", "a", []⟩]⟩ [Scope.cls "p"] (fun _ => true) := by decide +kernel

/-- Every retained note in an attached scope that is relevant is recalled: the port filters, it never loses one (`VbmMemory.eligible_complete`). -/
theorem recall_complete (b : Bank) (attached : List Scope) (relevant : Note → Bool) (n : Note)
    (hn : n ∈ b.notes) (hs : n.scope ∈ attached) (hr : relevant n = true) : n ∈ «recall» b attached relevant :=
  List.mem_filter.2 ⟨VbmMemory.eligible_complete b attached n hn hs, hr⟩

example : («recall» ⟨[⟨0, .cls "p", "a", []⟩, ⟨1, .domain "d", "b", []⟩]⟩ [Scope.cls "p"] (fun _ => true)) = [⟨0, .cls "p", "a", []⟩] := by decide +kernel

/-- An instance attached to no scope recalls nothing. -/
theorem recall_empty_when_unattached (b : Bank) (relevant : Note → Bool) : «recall» b [] relevant = [] := by
  refine List.eq_nil_iff_forall_not_mem.2 fun n hn => ?_
  have := recall_sound b [] relevant n hn
  simp at this

example : «recall» ⟨[⟨0, .cls "p", "a", []⟩]⟩ [] (fun _ => true) = [] := by decide +kernel

/-- An accepted consolidated note (`Bank.retainDerived`) cites at least one note, every citation of which names a held note: `VbmMemory.retainDerived_cites`. -/
theorem consolidate_cites (b b' : Bank) (c : Note) (h : b.retainDerived c = some b') :
    c.cites ≠ [] ∧ ∀ i ∈ c.cites, ∃ m ∈ b.notes, m.id = i :=
  VbmMemory.retainDerived_cites b c b' h

example : (Bank.retainDerived ⟨[⟨0, .cls "p", "a", []⟩]⟩ ⟨1, .cls "p", "lesson", [0]⟩).isSome = true := by decide +kernel

/-- A consolidated note without citations is refused. -/
theorem consolidate_refuses_unsourced (b : Bank) (c : Note) (h : c.cites = []) : b.retainDerived c = none := by
  simp [Bank.retainDerived, h]

example : (Bank.retainDerived ⟨[⟨0, .cls "p", "a", []⟩]⟩ ⟨1, .cls "p", "lesson", []⟩).isSome = false := by decide +kernel

example : (Bank.retainDerived ⟨[⟨0, .cls "p", "a", []⟩]⟩ ⟨1, .cls "p", "lesson", [9]⟩).isSome = false := by decide +kernel

/-- A worker (no identity given) cannot write a note of an identity scope. -/
theorem worker_cannot_write_identity (profile : String) (domain : Option String) (b : Bank) (n : Note) (name : String)
    (hs : n.scope = Scope.identity name) : retainBy (attach profile none domain) b n = none := by
  unfold retainBy
  have : n.scope ∉ attach profile none domain := by
    rw [hs]; exact attach_worker_has_no_identity profile domain name
  simp [this]

example : (retainBy (attach "coder" none (some "lung")) ⟨[]⟩ ⟨0, .identity "forge", "a", []⟩).isSome = false := by decide +kernel

example : (retainBy (attach "coder" none (some "lung")) ⟨[]⟩ ⟨0, .domain "lung", "a", []⟩).isSome = true := by decide +kernel

end LungSpec.MemoryPort
