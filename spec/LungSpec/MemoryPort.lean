import LungSpec.Identity
/-! # LungSpec.MemoryPort: the memory port of decision 0028 (the contract an agent relies on, generic over the store)

The memory SYSTEM is Prospecta (`vbm-memory` is the pure family library); this is lung's PORT. A memory holds NOTES. A note is verbatim, cites its sources (ids of other notes, an item, a journal entry) and
belongs to a SCOPE (`Identity.Scope`: class, domain, identity). An instance reads and writes only the scopes it is ATTACHED to (`Identity.attach`). Writes are APPEND-ONLY and need no merge: concurrent
instances may write at once. A recall returns only retained notes in an attached scope; WHAT IS RELEVANT is the memory system's judgement (embeddings, a cross-encoder: a model's, not code's), so it is a
PARAMETER of `recall`, never decided here. A consolidated note cites at least one retained source note. Pure, unwired: nothing imports it.

* `Note`, `Store`, `Store.has`: a note by id. `retain` appends unless the id is already there (a retried write is not duplicated); `retainAll` folds it; `retainBy` refuses a note whose scope is not attached.
* `recall s attached relevant`: the retained notes in an attached scope that `relevant` accepts. `consolidate`: accepted only when the sources are non-empty and each is a retained note's id.

Proved, each beside a non-vacuity witness: `retain_monotone`, `retain_idempotent`, `retainAll_order_free` (membership equivalence for two orders of the same distinct-id notes: concurrent writers need no merge),
`retainBy_scoped`, `recall_sound`, `recall_complete`, `recall_empty_when_unattached`, `consolidate_cites`, `consolidate_refuses_unsourced`, `worker_cannot_write_identity`.

NOT modelled, open in 0028: supersession (a note that corrects or replaces another, a lesson that stopped holding), learning from outcomes (linking a lesson to the later runs that used it), recall across
several banks in one ranked result (here a recall is over one store, filtered by the attached scopes), and what a worker may write itself against what it may only propose. Not proved either: that `relevant`
is a good judge, that a note is verbatim, that a source id names the right thing. -/
namespace LungSpec.MemoryPort
open LungSpec.Identity

/-- A note: its id, its scope, its verbatim text, the ids of the sources it cites. -/
structure Note where
  id : String
  scope : Scope
  text : String
  sources : List String
  deriving DecidableEq, Repr

/-- A memory: the notes retained, in the order written. -/
structure Store where
  notes : List Note
  deriving DecidableEq, Repr

/-- Whether a note of this id is retained. -/
def Store.has (s : Store) (id : String) : Bool := s.notes.any (fun m => m.id == id)

/-- Append-only write: the note is appended unless a note of its id is already there (a retried write is not duplicated). -/
def retain (s : Store) (n : Note) : Store :=
  if s.has n.id then s else ⟨s.notes ++ [n]⟩

/-- Retain each note in turn. -/
def retainAll (s : Store) (l : List Note) : Store := l.foldl retain s

/-- A write by an instance attached to these scopes: refused (none) when the note's scope is not attached. -/
def retainBy (attached : List Scope) (s : Store) (n : Note) : Option Store :=
  if n.scope ∈ attached then some (retain s n) else none

/-- The retained notes in an attached scope that the memory system judges relevant. -/
def «recall» (s : Store) (attached : List Scope) (relevant : Note → Bool) : List Note :=
  s.notes.filter (fun n => decide (n.scope ∈ attached) && relevant n)

/-- A consolidated note is accepted only when its sources are non-empty and every source id is a retained note's id. -/
def consolidate (s : Store) (c : Note) : Option Store :=
  if !c.sources.isEmpty && c.sources.all s.has then some (retain s c) else none

theorem has_iff (s : Store) (i : String) : s.has i = true ↔ ∃ m ∈ s.notes, m.id = i := by
  simp [Store.has]

theorem retain_of_has (s : Store) (n : Note) (h : s.has n.id = true) : retain s n = s := by
  unfold retain
  simp [h]

theorem retain_of_not_has (s : Store) (n : Note) (h : s.has n.id = false) : retain s n = ⟨s.notes ++ [n]⟩ := by
  unfold retain
  simp [h]

theorem has_retain (s : Store) (n : Note) (i : String) : (retain s n).has i = true ↔ s.has i = true ∨ n.id = i := by
  by_cases h : s.has n.id = true
  · rw [retain_of_has s n h]
    constructor
    · intro h'; exact Or.inl h'
    · rintro (h' | h')
      · exact h'
      · subst h'; exact h
  · have h' : s.has n.id = false := by simpa using h
    rw [retain_of_not_has s n h']
    simp only [has_iff, List.mem_append, List.mem_singleton]
    constructor
    · rintro ⟨m, hm | hm, e⟩
      · exact Or.inl ⟨m, hm, e⟩
      · subst hm; exact Or.inr e
    · rintro (⟨m, hm, e⟩ | e)
      · exact ⟨m, Or.inl hm, e⟩
      · exact ⟨n, Or.inr rfl, e⟩

theorem mem_retain (s : Store) (a n : Note) :
    n ∈ (retain s a).notes ↔ n ∈ s.notes ∨ (n = a ∧ s.has a.id = false) := by
  by_cases h : s.has a.id = true
  · rw [retain_of_has s a h]
    simp [h]
  · have h' : s.has a.id = false := by simpa using h
    rw [retain_of_not_has s a h']
    simp [h']

/-- A retained note is never lost by a later write. -/
theorem retain_monotone (s : Store) (n m : Note) (h : m ∈ s.notes) : m ∈ (retain s n).notes :=
  (mem_retain s n m).2 (Or.inl h)

example : (⟨"a", .cls "p", "t", []⟩ : Note) ∈ (retain ⟨[⟨"a", .cls "p", "t", []⟩]⟩ ⟨"b", .cls "p", "u", []⟩).notes := by decide +kernel

/-- Retaining the same note twice is retaining it once. -/
theorem retain_idempotent (s : Store) (n : Note) : retain (retain s n) n = retain s n := by
  have h : (retain s n).has n.id = true := (has_retain s n n.id).2 (Or.inr rfl)
  exact retain_of_has _ n h

example : retain (retain ⟨[]⟩ ⟨"a", .cls "p", "t", []⟩) ⟨"a", .cls "p", "t", []⟩ = retain ⟨[]⟩ ⟨"a", .cls "p", "t", []⟩ := by decide +kernel

/-- What `retainAll` holds when the ids written are distinct: the old notes, and the notes written whose id was not already there. -/
theorem mem_retainAll (l : List Note) : ∀ (s : Store) (n : Note), (l.map (·.id)).Nodup →
    (n ∈ (retainAll s l).notes ↔ n ∈ s.notes ∨ (n ∈ l ∧ s.has n.id = false)) := by
  induction l with
  | nil => intro s n _; simp [retainAll]
  | cons a t ih =>
    intro s n hnd
    have hnd2 := List.nodup_cons.1 (show (a.id :: t.map (·.id)).Nodup by simpa using hnd)
    have e : retainAll s (a :: t) = retainAll (retain s a) t := rfl
    rw [e, ih (retain s a) n hnd2.2, mem_retain]
    have key : (retain s a).has n.id = false ↔ s.has n.id = false ∧ a.id ≠ n.id := by
      have := has_retain s a n.id
      cases h1 : (retain s a).has n.id <;> cases h2 : s.has n.id <;> simp_all
    rw [key]
    by_cases hn : n ∈ s.notes
    · simp [hn]
    · by_cases hx : n = a
      · subst hx
        by_cases hq : s.has n.id = true
        · simp [hq]
        · have hq' : s.has n.id = false := by simpa using hq
          simp [hq']
      · have hat : n ∈ t → a.id ≠ n.id := by
          intro hin heq
          exact hnd2.1 (List.mem_map.2 ⟨n, hin, heq.symm⟩)
        by_cases ht : n ∈ t
        · simp [hn, hx, ht, hat ht]
        · simp [hn, hx, ht]

/-- Concurrent writers need no merge: two orders of the same distinct-id notes give stores with the same members. -/
theorem retainAll_order_free (s : Store) (l l' : List Note) (hnd : (l.map (·.id)).Nodup) (hperm : l.Perm l') (n : Note) :
    n ∈ (retainAll s l).notes ↔ n ∈ (retainAll s l').notes := by
  have hnd' : (l'.map (·.id)).Nodup := (hperm.map _).nodup_iff.1 hnd
  rw [mem_retainAll l s n hnd, mem_retainAll l' s n hnd']
  rw [hperm.mem_iff]

/-- Witness: two writers' notes, in either order. -/
example : ∀ n, n ∈ (retainAll ⟨[]⟩ [⟨"a", .cls "p", "t", []⟩, ⟨"b", .cls "p", "u", []⟩]).notes ↔
    n ∈ (retainAll ⟨[]⟩ [⟨"b", .cls "p", "u", []⟩, ⟨"a", .cls "p", "t", []⟩]).notes :=
  retainAll_order_free ⟨[]⟩ _ _ (by decide +kernel) (List.Perm.swap _ _ _)

/-- An accepted write is in an attached scope. -/
theorem retainBy_scoped (attached : List Scope) (s s' : Store) (n : Note) (h : retainBy attached s n = some s') : n.scope ∈ attached := by
  unfold retainBy at h
  by_cases hs : n.scope ∈ attached
  · exact hs
  · simp [hs] at h

example : retainBy [Scope.cls "p"] ⟨[]⟩ ⟨"a", .cls "p", "t", []⟩ = some ⟨[⟨"a", .cls "p", "t", []⟩]⟩ := by decide +kernel

example : retainBy [Scope.cls "p"] ⟨[]⟩ ⟨"a", .domain "d", "t", []⟩ = none := by decide +kernel

/-- Every recalled note is retained, in an attached scope and relevant. -/
theorem recall_sound (s : Store) (attached : List Scope) (relevant : Note → Bool) (n : Note) (h : n ∈ «recall» s attached relevant) :
    n ∈ s.notes ∧ n.scope ∈ attached ∧ relevant n = true := by
  unfold «recall» at h
  simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1, h.2.1, h.2.2⟩

example : ⟨"a", .cls "p", "t", []⟩ ∈ «recall» ⟨[⟨"a", .cls "p", "t", []⟩]⟩ [Scope.cls "p"] (fun _ => true) := by decide +kernel

/-- Every retained note in an attached scope that is relevant is recalled: the port filters, it never loses one. -/
theorem recall_complete (s : Store) (attached : List Scope) (relevant : Note → Bool) (n : Note)
    (hn : n ∈ s.notes) (hs : n.scope ∈ attached) (hr : relevant n = true) : n ∈ «recall» s attached relevant := by
  unfold «recall»
  simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨hn, hs, hr⟩

example : («recall» ⟨[⟨"a", .cls "p", "t", []⟩, ⟨"b", .domain "d", "u", []⟩]⟩ [Scope.cls "p"] (fun _ => true)) = [⟨"a", .cls "p", "t", []⟩] := by decide +kernel

/-- An instance attached to no scope recalls nothing. -/
theorem recall_empty_when_unattached (s : Store) (relevant : Note → Bool) : «recall» s [] relevant = [] := by
  unfold «recall»
  rw [List.filter_eq_nil_iff]
  intro n _
  simp

example : «recall» ⟨[⟨"a", .cls "p", "t", []⟩]⟩ [] (fun _ => true) = [] := by decide +kernel

/-- An accepted consolidated note has a non-empty source list, every id of which is retained. -/
theorem consolidate_cites (s s' : Store) (c : Note) (h : consolidate s c = some s') :
    c.sources ≠ [] ∧ ∀ i ∈ c.sources, s.has i = true := by
  unfold consolidate at h
  by_cases hc : (!c.sources.isEmpty && c.sources.all s.has) = true
  · simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hc
    refine ⟨?_, hc.2⟩
    intro e
    simp [e] at hc
  · simp [hc] at h

example : consolidate ⟨[⟨"a", .cls "p", "t", []⟩]⟩ ⟨"c", .cls "p", "lesson", ["a"]⟩ =
    some ⟨[⟨"a", .cls "p", "t", []⟩, ⟨"c", .cls "p", "lesson", ["a"]⟩]⟩ := by decide +kernel

/-- A consolidated note without sources is refused. -/
theorem consolidate_refuses_unsourced (s : Store) (c : Note) (h : c.sources = []) : consolidate s c = none := by
  unfold consolidate
  simp [h]

example : consolidate ⟨[⟨"a", .cls "p", "t", []⟩]⟩ ⟨"c", .cls "p", "lesson", []⟩ = none := by decide +kernel

example : consolidate ⟨[⟨"a", .cls "p", "t", []⟩]⟩ ⟨"c", .cls "p", "lesson", ["zz"]⟩ = none := by decide +kernel

/-- A worker (no identity given) cannot write a note of an identity scope. -/
theorem worker_cannot_write_identity (profile : String) (domain : Option String) (s : Store) (n : Note) (name : String)
    (hs : n.scope = Scope.identity name) : retainBy (attach profile none domain) s n = none := by
  unfold retainBy
  have : n.scope ∉ attach profile none domain := by
    rw [hs]; exact attach_worker_has_no_identity profile domain name
  simp [this]

example : retainBy (attach "coder" none (some "lung")) ⟨[]⟩ ⟨"a", .identity "forge", "t", []⟩ = none := by decide +kernel

example : (retainBy (attach "coder" none (some "lung")) ⟨[]⟩ ⟨"a", .domain "lung", "t", []⟩).isSome = true := by decide +kernel

end LungSpec.MemoryPort
