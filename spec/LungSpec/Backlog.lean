import Lean.Data.Json
/-! # LungSpec.Backlog: the steward's backlog, its readiness and its disjoint selection (decision 0053, duties 2 to 5), as a pure spec

STATUS: unwired (nothing imports it; no `impl/` binds it yet). The spec lands first, the wiring after.

The steward factors a goal into ITEMS (duty 3) and keeps them in a BACKLOG until they can be sent (duty 5). Nothing here names a project, a host, a person or a kind of work: ids, titles, classes and file keys are
strings, all data. The notions are the queue's own (`VbmDispatcher.Pool`): an entry's `files` are the item's `keys` (two items that share a key are serialised: `Queue.keysFree`), its `deps` are item ids that
must have LANDED (`Queue.depsMet`), its `priority` is lower-runs-first, and the ties break by the smaller id (`Pool.prec`).

* `Entry`: `id`, `title`, `files` (file keys), `deps` (entry ids that must have landed), `priority`, `cls`, `doneWhen`, `brief`. `Backlog`: a list of entries, in the order the steward wrote them.
* `decode`: a JSON array of objects with members `id` (a string, required), `priority` (a natural number, required), and `title`, `class`, `done_when`, `brief` (strings), `files`, `deps` (arrays of strings), each
  absent or null reading as empty. It refuses, with a typed `Refusal`: `notArray`, `notObject i`, `missingId i` (the entry at index `i` has no string id), `wrongType id field`, then on the entries read
  `duplicate id`, `unknownDep id dep` (entry `id` depends on `dep`, which is no entry), `cycle id` (`id` never becomes resolvable: it is on a dependency cycle or depends on one). The checks run in that order.
* The cycle check is by FUEL and structural: `resolve` runs the entry count many rounds, each resolving every entry whose deps are all resolved; an entry left unresolved is a cycle's. Its exact meaning is a
  STUCK SET (`stuck`): a nonempty set of ids in which every entry of the set depends on a member of the set (following deps inside it never ends, so it holds a cycle; every cycle is one). `cycleId_none_iff`
  proves that the fuel is enough: with every dep known, the check finds nothing exactly when there is no stuck set.
* `Facts` (`landed`, `queued`, `blocked`: entry ids), `ready b f`: not landed, not queued, not blocked, every dep landed, in backlog order.
* `disjoint a b`: no file key in common. `select held n rs`: sort `rs` by (priority, id) (`before`), then greedily take an entry iff its files avoid `held` (the keys of the items now in the queue) and the
  entries already taken, at most `n`.

Proved, each beside a non-vacuity witness: `decode_refuses_duplicate`, `decode_refuses_unknown_dep`, `decode_refuses_cycle` (and `cycleId_none_iff`), `ready_sound`, `ready_complete`,
`ready_monotone_in_landed`, `select_disjoint`, `select_ready`, `select_bounded`, `select_priority`, `select_deterministic`. Also `disjoint_comm`.

Not proved: that `Facts` is the truth about the queue (the caller's typed data), what the JSON numbers and strings mean beyond the decoder's own types, and that `n` is the fleet's free capacity (the caller's data). -/
namespace LungSpec.Backlog
open Lean

/-- One item of the backlog. -/
structure Entry where
  /-- The id: unique in a backlog. -/
  id : String
  /-- A short name, for people. -/
  title : String
  /-- The file keys the item touches (the queue's `keys`). -/
  files : List String
  /-- The ids of the entries that must have landed first. -/
  deps : List String
  /-- Lower runs first, as the queue does. -/
  priority : Nat
  /-- The class of the work (data). -/
  cls : String
  /-- The condition that ends the item. -/
  doneWhen : String
  /-- The brief, written just in time. -/
  brief : String
  deriving DecidableEq, Repr

/-- The steward's backlog: its entries, in the order written. -/
structure Backlog where
  /-- The entries. -/
  entries : List Entry
  deriving DecidableEq, Repr

/-- Why a backlog is refused. -/
inductive Refusal where
  /-- The document is not a JSON array. -/
  | notArray
  /-- The element at this index is not an object. -/
  | notObject (index : Nat)
  /-- The element at this index has no string `id`. -/
  | missingId (index : Nat)
  /-- The entry's field is present and of the wrong type (for `priority`: absent or not a natural number). -/
  | wrongType (id field : String)
  /-- Two entries have this id. -/
  | duplicate (id : String)
  /-- The entry `id` depends on `dep`, which is no entry. -/
  | unknownDep (id dep : String)
  /-- The entry `id` never becomes resolvable: it is on a dependency cycle or depends on one. -/
  | cycle (id : String)
  deriving DecidableEq, Repr

/-! ## Reading the entries -/

/-- A member of an object, or none when absent. -/
def raw (j : Json) (k : String) : Option Json := (j.getObjVal? k).toOption

/-- An optional string member: absent and null read as the empty string. -/
def strField (id field : String) : Option Json → Except Refusal String
  | none => .ok ""
  | some Json.null => .ok ""
  | some (Json.str s) => .ok s
  | some _ => .error (.wrongType id field)

/-- The strings of a list of JSON values, or none when one is not a string. -/
def strings : List Json → Option (List String)
  | [] => some []
  | Json.str s :: js => (strings js).map (s :: ·)
  | _ :: _ => none

/-- An optional array-of-strings member: absent and null read as empty. -/
def listField (id field : String) : Option Json → Except Refusal (List String)
  | none => .ok []
  | some Json.null => .ok []
  | some (Json.arr a) => match strings a.toList with
    | some l => .ok l
    | none => .error (.wrongType id field)
  | some _ => .error (.wrongType id field)

/-- The required priority member: a natural number. -/
def prioField (id : String) : Option Json → Except Refusal Nat
  | some j => match j.getNat? with
    | .ok n => .ok n
    | .error _ => .error (.wrongType id "priority")
  | none => .error (.wrongType id "priority")

/-- The entry at index `i`. -/
def entryOf (i : Nat) (j : Json) : Except Refusal Entry :=
  match j with
  | Json.obj _ =>
    match raw j "id" with
    | some (Json.str id) => do
      let title ← strField id "title" (raw j "title")
      let files ← listField id "files" (raw j "files")
      let deps ← listField id "deps" (raw j "deps")
      let priority ← prioField id (raw j "priority")
      let cls ← strField id "class" (raw j "class")
      let doneWhen ← strField id "done_when" (raw j "done_when")
      let brief ← strField id "brief" (raw j "brief")
      pure { id, title, files, deps, priority, cls, doneWhen, brief }
    | _ => .error (.missingId i)
  | _ => .error (.notObject i)

/-- The entries of a list of elements, from index `i`; the first refusal is the answer. -/
def entriesOf : Nat → List Json → Except Refusal (List Entry)
  | _, [] => .ok []
  | i, j :: js => do
    let e ← entryOf i j
    let r ← entriesOf (i + 1) js
    pure (e :: r)

/-- The entries of a document: a JSON array. -/
def parseEntries (j : Json) : Except Refusal (List Entry) :=
  match j with
  | Json.arr a => entriesOf 0 a.toList
  | _ => .error .notArray

/-! ## Validating: unique ids, known deps, no cycle -/

/-- The first id that occurs twice, given the ids already `seen`. -/
def dupGo : List String → List Entry → Option String
  | _, [] => none
  | seen, e :: es => if e.id ∈ seen then some e.id else dupGo (e.id :: seen) es

/-- The first entry id that is an id of an earlier entry. -/
def dupId (es : List Entry) : Option String := dupGo [] es

/-- The first (entry id, dep) whose dep is no entry's id. -/
def unknownDep (es : List Entry) : Option (String × String) :=
  es.findSome? fun e => (e.deps.find? fun d => !decide (d ∈ es.map (·.id))).map (e.id, ·)

/-- The entries not yet resolved (their id is not in `R`) whose deps are all in `R`. -/
def addable (es : List Entry) (R : List String) : List Entry :=
  es.filter fun e => !decide (e.id ∈ R) && e.deps.all fun d => decide (d ∈ R)

/-- One round: resolve every addable entry. -/
def stepR (es : List Entry) (R : List String) : List String := R ++ (addable es R).map (·.id)

/-- `k` rounds from `R`. -/
def resolve : Nat → List Entry → List String → List String
  | 0, _, R => R
  | k + 1, es, R => resolve k es (stepR es R)

/-- The entries whose id is not in `R`. -/
def unresolved (es : List Entry) (R : List String) : List Entry := es.filter fun e => !decide (e.id ∈ R)

/-- The id the cycle check names: the first entry left unresolved after as many rounds as there are entries. -/
def cycleId (es : List Entry) : Option String :=
  ((unresolved es (resolve es.length es [])).head?).map (·.id)

/-- A STUCK SET: a nonempty set of ids of entries in which every entry of the set depends on a member of the set. -/
def stuck (es : List Entry) (S : List String) : Prop :=
  (∃ e ∈ es, e.id ∈ S) ∧ ∀ e ∈ es, e.id ∈ S → ∃ d ∈ e.deps, d ∈ S

/-- The backlog of entries, or why they are refused: duplicates, then unknown deps, then cycles. -/
def validate (es : List Entry) : Except Refusal Backlog :=
  match dupId es with
  | some i => .error (.duplicate i)
  | none =>
    match unknownDep es with
    | some (i, d) => .error (.unknownDep i d)
    | none =>
      match cycleId es with
      | some i => .error (.cycle i)
      | none => .ok ⟨es⟩

/-- The backlog a JSON document says, or the typed refusal. -/
def decode (j : Json) : Except Refusal Backlog := (parseEntries j).bind validate

/-- The refusal of a decoding, if any (for the witnesses). -/
def refusal? : Except Refusal Backlog → Option Refusal
  | .error r => some r
  | .ok _ => none

theorem dupGo_none (es : List Entry) : ∀ seen : List String, dupGo seen es = none →
    (es.map (·.id)).Nodup ∧ ∀ e ∈ es, e.id ∉ seen := by
  induction es with
  | nil => intro seen _; simp
  | cons e es ih =>
    intro seen h
    by_cases hs : e.id ∈ seen
    · simp [dupGo, hs] at h
    · simp only [dupGo, hs, ite_false] at h
      obtain ⟨h1, h2⟩ := ih _ h
      refine ⟨?_, ?_⟩
      · rw [List.map_cons, List.nodup_cons]
        refine ⟨?_, h1⟩
        intro hm
        obtain ⟨x, hx, hxe⟩ := List.mem_map.1 hm
        exact h2 x hx (by simp [hxe])
      · intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact hs
        · exact fun hm => h2 x hx (List.mem_cons_of_mem _ hm)

theorem dupGo_some (es : List Entry) : ∀ (seen : List String) (i : String), dupGo seen es = some i →
    i ∈ es.map (·.id) ∧ (i ∈ seen ∨ 2 ≤ (es.map (·.id)).count i) := by
  induction es with
  | nil => intro seen i h; simp [dupGo] at h
  | cons e es ih =>
    intro seen i h
    by_cases hs : e.id ∈ seen
    · simp only [dupGo, hs, ite_true, Option.some.injEq] at h
      subst h
      exact ⟨by simp, Or.inl hs⟩
    · simp only [dupGo, hs, ite_false] at h
      obtain ⟨hm, hr⟩ := ih _ _ h
      refine ⟨List.mem_cons_of_mem _ hm, ?_⟩
      rcases hr with hr | hr
      · rcases List.mem_cons.1 hr with rfl | hr
        · right
          have := List.count_pos_iff.2 hm
          rw [List.map_cons, List.count_cons_self]
          omega
        · exact Or.inl hr
      · right
        rw [List.map_cons, List.count_cons]
        omega

/-- A duplicate id has no place in a backlog: the first id that occurs twice is named. -/
theorem dupId_some {es : List Entry} {i : String} (h : dupId es = some i) :
    2 ≤ (es.map (·.id)).count i := by
  rcases (dupGo_some es [] i h).2 with h2 | h2
  · simp at h2
  · exact h2

theorem dupId_none {es : List Entry} (h : (es.map (·.id)).Nodup) : dupId es = none := by
  cases hd : dupId es with
  | none => rfl
  | some i =>
    have := dupId_some hd
    have := h.count (a := i)
    split at this <;> omega

theorem unknownDep_some {es : List Entry} {i d : String} (h : unknownDep es = some (i, d)) :
    ∃ e ∈ es, e.id = i ∧ d ∈ e.deps ∧ d ∉ es.map (·.id) := by
  unfold unknownDep at h
  obtain ⟨l1, a, l2, hl, hf, _⟩ := List.findSome?_eq_some_iff.1 h
  obtain ⟨d', hd', hp⟩ := Option.map_eq_some_iff.1 hf
  have hq := List.find?_some hd'
  have hm := List.mem_of_find?_eq_some hd'
  simp only [Prod.mk.injEq] at hp
  obtain ⟨rfl, rfl⟩ := hp
  refine ⟨a, by simp [hl], rfl, hm, ?_⟩
  simpa using hq

theorem unknownDep_none {es : List Entry} (h : unknownDep es = none) :
    ∀ e ∈ es, ∀ d ∈ e.deps, d ∈ es.map (·.id) := by
  intro e he d hd
  unfold unknownDep at h
  have h1 := (List.findSome?_eq_none_iff.1 h) e he
  rw [Option.map_eq_none_iff, List.find?_eq_none] at h1
  have := h1 d hd
  simpa using this

theorem unknownDep_ne_none {es : List Entry} (e : Entry) (he : e ∈ es) (d : String) (hd : d ∈ e.deps)
    (hn : d ∉ es.map (·.id)) : ∃ i d', unknownDep es = some (i, d') := by
  cases h : unknownDep es with
  | none => exact absurd (unknownDep_none h e he d hd) hn
  | some p => exact ⟨p.1, p.2, rfl⟩

theorem addable_mem {es : List Entry} {R : List String} {e : Entry} (h : e ∈ addable es R) :
    e ∈ es ∧ e.id ∉ R ∧ ∀ d ∈ e.deps, d ∈ R := by
  simp only [addable, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    List.all_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1, h.2.1, h.2.2⟩

theorem mem_unresolved {es : List Entry} {R : List String} {e : Entry} :
    e ∈ unresolved es R ↔ e ∈ es ∧ e.id ∉ R := by
  simp [unresolved]

theorem resolve_avoids {es : List Entry} {S : List String} (hs : stuck es S) :
    ∀ (k : Nat) (R : List String), (∀ x ∈ R, x ∉ S) → ∀ x ∈ resolve k es R, x ∉ S := by
  intro k
  induction k with
  | zero => intro R h; exact h
  | succ k ih =>
    intro R h
    apply ih
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact h x hx
    · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
      obtain ⟨h1, h2, h3⟩ := addable_mem he
      intro hxS
      obtain ⟨d, hd, hdS⟩ := hs.2 e h1 hxS
      exact h (d) (h3 d hd) hdS

theorem resolve_fixed {es : List Entry} {R : List String} (h : addable es R = []) :
    ∀ k, resolve k es R = R := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih => simp [resolve, stepR, h, ih]

theorem unresolved_step_lt {es : List Entry} {R : List String} (h : addable es R ≠ []) :
    (unresolved es (stepR es R)).length < (unresolved es R).length := by
  have hsub : ∀ x, x ∈ R → x ∈ stepR es R := fun x hx => List.mem_append_left _ hx
  have heq : unresolved es (stepR es R) = (unresolved es R).filter (fun e => !decide (e.id ∈ stepR es R)) := by
    unfold unresolved
    rw [List.filter_filter]
    apply List.filter_congr
    intro e _
    by_cases h1 : e.id ∈ R
    · have := hsub _ h1
      simp [h1, this]
    · simp [h1]
  rw [heq]
  obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ h
  obtain ⟨h1, h2, _⟩ := addable_mem he
  apply List.length_filter_lt_length_iff_exists.2
  refine ⟨e, mem_unresolved.2 ⟨h1, h2⟩, ?_⟩
  have : e.id ∈ stepR es R := List.mem_append_right _ (List.mem_map_of_mem he)
  simp [this]

theorem fuel_enough (es : List Entry) : ∀ (k : Nat) (R : List String),
    (unresolved es R).length ≤ k → addable es (resolve k es R) = [] := by
  intro k
  induction k with
  | zero =>
    intro R h
    have h0 : unresolved es R = [] := List.length_eq_zero_iff.1 (Nat.le_zero.1 h)
    apply List.eq_nil_iff_forall_not_mem.2
    intro e he
    obtain ⟨h1, h2, _⟩ := addable_mem he
    have : e ∈ unresolved es R := mem_unresolved.2 ⟨h1, h2⟩
    rw [h0] at this
    simp at this
  | succ k ih =>
    intro R h
    by_cases hz : addable es R = []
    · rw [resolve_fixed hz]
      exact hz
    · have := unresolved_step_lt hz
      exact ih (stepR es R) (by omega)

/-- The fuel is enough: with every dependency known, the cycle check finds nothing exactly when there is no stuck set. -/
theorem cycleId_none_iff {es : List Entry} (hk : ∀ e ∈ es, ∀ d ∈ e.deps, d ∈ es.map (·.id)) :
    cycleId es = none ↔ ¬ ∃ S, stuck es S := by
  have hcyc : cycleId es = none ↔ unresolved es (resolve es.length es []) = [] := by
    unfold cycleId
    cases hu : unresolved es (resolve es.length es []) with
    | nil => simp
    | cons x xs => simp
  rw [hcyc]
  constructor
  · intro h ⟨S, hs⟩
    obtain ⟨e, he, heS⟩ := hs.1
    have := resolve_avoids hs es.length [] (by simp) e.id
    have hmem : e ∈ unresolved es (resolve es.length es []) :=
      mem_unresolved.2 ⟨he, fun hr => this hr heS⟩
    rw [h] at hmem
    simp at hmem
  · intro h
    refine Classical.byContradiction fun hne => ?_
    apply h
    have hfix := fuel_enough es es.length [] (by
      have := List.length_filter_le (fun e => !decide (e.id ∈ ([] : List String))) es
      simpa [unresolved] using this)
    refine ⟨(unresolved es (resolve es.length es [])).map (·.id), ?_, ?_⟩
    · obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hne
      exact ⟨x, (mem_unresolved.1 hx).1, List.mem_map_of_mem hx⟩
    · intro e he heS
      obtain ⟨x, hx, hxe⟩ := List.mem_map.1 heS
      have hnr : e.id ∉ resolve es.length es [] := by
        rw [← hxe]; exact (mem_unresolved.1 hx).2
      have : ¬ (∀ d ∈ e.deps, d ∈ resolve es.length es []) := by
        intro hall
        have : e ∈ addable es (resolve es.length es []) := by
          simp only [addable, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
            List.all_eq_true, decide_eq_true_eq]
          exact ⟨he, hnr, hall⟩
        rw [hfix] at this
        simp at this
      obtain ⟨d, hdn'⟩ := Classical.not_forall.1 this
      obtain ⟨hd, hdn⟩ := Classical.not_imp.1 hdn'
      refine ⟨d, hd, ?_⟩
      obtain ⟨e2, he2, rfl⟩ := List.mem_map.1 (hk e he d hd)
      exact List.mem_map.2 ⟨e2, mem_unresolved.2 ⟨he2, hdn⟩, rfl⟩

theorem cycleId_some {es : List Entry} {i : String} (h : cycleId es = some i) : ∃ e ∈ es, e.id = i := by
  unfold cycleId at h
  obtain ⟨e, he, hi⟩ := Option.map_eq_some_iff.1 h
  exact ⟨e, (mem_unresolved.1 (List.mem_of_mem_head? he)).1, hi⟩

theorem decode_eq {j : Json} {es : List Entry} (h : parseEntries j = .ok es) : decode j = validate es := by
  simp [decode, h, Except.bind]

/-- A backlog with an id twice is refused, naming an id that occurs twice. -/
theorem decode_refuses_duplicate {j : Json} {es : List Entry} (h : parseEntries j = .ok es)
    (hd : ¬ (es.map (·.id)).Nodup) :
    ∃ i, decode j = .error (.duplicate i) ∧ 2 ≤ (es.map (·.id)).count i := by
  rw [decode_eq h]
  cases hd' : dupId es with
  | none => exact absurd (by
      have := dupGo_none es [] hd'
      exact this.1) hd
  | some i => exact ⟨i, by simp [validate, hd'], dupId_some hd'⟩

/-- A dependency on an id that is no entry's is refused (the ids being unique), naming the entry and the dependency. -/
theorem decode_refuses_unknown_dep {j : Json} {es : List Entry} (h : parseEntries j = .ok es)
    (hnd : (es.map (·.id)).Nodup) (e : Entry) (he : e ∈ es) (d : String) (hd : d ∈ e.deps)
    (hn : d ∉ es.map (·.id)) :
    ∃ i d', decode j = .error (.unknownDep i d') ∧
      ∃ e' ∈ es, e'.id = i ∧ d' ∈ e'.deps ∧ d' ∉ es.map (·.id) := by
  rw [decode_eq h]
  obtain ⟨i, d', hu⟩ := unknownDep_ne_none e he d hd hn
  exact ⟨i, d', by simp [validate, dupId_none hnd, hu], unknownDep_some hu⟩

/-- A dependency cycle is refused (the ids being unique and every dependency known): a stuck set, which a cycle is, makes `decode` name an entry. -/
theorem decode_refuses_cycle {j : Json} {es : List Entry} (h : parseEntries j = .ok es)
    (hnd : (es.map (·.id)).Nodup) (hk : ∀ e ∈ es, ∀ d ∈ e.deps, d ∈ es.map (·.id))
    (S : List String) (hs : stuck es S) :
    ∃ i, decode j = .error (.cycle i) ∧ ∃ e ∈ es, e.id = i := by
  rw [decode_eq h]
  cases hc : cycleId es with
  | none => exact absurd hc (fun hc => (cycleId_none_iff hk).1 hc ⟨S, hs⟩)
  | some i =>
    have hu : unknownDep es = none := by
      cases hu : unknownDep es with
      | none => rfl
      | some p =>
        obtain ⟨e, he, _, hd, hn⟩ := unknownDep_some (i := p.1) (d := p.2) hu
        exact absurd (hk e he _ hd) hn
    exact ⟨i, by simp [validate, dupId_none hnd, hu, hc], cycleId_some hc⟩

/-! ## Readiness -/

/-- The typed facts the steward reads: the ids of the entries whose item has landed, is in the queue (ready or held), or ended blocked. -/
structure Facts where
  /-- The entry ids whose item has landed. -/
  landed : List String
  /-- The entry ids whose item is in the queue, ready or held. -/
  queued : List String
  /-- The entry ids whose item ended blocked. -/
  blocked : List String
  deriving DecidableEq, Repr

/-- An entry can be sent: not landed, not queued, not blocked, every dependency landed. -/
def isReady (f : Facts) (e : Entry) : Bool :=
  !decide (e.id ∈ f.landed) && !decide (e.id ∈ f.queued) && !decide (e.id ∈ f.blocked) &&
    e.deps.all fun d => decide (d ∈ f.landed)

/-- The entries that can be sent, in backlog order. -/
def ready (b : Backlog) (f : Facts) : List Entry := b.entries.filter (isReady f)

theorem isReady_iff (f : Facts) (e : Entry) : isReady f e = true ↔
    e.id ∉ f.landed ∧ e.id ∉ f.queued ∧ e.id ∉ f.blocked ∧ ∀ d ∈ e.deps, d ∈ f.landed := by
  simp [isReady, and_assoc]

/-- A ready entry is in the backlog, has every dependency landed, and is not landed, queued or blocked. -/
theorem ready_sound {b : Backlog} {f : Facts} {e : Entry} (h : e ∈ ready b f) :
    e ∈ b.entries ∧ (∀ d ∈ e.deps, d ∈ f.landed) ∧ e.id ∉ f.landed ∧ e.id ∉ f.queued ∧ e.id ∉ f.blocked := by
  obtain ⟨h1, h2⟩ := List.mem_filter.1 h
  obtain ⟨a, b', c, d⟩ := (isReady_iff f e).1 h2
  exact ⟨h1, d, a, b', c⟩

/-- Every entry of the backlog with every dependency landed, and not landed, queued or blocked, is ready. -/
theorem ready_complete {b : Backlog} {f : Facts} {e : Entry} (he : e ∈ b.entries)
    (hd : ∀ d ∈ e.deps, d ∈ f.landed) (h1 : e.id ∉ f.landed) (h2 : e.id ∉ f.queued) (h3 : e.id ∉ f.blocked) :
    e ∈ ready b f :=
  List.mem_filter.2 ⟨he, (isReady_iff f e).2 ⟨h1, h2, h3, hd⟩⟩

/-- Landing more entries never removes a ready entry, except the one that landed: if the landed ids grow (the queued and blocked ids as they were) and the entry's own id is not among the landed, it stays ready. -/
theorem ready_monotone_in_landed {b : Backlog} {f f' : Facts} {e : Entry} (h : e ∈ ready b f)
    (hl : ∀ x ∈ f.landed, x ∈ f'.landed) (hq : f'.queued = f.queued) (hb : f'.blocked = f.blocked)
    (hn : e.id ∉ f'.landed) : e ∈ ready b f' := by
  obtain ⟨he, hd, _, h2, h3⟩ := ready_sound h
  exact ready_complete he (fun d hd' => hl d (hd d hd')) hn (by rw [hq]; exact h2) (by rw [hb]; exact h3)

/-! ## Selection -/

/-- No file key in common. -/
def disjoint (a b : Entry) : Bool := a.files.all fun k => !decide (k ∈ b.files)

theorem disjoint_iff {a b : Entry} : disjoint a b = true ↔ ∀ k ∈ a.files, k ∉ b.files := by
  simp [disjoint]

theorem disjoint_comm (a b : Entry) : disjoint a b = disjoint b a := by
  cases h : disjoint a b
  · cases h2 : disjoint b a
    · rfl
    · exfalso
      have := disjoint_iff.1 h2
      have hh : disjoint a b = true := disjoint_iff.2 fun k hk hk' => this k hk' hk
      rw [h] at hh; exact Bool.false_ne_true hh
  · have := disjoint_iff.1 h
    exact (disjoint_iff.2 fun k hk hk' => this k hk' hk).symm

/-- Runs first: lower priority, then the smaller id (the queue's order). -/
def before (a b : Entry) : Bool := decide (a.priority < b.priority ∨ (a.priority = b.priority ∧ a.id ≤ b.id))

theorem before_total (a b : Entry) : before a b = true ∨ before b a = true := by
  simp only [before, decide_eq_true_eq]
  rcases Nat.lt_trichotomy a.priority b.priority with h | h | h
  · exact Or.inl (Or.inl h)
  · rcases String.le_total a.id b.id with h' | h'
    · exact Or.inl (Or.inr ⟨h, h'⟩)
    · exact Or.inr (Or.inr ⟨h.symm, h'⟩)
  · exact Or.inr (Or.inl h)

theorem before_trans {a b c : Entry} (h1 : before a b = true) (h2 : before b c = true) : before a c = true := by
  simp only [before, decide_eq_true_eq] at *
  rcases h1 with h1 | ⟨h1, h1'⟩ <;> rcases h2 with h2 | ⟨h2, h2'⟩
  · exact Or.inl (Nat.lt_trans h1 h2)
  · exact Or.inl (h2 ▸ h1)
  · exact Or.inl (h1 ▸ h2)
  · exact Or.inr ⟨h1.trans h2, String.le_trans h1' h2'⟩

theorem before_antisymm {a b : Entry} (h1 : before a b = true) (h2 : before b a = true) :
    a.priority = b.priority ∧ a.id = b.id := by
  simp only [before, decide_eq_true_eq] at *
  rcases h1 with h1 | ⟨h1, h1'⟩ <;> rcases h2 with h2 | ⟨h2, h2'⟩
  · omega
  · omega
  · omega
  · exact ⟨h1, String.le_antisymm h1' h2'⟩

/-- Insert into a list sorted by `before`. -/
def insertE (e : Entry) : List Entry → List Entry
  | [] => [e]
  | x :: xs => if before e x then e :: x :: xs else x :: insertE e xs

/-- Insertion sort by (priority, id). -/
def sortE : List Entry → List Entry
  | [] => []
  | x :: xs => insertE x (sortE xs)

theorem insertE_perm (e : Entry) (l : List Entry) : (insertE e l).Perm (e :: l) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons x xs ih =>
    by_cases h : before e x = true
    · simp [insertE, h]
    · simp only [insertE, h, Bool.false_eq_true, ite_false]
      exact ((ih.cons x).trans (List.Perm.swap e x xs))

theorem sortE_perm (l : List Entry) : (sortE l).Perm l := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons x xs ih => exact (insertE_perm x _).trans (ih.cons x)

theorem insertE_sorted (e : Entry) (l : List Entry) (hl : l.Pairwise (fun a b => before a b = true)) :
    (insertE e l).Pairwise (fun a b => before a b = true) := by
  induction l with
  | nil => simp [insertE]
  | cons x xs ih =>
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 hl
    by_cases h : before e x = true
    · simp only [insertE, h, ite_true]
      refine List.pairwise_cons.2 ⟨?_, hl⟩
      intro y hy
      rcases List.mem_cons.1 hy with rfl | hy
      · exact h
      · exact before_trans h (h1 y hy)
    · simp only [insertE, h, Bool.false_eq_true, ite_false]
      refine List.pairwise_cons.2 ⟨?_, ih h2⟩
      intro y hy
      rcases List.mem_cons.1 ((insertE_perm e xs).mem_iff.1 hy) with rfl | hy
      · rcases before_total y x with h' | h'
        · exact absurd h' h
        · exact h'
      · exact h1 y hy

theorem sortE_sorted (l : List Entry) : (sortE l).Pairwise (fun a b => before a b = true) := by
  induction l with
  | nil => simp [sortE]
  | cons x xs ih => exact insertE_sorted x _ ih

/-- Greedy: the entries, in the order given, whose files avoid `h` (the keys held, and those of the entries taken), at most `n`. -/
def pick : List String → Nat → List Entry → List Entry
  | _, _, [] => []
  | _, 0, _ :: _ => []
  | h, n + 1, e :: es =>
    if e.files.all (fun k => !decide (k ∈ h)) then e :: pick (e.files ++ h) n es else pick h (n + 1) es

/-- The selection: greedy in (priority, id) order. `held` is the file keys of the items now in the queue; `n` the number to send. -/
def select (held : List String) (n : Nat) (rs : List Entry) : List Entry := pick held n (sortE rs)

theorem pick_sub (l : List Entry) : ∀ (h : List String) (n : Nat), ∀ e ∈ pick h n l, e ∈ l := by
  induction l with
  | nil => intro h n e he; simp [pick] at he
  | cons x xs ih =>
    intro h n e he
    cases n with
    | zero => simp [pick] at he
    | succ n =>
      by_cases hc : x.files.all (fun k => !decide (k ∈ h)) = true
      · simp only [pick, hc, ite_true] at he
        rcases List.mem_cons.1 he with rfl | he
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih _ _ e he)
      · simp only [pick, hc] at he
        exact List.mem_cons_of_mem _ (ih _ _ e he)

theorem pick_length (l : List Entry) : ∀ (h : List String) (n : Nat), (pick h n l).length ≤ n := by
  induction l with
  | nil => intro h n; simp [pick]
  | cons x xs ih =>
    intro h n
    cases n with
    | zero => simp [pick]
    | succ n =>
      by_cases hc : x.files.all (fun k => !decide (k ∈ h)) = true
      · simp only [pick, hc, ite_true, List.length_cons]
        have := ih (x.files ++ h) n
        omega
      · simp only [pick, hc]
        exact ih _ _

theorem pick_disjoint (l : List Entry) : ∀ (h : List String) (n : Nat),
    (∀ e ∈ pick h n l, ∀ k ∈ e.files, k ∉ h) ∧ (pick h n l).Pairwise (fun a b => disjoint a b = true) := by
  induction l with
  | nil => intro h n; simp [pick]
  | cons x xs ih =>
    intro h n
    cases n with
    | zero => simp [pick]
    | succ n =>
      by_cases hc : x.files.all (fun k => !decide (k ∈ h)) = true
      · simp only [pick, hc, ite_true]
        obtain ⟨i1, i2⟩ := ih (x.files ++ h) n
        refine ⟨?_, List.pairwise_cons.2 ⟨?_, i2⟩⟩
        · intro e he k hk
          rcases List.mem_cons.1 he with rfl | he
          · simpa using List.all_eq_true.1 hc k hk
          · intro hkh
            exact i1 e he k hk (List.mem_append_right _ hkh)
        · intro y hy
          rw [disjoint_iff]
          intro k hk hky
          exact i1 y hy k hky (List.mem_append_left _ hk)
      · simp only [pick, hc]
        exact ih _ _

/-- The selected entries are pairwise disjoint and disjoint from `held`. -/
theorem select_disjoint (held : List String) (n : Nat) (rs : List Entry) :
    (∀ e ∈ select held n rs, ∀ k ∈ e.files, k ∉ held) ∧
      (select held n rs).Pairwise (fun a b => disjoint a b = true) :=
  pick_disjoint (sortE rs) held n

/-- Every selected entry is in the list given. -/
theorem select_ready (held : List String) (n : Nat) (rs : List Entry) : ∀ e ∈ select held n rs, e ∈ rs :=
  fun e he => (sortE_perm rs).mem_iff.1 (pick_sub _ _ _ e he)

/-- At most `n` are selected. -/
theorem select_bounded (held : List String) (n : Nat) (rs : List Entry) : (select held n rs).length ≤ n :=
  pick_length _ _ _

theorem pick_skipped (l : List Entry) (hs : l.Pairwise (fun a b => before a b = true)) :
    ∀ (h : List String) (n : Nat) (e : Entry), e ∈ l → e ∉ pick h n l →
      (pick h n l).length = n ∨ (∃ k ∈ e.files, k ∈ h) ∨
      ∃ s ∈ pick h n l, before s e = true ∧ disjoint e s = false := by
  induction l with
  | nil => intro h n e he; simp at he
  | cons x xs ih =>
    intro h n e he hn
    obtain ⟨hx, hxs⟩ := List.pairwise_cons.1 hs
    cases n with
    | zero => left; simp [pick]
    | succ n =>
      by_cases hc : x.files.all (fun k => !decide (k ∈ h)) = true
      · simp only [pick, hc, ite_true] at hn ⊢
        rcases List.mem_cons.1 he with rfl | he
        · exact absurd List.mem_cons_self hn
        · have hn' : e ∉ pick (x.files ++ h) n xs := fun hh => hn (List.mem_cons_of_mem _ hh)
          rcases ih hxs _ _ e he hn' with h1 | ⟨k, hk, hkm⟩ | ⟨s, hsm, hb, hd⟩
          · left; simp [h1]
          · rcases List.mem_append.1 hkm with hkm | hkm
            · right; right
              refine ⟨x, List.mem_cons_self, hx e he, ?_⟩
              cases hdd : disjoint e x
              · rfl
              · exact absurd hkm (disjoint_iff.1 hdd k hk)
            · exact Or.inr (Or.inl ⟨k, hk, hkm⟩)
          · exact Or.inr (Or.inr ⟨s, List.mem_cons_of_mem _ hsm, hb, hd⟩)
      · simp only [pick, hc] at hn ⊢
        rcases List.mem_cons.1 he with rfl | he
        · right; left
          have : ¬ ∀ k ∈ e.files, k ∉ h := fun hh => hc (List.all_eq_true.2 fun k hk => by simpa using hh k hk)
          obtain ⟨k, hk'⟩ := Classical.not_forall.1 this
          obtain ⟨hk, hkh⟩ := Classical.not_imp.1 hk'
          exact ⟨k, hk, Classical.not_not.1 hkh⟩
        · exact ih hxs _ _ e he hn

/-- An entry of the list that is not selected is passed over only because `n` was reached, or because it clashes with `held`, or with a selected entry that runs before it: no entry that is conflict-free and has priority is passed over. -/
theorem select_priority (held : List String) (n : Nat) (rs : List Entry) (e : Entry) (he : e ∈ rs)
    (hn : e ∉ select held n rs) :
    (select held n rs).length = n ∨ (∃ k ∈ e.files, k ∈ held) ∨
      ∃ s ∈ select held n rs, before s e = true ∧ disjoint e s = false :=
  pick_skipped (sortE rs) (sortE_sorted rs) held n e ((sortE_perm rs).mem_iff.2 he) hn

theorem inj_of_nodup {l : List Entry} (h : (l.map (·.id)).Nodup) {a b : Entry} (ha : a ∈ l) (hb : b ∈ l)
    (hid : a.id = b.id) : a = b := by
  induction l with
  | nil => simp at ha
  | cons x xs ih =>
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.1 ha with ha' | ha' <;> rcases List.mem_cons.1 hb with hb' | hb'
    · rw [ha', hb']
    · exfalso; apply h.1; rw [ha'] at hid; rw [hid]; exact List.mem_map_of_mem hb'
    · exfalso; apply h.1; rw [hb'] at hid; rw [← hid]; exact List.mem_map_of_mem ha'
    · exact ih h.2 ha' hb'

/-- The selection depends on the entries and not on their order, when their ids are distinct (as a decoded backlog's are): a permutation of the input gives the same selection. -/
theorem select_deterministic (held : List String) (n : Nat) {rs rs' : List Entry}
    (hp : rs.Perm rs') (hnd : (rs.map (·.id)).Nodup) : select held n rs = select held n rs' := by
  unfold select
  have : sortE rs = sortE rs' := by
    apply List.Perm.eq_of_pairwise (le := fun a b => before a b = true) _ (sortE_sorted rs) (sortE_sorted rs')
    · exact ((sortE_perm rs).trans hp).trans (sortE_perm rs').symm
    · intro a b ha hb h1 h2
      have ha' : a ∈ rs := (sortE_perm rs).mem_iff.1 ha
      have hb' : b ∈ rs := hp.mem_iff.2 ((sortE_perm rs').mem_iff.1 hb)
      exact inj_of_nodup hnd ha' hb' (before_antisymm h1 h2).2
  rw [this]

/-! ## Witnesses: concrete small backlogs -/

/-- The JSON of one entry, for the witnesses. -/
def ej (id : String) (files deps : List String) (prio : Nat) : Json :=
  Json.mkObj [("id", Json.str id), ("priority", toJson prio),
    ("files", Json.arr (files.map Json.str).toArray), ("deps", Json.arr (deps.map Json.str).toArray)]

/-- An entry, for the witnesses. -/
def en (id : String) (files deps : List String) (prio : Nat) : Entry :=
  { id, title := "", files, deps, priority := prio, cls := "", doneWhen := "", brief := "" }

/-- A good backlog: a, then b after a, and c apart. -/
def jGood : Json := Json.arr #[ej "a" ["x"] [] 1, ej "b" ["x"] ["a"] 2, ej "c" ["y"] [] 3]
/-- Two entries named `a`. -/
def jDup : Json := Json.arr #[ej "a" [] [] 1, ej "b" [] [] 1, ej "a" [] [] 2]
/-- `a` depends on `z`, which is no entry. -/
def jUnknown : Json := Json.arr #[ej "a" [] ["z"] 1, ej "b" [] [] 1]
/-- `a` and `b` depend on each other. -/
def jCycle : Json := Json.arr #[ej "c" [] [] 1, ej "a" [] ["b"] 1, ej "b" [] ["a"] 1]

/-- The good backlog decodes (to entries with their fields). -/
example : (decode jGood).toOption = some ⟨[en "a" ["x"] [] 1, en "b" ["x"] ["a"] 2, en "c" ["y"] [] 3]⟩ := by
  decide +kernel
/-- Not an array, an element that is not an object, an entry without an id: typed refusals. -/
example : refusal? (decode (Json.str "x")) = some .notArray ∧ refusal? (decode (Json.arr #[Json.null])) = some (.notObject 0) ∧
    refusal? (decode (Json.arr #[Json.mkObj []])) = some (.missingId 0) := by decide +kernel

-- Non-vacuity of `decode_refuses_duplicate`: the document decodes to entries, whose ids are not unique.
example : (parseEntries jDup).toOption = some [en "a" [] [] 1, en "b" [] [] 1, en "a" [] [] 2] := by decide +kernel
example : refusal? (decode jDup) = some (.duplicate "a") := by decide +kernel
example : ¬ (([en "a" [] [] 1, en "b" [] [] 1, en "a" [] [] 2].map (·.id)).Nodup) := by decide
-- Non-vacuity of `decode_refuses_unknown_dep`: unique ids, a dependency that is no id.
example : (parseEntries jUnknown).toOption = some [en "a" [] ["z"] 1, en "b" [] [] 1] := by decide +kernel
example : refusal? (decode jUnknown) = some (.unknownDep "a" "z") := by decide +kernel
example : (([en "a" [] ["z"] 1, en "b" [] [] 1].map (·.id)).Nodup) ∧ "z" ∉ [en "a" [] ["z"] 1, en "b" [] [] 1].map (·.id) := by
  decide
-- Non-vacuity of `decode_refuses_cycle`: unique ids, known deps, a stuck set `{a, b}`.
example : (parseEntries jCycle).toOption = some [en "c" [] [] 1, en "a" [] ["b"] 1, en "b" [] ["a"] 1] := by decide +kernel
example : refusal? (decode jCycle) = some (.cycle "a") := by decide +kernel
example : stuck [en "c" [] [] 1, en "a" [] ["b"] 1, en "b" [] ["a"] 1] ["a", "b"] := by
  refine ⟨⟨en "a" [] ["b"] 1, by simp, by simp [en]⟩, ?_⟩
  intro e he hS
  simp [en] at he hS
  rcases he with rfl | rfl | rfl <;> simp_all
example : (([en "c" [] [] 1, en "a" [] ["b"] 1, en "b" [] ["a"] 1].map (·.id)).Nodup) := by decide
example : ∀ e ∈ [en "c" [] [] 1, en "a" [] ["b"] 1, en "b" [] ["a"] 1], ∀ d ∈ e.deps,
    d ∈ [en "c" [] [] 1, en "a" [] ["b"] 1, en "b" [] ["a"] 1].map (·.id) := by decide
/-- An acyclic backlog has no stuck set, by `cycleId_none_iff`: the check finds nothing. -/
example : cycleId [en "a" [] [] 1, en "b" [] ["a"] 1] = none := by decide +kernel

/-- The entries of the good backlog. -/
def goodB : Backlog := ⟨[en "a" ["x"] [] 1, en "b" ["x"] ["a"] 2, en "c" ["y"] [] 3]⟩

-- `ready_sound` and `ready_complete`: nothing landed, `a` and `c` are ready; `a` landed, `b` and `c`; `c` queued, `a` only; `a` blocked, `c` only.
example : (ready goodB ⟨[], [], []⟩).map (·.id) = ["a", "c"] := by decide +kernel
example : (ready goodB ⟨["a"], [], []⟩).map (·.id) = ["b", "c"] := by decide +kernel
example : (ready goodB ⟨[], ["c"], []⟩).map (·.id) = ["a"] := by decide +kernel
example : (ready goodB ⟨[], [], ["a"]⟩).map (·.id) = ["c"] := by decide +kernel
-- `ready_monotone_in_landed`: `c` is ready; with `a` landed too (queued, blocked as before) it stays ready; its hypotheses hold.
example : en "c" ["y"] [] 3 ∈ ready goodB ⟨[], [], []⟩ ∧ en "c" ["y"] [] 3 ∈ ready goodB ⟨["a"], [], []⟩ := by decide +kernel
example : (∀ x ∈ ([] : List String), x ∈ ["a"]) ∧ ("c" ∉ ["a"]) := by decide
/-- The exception: the entry that itself landed leaves `ready`. -/
example : en "c" ["y"] [] 3 ∉ ready goodB ⟨["c"], [], []⟩ := by decide +kernel

/-- Four entries: `p` and `q` share key `x`; `r` has `y`; `s` has `x` and `y`. -/
def sel4 : List Entry := [en "s" ["x", "y"] [] 4, en "r" ["y"] [] 2, en "q" ["x"] [] 1, en "p" ["x"] [] 1]

/-- Greedy by (priority, id): `p` (priority 1, id before `q`), then `r`; `q` clashes with `p`, `s` with both. -/
example : (select [] 5 sel4).map (·.id) = ["p", "r"] := by decide +kernel
-- `select_bounded`: at most `n`.
example : (select [] 1 sel4).map (·.id) = ["p"] ∧ (select [] 0 sel4).map (·.id) = [] := by decide +kernel
-- `select_disjoint`: `held` keys are avoided.
example : (select ["x"] 5 sel4).map (·.id) = ["r"] := by decide +kernel
example : disjoint (en "p" ["x"] [] 1) (en "r" ["y"] [] 2) = true ∧ disjoint (en "p" ["x"] [] 1) (en "q" ["x"] [] 1) = false := by decide
-- `select_ready`: every selected entry is among those given (above: `p`, `r` are in `sel4`).
example : ∀ e ∈ select [] 5 sel4, e ∈ sel4 := select_ready [] 5 sel4
-- `select_priority`: `q` is skipped, for a clash with `p`, which runs before it; with `n = 1` it is skipped for the count too.
example : en "q" ["x"] [] 1 ∈ sel4 ∧ en "q" ["x"] [] 1 ∉ select [] 5 sel4 ∧
    before (en "p" ["x"] [] 1) (en "q" ["x"] [] 1) = true ∧ disjoint (en "q" ["x"] [] 1) (en "p" ["x"] [] 1) = false := by
  decide +kernel
example : en "r" ["y"] [] 2 ∈ sel4 ∧ en "r" ["y"] [] 2 ∉ select [] 1 sel4 ∧ (select [] 1 sel4).length = 1 := by decide +kernel
-- `select_deterministic`: a permutation of the input gives the same selection; its hypotheses hold.
example : select [] 5 sel4 = select [] 5 sel4.reverse := by decide +kernel
example : sel4.Perm sel4.reverse ∧ (sel4.map (·.id)).Nodup := ⟨List.reverse_perm _ |>.symm, by decide⟩

end LungSpec.Backlog
