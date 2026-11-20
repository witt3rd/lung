import Lean.Data.Json
import Std.Data.String.ToNat
/-! # LungSpec.FleetView: the console's typed read model and the delta between two views (decisions 0055 consequences 4 to 6, 0054 principle 2), as a pure spec

STATUS: unwired (nothing imports it; no `impl/` binds it yet). The spec lands first, the wiring after.

THE POINT: any UI (a web console on an edge platform, a native observer, a terminal) renders the SAME typed view and receives the SAME typed deltas; the UI never reads lung internals. A view is a set
of KEYED SECTIONS (portfolio, projects, workers, alerts, queue rows, trend points, digests). A section is a list of `(key, row)` with distinct keys; ORDER IS NOT PART OF A VIEW, so every statement
about a view is by `lookup`, never by list equality. The delta between two views of one section is a typed list of `Change`s (`upsert` a new or different row, `remove` a key no longer present), and a
fan-out (a Durable Object, a socket) sends exactly that list.

A row is a `Lean.Json`, and `Lean.Json` has no usable equality (its `BEq` is a private partial function, `DecidableEq` does not derive, and the kernel cannot run `Json.compress`, which is partial).
"The same row" is therefore decided on a CANONICAL FORM, `canon`: a structural, length-prefixed rendering of the row (`none` for a row nested deeper than `canonDepth`, which is then never
called the same: the safe side is to send it). `sameRow` compares two canonical forms. The theorems that need "the same canonical form means the same row" take the hypothesis `Faithful a b`
(rows under one key with one canonical form are equal: true of any real view, `faithful_self` for one section against itself), and `diff_self` takes `Renderable a` (no row is too deep to render).

Proved (each with a concrete witness beside it): `diff_apply` (for sections with distinct keys and `Faithful a b`, `lookup (apply (diff a b) a) k = lookup b k` for every key: applying the delta to the
old view gives the new one); `diff_self` (`diff a a = []`); `diff_minimal_upsert` and `diff_upsert_changes` (every `upsert` names a row of `b` that the old section does not hold as the same row) and
`diff_minimal_remove` (every `remove` names a key of `a` that is absent from `b`); `apply_nodup` (a delta applied to distinct keys keeps them distinct); `apply_append` (two deltas in order are one list),
`apply_append_diff` and `apply_compose` (the second delta applied to the result of the first gives the end view, by lookup); `worker_key_injective`, `alert_key_injective`, `project_key_injective` and
`trend_key_injective` (distinct identities, distinct keys: the key is a function of the identity fields only, `worker_key_identity`, with the unit-separator character reserved in the first field of a
two-field key, `key2_injective`); `digestLine_carries` (a project's line carries its name and its numbers verbatim, by `rfl` on the `s!` template), `digestLines_length` and `digestOf_pair` (one line per
project; which line comes first, and what a scoreboard ranks, is NOT decided here).

What is not proved here: that the events and the queue produce these rows (the projections are a later module, wired by 0054), and that a UI applies a delta in order (the transport's contract). -/
namespace LungSpec.FleetView

open Lean (Json toJson)

/-- A keyed section of a view: `(key, row)` pairs; keys are distinct in a well-formed section, order carries no meaning. -/
abbrev Section := List (String × Json)

/-- The keys of a section are distinct. -/
def nodupKeys (s : Section) : Prop := (s.map Prod.fst).Nodup

/-- The row under a key (the first match; unique when the keys are distinct). -/
def lookup : Section → String → Option Json
  | [], _ => none
  | (k', r) :: t, k => if k' = k then some r else lookup t k

/-- One change of a delta: set a row under a key (new or different), or drop a key. -/
inductive Change where
  | upsert (k : String) (row : Json)
  | remove (k : String)

/-- The key a change names. -/
def Change.key : Change → String
  | .upsert k _ => k
  | .remove k => k

/-- What the key holds after the change: the new row, or nothing. -/
def Change.result : Change → Option Json
  | .upsert _ r => some r
  | .remove _ => none

/-- The deepest nesting of a row that `canon` renders (it only bounds the recursion of a structural function; a deeper row renders to `none` and is always sent, never skipped). -/
def canonDepth : Nat := 64

/-- The canonical form of a row at a fuel: structural over the fuel, `none` when the fuel runs out. Strings and keys are length-prefixed, so the form is unambiguous. -/
def canonN : Nat → Json → Option String
  | 0, _ => none
  | n + 1, j =>
    match j with
    | .null => some "n"
    | .bool b => some (if b then "t" else "f")
    | .num x => some ("#" ++ toString x.mantissa ++ "e" ++ toString x.exponent)
    | .str t => some (toString t.length ++ ":" ++ t)
    | .arr es => (es.toList.mapM (canonN n)).map (fun l => "[" ++ String.intercalate "," l ++ "]")
    | .obj kv =>
      (kv.toList.mapM (fun p => (canonN n p.2).map (fun v => toString p.1.length ++ ":" ++ p.1 ++ "=" ++ v))).map
        (fun l => "{" ++ String.intercalate "," l ++ "}")

/-- The canonical form of a row. -/
def canon (j : Json) : Option String := canonN canonDepth j

/-- Whether a candidate row is the row already held (`some`), compared on the canonical form; a row that cannot be rendered is never the same. -/
def sameRow : Option Json → Json → Bool
  | some r', r =>
    match canon r', canon r with
    | some x, some y => decide (x = y)
    | _, _ => false
  | none, _ => false

/-- The upserts: for each row of the new section (structural over it), one when the old section lacks the key or holds a different row. -/
def ups (old : Section) : Section → List Change
  | [] => []
  | (k, r) :: t => if sameRow (lookup old k) r then ups old t else Change.upsert k r :: ups old t

/-- The removals: for each key of the old section (structural over it), one when the new section no longer holds it. -/
def rems (new : Section) : Section → List Change
  | [] => []
  | (k, _) :: t => if (lookup new k).isNone then Change.remove k :: rems new t else rems new t

/-- The delta from the old view of a section to the new one: the upserts, then the removals. -/
def diff (old new : Section) : List Change := ups old new ++ rems new old

/-- A section without the rows of one key. -/
def dropKey (j : String) : Section → Section
  | [] => []
  | (k, r) :: t => if k = j then dropKey j t else (k, r) :: dropKey j t

/-- One change applied: an upsert puts the row first and drops any older row of the key; a remove drops the key. -/
def applyOne : Change → Section → Section
  | .upsert k r, s => (k, r) :: dropKey k s
  | .remove k, s => dropKey k s

/-- A delta applied in order. -/
def apply : List Change → Section → Section
  | [], s => s
  | c :: cs, s => apply cs (applyOne c s)

/-- Rows under one key with one canonical form are equal (true of any real view: a row is built once). -/
def Faithful (a b : Section) : Prop :=
  ∀ k x y, lookup a k = some x → lookup b k = some y → canon x = canon y → (canon x).isSome = true → x = y

/-- Every row of the section can be rendered (none is nested past `canonDepth`). -/
def Renderable (a : Section) : Prop := ∀ p ∈ a, (canon p.2).isSome = true

theorem sameRow_some (o : Option Json) (r : Json) (h : sameRow o r = true) :
    ∃ x, o = some x ∧ canon x = canon r ∧ (canon x).isSome = true := by
  cases o with
  | none => simp [sameRow] at h
  | some x =>
    refine ⟨x, rfl, ?_⟩
    simp only [sameRow] at h
    cases hx : canon x <;> cases hr : canon r <;> simp_all

theorem sameRow_refl (r : Json) (h : (canon r).isSome = true) : sameRow (some r) r = true := by
  cases hr : canon r <;> simp_all [sameRow]

/-! ## Lemmas about `lookup` and `apply` -/

theorem lookup_cons (k' k : String) (r : Json) (t : Section) :
    lookup ((k', r) :: t) k = if k' = k then some r else lookup t k := rfl

theorem mem_of_lookup : ∀ (t : Section) (k : String) (r : Json), lookup t k = some r → (k, r) ∈ t
  | [], _, _, h => by simp [lookup] at h
  | (k', r') :: t, k, r, h => by
    by_cases hk : k' = k
    · subst hk
      simp [lookup] at h
      subst h
      simp
    · simp only [lookup, hk, ite_false] at h
      exact List.mem_cons_of_mem _ (mem_of_lookup t k r h)

theorem lookup_isSome_of_mem : ∀ (t : Section) (k : String) (r : Json), (k, r) ∈ t → (lookup t k).isSome = true
  | [], _, _, h => by simp at h
  | (k', r') :: t, k, r, h => by
    by_cases hk : k' = k
    · simp [lookup, hk]
    · simp only [lookup, hk, ite_false]
      rcases List.mem_cons.mp h with h | h
      · exact absurd (by simp at h; exact h.1.symm) hk
      · exact lookup_isSome_of_mem t k r h

theorem lookup_of_mem : ∀ (t : Section) (k : String) (r : Json), nodupKeys t → (k, r) ∈ t → lookup t k = some r
  | [], _, _, _, h => by simp at h
  | (k', r') :: t, k, r, hn, h => by
    unfold nodupKeys at hn
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hn
    rcases List.mem_cons.mp h with h | h
    · simp at h
      obtain ⟨h1, h2⟩ := h
      subst h1; subst h2
      simp [lookup]
    · have hk : k' ≠ k := by
        intro e
        subst e
        exact hn.1 ⟨(k', r), h, rfl⟩
      simp only [lookup, hk, ite_false]
      exact lookup_of_mem t k r hn.2 h

theorem lookup_dropKey (s : Section) (k j : String) :
    lookup (dropKey j s) k = if j = k then none else lookup s k := by
  induction s with
  | nil => simp [dropKey, lookup]
  | cons p t ih =>
    obtain ⟨k', r⟩ := p
    by_cases h1 : k' = j
    · subst h1
      by_cases h2 : k' = k
      · subst h2; simp [dropKey, ih]
      · simp [dropKey, ih, lookup, h2]
    · by_cases h2 : k' = k
      · subst h2; simp [dropKey, lookup, h1]
        intro h; exact absurd h.symm h1
      · simp [dropKey, lookup, h1, h2, ih]

theorem lookup_applyOne (c : Change) (s : Section) (k : String) :
    lookup (applyOne c s) k = if c.key = k then c.result else lookup s k := by
  cases c with
  | upsert j r =>
    simp only [applyOne, lookup_cons, lookup_dropKey, Change.key, Change.result]
    by_cases h : j = k <;> simp [h]
  | remove j =>
    rw [applyOne, lookup_dropKey]
    by_cases h : j = k <;> simp [h, Change.key, Change.result]

theorem apply_untouched : ∀ (cs : List Change) (s : Section) (k : String),
    (∀ c ∈ cs, c.key ≠ k) → lookup (apply cs s) k = lookup s k
  | [], _, _, _ => rfl
  | c :: cs, s, k, h => by
    simp only [apply]
    rw [apply_untouched cs _ k (fun c' hc' => h c' (List.mem_cons_of_mem _ hc')), lookup_applyOne]
    simp [h c List.mem_cons_self]

theorem apply_append (cs ds : List Change) (s : Section) : apply (cs ++ ds) s = apply ds (apply cs s) := by
  induction cs generalizing s with
  | nil => rfl
  | cons c cs ih => simp [apply, ih]

theorem apply_congr : ∀ (cs : List Change) (s t : Section),
    (∀ k, lookup s k = lookup t k) → ∀ k, lookup (apply cs s) k = lookup (apply cs t) k
  | [], _, _, h => h
  | c :: cs, s, t, h => by
    apply apply_congr cs
    intro k
    rw [lookup_applyOne, lookup_applyOne, h k]

/-- Removals only: once a key is gone, or named, it is gone. -/
theorem apply_removes : ∀ (cs : List Change) (s : Section) (k : String),
    (∀ c ∈ cs, ∃ j, c = Change.remove j) → (lookup s k = none ∨ Change.remove k ∈ cs) →
    lookup (apply cs s) k = none
  | [], _, _, _, h => by
    rcases h with h | h
    · exact h
    · simp at h
  | c :: cs, s, k, hall, h => by
    obtain ⟨j, hj⟩ := hall c List.mem_cons_self
    subst hj
    simp only [apply]
    apply apply_removes cs _ k (fun c' hc' => hall c' (List.mem_cons_of_mem _ hc'))
    by_cases hjk : j = k
    · left; rw [lookup_applyOne]; simp [Change.key, Change.result, hjk]
    · rcases h with h | h
      · left; rw [lookup_applyOne]; simp [Change.key, hjk, h]
      · right
        rcases List.mem_cons.mp h with h | h
        · simp at h; exact absurd h.symm hjk
        · exact h

theorem mem_dropKey : ∀ (s : Section) (j : String) (p : String × Json), p ∈ dropKey j s ↔ p ∈ s ∧ p.1 ≠ j
  | [], _, _ => by simp [dropKey]
  | (k, r) :: t, j, p => by
    by_cases h : k = j
    · subst h
      simp only [dropKey, ite_true, mem_dropKey t, List.mem_cons]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨Or.inr h1, h2⟩
      · rintro ⟨h1 | h1, h2⟩
        · subst h1; exact absurd rfl h2
        · exact ⟨h1, h2⟩
    · simp only [dropKey, h, ite_false, List.mem_cons, mem_dropKey t]
      constructor
      · rintro (h1 | ⟨h1, h2⟩)
        · subst h1; exact ⟨Or.inl rfl, h⟩
        · exact ⟨Or.inr h1, h2⟩
      · rintro ⟨h1 | h1, h2⟩
        · exact Or.inl h1
        · exact Or.inr ⟨h1, h2⟩

theorem dropKey_sublist : ∀ (s : Section) (j : String), List.Sublist (dropKey j s) s
  | [], _ => by simp [dropKey]
  | (k, r) :: t, j => by
    by_cases h : k = j
    · simp only [dropKey, h, ite_true]; exact (dropKey_sublist t j).cons _
    · simp only [dropKey, h, ite_false]; exact (dropKey_sublist t j).cons_cons _

theorem apply_nodup : ∀ (cs : List Change) (s : Section), nodupKeys s → nodupKeys (apply cs s)
  | [], _, h => h
  | c :: cs, s, h => by
    simp only [apply]
    apply apply_nodup cs
    have hf : nodupKeys (dropKey c.key s) := List.Nodup.sublist ((dropKey_sublist s c.key).map Prod.fst) h
    cases c with
    | remove j => exact hf
    | upsert j r =>
      unfold nodupKeys at hf ⊢
      simp only [Change.key] at hf
      simp only [applyOne, List.map_cons, List.nodup_cons, List.mem_map]
      refine ⟨?_, hf⟩
      rintro ⟨p, hp, hpj⟩
      exact ((mem_dropKey s j p).mp hp).2 hpj

/-! ## What `ups` and `rems` contain -/

theorem mem_ups : ∀ (old t : Section) (c : Change), c ∈ ups old t →
    ∃ k r, c = Change.upsert k r ∧ (k, r) ∈ t ∧ sameRow (lookup old k) r = false
  | _, [], _, h => by simp [ups] at h
  | old, (k, r) :: t, c, h => by
    unfold ups at h
    by_cases hs : sameRow (lookup old k) r = true
    · simp only [hs, ite_true] at h
      obtain ⟨k', r', e, hm, hf⟩ := mem_ups old t c h
      exact ⟨k', r', e, List.mem_cons_of_mem _ hm, hf⟩
    · simp only [hs] at h
      rcases List.mem_cons.mp h with h | h
      · subst h
        exact ⟨k, r, rfl, List.mem_cons_self, by simpa using hs⟩
      · obtain ⟨k', r', e, hm, hf⟩ := mem_ups old t c h
        exact ⟨k', r', e, List.mem_cons_of_mem _ hm, hf⟩

theorem mem_rems : ∀ (new t : Section) (c : Change), c ∈ rems new t →
    ∃ k r, c = Change.remove k ∧ (k, r) ∈ t ∧ lookup new k = none
  | _, [], _, h => by simp [rems] at h
  | new, (k, r) :: t, c, h => by
    unfold rems at h
    by_cases hs : (lookup new k).isNone = true
    · simp only [hs, ite_true] at h
      rcases List.mem_cons.mp h with h | h
      · subst h
        exact ⟨k, r, rfl, List.mem_cons_self, by simpa using hs⟩
      · obtain ⟨k', r', e, hm, hf⟩ := mem_rems new t c h
        exact ⟨k', r', e, List.mem_cons_of_mem _ hm, hf⟩
    · simp only [hs] at h
      obtain ⟨k', r', e, hm, hf⟩ := mem_rems new t c h
      exact ⟨k', r', e, List.mem_cons_of_mem _ hm, hf⟩

theorem remove_mem_rems : ∀ (new t : Section) (k : String) (r : Json), (k, r) ∈ t → lookup new k = none →
    Change.remove k ∈ rems new t
  | _, [], _, _, h, _ => by simp at h
  | new, (k', r') :: t, k, r, h, hn => by
    unfold rems
    by_cases hs : (lookup new k').isNone = true
    · simp only [hs, ite_true]
      rcases List.mem_cons.mp h with h | h
      · simp at h; rw [← h.1]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (remove_mem_rems new t k r h hn)
    · simp only [hs]
      rcases List.mem_cons.mp h with h | h
      · obtain ⟨h1, _⟩ := (by simpa using h : k = k' ∧ r = r')
        subst h1; simp [hn] at hs
      · exact remove_mem_rems new t k r h hn

theorem ups_apply_none (old t s : Section) (k : String) (h : lookup t k = none) :
    lookup (apply (ups old t) s) k = lookup s k := by
  apply apply_untouched
  intro c hc hck
  obtain ⟨k', r, e, hm, _⟩ := mem_ups old t c hc
  subst e
  have := lookup_isSome_of_mem t k' r hm
  simp only [Change.key] at hck
  subst hck
  simp [h] at this

theorem ups_same (old : Section) (k : String) (r : Json) (t : Section) (h : sameRow (lookup old k) r = true) :
    ups old ((k, r) :: t) = ups old t := by
  show (if sameRow (lookup old k) r = true then ups old t else Change.upsert k r :: ups old t) = _
  simp [h]

theorem ups_diff (old : Section) (k : String) (r : Json) (t : Section) (h : ¬ sameRow (lookup old k) r = true) :
    ups old ((k, r) :: t) = Change.upsert k r :: ups old t := by
  show (if sameRow (lookup old k) r = true then ups old t else Change.upsert k r :: ups old t) = _
  simp [h]

theorem ups_apply_some : ∀ (old t s : Section) (k : String) (r : Json), nodupKeys t → lookup t k = some r →
    lookup (apply (ups old t) s) k = if sameRow (lookup old k) r = true then lookup s k else some r
  | _, [], _, _, _, _, h => by simp [lookup] at h
  | old, (k0, r0) :: t, s, k, r, hn, h => by
    have hn' : nodupKeys t := by
      unfold nodupKeys at hn
      simp only [List.map_cons, List.nodup_cons] at hn
      exact hn.2
    have hk0 : k0 ∉ t.map Prod.fst := by
      unfold nodupKeys at hn
      simp only [List.map_cons, List.nodup_cons] at hn
      exact hn.1
    by_cases hk : k0 = k
    · subst hk
      simp only [lookup, ite_true, Option.some.injEq] at h
      subst r
      have ht : lookup t k0 = none := by
        cases hl : lookup t k0 with
        | none => rfl
        | some r' =>
          exact absurd (List.mem_map.mpr ⟨(k0, r'), mem_of_lookup t k0 r' hl, rfl⟩) hk0
      by_cases hs : sameRow (lookup old k0) r0 = true
      · rw [ups_same old k0 r0 t hs]; simp only [hs, ite_true]
        exact ups_apply_none old t s k0 ht
      · rw [ups_diff old k0 r0 t hs]; simp only [hs]; rw [apply, ups_apply_none old t _ k0 ht, lookup_applyOne]
        simp [Change.key, Change.result]
    · simp only [lookup, hk, ite_false] at h
      have ih := ups_apply_some old t
      by_cases hs : sameRow (lookup old k0) r0 = true
      · rw [ups_same old k0 r0 t hs]
        exact ih s k r hn' h
      · rw [ups_diff old k0 r0 t hs, apply, ih _ k r hn' h, lookup_applyOne]
        simp [Change.key, hk]

/-! ## The theorems -/

/-- THE delta law: applying `diff a b` to `a` gives `b`, as a keyed set (by lookup: order is not part of a view). -/
theorem diff_apply (a b : Section) (hb : nodupKeys b) (hf : Faithful a b) (k : String) :
    lookup (apply (diff a b) a) k = lookup b k := by
  unfold diff
  rw [apply_append]
  cases hbk : lookup b k with
  | none =>
    have hm : lookup (apply (ups a b) a) k = lookup a k := ups_apply_none a b a k hbk
    cases hak : lookup a k with
    | none =>
      exact apply_removes (rems b a) (apply (ups a b) a) k
        (fun c hc => by
          obtain ⟨j, r, e, _⟩ := mem_rems b a c hc
          exact ⟨j, e⟩) (Or.inl (by rw [hm, hak]))
    | some r =>
      exact apply_removes (rems b a) (apply (ups a b) a) k
        (fun c hc => by
          obtain ⟨j, r, e, _⟩ := mem_rems b a c hc
          exact ⟨j, e⟩) (Or.inr (remove_mem_rems b a k r (mem_of_lookup a k r hak) hbk))
  | some r =>
    have hm := ups_apply_some a b a k r hb hbk
    have hu : lookup (apply (rems b a) (apply (ups a b) a)) k = lookup (apply (ups a b) a) k := by
      apply apply_untouched
      intro c hc hck
      obtain ⟨j, r', e, _, hn⟩ := mem_rems b a c hc
      subst e
      simp only [Change.key] at hck
      subst hck
      simp [hbk] at hn
    rw [hu, hm]
    by_cases hs : sameRow (lookup a k) r = true
    · simp only [hs, ite_true]
      obtain ⟨x, hx, hc, hi⟩ := sameRow_some _ _ hs
      rw [hx, hf k x r hx hbk hc hi]
    · simp [hs]

/-- Nothing changed, nothing sent. -/
theorem diff_self (a : Section) (ha : nodupKeys a) (hr : Renderable a) : diff a a = [] := by
  unfold diff
  have h1 : ∀ t : Section, (∀ p ∈ t, lookup a p.1 = some p.2) → (∀ p ∈ t, p ∈ a) → ups a t = [] := by
    intro t
    induction t with
    | nil => intro _ _; rfl
    | cons p t ih =>
      intro h hrt
      obtain ⟨k, r⟩ := p
      have := h (k, r) List.mem_cons_self
      have hs := sameRow_refl r (hr (k, r) (hrt (k, r) List.mem_cons_self))
      simp only [ups, this, hs, ite_true]
      exact ih (fun q hq => h q (List.mem_cons_of_mem _ hq)) (fun q hq => hrt q (List.mem_cons_of_mem _ hq))
  have h2 : ∀ t : Section, (∀ p ∈ t, (lookup a p.1).isSome = true) → rems a t = [] := by
    intro t
    induction t with
    | nil => intro _; rfl
    | cons p t ih =>
      intro h
      obtain ⟨k, r⟩ := p
      have := h (k, r) List.mem_cons_self
      simp only [rems]
      have hn : ¬ ((lookup a k).isNone = true) := by
        cases hl : lookup a k <;> simp_all
      simp only [hn]
      exact ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
  rw [h1 a (fun p hp => lookup_of_mem a p.1 p.2 ha hp) (fun p hp => hp),
    h2 a (fun p hp => lookup_isSome_of_mem a p.1 p.2 hp)]
  rfl

/-- Every upsert changes the row it names (the old row is absent, has another canonical form, or cannot be rendered, so it is not "the same row") and names a row of the new section. -/
theorem diff_minimal_upsert (a b : Section) (k : String) (r : Json) (h : Change.upsert k r ∈ diff a b) :
    sameRow (lookup a k) r = false ∧ (k, r) ∈ b := by
  unfold diff at h
  rcases List.mem_append.mp h with h | h
  · obtain ⟨k', r', e, hm, hs⟩ := mem_ups a b _ h
    injection e with e1 e2
    subst e1; subst e2
    exact ⟨hs, hm⟩
  · obtain ⟨k', r', e, _⟩ := mem_rems b a _ h
    cases e

/-- For a row that can be rendered, an upsert changes it for real: the old section does not hold that very row under the key. -/
theorem diff_upsert_changes (a b : Section) (k : String) (r : Json) (h : Change.upsert k r ∈ diff a b)
    (hr : (canon r).isSome = true) : lookup a k ≠ some r := by
  intro hl
  have := (diff_minimal_upsert a b k r h).1
  rw [hl, sameRow_refl r hr] at this
  exact absurd this (by simp)

/-- Every remove names a key of the old section that the new one no longer holds. -/
theorem diff_minimal_remove (a b : Section) (k : String) (h : Change.remove k ∈ diff a b) :
    k ∈ a.map Prod.fst ∧ lookup b k = none := by
  unfold diff at h
  rcases List.mem_append.mp h with h | h
  · obtain ⟨k', r', e, _⟩ := mem_ups a b _ h
    cases e
  · obtain ⟨k', r', e, hm, hn⟩ := mem_rems b a _ h
    injection e with e1
    subst e1
    exact ⟨List.mem_map.mpr ⟨(_, r'), hm, rfl⟩, hn⟩

/-- Two deltas in order are one list: and the result is the new view of the second. -/
theorem apply_append_diff (a b c : Section) (hb : nodupKeys b) (hc : nodupKeys c)
    (hab : Faithful a b) (hbc : Faithful b c) (k : String) :
    lookup (apply (diff a b ++ diff b c) a) k = lookup c k := by
  rw [apply_append]
  have h1 := diff_apply a b hb hab
  rw [apply_congr (diff b c) _ b h1 k]
  exact diff_apply b c hc hbc k

/-- The same, with the intermediate view named: the delta of the end result applies to what the first delta produced. -/
theorem apply_compose (a b c : Section) (hb : nodupKeys b) (hc : nodupKeys c)
    (hab : Faithful a b) (hbc : Faithful b c) (k : String) :
    lookup (apply (diff b c) (apply (diff a b) a)) k = lookup c k := by
  rw [← apply_append]
  exact apply_append_diff a b c hb hc hab hbc k

/-- A section is faithful to itself. -/
theorem faithful_self (a : Section) : Faithful a a := by
  intro k x y hx hy _ _
  rw [hx] at hy
  exact Option.some.inj hy

/-! ## Witnesses for the delta laws (small concrete sections) -/

instance : DecidablePred nodupKeys := fun s => by unfold nodupKeys; infer_instance

/-- The shape of a change, decidable: the key it names and the canonical form of what the key holds afterwards (`none` for a remove). -/
def Change.shape (c : Change) : String × Option String := (c.key, c.result.bind canon)

/-- The canonical form of what a section holds under a key (`none`: nothing, or a row that cannot be rendered). -/
def canonAt (s : Section) (k : String) : Option String := (lookup s k).bind canon

/-- A small old view: `x` and `y` and `w`. -/
def exA : Section := [("x", Json.num 1), ("y", Json.num 2), ("w", Json.str "same")]

/-- A small new view: `y` changed, `w` kept, `z` new, `x` gone. -/
def exB : Section := [("y", Json.num 3), ("z", Json.num 4), ("w", Json.str "same")]

/-- A third view, for the composition law: `z` changed, `y` gone, `v` new. -/
def exC : Section := [("z", Json.num 5), ("w", Json.str "same"), ("v", Json.null)]

example : (diff exA exB).map Change.shape = [("y", some "#3e0"), ("z", some "#4e0"), ("x", none)] := by decide +kernel

/-- Non-vacuity of `diff_apply`: the hypotheses hold for `exA`, `exB`, and the conclusion is checked at every key of both. -/
theorem faithful_exA_exB : Faithful exA exB := by
  intro k x y hx hy hc hi
  by_cases h1 : "x" = k
  · subst h1; simp_all [exA, exB, lookup]
  by_cases h2 : "y" = k
  · subst h2
    simp [exA, exB, lookup] at hx hy
    subst hx; subst hy
    exact absurd hc (by decide +kernel)
  by_cases h3 : "w" = k
  · subst h3; simp_all [exA, exB, lookup]
  by_cases h4 : "z" = k
  · subst h4; simp_all [exA, lookup]
  simp_all [exA, lookup]

example : nodupKeys exB := by decide +kernel

example : ∀ k ∈ ["x", "y", "w", "z", "v"], canonAt (apply (diff exA exB) exA) k = canonAt exB k := by decide +kernel

example : ∀ k, lookup (apply (diff exA exB) exA) k = lookup exB k := diff_apply exA exB (by decide +kernel) faithful_exA_exB

/-- Non-vacuity of `diff_self`: the hypotheses hold for `exA`. -/
example : nodupKeys exA ∧ Renderable exA := ⟨by decide +kernel, by unfold Renderable exA; decide +kernel⟩

example : diff exA exA = [] := diff_self exA (by decide +kernel) (by unfold Renderable exA; decide +kernel)

example : (diff exA exA).length = 0 := by decide +kernel

/-- Non-vacuity of `diff_minimal_upsert`: `diff exA exB` has an upsert, and it names a row of `exB` whose old row is not the same. -/
example : sameRow (lookup exA "y") (Json.num 3) = false ∧ ("y", Json.num 3) ∈ exB := ⟨by decide +kernel, by simp [exB]⟩

/-- Non-vacuity of `diff_minimal_remove`: `diff exA exB` removes `x`, which `exA` has and `exB` lacks. -/
example : "x" ∈ exA.map Prod.fst ∧ lookup exB "x" = none := by decide +kernel

/-- Non-vacuity of `apply_nodup`: a delta that upserts and removes, over distinct keys, leaves them distinct. -/
example : nodupKeys (apply (diff exA exB) exA) := by decide +kernel

/-- Non-vacuity of `apply_append`: the two deltas in order, as one list. -/
example : (apply (diff exA exB ++ diff exB exC) exA).map (fun p => p.1) = (apply (diff exB exC) (apply (diff exA exB) exA)).map (fun p => p.1) := by
  rw [apply_append]

/-- Non-vacuity of `apply_compose`: three views, the hypotheses hold, and the end result is `exC`. -/
theorem faithful_exB_exC : Faithful exB exC := by
  intro k x y hx hy hc hi
  by_cases h1 : "x" = k
  · subst h1; simp_all [exB, lookup]
  by_cases h2 : "y" = k
  · subst h2; simp_all [exC, exB, lookup]
  by_cases h3 : "w" = k
  · subst h3; simp_all [exC, exB, lookup]
  by_cases h4 : "z" = k
  · subst h4
    simp [exC, exB, lookup] at hx hy
    subst hx; subst hy
    exact absurd hc (by decide +kernel)
  by_cases h5 : "v" = k
  · subst h5; simp_all [exB, lookup]
  simp_all [exB, lookup]

example : ∀ k ∈ ["x", "y", "w", "z", "v"], canonAt (apply (diff exB exC) (apply (diff exA exB) exA)) k = canonAt exC k := by decide +kernel

example : ∀ k, lookup (apply (diff exB exC) (apply (diff exA exB) exA)) k = lookup exC k :=
  apply_compose exA exB exC (by decide +kernel) (by decide +kernel) faithful_exA_exB faithful_exB_exC

/-! ## The typed rows, and their keys

A key is a function of the identity fields only (not of the numbers, which change). A two-field key joins the fields with the unit-separator character, reserved: the first field must not contain it
(`NoSep`); that is the one hypothesis of an injectivity theorem, and a reader of the events refuses a name that has it. -/

/-- The reserved separator of a two-field key. -/
def sep : Char := '\x1f'

/-- A string without the reserved separator. -/
def NoSep (s : String) : Prop := ¬ (sep ∈ s.toList)

instance : DecidablePred NoSep := fun s => by unfold NoSep; infer_instance

/-- The key of a two-field identity. -/
def key2 (a b : String) : String := a ++ String.singleton sep ++ b

theorem list_sep_inj : ∀ (a a' b b' : List Char), sep ∉ a → sep ∉ a' → a ++ sep :: b = a' ++ sep :: b' → a = a' ∧ b = b'
  | [], [], b, b', _, _, h => by simpa using h
  | [], x :: a', b, b', _, h2, h => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    exact absurd (by rw [h.1]; exact List.mem_cons_self) h2
  | x :: a, [], b, b', h1, _, h => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    exact absurd (by rw [← h.1]; exact List.mem_cons_self) h1
  | x :: a, y :: a', b, b', h1, h2, h => by
    simp only [List.cons_append, List.cons.injEq] at h
    have := list_sep_inj a a' b b' (fun m => h1 (List.mem_cons_of_mem _ m)) (fun m => h2 (List.mem_cons_of_mem _ m)) h.2
    exact ⟨by rw [h.1, this.1], this.2⟩

/-- Distinct identities, distinct keys: a two-field key determines both fields (the first free of the separator). -/
theorem key2_injective (a b a' b' : String) (h : NoSep a) (h' : NoSep a') (e : key2 a b = key2 a' b') : a = a' ∧ b = b' := by
  have e2 := congrArg String.toList e
  simp only [key2, String.toList_append, String.toList_singleton, List.append_assoc, List.singleton_append] at e2
  have := list_sep_inj _ _ _ _ h h' e2
  exact ⟨String.toList_inj.mp this.1, String.toList_inj.mp this.2⟩

example : key2 "h1" "i1" ≠ key2 "h1" "i2" := by decide +kernel

example : NoSep "h1" ∧ NoSep "h2" ∧ key2 "h1" "i" ≠ key2 "h2" "i" := by decide +kernel

/-- A number as a row member. -/
def num (n : Nat) : Json := Json.num n

/-- An optional number as a row member: `null` when absent. -/
def optNum : Option Nat → Json
  | none => Json.null
  | some n => num n

/-- A worker: one running instance of an agent on a host, on an item. -/
structure WorkerRow where
  host : String
  «instance» : String
  item : String
  phase : String
  /-- What the run has spent so far, in pico-dollars; none when it is not recorded (NOT 0). -/
  spentPico : Option Nat
  sinceSeconds : Nat
  /-- Seconds since the worker's last recorded activity; none when no record of any is readable (never an invented value). -/
  idleSeconds : Option Nat

/-- A worker's identity is its host and instance; the rest is what the console shows about it. The spend and the idle seconds are `null` when they are not recorded. -/
def WorkerRow.toRow (w : WorkerRow) : String × Json :=
  (key2 w.host w.«instance», Json.mkObj [("host", Json.str w.host), ("instance", Json.str w.«instance»), ("item", Json.str w.item),
    ("phase", Json.str w.phase), ("spent_pico", optNum w.spentPico), ("since_seconds", num w.sinceSeconds), ("idle_seconds", optNum w.idleSeconds)])

/-- An alert: a kind of trouble about a subject, since a time. -/
structure AlertRow where
  kind : String
  subject : String
  since : Nat
  /-- The display title of the item (the queue row's), so the console can say WHAT needs attention. -/
  title : String
  /-- The item's project. -/
  project : String

/-- An alert's identity is its kind and subject. -/
def AlertRow.toRow (a : AlertRow) : String × Json :=
  (key2 a.kind a.subject, Json.mkObj [("kind", Json.str a.kind), ("subject", Json.str a.subject), ("since", num a.since),
    ("title", Json.str a.title), ("project", Json.str a.project)])

/-- A project's line of the portfolio: its queue counts, spend, optional budget and open alerts (amounts in pico-dollars, integers, never floats). -/
structure ProjectRow where
  project : String
  ready : Nat
  held : Nat
  blocked : Nat
  running : Nat
  spentPico : Nat
  budgetPico : Option Nat
  alerts : Nat

/-- A project's identity is its name. -/
def ProjectRow.toRow (p : ProjectRow) : String × Json :=
  (p.project, Json.mkObj [("project", Json.str p.project), ("ready", num p.ready), ("held", num p.held), ("blocked", num p.blocked),
    ("running", num p.running), ("spent_pico", num p.spentPico), ("budget_pico", optNum p.budgetPico), ("alerts", num p.alerts)])

/-- One point of a trend series. -/
structure TrendPoint where
  series : String
  «at» : Nat
  value : Nat

/-- A point's identity is its series and its time. -/
def TrendPoint.toRow (t : TrendPoint) : String × Json :=
  (key2 t.series (toString t.«at»), Json.mkObj [("series", Json.str t.series), ("at", num t.«at»), ("value", num t.value)])

/-- A worker row's key determines its host and instance (the host free of the separator). -/
theorem worker_key_injective (w w' : WorkerRow) (h : NoSep w.host) (h' : NoSep w'.host) (e : w.toRow.1 = w'.toRow.1) :
    w.host = w'.host ∧ w.«instance» = w'.«instance» :=
  key2_injective _ _ _ _ h h' e

/-- An alert row's key determines its kind and subject (the kind free of the separator). -/
theorem alert_key_injective (a a' : AlertRow) (h : NoSep a.kind) (h' : NoSep a'.kind) (e : a.toRow.1 = a'.toRow.1) :
    a.kind = a'.kind ∧ a.subject = a'.subject :=
  key2_injective _ _ _ _ h h' e

/-- A project row's key is its name. -/
theorem project_key_injective (p p' : ProjectRow) (e : p.toRow.1 = p'.toRow.1) : p.project = p'.project := e

/-- A trend point's key determines its series and its time (the series free of the separator). -/
theorem trend_key_injective (t t' : TrendPoint) (h : NoSep t.series) (h' : NoSep t'.series) (e : t.toRow.1 = t'.toRow.1) :
    t.series = t'.series ∧ t.«at» = t'.«at» := by
  have := key2_injective _ _ _ _ h h' e
  exact ⟨this.1, Nat.repr_inj.mp this.2⟩

/-- A worker's key is a function of its identity fields only: the numbers and the phase do not move it. -/
theorem worker_key_identity (w : WorkerRow) (item phase : String) (s : Option Nat) (t : Nat) :
    ({ w with item := item, phase := phase, spentPico := s, sinceSeconds := t, idleSeconds := none } : WorkerRow).toRow.1 = w.toRow.1 := rfl

/-- A project's key is its name, and a trend point's key does not depend on its value. -/
theorem trend_key_identity (t : TrendPoint) (v : Nat) : ({ t with value := v } : TrendPoint).toRow.1 = t.toRow.1 := rfl

def exW1 : WorkerRow := { host := "h1", «instance» := "i1", item := "a", phase := "run", spentPico := some 7, sinceSeconds := 3, idleSeconds := none }
def exW2 : WorkerRow := { exW1 with «instance» := "i2" }
def exAl1 : AlertRow := { kind := "stuck", subject := "a", since := 5, title := "t", project := "p" }
def exAl2 : AlertRow := { exAl1 with subject := "b" }
def exP1 : ProjectRow := { project := "p1", ready := 1, held := 2, blocked := 3, running := 4, spentPico := 5, budgetPico := some 6, alerts := 7 }
def exP2 : ProjectRow := { exP1 with project := "p2", budgetPico := none }
def exT1 : TrendPoint := { series := "spend", «at» := 10, value := 1 }
def exT2 : TrendPoint := { exT1 with «at» := 11 }

/-- Non-vacuity of the key theorems: the hypotheses hold for these rows, and the keys differ when the identities do. -/
example : NoSep exW1.host ∧ NoSep exAl1.kind ∧ NoSep exT1.series := by decide +kernel
example : exW1.toRow.1 ≠ exW2.toRow.1 := by decide +kernel
example : exAl1.toRow.1 ≠ exAl2.toRow.1 := by decide +kernel
example : exP1.toRow.1 ≠ exP2.toRow.1 := by decide +kernel
example : exT1.toRow.1 ≠ exT2.toRow.1 := by decide +kernel
example : exW1.host = exW1.host ∧ exW1.«instance» = exW1.«instance» := worker_key_injective exW1 exW1 (by decide +kernel) (by decide +kernel) rfl
example : exT1.series = exT1.series ∧ exT1.«at» = exT1.«at» := trend_key_injective exT1 exT1 (by decide +kernel) (by decide +kernel) rfl

/-- A section of rows built by `toRow` has distinct keys when the identities differ (witness: two projects). -/
example : nodupKeys [exP1.toRow, exP2.toRow] := by decide +kernel

/-! ## The digest: typed lines, each carrying its numbers verbatim -/

/-- The budget member of a digest line: the number, or `none`. -/
def budgetText : Option Nat → String
  | none => "none"
  | some n => s!"{n}"

/-- One project's digest line: the name and every number of the row, verbatim, in the row's field order. Nothing is ranked, summed or rounded here. -/
def digestLine (r : ProjectRow) : String :=
  s!"{r.project} ready={r.ready} held={r.held} blocked={r.blocked} running={r.running} spent_pico={r.spentPico} budget_pico={budgetText r.budgetPico} alerts={r.alerts}"

/-- One line per project, in the order given. -/
def digestLines (rows : List ProjectRow) : List String := rows.map digestLine

/-- The digest: the lines, one per project, separated by a newline. Which project comes first is the caller's order, not decided here. -/
def digestOf (rows : List ProjectRow) : String := String.intercalate "\n" (digestLines rows)

/-- The line of a row contains its project name and its numbers, verbatim (structurally: the `s!` template itself). -/
theorem digestLine_carries (r : ProjectRow) :
    digestLine r = s!"{r.project} ready={r.ready} held={r.held} blocked={r.blocked} running={r.running} spent_pico={r.spentPico} budget_pico={budgetText r.budgetPico} alerts={r.alerts}" := rfl

/-- The budget member is the budget verbatim when there is one. -/
theorem budgetText_some (n : Nat) : budgetText (some n) = s!"{n}" := rfl

/-- One line per project. -/
theorem digestLines_length (rows : List ProjectRow) : (digestLines rows).length = rows.length := by
  simp [digestLines]

/-- No project, no digest. -/
theorem digestOf_nil : digestOf [] = "" := rfl

/-- One project, one line, no separator. -/
theorem digestOf_single (r : ProjectRow) : digestOf [r] = digestLine r := rfl

/-- Two projects: their lines, separated by one newline. -/
theorem digestOf_pair (r r' : ProjectRow) : digestOf [r, r'] = digestLine r ++ "\n" ++ digestLine r' := rfl

example : digestOf [exP1] = "p1 ready=1 held=2 blocked=3 running=4 spent_pico=5 budget_pico=6 alerts=7" := by decide +kernel
example : digestOf [exP1, exP2] =
    "p1 ready=1 held=2 blocked=3 running=4 spent_pico=5 budget_pico=6 alerts=7\np2 ready=1 held=2 blocked=3 running=4 spent_pico=5 budget_pico=none alerts=7" := by decide +kernel
example : (digestLines [exP1, exP2]).length = 2 := by decide +kernel

end LungSpec.FleetView
