module

@[expose] public section


/-! # Route: how an item's model class and its reasoning level are chosen

Decisions 0026 (code decides, a model judges) and 0030 section 4 (a model and a reasoning effort are configuration), and the
captain's design of 2026-11-10. After a host claims an item it asks a **decision model** about the task; the answers choose a
model **class** (`fast < everyday < frontier`) and a **reasoning level** (`none < low < normal < high`, normalised across
models). The judgments come through the Judge port (decision 0026, `LungSpec.Judge`: probabilities in permille naturals,
never floats; a failed call is an ERROR and never an answer); **this module is the truth table** that turns them into a
decision, so a decision is a function of typed data and never of prose.

* **An explicit value on the queued item wins**, each field independently (`Explicit`; `decide_explicit_class`,
  `decide_explicit_level`).
* **A failed judgement never guesses** (`decide_class_failed`, `decide_class_malformed`, `decide_level_failed`,
  `decide_level_malformed`, `decide_failed_le`): no answer, or a probability list that is not exactly one number per
  option, gives the CONFIGURED default and a source of `default` — never `router`, never a truncation, never a padding.
* **`argmaxUp`** turns a probability list into an option, ties going to the HIGHER index (`argmaxUp_isMax`,
  `argmaxUp_highest`): under-powering wastes a whole run, over-powering costs dollars. So the Judge's `Thresholds`/`tri` are
  not needed here: a ladder question is a choice between ordered options, and the choice is argmax, not a band — the permille
  scale and the "a failed call is an ERROR, never an answer" rule of decision 0026 are what carries over.
* **Which model and which provider parameter serve a (class, level) is DATA** (`Registry`), never a table in this spec: the
  model id and the reasoning parameter are opaque strings the registry spells, and this module never inspects either. A
  registry with no entry for a pair is not an error: `resolve` walks UP the class ladder to the nearest configured class
  (`resolve_configured`, `resolve_smallest`), so a brief the model scores `high` reasoning but `fast` class — a combination
  measured on 2026-11-10 — runs on the nearest class the registry configures with `high`.

Measured context (2026-11-10, 16 real briefs, 0.27 s and about $0.0001 each): the decision model scored spec and proof tasks
about 3.0 of 3 (high) and a one-line doc fix 1.4, and it chose `frontier` for the spec tasks and `fast` for the doc fix. One
brief got reasoning 2.79 (high) but class `fast`: the two questions are independent, so their answers can contradict, which is
why the upward resolution is DATA (a registry that has no `(fast, high)` entry) and not a rule in this spec.

**Wired at claim time** (2026-11-11): `LungSpec.RouteRun` is the command `lung-agent route` over this truth table (the state,
the two questions on the judge's wire, the reply read back as `Answers`, the host's `classes` registry, the line) and
`LungSpec.ClaimPlan` is what `pool/claim` records of its decision; `impl/Lung/Route.lean` is the I/O. The questions the judge
is asked are data in `LungSpec.RouteQuestions`. Out of scope: escalating a retry or a failed round, the Judge client itself,
and per-step effort (0034 section 3: this is the item's level, chosen once, not each request's).
-/
namespace LungSpec
namespace Route

/-! ## The two ladders -/

/-- The model classes, ordered `fast < everyday < frontier` (decision 0030). This spec names classes, never a vendor. -/
inductive Class where
  /-- A small, well-specified edit that a cheap model does reliably. -/
  | fast
  /-- Ordinary engineering work in a familiar codebase. -/
  | everyday
  /-- Hard, novel or high-stakes work, where the strongest model is worth its cost. -/
  | frontier
  deriving Repr, DecidableEq

/-- The reasoning levels, ordered `none < low < normal < high` and normalised across models. -/
inductive Level where
  /-- A mechanical edit, a lookup, or deleting something clearly named. -/
  | none
  /-- A routine change that follows an obvious pattern. -/
  | low
  /-- Care across several parts, and some judgement. -/
  | normal
  /-- Deep multi-step reasoning, a proof, or a design with subtle invariants where a mistake is easy to make. -/
  | high
  deriving Repr, DecidableEq

namespace Class
/-- The ladder as a number: `fast` 0, `everyday` 1, `frontier` 2. -/
def rank : Class → Nat
  | fast => 0
  | everyday => 1
  | frontier => 2
/-- `a ≤ b` iff `a` is at or below `b` on the ladder. -/
instance instLE : LE Class := ⟨fun a b => a.rank ≤ b.rank⟩
/-- `a < b` iff `a` is below `b` on the ladder. -/
instance instLT : LT Class := ⟨fun a b => a.rank < b.rank⟩
instance instDecLE (a b : Class) : Decidable (a ≤ b) := Nat.decLe a.rank b.rank
instance instDecLT (a b : Class) : Decidable (a < b) := Nat.decLt a.rank b.rank

/-- The option at a position of the ladder (`argmaxUp`'s answer, turned into a class). A position past the top is the top:
`ofRank` is total, and `ofRank_mem_all` says a position inside the ladder is an option of `all`. -/
def ofRank : Nat → Class
  | 0 => fast
  | 1 => everyday
  | _ => frontier

/-- **Every class, in ascending order**: the order a `class` answer's probabilities come in. -/
def all : List Class := [fast, everyday, frontier]

/-- **`all` holds every class**: no class is left out of the judge's options. -/
theorem mem_all (c : Class) : c ∈ all := by cases c <;> decide

/-- The ladder is three long: the length `Answers.classWellFormed` requires of a `class` answer (a list of any other length is
a failed judgement, `decide_class_malformed`). -/
theorem all_length : all.length = 3 := rfl

/-- **A position inside the ladder is an option of `all`**: `ofRank` never invents a class outside the judge's options. -/
theorem ofRank_mem_all (n : Nat) (h : n < all.length) : ofRank n ∈ all := by
  rw [all_length] at h
  rcases n with _ | _ | n
  · decide
  · decide
  · rw [show ofRank (n + 2) = frontier from rfl]; decide

/-- Every class at or above `c`, ascending: the order `resolve` searches, so the SMALLEST configured class wins. -/
def atOrAbove : Class → List Class
  | .fast => [.fast, .everyday, .frontier]
  | .everyday => [.everyday, .frontier]
  | .frontier => [.frontier]

/-- **At or above, exactly**: `c'` is in `c`'s ascending list iff `c ≤ c'`. -/
theorem atOrAbove_mem (c c' : Class) : c' ∈ c.atOrAbove ↔ c ≤ c' := by cases c <;> cases c' <;> decide

/-- **A class is at or above itself**: the list `resolve` searches is never empty. -/
theorem mem_atOrAbove (c : Class) : c ∈ c.atOrAbove := (atOrAbove_mem c c).mpr (Nat.le_refl c.rank)

/-- **`c` heads its own list**: the list `resolve` searches starts with the class asked for. -/
theorem atOrAbove_eq_cons (c : Class) : c.atOrAbove = c :: c.atOrAbove.tail := by cases c <;> rfl

/-- **The list is ascending**: `fast < everyday < frontier`, in that order. -/
theorem atOrAbove_pairwise (c : Class) : c.atOrAbove.Pairwise (· < ·) := by cases c <;> decide
end Class

namespace Level
/-- The ladder as a number: `none` 0, `low` 1, `normal` 2, `high` 3. -/
def rank : Level → Nat
  | none => 0
  | low => 1
  | normal => 2
  | high => 3
/-- `a ≤ b` iff `a` is at or below `b` on the ladder. -/
instance instLE : LE Level := ⟨fun a b => a.rank ≤ b.rank⟩
/-- `a < b` iff `a` is below `b` on the ladder. -/
instance instLT : LT Level := ⟨fun a b => a.rank < b.rank⟩
instance instDecLE (a b : Level) : Decidable (a ≤ b) := Nat.decLe a.rank b.rank
instance instDecLT (a b : Level) : Decidable (a < b) := Nat.decLt a.rank b.rank

/-- The level at a position of the ladder. A position past the top is the top: `ofRank` is total, and `ofRank_mem_all` says a
position inside the ladder is an option of `all`. -/
def ofRank : Nat → Level
  | 0 => none
  | 1 => low
  | 2 => normal
  | _ => high

/-- **Every level, in ascending order**: the order a `reasoning` answer's probabilities come in. -/
def all : List Level := [none, low, normal, high]

/-- **`all` holds every level**: no level is left out of the judge's options. -/
theorem mem_all (l : Level) : l ∈ all := by cases l <;> decide

/-- The ladder is four long: the length `Answers.levelWellFormed` requires of a `reasoning` answer (a list of any other length
is a failed judgement, `decide_level_malformed`). -/
theorem all_length : all.length = 4 := rfl

/-- **A position inside the ladder is an option of `all`**: `ofRank` never invents a level outside the judge's options. -/
theorem ofRank_mem_all (n : Nat) (h : n < all.length) : ofRank n ∈ all := by
  rw [all_length] at h
  rcases n with _ | _ | _ | n
  · decide
  · decide
  · decide
  · rw [show ofRank (n + 3) = high from rfl]; decide
end Level

/-! ## A route, and the registry that serves (class, level) pairs -/

/-- **A route**: a model id and the optional provider reasoning parameter. Both are opaque strings the registry spells; this
spec never inspects either one (no vendor, no model id, no parameter name). -/
structure Route where
  /-- The model id, as the registry spells it. -/
  model : String
  /-- The provider's reasoning parameter, if the registry sets one; the spec only passes it through. -/
  reasoning : Option String
  deriving Repr, DecidableEq

/-- **The registry**: which `(class, level)` pair a route serves. DATA — a parameter of every definition and theorem here,
never a table in this spec. Registry order decides between two entries for the same pair (`lookup` takes the first). -/
abbrev Registry := List (Class × Level × Route)

/-- The registry's entries at level `l`, as (class, route), in registry order. -/
def Registry.pairs (r : Registry) (l : Level) : List (Class × Route) :=
  (r.filter (fun e => e.2.1 = l)).map (fun e => (e.1, e.2.2))

/-- **The block is the registry's own entries**: `(c, rt)` is at level `l` exactly when `(c, l, rt)` is in the registry. -/
theorem mem_pairs (r : Registry) (l : Level) (c : Class) (rt : Route) :
    (c, rt) ∈ r.pairs l ↔ (c, l, rt) ∈ r := by
  rw [Registry.pairs, List.mem_map]
  constructor
  · rintro ⟨e, he, heq⟩
    obtain ⟨c0, l0, rt0⟩ := e
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    rw [List.mem_filter] at he
    obtain ⟨h1, h2⟩ := he
    rw [decide_eq_true_eq] at h2
    rwa [← h2]
  · intro h
    exact ⟨(c, l, rt), by refine List.mem_filter.mpr ⟨h, ?_⟩; simp, rfl⟩

/-- **The route the registry serves for a pair**: the first entry for that pair, or `none`. -/
def Registry.lookup (r : Registry) (c : Class) (l : Level) : Option Route :=
  ((r.pairs l).find? (fun e => decide (e.1 = c))).map (fun e => e.2)

/-- **The registry answered**: what `lookup` gives is one of the registry's own entries. -/
theorem lookup_sound (r : Registry) (c : Class) (l : Level) (rt : Route) (h : r.lookup c l = some rt) :
    (c, l, rt) ∈ r := by
  rw [Registry.lookup] at h
  rw [Option.map_eq_some_iff] at h
  rcases h with ⟨⟨c0, rt0⟩, he, rfl⟩
  have hmem : (c0, rt0) ∈ r.pairs l :=
    List.mem_of_find?_eq_some (p := fun e : Class × Route => decide (e.1 = c)) he
  have hpred : decide (c0 = c) = true :=
    List.find?_some (p := fun e : Class × Route => decide (e.1 = c)) he
  rw [decide_eq_true_eq] at hpred
  subst hpred
  exact (mem_pairs r l c0 rt0).mp hmem

/-- **The registry is never silent about its own entry**: a configured pair has a route, so `lookup` is `some`. -/
theorem lookup_isSome (r : Registry) (c : Class) (l : Level) (rt : Route) (h : (c, l, rt) ∈ r) :
    ∃ rt', r.lookup c l = some rt' := by
  have hmem : (c, rt) ∈ r.pairs l := (mem_pairs r l c rt).mpr h
  cases hf : (r.pairs l).find? (fun e => decide (e.1 = c)) with
  | none => exact absurd ((List.find?_eq_none.mp hf) (c, rt) hmem) (by simp)
  | some e => exact ⟨e.2, by rw [Registry.lookup, hf]; rfl⟩

/-- **`lookup` is `none` exactly when the pair is not configured**: the registry never holds a route it will not give. -/
theorem lookup_none (r : Registry) (c : Class) (l : Level) :
    r.lookup c l = none ↔ ∀ rt, (c, l, rt) ∉ r := by
  constructor
  · intro h rt hmem
    obtain ⟨rt', h'⟩ := lookup_isSome r c l rt hmem
    rw [h] at h'
    exact nomatch h'
  · intro h
    cases hl : r.lookup c l with
    | none => rfl
    | some rt => exact absurd (lookup_sound r c l rt hl) (h rt)

/-- **The search `resolve` performs**: the first class of `cs` whose pair the registry configures, with its route; `none` when
no class of `cs` is configured at that level. -/
def resolveFrom (r : Registry) (l : Level) : List Class → Option (Class × Route)
  | [] => none
  | c :: cs =>
    match r.lookup c l with
    | some rt => some (c, rt)
    | none => resolveFrom r l cs

/-- **The route for a class and a level**: the SMALLEST class at or above `c` that the registry configures at level `l`, with
its route; `none` when no class at or above `c` has that level. The search goes UP, never down, and it is DATA that decides
which class serves a pair: a pair the registry has no entry for is served by the nearest stronger class that has one. -/
def Registry.resolve (r : Registry) (c : Class) (l : Level) : Option (Class × Route) :=
  resolveFrom r l c.atOrAbove

/-- **The search never decides on its own**: `resolveFrom` is `none` exactly when every class of the list is unconfigured. -/
theorem resolveFrom_none (r : Registry) (l : Level) (cs : List Class) :
    resolveFrom r l cs = none ↔ ∀ c ∈ cs, r.lookup c l = none := by
  induction cs with
  | nil => simp [resolveFrom]
  | cons c cs ih =>
    rw [resolveFrom]
    split
    · rename_i rt hrt
      constructor
      · intro h; exact absurd h (by simp)
      · intro h
        have := h c (List.mem_cons_self ..)
        rw [hrt] at this
        exact absurd this (by simp)
    · rename_i hrt
      constructor
      · intro h c' hc'
        rcases List.mem_cons.mp hc' with rfl | hc'
        · exact hrt
        · exact ih.mp h c' hc'
      · intro h
        exact ih.mpr (fun c' hc' => h c' (List.mem_cons_of_mem _ hc'))

/-- **The search finds a configured class, and every earlier class of the list is unconfigured** (the list must ascend, which
`Class.atOrAbove_pairwise` says `atOrAbove` does: that is what makes the first hit the smallest). -/
theorem resolveFrom_finds (r : Registry) (l : Level) :
    ∀ (cs : List Class), cs.Pairwise (· < ·) → ∀ c rt, resolveFrom r l cs = some (c, rt) →
      c ∈ cs ∧ r.lookup c l = some rt ∧ ∀ c' ∈ cs, c' < c → r.lookup c' l = none := by
  intro cs
  induction cs with
  | nil => intro _ c rt h; exact absurd h (by simp [resolveFrom])
  | cons c0 cs ih =>
    intro hpair c rt h
    rw [List.pairwise_cons] at hpair
    obtain ⟨hbelow, hpcs⟩ := hpair
    rw [resolveFrom] at h
    split at h
    · rename_i rt0 hrt0
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨List.mem_cons_self .., hrt0, ?_⟩
      intro c' hc' hlt
      rcases List.mem_cons.mp hc' with rfl | hc'
      · exact absurd hlt (Nat.lt_irrefl _)
      · have h1 : c0.rank < c'.rank := hbelow c' hc'
        have h2 : c'.rank < c0.rank := hlt
        omega
    · rename_i hrt0
      obtain ⟨hmem, hlook, hsmall⟩ := ih hpcs c rt h
      exact ⟨List.mem_cons_of_mem _ hmem, hlook, fun c' hc' hlt => by
        rcases List.mem_cons.mp hc' with rfl | hc'
        · exact hrt0
        · exact hsmall c' hc' hlt⟩

/-- **(e) it is a pair that IS configured**: `resolve` answers only a route the registry holds, at the class it names. -/
theorem resolve_configured (r : Registry) (c : Class) (l : Level) (c' : Class) (rt : Route)
    (h : r.resolve c l = some (c', rt)) : (c', l, rt) ∈ r := by
  have hs := resolveFrom_finds r l c.atOrAbove (Class.atOrAbove_pairwise c) c' rt h
  exact lookup_sound r c' l rt hs.2.1

/-- **(e) it returns a class at or above the one asked for**: `resolve` never goes DOWN the ladder. -/
theorem resolve_atOrAbove (r : Registry) (c : Class) (l : Level) (c' : Class) (rt : Route)
    (h : r.resolve c l = some (c', rt)) : c ≤ c' := by
  have hs := resolveFrom_finds r l c.atOrAbove (Class.atOrAbove_pairwise c) c' rt h
  exact (Class.atOrAbove_mem c c').mp hs.1

/-- **(e) it is the SMALLEST such class**: every class at or above `c` and below the one returned is unconfigured at `l`. -/
theorem resolve_smallest (r : Registry) (c : Class) (l : Level) (c' : Class) (rt : Route)
    (h : r.resolve c l = some (c', rt)) : ∀ c'', c ≤ c'' → c'' < c' → r.lookup c'' l = none := by
  have hs := resolveFrom_finds r l c.atOrAbove (Class.atOrAbove_pairwise c) c' rt h
  intro c'' hle hlt
  exact hs.2.2 c'' ((Class.atOrAbove_mem c c'').mpr hle) hlt

/-- **(e) it is `none` exactly when no class at or above `c` has the level**: nothing is lost and nothing is invented. -/
theorem resolve_none (r : Registry) (c : Class) (l : Level) :
    r.resolve c l = none ↔ ∀ c', c ≤ c' → r.lookup c' l = none := by
  rw [Registry.resolve, resolveFrom_none]
  constructor
  · intro h c' hle
    exact h c' ((Class.atOrAbove_mem c c').mpr hle)
  · intro h c' hc'
    exact h c' ((Class.atOrAbove_mem c c').mp hc')

/-- **(e) a configured pair comes back unchanged**: if the registry configures `(c, l)` then `resolve` answers `(c, l)`'s own
route, not a stronger class's. -/
theorem resolve_self (r : Registry) (c : Class) (l : Level) (rt : Route) (h : r.lookup c l = some rt) :
    r.resolve c l = some (c, rt) := by
  rw [Registry.resolve, Class.atOrAbove_eq_cons c, resolveFrom, h]

/-! ## The decision: what is asked, what is answered, what is decided -/

/-- **Where a field's value came from**: the queued item's explicit value, the router's judgement, or the configured default. -/
inductive Source where
  /-- The queued item named it: `Explicit`. -/
  | item
  /-- The judgement named it: `argmaxUp` over the question's probabilities. -/
  | router
  /-- No explicit value and no usable judgement: the configured default, tagged as such. -/
  | default
  deriving Repr, DecidableEq

/-- **What the queued item says itself**: an explicit class, an explicit level, or neither, each field independent. -/
structure Explicit where
  /-- An explicit model class (`class` on the item). -/
  «class» : Option Class := none
  /-- An explicit reasoning level (`reasoning` on the item). -/
  level : Option Level := none
  deriving Repr, DecidableEq

/-- **What the judge answered to the two questions**: one probability per option in permille naturals (the Judge port's
scale, decision 0026), `classP` in the order of `Class.all` and `levelP` in the order of `Level.all`. `none` is a judgement
that FAILED — an ERROR and never an answer. A list that is not exactly one probability per option is a failed judgement too
(`Answers.classIndex`, `Answers.levelIndex`): it is never truncated and never padded. -/
structure Answers where
  /-- The `class` question's probabilities, or `none` when the call failed. -/
  classP : Option (List Nat) := none
  /-- The `reasoning` question's probabilities, or `none` when the call failed. -/
  levelP : Option (List Nat) := none
  deriving Repr, DecidableEq

/-- **What this host is configured to fall back on**: a class and a level. Configuration, so a `Config` is a parameter of
every definition and theorem here, and this spec names no default of its own. -/
structure Config where
  /-- The class a failed judgement falls back on. -/
  defaultClass : Class
  /-- The level a failed judgement falls back on. -/
  defaultLevel : Level
  deriving Repr, DecidableEq

/-- **The router's decision**: the class, the level, and where each came from. -/
structure Decision where
  /-- The chosen model class. -/
  «class» : Class
  /-- The chosen reasoning level. -/
  level : Level
  /-- Where the class came from. -/
  classSource : Source
  /-- Where the level came from. -/
  levelSource : Source
  deriving Repr, DecidableEq

/-! ## `argmaxUp`: which option the probabilities name -/

/-- **The index of a largest probability**, on a probability list `ps` in the order of its options; ties go to the HIGHER
index (under-powering wastes a whole run, over-powering costs dollars), and the empty list is `none`. Total: every list is
answered or is the empty one. -/
def argmaxUp : List Nat → Option Nat
  | [] => none
  | p :: ps =>
    match argmaxUp ps with
    | none => some 0
    | some i => if p ≤ ps.getD i 0 then some (i + 1) else some 0

/-- The empty list has no index: nothing to name. -/
theorem argmaxUp_nil : argmaxUp [] = none := rfl

/-- A list whose tail has no index names its head. -/
theorem argmaxUp_cons_none {p : Nat} {ps : List Nat} (h : argmaxUp ps = none) :
    argmaxUp (p :: ps) = some 0 := by simp only [argmaxUp, h]

/-- A list whose tail names index `i` names `i + 1` when the head is no larger, and its head otherwise. -/
theorem argmaxUp_cons_some {p : Nat} {ps : List Nat} {i : Nat} (h : argmaxUp ps = some i) :
    argmaxUp (p :: ps) = if p ≤ ps.getD i 0 then some (i + 1) else some 0 := by simp only [argmaxUp, h]

/-- **Every non-empty list has an index**: `argmaxUp` never answers `none` for a list with a member. -/
theorem argmaxUp_isSome : ∀ ps : List Nat, ps ≠ [] → ∃ i, argmaxUp ps = some i
  | [], h => absurd rfl h
  | p :: ps, _ => by
    cases h : argmaxUp ps with
    | none => exact ⟨0, argmaxUp_cons_none h⟩
    | some i =>
      rw [argmaxUp_cons_some h]
      split
      · exact ⟨i + 1, rfl⟩
      · exact ⟨0, rfl⟩

/-- **(d) `none` exactly on the empty list**: a judgement's list that has a member always names an option. -/
theorem argmaxUp_none_iff (ps : List Nat) : argmaxUp ps = none ↔ ps = [] := by
  constructor
  · intro h
    cases ps with
    | nil => rfl
    | cons p ps =>
      obtain ⟨i, hi⟩ := argmaxUp_isSome (p :: ps) (by simp)
      rw [h] at hi
      exact absurd hi.symm (by simp)
  · intro h; subst h; rfl

/-- An index that the list carries is inside it. -/
theorem getElem?_lt {ps : List Nat} {i : Nat} {p : Nat} (h : ps[i]? = some p) : i < ps.length := by
  rcases Nat.lt_or_ge i ps.length with h' | h'
  · exact h'
  · rw [List.getElem?_eq_none_iff.mpr h'] at h
    exact absurd h (by simp)

/-- `getD` at a position the list carries is that position's element (the zero is never read). -/
theorem getD_of_getElem? {ps : List Nat} {i : Nat} {p : Nat} (h : ps[i]? = some p) : ps.getD i 0 = p := by
  rw [List.getD_eq_getElem?_getD, h]; rfl

/-- **The index and the element `argmaxUp` names, in full**: the index is inside the list, the element at it is the largest of
the list, and every index after it holds a strictly smaller element (`argmaxUp_highest` states the tie rule alone). -/
theorem argmaxUp_spec : ∀ (ps : List Nat) (i : Nat), argmaxUp ps = some i →
    i < ps.length ∧ ∃ p, ps[i]? = some p ∧ (∀ q ∈ ps, q ≤ p) ∧ ∀ j q, i < j → ps[j]? = some q → q < p
  | [], i, h => by
    rw [argmaxUp_nil] at h
    exact absurd h (by simp)
  | p :: ps, i, h => by
    cases h' : argmaxUp ps with
    | none =>
      have hps : ps = [] := (argmaxUp_none_iff ps).mp h'
      subst hps
      rw [argmaxUp_cons_none (p := p) h'] at h
      have hi : i = 0 := by rw [Option.some.injEq] at h; exact h.symm
      subst hi
      refine ⟨by simp, p, by simp, ?_, ?_⟩
      · intro q hq
        rw [List.mem_singleton] at hq
        subst hq; exact Nat.le_refl q
      · intro j q hj hq
        cases j with
        | zero => omega
        | succ j' => simp at hq
    | some i' =>
      obtain ⟨hlen, p', hp', hmax, hgt⟩ := argmaxUp_spec ps i' h'
      rw [argmaxUp_cons_some h'] at h
      rw [getD_of_getElem? hp'] at h
      split at h
      · rename_i hle
        have hi : i = i' + 1 := by rw [Option.some.injEq] at h; exact h.symm
        subst hi
        refine ⟨by simp; omega, p', by rw [List.getElem?_cons_succ]; exact hp', ?_, ?_⟩
        · intro q hq
          rcases List.mem_cons.mp hq with rfl | hq
          · exact hle
          · exact hmax q hq
        · intro j q hj hq
          cases j with
          | zero => omega
          | succ j' =>
            rw [List.getElem?_cons_succ] at hq
            exact hgt j' q (by omega) hq
      · rename_i hle
        have hi : i = 0 := by rw [Option.some.injEq] at h; exact h.symm
        subst hi
        refine ⟨by simp, p, by simp, ?_, ?_⟩
        · intro q hq
          rcases List.mem_cons.mp hq with heq | hq
          · rw [heq]; exact Nat.le_refl p
          · have := hmax q hq; omega
        · intro j q hj hq
          cases j with
          | zero => omega
          | succ j' =>
            rw [List.getElem?_cons_succ] at hq
            have hm := hmax q (by rw [List.mem_iff_getElem?]; exact ⟨j', hq⟩)
            omega

/-- **(d) the index of a maximal element**: `argmaxUp` names a position inside the list whose probability is at least every
other probability of the list — it never names an option the judge did not prefer. -/
theorem argmaxUp_isMax (ps : List Nat) (i : Nat) (h : argmaxUp ps = some i) :
    i < ps.length ∧ ∃ p, ps[i]? = some p ∧ ∀ q ∈ ps, q ≤ p := by
  obtain ⟨h1, p, hp, hmax, _⟩ := argmaxUp_spec ps i h
  exact ⟨h1, p, hp, hmax⟩

/-- **(d) among equal maxima, the HIGHEST index**: every index after the one `argmaxUp` names holds a strictly smaller
probability, so a tie never goes to the lower option (under-powering wastes a whole run). -/
theorem argmaxUp_highest (ps : List Nat) (i : Nat) (h : argmaxUp ps = some i) (j : Nat) (q : Nat)
    (hij : i < j) (hq : ps[j]? = some q) : ∃ p, ps[i]? = some p ∧ q < p := by
  obtain ⟨_, p0, hp0, _, hgt⟩ := argmaxUp_spec ps i h
  exact ⟨p0, hp0, hgt j q hij hq⟩

/-! ## The truth table: `decide` -/

/-- **The class option a `class` answer names**: the index `argmaxUp` picks, or `none` when the call failed or the list is
not exactly one probability per option (`Class.all_length`). A list of the wrong length is a FAILED judgement: never
truncated, never padded. -/
def Answers.classIndex (a : Answers) : Option Nat :=
  match a.classP with
  | none => none
  | some ps => if ps.length = Class.all.length then argmaxUp ps else none

/-- **The level option a `reasoning` answer names**: the index `argmaxUp` picks, or `none` when the call failed or the list is
not exactly one probability per option (`Level.all_length`). A list of the wrong length is a FAILED judgement: never
truncated, never padded. -/
def Answers.levelIndex (a : Answers) : Option Nat :=
  match a.levelP with
  | none => none
  | some ps => if ps.length = Level.all.length then argmaxUp ps else none

/-- **A `class` judgement is well formed**: an answer carrying exactly one probability per option. -/
def Answers.classWellFormed (a : Answers) : Prop :=
  ∃ ps, a.classP = some ps ∧ ps.length = Class.all.length

/-- **A `reasoning` judgement is well formed**: an answer carrying exactly one probability per option. -/
def Answers.levelWellFormed (a : Answers) : Prop :=
  ∃ ps, a.levelP = some ps ∧ ps.length = Level.all.length

/-- **What a `class` answer carrying a list names**: `argmaxUp` of that list when it holds one probability per option, and
`none` otherwise — a list of another length is not read at all (the failed call's own branch is `Answers.classIndex`'s
`none`). -/
theorem Answers.classIndex_eq (a : Answers) (ps : List Nat) (h : a.classP = some ps) :
    a.classIndex = if ps.length = Class.all.length then argmaxUp ps else none := by
  simp [Answers.classIndex, h]

/-- **What a `reasoning` answer carrying a list names**: `argmaxUp` of that list when it holds one probability per option, and
`none` otherwise — a list of another length is not read at all (the failed call's own branch is `Answers.levelIndex`'s
`none`). -/
theorem Answers.levelIndex_eq (a : Answers) (ps : List Nat) (h : a.levelP = some ps) :
    a.levelIndex = if ps.length = Level.all.length then argmaxUp ps else none := by
  simp [Answers.levelIndex, h]

/-- **The class, and where it came from**, per field: an explicit class wins; else the judgement's option when the judgement
was usable; else the configured default, tagged `default`. -/
def decideClass (cfg : Config) (e : Explicit) (a : Answers) : Class × Source :=
  match e.class with
  | some c => (c, .item)
  | none =>
    match a.classIndex with
    | some i => (Class.ofRank i, .router)
    | none => (cfg.defaultClass, .default)

/-- **The level, and where it came from**, per field, by the same table as the class. -/
def decideLevel (cfg : Config) (e : Explicit) (a : Answers) : Level × Source :=
  match e.level with
  | some l => (l, .item)
  | none =>
    match a.levelIndex with
    | some i => (Level.ofRank i, .router)
    | none => (cfg.defaultLevel, .default)

/-- **THE TRUTH TABLE**: `decide` answers the class, the level, and each field's source, from the item's explicit values, the
judge's answers and the host's configuration alone. Total, pure, and a function of typed data: no prose, no heuristic. -/
def decide (cfg : Config) (e : Explicit) (a : Answers) : Decision where
  «class» := (decideClass cfg e a).1
  level := (decideLevel cfg e a).1
  classSource := (decideClass cfg e a).2
  levelSource := (decideLevel cfg e a).2

/-- **`plan`**: the route and the class that serves the decided pair, through the registry. `none` when the registry
configures no class at or above the decided one for that level: what to do then is the caller's policy, not this spec's. -/
def plan (r : Registry) (d : Decision) : Option (Class × Route) :=
  r.resolve d.class d.level

/-! ### (a) An explicit value is never overridden -/

/-- **(a) An explicit class is never overridden**, whatever the judge answered and whatever the configuration is: the class
the item names is the class, and its source is `item`. -/
theorem decide_explicit_class (cfg : Config) (e : Explicit) (a : Answers) (c : Class)
    (h : e.class = some c) :
    (decide cfg e a).class = c ∧ (decide cfg e a).classSource = .item := by
  simp [decide, decideClass, h]

/-- **(a) An explicit level is never overridden**, whatever the judge answered: the level the item names is the level, and its
source is `item`. -/
theorem decide_explicit_level (cfg : Config) (e : Explicit) (a : Answers) (l : Level)
    (h : e.level = some l) :
    (decide cfg e a).level = l ∧ (decide cfg e a).levelSource = .item := by
  simp [decide, decideLevel, h]

/-- **(a) An explicit class never decides the level**: with an explicit class and a usable `reasoning` judgement, the class is
the item's and the level is the judge's — one field's explicit value never decides the other (the mirror statement is in
`decide_explicit_level_only`). -/
theorem decide_explicit_class_only (cfg : Config) (e : Explicit) (a : Answers) (c : Class)
    (hc : e.class = some c) (hl : e.level = none) (i : Nat) (hi : a.levelIndex = some i) :
    (decide cfg e a).class = c ∧ (decide cfg e a).level = Level.ofRank i ∧
      (decide cfg e a).levelSource = .router := by
  refine ⟨(decide_explicit_class cfg e a c hc).1, ?_, ?_⟩
  · simp [decide, decideLevel, hl, hi]
  · simp [decide, decideLevel, hl, hi]

/-- **(a) An explicit level never decides the class**: the mirror of `decide_explicit_class_only`, so the independence holds in
both directions and no field's explicit value can decide the other. -/
theorem decide_explicit_level_only (cfg : Config) (e : Explicit) (a : Answers) (l : Level)
    (hl : e.level = some l) (hc : e.class = none) (i : Nat) (hi : a.classIndex = some i) :
    (decide cfg e a).level = l ∧ (decide cfg e a).class = Class.ofRank i ∧
      (decide cfg e a).classSource = .router := by
  refine ⟨(decide_explicit_level cfg e a l hl).1, ?_, ?_⟩
  · simp [decide, decideClass, hc, hi]
  · simp [decide, decideClass, hc, hi]

/-! ### (b) A failed judgement gives the configured default, tagged as such -/

/-- **(b) A failed `class` judgement is the configured default**, with source `default` — never `router`, whatever the
configuration is (the level's mirror is `decide_level_failed`). -/
theorem decide_class_failed (cfg : Config) (e : Explicit) (a : Answers)
    (he : e.class = none) (ha : a.classP = none) :
    (decide cfg e a).class = cfg.defaultClass ∧ (decide cfg e a).classSource = .default := by
  simp [decide, decideClass, Answers.classIndex, he, ha]

/-- **(b) A failed `reasoning` judgement is the configured default**, with source `default` — never `router`, whatever the
configuration and the item are. -/
theorem decide_level_failed (cfg : Config) (e : Explicit) (a : Answers)
    (he : e.level = none) (ha : a.levelP = none) :
    (decide cfg e a).level = cfg.defaultLevel ∧ (decide cfg e a).levelSource = .default := by
  simp [decide, decideLevel, Answers.levelIndex, he, ha]

/-- **(b) A MALFORMED `class` answer is a failed judgement**: a list that is not one probability per option gives the
configured default and source `default` — it is never truncated, never padded, never read as a shorter answer. -/
theorem decide_class_malformed (cfg : Config) (e : Explicit) (a : Answers) (ps : List Nat)
    (he : e.class = none) (ha : a.classP = some ps) (hlen : ps.length ≠ Class.all.length) :
    (decide cfg e a).class = cfg.defaultClass ∧ (decide cfg e a).classSource = .default := by
  simp [decide, decideClass, Answers.classIndex, he, ha, hlen]

/-- **(b) A MALFORMED `reasoning` answer is a failed judgement**: the configured default and source `default`. -/
theorem decide_level_malformed (cfg : Config) (e : Explicit) (a : Answers) (ps : List Nat)
    (he : e.level = none) (ha : a.levelP = some ps) (hlen : ps.length ≠ Level.all.length) :
    (decide cfg e a).level = cfg.defaultLevel ∧ (decide cfg e a).levelSource = .default := by
  simp [decide, decideLevel, Answers.levelIndex, he, ha, hlen]

/-! ### (c) A usable judgement is the `argmaxUp` option, tagged `router` -/

/-- **(c) A well-formed `class` judgement decides the class**: with no explicit value, the class is the option `argmaxUp` names
and its source is `router`. -/
theorem decide_class_router (cfg : Config) (e : Explicit) (a : Answers) (ps : List Nat) (i : Nat)
    (he : e.class = none) (ha : a.classP = some ps) (hlen : ps.length = Class.all.length)
    (hi : argmaxUp ps = some i) :
    (decide cfg e a).class = Class.ofRank i ∧ (decide cfg e a).classSource = .router := by
  simp [decide, decideClass, Answers.classIndex, he, ha, hlen, hi]

/-- **(c) A well-formed `reasoning` judgement decides the level**: with no explicit value, the level is the option `argmaxUp`
names and its source is `router`. -/
theorem decide_level_router (cfg : Config) (e : Explicit) (a : Answers) (ps : List Nat) (i : Nat)
    (he : e.level = none) (ha : a.levelP = some ps) (hlen : ps.length = Level.all.length)
    (hi : argmaxUp ps = some i) :
    (decide cfg e a).level = Level.ofRank i ∧ (decide cfg e a).levelSource = .router := by
  simp [decide, decideLevel, Answers.levelIndex, he, ha, hlen, hi]

/-- **The index a `class` answer names, when it names one, is inside the ladder**: what makes `ofRank` an option of `all`. -/
theorem classIndex_lt (a : Answers) (i : Nat) (h : a.classIndex = some i) : i < Class.all.length := by
  cases hp : a.classP with
  | none => rw [Answers.classIndex, hp] at h; exact absurd h (by simp)
  | some ps =>
    rw [Answers.classIndex_eq a ps hp] at h
    split at h
    · rename_i hlen
      have := (argmaxUp_isMax ps i h).1
      omega
    · exact absurd h (by simp)

/-- **The index a `reasoning` answer names, when it names one, is inside the ladder**: what makes `ofRank` an option of `all`. -/
theorem levelIndex_lt (a : Answers) (i : Nat) (h : a.levelIndex = some i) : i < Level.all.length := by
  cases hp : a.levelP with
  | none => rw [Answers.levelIndex, hp] at h; exact absurd h (by simp)
  | some ps =>
    rw [Answers.levelIndex_eq a ps hp] at h
    split at h
    · rename_i hlen
      have := (argmaxUp_isMax ps i h).1
      omega
    · exact absurd h (by simp)

/-- **(c) The judgement's option is an option of the question**: a usable answer only ever decides a class the judge was
offered (`Class.mem_all`), never one outside the ladder. -/
theorem decide_class_mem (cfg : Config) (e : Explicit) (a : Answers) (i : Nat)
    (he : e.class = none) (hi : a.classIndex = some i) :
    (decide cfg e a).class ∈ Class.all := by
  have hlt := classIndex_lt a i hi
  simp only [decide, decideClass, he, hi]
  exact Class.ofRank_mem_all i hlt

/-- **(c) The judgement's option is an option of the question**, for the level. -/
theorem decide_level_mem (cfg : Config) (e : Explicit) (a : Answers) (i : Nat)
    (he : e.level = none) (hi : a.levelIndex = some i) :
    (decide cfg e a).level ∈ Level.all := by
  have hlt := levelIndex_lt a i hi
  simp only [decide, decideLevel, he, hi]
  exact Level.ofRank_mem_all i hlt

/-! ### (f) `decide` raises nothing by itself on failure -/

/-- **(f) A failed judgement is never an escalation**: when a field has no explicit value and its judgement gave no option,
the decided class (resp. level) is at or below the configured default — never above it. `classIndex`/`levelIndex` being
`none` is exactly a failed call (`decide_class_failed`) or a list that is not one probability per option
(`decide_class_malformed`); the two fields are stated apart because a failure in one says nothing about the other.
`decide` itself has no error path to raise from: it is one total function of typed data (`decide_mem_all`). -/
theorem decide_failed_le (cfg : Config) (e : Explicit) (a : Answers) :
    (e.class = none → a.classIndex = none → (decide cfg e a).class ≤ cfg.defaultClass) ∧
      (e.level = none → a.levelIndex = none → (decide cfg e a).level ≤ cfg.defaultLevel) := by
  constructor
  · intro hc hac
    simp only [decide, decideClass, hc, hac]
    exact Nat.le_refl _
  · intro hl hal
    simp only [decide, decideLevel, hl, hal]
    exact Nat.le_refl _

/-- **`decide` answers nothing but an option of the ladder** (totality's other half, which (f) relies on): every field of every
decision is a class or a level the ladders hold, whatever the item, the answers and the configuration are — there is no fourth
class, no error path and no invented option. -/
theorem decide_mem_all (cfg : Config) (e : Explicit) (a : Answers) :
    (decide cfg e a).class ∈ Class.all ∧ (decide cfg e a).level ∈ Level.all := by
  constructor
  · unfold decide decideClass
    cases e.class with
    | some c => exact Class.mem_all c
    | none =>
      cases hi : a.classIndex with
      | some i => exact Class.ofRank_mem_all i (classIndex_lt a i hi)
      | none => exact Class.mem_all _
  · unfold decide decideLevel
    cases e.level with
    | some l => exact Level.mem_all l
    | none =>
      cases hi : a.levelIndex with
      | some i => exact Level.ofRank_mem_all i (levelIndex_lt a i hi)
      | none => exact Level.mem_all _

/-! ### Non-vacuity: concrete data that meets every hypothesis

A conditional theorem whose hypothesis cannot hold is not a theorem, and the prover will not say so. Each theorem above with a
hypothesis is met here by concrete data: a registry that serves some pairs and not others (including one with NO `(fast, high)`
entry, the measured case), an answer that failed, an answer of the wrong length, a well-formed answer, and an item that names
one field explicitly. The routes' strings are registry data and stand for whatever the host's registry spells; this spec never
reads them. -/

/-- One route, as a registry spells it (registry data, not a model id this spec knows). -/
def wRouteFast : Route := ⟨"r1", none⟩
/-- Another route. -/
def wRouteEveryday : Route := ⟨"r2", none⟩
/-- The route the registry serves for `(everyday, high)`; its reasoning parameter is an opaque string too. -/
def wRouteEverydayHigh : Route := ⟨"r3", some "high"⟩

/-- The route the registry serves for `(frontier, none)`. -/
def wRouteFrontier : Route := ⟨"r4", none⟩

/-- **A registry with NO `(fast, high)` entry** (and none for `(frontier, high)` either): the measured combination.
`resolve fast high` must walk UP to `everyday`, which is what `witness_resolve_up` proves. -/
def wRegistry : Registry :=
  [(.fast, .none, wRouteFast), (.everyday, .none, wRouteEveryday), (.everyday, .high, wRouteEverydayHigh),
   (.frontier, .none, wRouteFrontier)]

/-- A configuration: the fallback a failed judgement gets. Configuration is data, so the witness picks one. -/
def wConfig : Config := ⟨.everyday, .normal⟩

/-- An item that names BOTH fields explicitly. -/
def wExplicitBoth : Explicit := ⟨some .frontier, some .high⟩

/-- An item that names only the class. -/
def wExplicitClassOnly : Explicit := ⟨some .fast, none⟩

/-- An item that names nothing: both fields are the router's to decide. -/
def wExplicitNone : Explicit := ⟨none, none⟩

/-- A well-formed answer: three class probabilities and four level probabilities, in the order of `Class.all`/`Level.all`. -/
def wAnswers : Answers := ⟨some [10, 100, 900], some [5, 10, 15, 970]⟩

/-- An answer whose two judgements both FAILED (the Judge port's ERROR, decision 0026). -/
def wFailed : Answers := ⟨none, none⟩

/-- An answer whose class list is one short and whose level list is one long: not one probability per option. -/
def wMalformed : Answers := ⟨some [10, 900], some [5, 10, 15, 100, 870]⟩

/-- **The `(fast, high)` pair has no route here**: the witness registry's lookup for it is `none`, which is what the upward
resolution in `witness_resolve_up` answers from — the pair's absence is also stated in `witness_lookup_none`. -/
theorem witness_no_fast_high : wRegistry.lookup .fast .high = none := by decide

/-- **`resolve` walks UP the ladder**: with no `(fast, high)` entry, `resolve fast high` answers the `everyday` route, the only
class at or above `fast` that this registry configures with `high` — the measured class/level contradiction, handled as data. -/
theorem witness_resolve_up : wRegistry.resolve .fast .high = some (.everyday, wRouteEverydayHigh) := by decide

/-- **`lookup_sound`'s hypothesis is met**: the registry does answer a pair, and that entry is its own. -/
theorem witness_lookup_sound :
    wRegistry.lookup .everyday .high = some wRouteEverydayHigh ∧
      (.everyday, .high, wRouteEverydayHigh) ∈ wRegistry := by decide

/-- **`lookup_none`'s unconfigured side is met**: a pair the registry does not hold has no route. -/
theorem witness_lookup_none : wRegistry.lookup .frontier .high = none ∧ ∀ rt, (.frontier, .high, rt) ∉ wRegistry := by
  refine ⟨by decide, ?_⟩
  intro rt h
  simp [wRegistry] at h

/-- **`resolve_self`'s hypothesis is met**: a configured pair, answered unchanged. -/
theorem witness_resolve_self : wRegistry.resolve .everyday .high = some (.everyday, wRouteEverydayHigh) := by decide

/-- **`resolve_none`'s `none` side is met**: the witness registry configures no class at or above `frontier` with `high`, so
`resolve frontier high` is `none`. -/
theorem witness_resolve_none : wRegistry.resolve .frontier .high = none := by decide

/-- **`argmaxUp` on the empty list, on a strict maximum and on a tie**: `none` on `[]`, index 1 for `[1, 5, 3]`, and a tie among
maxima goes to the HIGHER index (`[5, 1, 5]` names 2, `[4, 4]` names 1). -/
theorem witness_argmaxUp :
    argmaxUp [] = none ∧ argmaxUp [1, 5, 3] = some 1 ∧ argmaxUp [5, 1, 5] = some 2 ∧ argmaxUp [4, 4] = some 1 := by
  decide

/-- **`argmaxUp_spec`'s hypothesis is met**: the list `[2, 9, 9, 1]` names index 2, which is inside the list, holds its largest
element (9) — every member is at most 9 — and the one index after it holds a strictly smaller element. -/
theorem witness_argmaxUp_spec :
    argmaxUp [2, 9, 9, 1] = some 2 ∧ ([2, 9, 9, 1] : List Nat)[2]? = some 9 ∧
      (∀ q ∈ ([2, 9, 9, 1] : List Nat), q ≤ 9) ∧ ([2, 9, 9, 1] : List Nat)[3]? = some 1 ∧ (1 : Nat) < 9 := by
  decide

/-- **`argmaxUp_isSome`'s hypothesis is met** by the one-element list `[7]`, which is not `[]`. -/
theorem witness_argmaxUp_isSome : argmaxUp [7] = some 0 ∧ argmaxUp [7] ≠ none := by decide

/-- **`ofRank_mem_all`'s hypothesis is met**: position 2 of the class ladder is `frontier` and position 3 of the level ladder is
`high`, both inside their ladder and both an option of `all`. -/
theorem witness_ofRank_mem :
    Class.ofRank 2 = .frontier ∧ Class.ofRank 2 ∈ Class.all ∧
      Level.ofRank 3 = .high ∧ Level.ofRank 3 ∈ Level.all := by decide

/-- **(a) an explicit field is never overridden, shown**: an item naming both fields keeps them both, with source `item`, even
though the judge answered `frontier`/`high` here and could have answered anything. -/
theorem witness_explicit :
    (decide wConfig wExplicitBoth wAnswers).class = .frontier ∧
      (decide wConfig wExplicitBoth wAnswers).classSource = .item ∧
      (decide wConfig wExplicitBoth wAnswers).level = .high ∧
      (decide wConfig wExplicitBoth wAnswers).levelSource = .item := by
  decide

/-- **(a) the fields are independent, shown**: an item naming only `fast` keeps `fast` from the item and takes the level from
the judge's answer (`high`, index 3), with source `router`. -/
theorem witness_explicit_class_only :
    (decide wConfig wExplicitClassOnly wAnswers).class = .fast ∧
      (decide wConfig wExplicitClassOnly wAnswers).classSource = .item ∧
      (decide wConfig wExplicitClassOnly wAnswers).level = .high ∧
      (decide wConfig wExplicitClassOnly wAnswers).levelSource = .router := by
  decide

/-- **(b) a failed judgement is the configured default, shown**: nothing explicit, both calls failed, so the fields are the
configuration's and their source is `default` — never `router`. -/
theorem witness_failed :
    (decide wConfig wExplicitNone wFailed).class = .everyday ∧
      (decide wConfig wExplicitNone wFailed).classSource = .default ∧
      (decide wConfig wExplicitNone wFailed).level = .normal ∧
      (decide wConfig wExplicitNone wFailed).levelSource = .default := by
  decide

/-- **(b) a malformed judgement is a failed one, shown**: a class list of two and a level list of five are not truncated and not
padded — they give the configured default, source `default`. -/
theorem witness_malformed :
    (decide wConfig wExplicitNone wMalformed).class = .everyday ∧
      (decide wConfig wExplicitNone wMalformed).classSource = .default ∧
      (decide wConfig wExplicitNone wMalformed).level = .normal ∧
      (decide wConfig wExplicitNone wMalformed).levelSource = .default := by
  decide

/-- **(c) a usable judgement is the `argmaxUp` option, shown**: no explicit value, well-formed answers, so the class is
`frontier` (the largest probability, index 2) and the level is `high` (index 3), both with source `router`. -/
theorem witness_router :
    (decide wConfig wExplicitNone wAnswers).class = .frontier ∧
      (decide wConfig wExplicitNone wAnswers).classSource = .router ∧
      (decide wConfig wExplicitNone wAnswers).level = .high ∧
      (decide wConfig wExplicitNone wAnswers).levelSource = .router := by
  decide

/-- **(f) a failed judgement is never above the default, shown**: the two witnesses' decisions sit AT the configuration's
fallback, so nothing was escalated by a failure. -/
theorem witness_failed_notAbove :
    ¬ wConfig.defaultClass < (decide wConfig wExplicitNone wFailed).class ∧
      ¬ wConfig.defaultLevel < (decide wConfig wExplicitNone wFailed).level := by
  decide

/-- **`plan` at a pair the registry serves**: the witness registry has a `(frontier, none)` entry, so a decision for
`frontier`/`none` plans a route; at `(fast, high)` it plans the `everyday` route the registry does have. -/
theorem witness_plan :
    (plan wRegistry ⟨.frontier, .none, .router, .router⟩).map (fun p => p.1) = some .frontier ∧
      (plan wRegistry ⟨.fast, .high, .router, .router⟩).map (fun p => p.1) = some .everyday := by
  decide

/-- **`lookup_isSome`'s hypothesis is met**: `(.everyday, .high, wRouteEverydayHigh)` is in `wRegistry`, so `lookup` is `some`. -/
theorem witness_lookup_isSome :
    (.everyday, .high, wRouteEverydayHigh) ∈ wRegistry ∧
      ∃ rt', wRegistry.lookup .everyday .high = some rt' := by
  refine ⟨by decide, wRouteEverydayHigh, by decide⟩

/-- **`resolveFrom_finds`'s hypotheses are met**: `Class.fast.atOrAbove` is pairwise ascending, and `resolveFrom` finds `.everyday`. -/
theorem witness_resolveFrom_finds :
    Class.fast.atOrAbove.Pairwise (· < ·) ∧
      resolveFrom wRegistry .high Class.fast.atOrAbove = some (.everyday, wRouteEverydayHigh) ∧
      (.everyday : Class) ∈ Class.fast.atOrAbove ∧
      wRegistry.lookup .everyday .high = some wRouteEverydayHigh ∧
      (∀ c' ∈ Class.fast.atOrAbove, c' < .everyday → wRegistry.lookup c' .high = none) := by
  have hf := resolveFrom_finds wRegistry .high Class.fast.atOrAbove (Class.atOrAbove_pairwise .fast) .everyday wRouteEverydayHigh (by decide)
  exact ⟨Class.atOrAbove_pairwise .fast, by decide, hf.1, hf.2.1, hf.2.2⟩

/-- **`resolve_configured`, `resolve_atOrAbove`, and `resolve_smallest`'s hypothesis is met**: `wRegistry.resolve .fast .high = some (.everyday, wRouteEverydayHigh)` satisfies membership, `.fast ≤ .everyday`, and minimality. -/
theorem witness_resolve_properties :
    wRegistry.resolve .fast .high = some (.everyday, wRouteEverydayHigh) ∧
      (.everyday, .high, wRouteEverydayHigh) ∈ wRegistry ∧
      Class.fast ≤ Class.everyday ∧
      (∀ c'', Class.fast ≤ c'' → c'' < Class.everyday → wRegistry.lookup c'' .high = none) := by
  refine ⟨witness_resolve_up,
    resolve_configured wRegistry .fast .high .everyday wRouteEverydayHigh witness_resolve_up,
    resolve_atOrAbove wRegistry .fast .high .everyday wRouteEverydayHigh witness_resolve_up,
    resolve_smallest wRegistry .fast .high .everyday wRouteEverydayHigh witness_resolve_up⟩

/-- **`resolve_self`'s hypothesis is met**: `wRegistry.lookup .everyday .high = some wRouteEverydayHigh` and `resolve` returns it unchanged. -/
theorem witness_resolve_self_hyp :
    wRegistry.lookup .everyday .high = some wRouteEverydayHigh ∧
      wRegistry.resolve .everyday .high = some (.everyday, wRouteEverydayHigh) := by
  decide

/-- **`argmaxUp_cons_none` and `argmaxUp_cons_some`'s hypotheses are met**: `argmaxUp [] = none` gives index 0 for `[5]`, and `argmaxUp [5, 3] = some 0` gives index 0 for `[7, 5, 3]` and index 1 for `[2, 5, 3]`. -/
theorem witness_argmaxUp_cons :
    argmaxUp [] = none ∧ argmaxUp [5] = some 0 ∧
      argmaxUp [5, 3] = some 0 ∧ argmaxUp [7, 5, 3] = some 0 ∧ argmaxUp [2, 5, 3] = some 1 := by
  decide

/-- **`getElem?_lt` and `getD_of_getElem?`'s hypothesis is met**: index 2 of `[2, 9, 9, 1]` is `some 9`, `2 < 4`, and `getD` returns 9. -/
theorem witness_getElem?_lt :
    ([2, 9, 9, 1] : List Nat)[2]? = some 9 ∧
      2 < ([2, 9, 9, 1] : List Nat).length ∧
      ([2, 9, 9, 1] : List Nat).getD 2 0 = 9 := by
  decide

/-- **`Answers.classIndex_eq` and `Answers.levelIndex_eq`'s hypotheses are met**: `wAnswers` carries well-formed probability lists, returning indices `2` and `3`. -/
theorem witness_answers_index :
    wAnswers.classP = some [10, 100, 900] ∧ wAnswers.classIndex = some 2 ∧
      wAnswers.levelP = some [5, 10, 15, 970] ∧ wAnswers.levelIndex = some 3 := by
  decide

/-- **`decide_explicit_level_only`'s hypotheses are met**: an item naming only `high` level keeps `high` from the item and takes the class from the judge's answer (`frontier`, index 2), with source `router`. -/
theorem witness_explicit_level_only :
    (⟨none, some .high⟩ : Explicit).level = some .high ∧
      (⟨none, some .high⟩ : Explicit).class = none ∧
      wAnswers.classIndex = some 2 ∧
      (decide wConfig ⟨none, some .high⟩ wAnswers).level = .high ∧
      (decide wConfig ⟨none, some .high⟩ wAnswers).class = .frontier ∧
      (decide wConfig ⟨none, some .high⟩ wAnswers).classSource = .router := by
  decide

/-- **`classIndex_lt` and `levelIndex_lt`'s hypotheses are met**: `wAnswers.classIndex = some 2` with `2 < Class.all.length` and `wAnswers.levelIndex = some 3` with `3 < Level.all.length`. -/
theorem witness_index_lt :
    wAnswers.classIndex = some 2 ∧ 2 < Class.all.length ∧
      wAnswers.levelIndex = some 3 ∧ 3 < Level.all.length := by
  decide

/-- **`decide_class_mem` and `decide_level_mem`'s hypotheses are met**: with no explicit values and usable answers, the decided class and level belong to `Class.all` and `Level.all`. -/
theorem witness_decide_mem :
    wExplicitNone.class = none ∧ wAnswers.classIndex = some 2 ∧
      (decide wConfig wExplicitNone wAnswers).class ∈ Class.all ∧
      wExplicitNone.level = none ∧ wAnswers.levelIndex = some 3 ∧
      (decide wConfig wExplicitNone wAnswers).level ∈ Level.all := by
  decide

end Route
end LungSpec

end
