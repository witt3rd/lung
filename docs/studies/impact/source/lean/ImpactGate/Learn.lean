import ImpactGate.Risk

/-!
# Learning the cut from what humans answer and what happens next

The cut is the first risk rank at which a human decides (see `Risk.lean`). It is kept per
(accountable human, class) and, where a project narrows it, per project. This file
models the record of one such key and how it moves.

Evidence is the human's answers and the outcomes that follow. The state moves slowly
up and fast down:

* up: only on an audit pass, only after `N` consecutive clean outcomes **at the
  frontier** (decisions whose risk rank equals the cut, which a human answered), and
  only by one step, and never above the human's own cap;
* down: one harmful outcome of an autonomous decision lowers the cut by one at once;
  an override, a decay tick, or a new model or definition each reset the streak, and
  the last two also lower the cut by one.

Learning cannot touch the policy (the reserved classes, the money cap, the delegate
rule): `Store.step` carries the policy through unchanged.
-/

namespace Gate

/-- The learned record for one key. -/
structure Learn where
  /-- The first risk rank at which a human decides. -/
  cut : Nat
  /-- The most autonomy the human allows: `cut ≤ cap ≤ 3`. -/
  cap : Nat
  /-- Consecutive clean frontier outcomes since the last change. -/
  streak : Nat
  /-- The cut the key started with: decay lowers the cut toward it and never below. -/
  start : Nat
  deriving DecidableEq, Repr

/-- The invariant of a well-formed record. -/
def Learn.Valid (s : Learn) : Prop := s.cut ≤ s.cap ∧ s.cap ≤ 3

/-- What can happen. -/
inductive Event where
  /-- A decision at risk rank `r`, answered by a human as proposed, ended clean (after its
  observation window). -/
  | clean (r : Nat)
  /-- A decision at risk rank `r` ended harmful, or its acceptance was reverted. -/
  | harmful (r : Nat)
  /-- A human overrode the agent's recommendation. -/
  | override
  /-- A sampled audit of recent decisions found no fault (or the human confirmed a proposed
  raise). The only event that can raise the cut. -/
  | auditPass
  /-- Time passed with no evidence. -/
  | decay
  /-- The model or the class definition behind the judgments was replaced. -/
  | newDefinition
  /-- The human set the most autonomy they allow. -/
  | setCap (n : Nat)
  deriving DecidableEq, Repr

/-- One update. `N` is the number of consecutive clean frontier outcomes a raise needs. -/
def Learn.step (N : Nat) (s : Learn) : Event → Learn
  | .clean r => if r = s.cut then { s with streak := s.streak + 1 } else s
  | .harmful r =>
      if r < s.cut then { s with cut := s.cut - 1, streak := 0 } else { s with streak := 0 }
  | .override => { s with streak := 0 }
  | .auditPass =>
      if N ≤ s.streak ∧ s.cut < s.cap then { s with cut := s.cut + 1, streak := 0 } else s
  | .decay =>
      { s with streak := 0, cut := if s.start < s.cut then s.cut - 1 else s.cut }
  | .newDefinition => { s with streak := 0, cut := s.cut - 1 }
  | .setCap n => { s with cap := min n 3, cut := min s.cut (min n 3) }

/-- Run a list of events, oldest first. -/
def Learn.run (N : Nat) (s : Learn) (es : List Event) : Learn := es.foldl (Learn.step N) s

/-- One for a clean event, none for any other. -/
def Event.cleanUnit : Event → Nat
  | .clean _ => 1
  | _ => 0

/-- The number of clean events in a list. -/
def cleanCount : List Event → Nat
  | [] => 0
  | e :: es => e.cleanUnit + cleanCount es

/-! ## Safety theorems -/

theorem step_valid (N : Nat) (s : Learn) (h : s.Valid) (e : Event) : (s.step N e).Valid := by
  obtain ⟨h1, h2⟩ := h
  cases e with
  | clean r => by_cases hr : r = s.cut <;> simp [Learn.step, Learn.Valid, hr, h1, h2]
  | harmful r =>
      by_cases hr : r < s.cut <;> simp [Learn.step, Learn.Valid, hr, h2] <;> omega
  | override => simp [Learn.step, Learn.Valid, h1, h2]
  | auditPass =>
      by_cases hh : N ≤ s.streak ∧ s.cut < s.cap
      · simp only [Learn.step, hh, and_self, ite_true, Learn.Valid]; omega
      · simp only [Learn.step, hh, ite_false, Learn.Valid]; omega
  | decay =>
      by_cases hs : s.start < s.cut <;> simp [Learn.step, Learn.Valid, hs, h2] <;> omega
  | newDefinition => simp [Learn.step, Learn.Valid, h2]; omega
  | setCap n => simp [Learn.step, Learn.Valid]; omega

/-- **The cut never exceeds the human's cap, and the cap never exceeds the top of the
scale, whatever the sequence of events.** So a floor (rank 4) is reserved after any
history of learning. -/
theorem run_valid (N : Nat) (es : List Event) : ∀ (s : Learn), s.Valid → (s.run N es).Valid := by
  induction es with
  | nil => intro s h; exact h
  | cons e es ih => intro s h; exact ih _ (step_valid N s h e)

/-- **After any history, a floored action is still reserved**: the learned cut can never
make `unbounded` autonomous. -/
theorem floor_survives_learning (p : Policy) (N : Nat) (s : Learn) (es : List Event)
    (a : Action) (h : floorTouched p a = true) :
    verdict (s.run N es).cut (actionRisk p a) = .reserve :=
  floor_touched_reserved p a h _

/-- **One harmful outcome of an autonomous decision lowers the cut at once**, by exactly
one, and resets the streak. -/
theorem harmful_lowers (N : Nat) (s : Learn) (r : Nat) (h : r < s.cut) :
    (s.step N (.harmful r)).cut + 1 = s.cut ∧ (s.step N (.harmful r)).streak = 0 := by
  first | (simp [Learn.step, h]; omega) | simp [Learn.step, h]

/-- After that lowering, a decision at the risk rank that was autonomous one moment ago
(the old frontier minus one) is reserved. -/
theorem harmful_reserves_frontier (N : Nat) (s : Learn) (r : Nat) (h : r < s.cut)
    (k : Risk) (hk : k.rank = s.cut - 1) :
    verdict (s.step N (.harmful r)).cut k = .reserve := by
  have := (harmful_lowers N s r h).1
  unfold verdict; split
  · omega
  · rfl

/-- The only event that can raise the cut is an audit pass, and then by exactly one, after
at least `N` clean frontier outcomes, and only under the cap. -/
theorem raise_only_by_audit (N : Nat) (s : Learn) (e : Event) (h : s.cut < (s.step N e).cut) :
    e = .auditPass ∧ N ≤ s.streak ∧ s.cut < s.cap ∧ (s.step N e).cut = s.cut + 1 := by
  cases e with
  | clean r => by_cases hr : r = s.cut <;> simp [Learn.step, hr] at h
  | harmful r => by_cases hr : r < s.cut <;> simp [Learn.step, hr] at h <;> omega
  | override => simp [Learn.step] at h
  | auditPass =>
      by_cases hh : N ≤ s.streak ∧ s.cut < s.cap
      · simp [Learn.step, hh.1, hh.2]
      · simp only [Learn.step, hh, ite_false] at h; omega
  | decay => by_cases hs : s.start < s.cut <;> simp [Learn.step, hs] at h <;> omega
  | newDefinition => simp only [Learn.step] at h; omega
  | setCap n => simp [Learn.step] at h; omega

/-- A clean outcome away from the frontier changes nothing: lots of easy clean outcomes
cannot earn authority for hard decisions. -/
theorem clean_off_frontier (N : Nat) (s : Learn) (r : Nat) (h : r ≠ s.cut) :
    s.step N (.clean r) = s := by
  simp [Learn.step, h]

/-- Decay never raises the cut. -/
theorem decay_never_raises (N : Nat) (s : Learn) : (s.step N .decay).cut ≤ s.cut := by
  by_cases hs : s.start < s.cut <;> simp [Learn.step, hs]

/-- A new model or definition starts one level lower (and not below zero). -/
theorem new_definition_lowers (N : Nat) (s : Learn) :
    (s.step N .newDefinition).cut = s.cut - 1 ∧ (s.step N .newDefinition).streak = 0 := by
  simp [Learn.step]

/-- The potential `N * cut + streak` grows by at most one per clean event, and never
otherwise. This is the engine of the bound below. -/
theorem potential_step (N : Nat) (s : Learn) (e : Event) :
    N * (s.step N e).cut + (s.step N e).streak ≤
      N * s.cut + s.streak + e.cleanUnit := by
  have m1 : N * (s.cut - 1) ≤ N * s.cut := Nat.mul_le_mul_left N (Nat.sub_le s.cut 1)
  have m2 : ∀ y : Nat, N * min s.cut y ≤ N * s.cut := fun y =>
    Nat.mul_le_mul_left N (Nat.min_le_left s.cut y)
  have m3 : N * (s.cut + 1) = N * s.cut + N := by rw [Nat.mul_add]; omega
  cases e with
  | clean r =>
      by_cases hr : r = s.cut <;> simp [Learn.step, Event.cleanUnit, hr] <;> omega
  | harmful r =>
      by_cases hr : r < s.cut <;> simp [Learn.step, Event.cleanUnit, hr] <;> omega
  | override => simp [Learn.step, Event.cleanUnit]
  | auditPass =>
      by_cases hh : N ≤ s.streak ∧ s.cut < s.cap
      · simp only [Learn.step, hh, and_self, ite_true, Event.cleanUnit]; omega
      · simp only [Learn.step, hh, ite_false, Event.cleanUnit]; omega
  | decay =>
      by_cases hs : s.start < s.cut <;> simp [Learn.step, Event.cleanUnit, hs] <;> omega
  | newDefinition => simp [Learn.step, Event.cleanUnit]; omega
  | setCap n => have := m2 (min n 3); simp [Learn.step, Event.cleanUnit]; omega

theorem potential_run (N : Nat) (es : List Event) : ∀ (s : Learn),
    N * (s.run N es).cut + (s.run N es).streak ≤ N * s.cut + s.streak + cleanCount es := by
  induction es with
  | nil => intro s; simp [Learn.run, cleanCount]
  | cons e es ih =>
    intro s
    have h1 := potential_step N s e
    have h2 := ih (s.step N e)
    have h3 : s.run N (e :: es) = (s.step N e).run N es := rfl
    rw [h3]
    simp only [cleanCount]
    omega

/-- **The ceiling after `k` clean outcomes is bounded by the rule.** From a record with
streak `z`, after any history with `k` clean events, `N` times the cut is at most `N`
times the start plus `z + k`: the cut rises at most one step per `N` clean outcomes. -/
theorem cut_bound_mul (N : Nat) (es : List Event) (s : Learn) :
    N * (s.run N es).cut ≤ N * s.cut + s.streak + cleanCount es := by
  have := potential_run N es s
  omega

/-- The same bound as a division: the cut rises by at most `(streak + k) / N`. -/
theorem cut_bound (N : Nat) (hN : 0 < N) (es : List Event) (s : Learn) :
    (s.run N es).cut ≤ s.cut + (s.streak + cleanCount es) / N := by
  have hb := cut_bound_mul N es s
  refine Nat.le_of_not_lt (fun hcon => ?_)
  have hge : s.cut + (s.streak + cleanCount es) / N + 1 ≤ (s.run N es).cut := by omega
  have hm := Nat.mul_le_mul_left N hge
  have hd := Nat.div_add_mod (s.streak + cleanCount es) N
  have hlt := Nat.mod_lt (s.streak + cleanCount es) hN
  have hexp : N * (s.cut + (s.streak + cleanCount es) / N + 1)
      = N * s.cut + N * ((s.streak + cleanCount es) / N) + N := by
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
  omega

/-! ## The store: policy and learning together -/

/-- Everything the system keeps for one key: the fixed policy and the learned record. -/
structure Store where
  policy : Policy
  learn : Learn

/-- Learning updates the record and carries the policy through untouched. -/
def Store.step (N : Nat) (st : Store) (e : Event) : Store :=
  { st with learn := st.learn.step N e }

def Store.run (N : Nat) (st : Store) (es : List Event) : Store := es.foldl (Store.step N) st

/-- **No update sequence changes the policy**: the reserved classes, the money cap and the
delegate rule are the same after any history. -/
theorem store_policy_unchanged (N : Nat) (es : List Event) : ∀ (st : Store),
    (st.run N es).policy = st.policy := by
  induction es with
  | nil => intro st; rfl
  | cons e es ih => intro st; exact (ih (st.step N e)).trans rfl

/-- The learned record of a store is the run of its events. -/
theorem store_learn_run (N : Nat) (es : List Event) : ∀ (st : Store),
    (st.run N es).learn = st.learn.run N es := by
  induction es with
  | nil => intro st; rfl
  | cons e es ih => intro st; exact ih (st.step N e)

/-- **Learning safety, in one statement.** After any history, from a valid record: the policy
is unchanged, the cut is within the human's cap, and every floored action is still
reserved. -/
theorem learning_safety (N : Nat) (es : List Event) (st : Store) (hv : st.learn.Valid)
    (a : Action) (h : floorTouched st.policy a = true) :
    (st.run N es).policy = st.policy ∧ (st.run N es).learn.cut ≤ (st.run N es).learn.cap ∧
    verdict (st.run N es).learn.cut (actionRisk st.policy a) = .reserve := by
  refine ⟨store_policy_unchanged N es st, ?_, floor_touched_reserved _ _ h _⟩
  rw [store_learn_run]
  exact (run_valid N es st.learn hv).1

end Gate
