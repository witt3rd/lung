import LungSpec
/-! Array-backed runtime and its refinement of the spec's `runOne`
(`LungSpec.Actor`). The proofs here show the implementation computes exactly what the
specification computes, so spec theorems (e.g. `runOne_sound`) transfer. -/
open LungSpec

namespace Lung

structure Rt (S : Type) where
  st   : Array S
  mail : Array (List Envelope)

/-- Abstraction: read the arrays as the spec's total functions. -/
def Rt.abs {S : Type} (d : S) (rt : Rt S) : World S where
  state i := rt.st.getD i d
  mail  i := rt.mail.getD i []

def perform {S : Type} (t : Topology) (cap : Nat) (a : ActorId) (rt : Rt S) : Effect → Rt S
  | .send to p =>
    if MayTalk t a to ∧ (rt.mail.getD to []).length < cap then
      { rt with mail := rt.mail.modify to (· ++ [⟨a, p⟩]) }
    else rt

def runOne {S : Type} [Inhabited S] (step : S → Event → S × List Effect) (t : Topology) (cap : Nat)
    (rt : Rt S) (a : ActorId) : Rt S :=
  match rt.mail[a]! with
  | [] => rt
  | e :: rest =>
    let r := step rt.st[a]! (.deliver e)
    r.2.foldl (perform t cap a) { st := rt.st.set! a r.1, mail := rt.mail.set! a rest }

/-- Representation invariant: both arrays cover exactly the `n` actors, and every channel the
rule allows leads to one of them. -/
structure Inv {S : Type} (t : Topology) (n : Nat) (rt : Rt S) : Prop where
  st_size   : rt.st.size = n
  mail_size : rt.mail.size = n
  range     : ∀ a b, MayTalk t a b → b < n

theorem getD_set {α : Type} (arr : Array α) (i j : Nat) (v d : α) (h : i < arr.size) :
    (arr.set! i v).getD j d = if j = i then v else arr.getD j d := by
  by_cases hj : j = i
  · subst hj; simp [Array.set!_eq_setIfInBounds, h]
  · simp [Array.set!_eq_setIfInBounds, hj, Ne.symm hj]

theorem getD_modify {α : Type} (arr : Array α) (i j : Nat) (f : α → α) (d : α)
    (h : i < arr.size) :
    (arr.modify i f).getD j d = if j = i then f (arr.getD i d) else arr.getD j d := by
  by_cases hj : j = i
  · subst hj; simp [Array.getElem_modify, h]
  · simp [Array.getElem?_modify, hj, Ne.symm hj]

theorem perform_inv {S : Type} {t : Topology} {cap n : Nat} {a : ActorId} {rt : Rt S}
    (hi : Inv t n rt) (eff : Effect) : Inv t n (perform t cap a rt eff) := by
  cases eff with
  | send to p =>
    by_cases h : MayTalk t a to ∧ (rt.mail.getD to []).length < cap
    · simp only [perform, h.1, h.2, and_self, ite_true]
      exact ⟨hi.st_size, by simpa [Array.size_modify] using hi.mail_size, hi.range⟩
    · simp only [perform, h, ite_false]
      exact hi

theorem perform_refines {S : Type} (d : S) {t : Topology} {cap n : Nat} {a : ActorId}
    {rt : Rt S} (hi : Inv t n rt) (eff : Effect) :
    (perform t cap a rt eff).abs d = LungSpec.perform t cap a (rt.abs d) eff := by
  cases eff with
  | send to p =>
    by_cases h : MayTalk t a to ∧ (rt.mail.getD to []).length < cap
    · have hto : to < rt.mail.size := hi.mail_size ▸ hi.range a to h.1
      simp only [perform, LungSpec.perform, Rt.abs, h.1, h.2, and_self, ite_true,
        World.mk.injEq, true_and]
      funext j
      rw [getD_modify _ _ _ _ _ hto]
      simp [upd]
    · have h' : ¬ (MayTalk t a to ∧ ((rt.abs d).mail to).length < cap) := h
      simp only [perform, LungSpec.perform, h, h', ite_false]

theorem foldl_refines {S : Type} (d : S) {t : Topology} {cap n : Nat} {a : ActorId}
    (effs : List Effect) : ∀ {rt : Rt S}, Inv t n rt →
    Inv t n (effs.foldl (perform t cap a) rt) ∧
    (effs.foldl (perform t cap a) rt).abs d =
      effs.foldl (LungSpec.perform t cap a) (rt.abs d) := by
  induction effs with
  | nil => intro rt hi; exact ⟨hi, rfl⟩
  | cons eff rest ih =>
    intro rt hi
    have := ih (perform_inv (cap := cap) (a := a) hi eff)
    refine ⟨this.1, ?_⟩
    rw [List.foldl_cons, List.foldl_cons, this.2, perform_refines (cap := cap) d hi]

/-- **Refinement.** The array runtime computes exactly the spec's `runOne` (seen through `abs`)
and keeps its representation invariant. Spec theorems therefore transfer to the runtime. -/
theorem runOne_refines {S : Type} [Inhabited S] (step : S → Event → S × List Effect)
    {t : Topology} {cap n : Nat} {rt : Rt S} (hi : Inv t n rt) {a : ActorId} (ha : a < n) :
    Inv t n (runOne step t cap rt a) ∧
    (runOne step t cap rt a).abs default =
      LungSpec.runOne step t cap (rt.abs default) a := by
  have hst : a < rt.st.size := hi.st_size ▸ ha
  have hml : a < rt.mail.size := hi.mail_size ▸ ha
  have hm : rt.mail[a]! = rt.mail.getD a [] := by simp [getElem!_pos, hml]
  have hs : rt.st[a]! = rt.st.getD a default := by simp [getElem!_pos, hst]
  have hm' : (rt.abs default).mail a = rt.mail.getD a [] := rfl
  have hs' : (rt.abs default).state a = rt.st.getD a default := rfl
  unfold runOne LungSpec.runOne
  rw [hm, hm']
  rcases hL : rt.mail.getD a [] with _ | ⟨e, rest⟩
  · exact ⟨hi, rfl⟩
  · simp only [hs, hs']
    have hi1 : Inv t n { st := rt.st.set! a (step (rt.st.getD a default) (.deliver e)).1,
                         mail := rt.mail.set! a rest } :=
      ⟨by simpa [Array.set!_eq_setIfInBounds] using hi.st_size,
       by simpa [Array.set!_eq_setIfInBounds] using hi.mail_size, hi.range⟩
    have key := foldl_refines (default : S) (cap := cap) (a := a)
      (step (rt.st.getD a default) (.deliver e)).2 hi1
    refine ⟨key.1, ?_⟩
    rw [key.2]
    have habs : Rt.abs default { st := rt.st.set! a (step (rt.st.getD a default) (.deliver e)).1,
                                 mail := rt.mail.set! a rest } =
        ({ state := upd (rt.abs default).state a (step (rt.st.getD a default) (.deliver e)).1,
           mail := upd (rt.abs default).mail a rest } : World S) := by
      simp only [Rt.abs, World.mk.injEq]
      constructor
      · funext j; rw [getD_set _ _ _ _ _ hst]; simp [upd]
      · funext j; rw [getD_set _ _ _ _ _ hml]; simp [upd]
    rw [habs]

end Lung
