import LungSpec
/-! Array-backed runtime and its refinement of the spec's `runOne`
(`LungSpec.Actor`). The proofs here show the implementation computes exactly what the
specification computes, so spec theorems (e.g. `runOne_sound`) transfer. -/
open LungSpec

namespace Lung

structure Rt (S : Type) where
  st   : Array S
  mail : Array (List Envelope)
  sys  : Array (List SysEvent)
  llm  : Array (Option LlmReq)
  cancel : Array Bool

/-- Abstraction: read the arrays as the spec's total functions. -/
def Rt.abs {S : Type} (d : S) (rt : Rt S) : World S where
  state i := rt.st.getD i d
  mail  i := rt.mail.getD i []
  sys   i := rt.sys.getD i []
  llm   i := rt.llm.getD i none
  cancel i := rt.cancel.getD i false

def pushRefusal {S : Type} (cap : Nat) (rt : Rt S) (a : ActorId) (s : SysEvent) : Rt S :=
  if (rt.sys.getD a []).length + 1 < cap then
    { rt with sys := rt.sys.modify a (· ++ [s]) }
  else rt

def perform {S : Type} (t : Topology) (cap : Nat) (a : ActorId) (rt : Rt S) : Effect → Rt S
  | .send to p =>
    if MayTalk t a to ∧ (rt.mail.getD to []).length < cap then
      { rt with mail := rt.mail.modify to (· ++ [⟨a, p⟩]) }
    else pushRefusal cap rt a (.refused to p (if MayTalk t a to then .full else .noChannel))
  | .callLlm p =>
    match rt.llm.getD a none with
    | none => { rt with llm := rt.llm.set! a (some p) }
    | some _ => pushRefusal cap rt a (.llmFailed ⟨.config, none⟩)

/-- The outside world finishes `a`'s LLM call (mirrors `LungSpec.llmComplete`). -/
def llmComplete {S : Type} (cap : Nat) (rt : Rt S) (a : ActorId) (r : Completion) : Rt S :=
  match rt.llm.getD a none with
  | none => rt
  | some _ =>
    let rt1 : Rt S := { rt with llm := rt.llm.set! a none }
    if (rt1.sys.getD a []).length < cap then
      { rt1 with sys := rt1.sys.modify a (· ++
          [match r with | .reply x u => .llmReply x u | .failed f => .llmFailed f]) }
    else rt1

def runOne {S : Type} [Inhabited S] (step : S → Event → S × List Effect) (t : Topology)
    (cap : Nat) (rt : Rt S) (a : ActorId) : Rt S :=
  if rt.cancel.getD a false = true then
    let r := step rt.st[a]! .cancel
    r.2.foldl (perform t cap a) { rt with st := rt.st.set! a r.1, cancel := rt.cancel.set! a false }
  else
    match rt.sys.getD a [], rt.mail.getD a [] with
    | s :: rest, _ =>
      let r := step rt.st[a]! (.sys s)
      r.2.foldl (perform t cap a) { rt with st := rt.st.set! a r.1, sys := rt.sys.set! a rest }
    | [], e :: rest =>
      let r := step rt.st[a]! (.deliver e)
      r.2.foldl (perform t cap a) { rt with st := rt.st.set! a r.1, mail := rt.mail.set! a rest }
    | [], [] => rt

/-- Ask `a` to stop (mirrors `LungSpec.requestCancel`). -/
def requestCancel {S : Type} (rt : Rt S) (a : ActorId) : Rt S :=
  { rt with cancel := rt.cancel.set! a true }

/-- Representation invariant: all arrays cover exactly the `n` actors, and every channel the
rule allows leads to one of them. -/
structure Inv {S : Type} (t : Topology) (n : Nat) (rt : Rt S) : Prop where
  st_size   : rt.st.size = n
  mail_size : rt.mail.size = n
  sys_size  : rt.sys.size = n
  llm_size  : rt.llm.size = n
  cancel_size : rt.cancel.size = n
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

theorem pushRefusal_inv {S : Type} {t : Topology} {cap n : Nat} {rt : Rt S}
    (hi : Inv t n rt) (a : ActorId) (s : SysEvent) : Inv t n (pushRefusal cap rt a s) := by
  unfold pushRefusal
  split
  · exact ⟨hi.st_size, hi.mail_size, by simpa [Array.size_modify] using hi.sys_size,
      hi.llm_size, hi.cancel_size, hi.range⟩
  · exact hi

theorem pushRefusal_refines {S : Type} (d : S) {t : Topology} {cap n : Nat} {rt : Rt S}
    (hi : Inv t n rt) {a : ActorId} (ha : a < n) (s : SysEvent) :
    (pushRefusal cap rt a s).abs d = LungSpec.pushRefusal cap (rt.abs d) a s := by
  have has : a < rt.sys.size := hi.sys_size ▸ ha
  by_cases c : (rt.sys.getD a []).length + 1 < cap
  · have c' : ((rt.abs d).sys a).length + 1 < cap := c
    simp only [pushRefusal, LungSpec.pushRefusal, c, ite_true, Rt.abs, World.mk.injEq,
      true_and, and_true]
    funext j
    rw [getD_modify _ _ _ _ _ has]
    simp [upd]
  · have c' : ¬ ((rt.abs d).sys a).length + 1 < cap := c
    simp only [pushRefusal, LungSpec.pushRefusal, c, c', ite_false]

theorem perform_inv {S : Type} {t : Topology} {cap n : Nat} {a : ActorId} {rt : Rt S}
    (hi : Inv t n rt) (eff : Effect) : Inv t n (perform t cap a rt eff) := by
  cases eff with
  | send to p =>
    by_cases h : MayTalk t a to ∧ (rt.mail.getD to []).length < cap
    · simp only [perform, h.1, h.2, and_self, ite_true]
      exact ⟨hi.st_size, by simpa [Array.size_modify] using hi.mail_size, hi.sys_size,
        hi.llm_size, hi.cancel_size, hi.range⟩
    · simp only [perform, h, ite_false]
      exact pushRefusal_inv hi _ _
  | callLlm p =>
    simp only [perform]
    split
    · exact ⟨hi.st_size, hi.mail_size, hi.sys_size,
        by simpa [Array.set!_eq_setIfInBounds] using hi.llm_size, hi.cancel_size, hi.range⟩
    · exact pushRefusal_inv hi _ _

theorem perform_refines {S : Type} (d : S) {t : Topology} {cap n : Nat} {a : ActorId}
    {rt : Rt S} (hi : Inv t n rt) (ha : a < n) (eff : Effect) :
    (perform t cap a rt eff).abs d = LungSpec.perform t cap a (rt.abs d) eff := by
  cases eff with
  | send to p =>
    by_cases h : MayTalk t a to ∧ (rt.mail.getD to []).length < cap
    · have hto : to < rt.mail.size := hi.mail_size ▸ hi.range a to h.1
      simp only [perform, LungSpec.perform, Rt.abs, h.1, h.2, and_self, ite_true,
        World.mk.injEq, true_and, and_true]
      funext j
      rw [getD_modify _ _ _ _ _ hto]
      simp [upd]
    · have h' : ¬ (MayTalk t a to ∧ ((rt.abs d).mail to).length < cap) := h
      simp only [perform, LungSpec.perform, h, h', ite_false]
      exact pushRefusal_refines d hi ha _
  | callLlm p =>
    have hl : a < rt.llm.size := hi.llm_size ▸ ha
    have hd : (rt.abs d).llm a = rt.llm.getD a none := rfl
    rcases hL : rt.llm.getD a none with _ | q
    · simp only [perform, LungSpec.perform, hd, hL]
      simp only [Rt.abs, World.mk.injEq, true_and, and_true]
      funext j
      rw [getD_set _ _ _ _ _ hl]
      simp [upd]
    · simp only [perform, LungSpec.perform, hd, hL]
      exact pushRefusal_refines d hi ha _

theorem foldl_refines {S : Type} (d : S) {t : Topology} {cap n : Nat} {a : ActorId}
    (ha : a < n) (effs : List Effect) : ∀ {rt : Rt S}, Inv t n rt →
    Inv t n (effs.foldl (perform t cap a) rt) ∧
    (effs.foldl (perform t cap a) rt).abs d =
      effs.foldl (LungSpec.perform t cap a) (rt.abs d) := by
  induction effs with
  | nil => intro rt hi; exact ⟨hi, rfl⟩
  | cons eff rest ih =>
    intro rt hi
    have := ih (perform_inv (cap := cap) (a := a) hi eff)
    refine ⟨this.1, ?_⟩
    rw [List.foldl_cons, List.foldl_cons, this.2, perform_refines (cap := cap) d hi ha]

theorem llmComplete_inv {S : Type} {t : Topology} {cap n : Nat} {rt : Rt S}
    (hi : Inv t n rt) (a : ActorId) (r : Completion) : Inv t n (llmComplete cap rt a r) := by
  unfold llmComplete
  split
  · exact hi
  · dsimp only
    split
    · exact ⟨hi.st_size, hi.mail_size, by simpa [Array.size_modify] using hi.sys_size,
        by simpa [Array.set!_eq_setIfInBounds] using hi.llm_size, hi.cancel_size, hi.range⟩
    · exact ⟨hi.st_size, hi.mail_size, hi.sys_size,
        by simpa [Array.set!_eq_setIfInBounds] using hi.llm_size, hi.cancel_size, hi.range⟩

/-- The driver's completion step refines the spec's `llmComplete`. -/
theorem llmComplete_refines {S : Type} (d : S) {t : Topology} {cap n : Nat} {rt : Rt S}
    (hi : Inv t n rt) {a : ActorId} (ha : a < n) (r : Completion) :
    (llmComplete cap rt a r).abs d = LungSpec.llmComplete cap (rt.abs d) a r := by
  have hl : a < rt.llm.size := hi.llm_size ▸ ha
  have hy : a < rt.sys.size := hi.sys_size ▸ ha
  have hd : (rt.abs d).llm a = rt.llm.getD a none := rfl
  unfold llmComplete LungSpec.llmComplete
  rw [hd]
  rcases hL : rt.llm.getD a none with _ | q
  · rfl
  · dsimp only
    by_cases c : (rt.sys.getD a []).length < cap
    · simp only [Rt.abs, c, ite_true, World.mk.injEq]
      refine ⟨trivial, trivial, ?_, ?_, trivial⟩
      · funext j; rw [getD_modify _ _ _ _ _ hy]; cases r <;> simp [upd]
      · funext j; rw [getD_set _ _ _ _ _ hl]; simp [upd]
    · simp only [Rt.abs, c, ite_false, World.mk.injEq]
      refine ⟨trivial, trivial, trivial, ?_, trivial⟩
      funext j; rw [getD_set _ _ _ _ _ hl]; simp [upd]

/-- **Refinement.** The array runtime computes exactly the spec's `runOne` (seen through `abs`)
and keeps its representation invariant. Spec theorems therefore transfer to the runtime. -/
theorem runOne_refines {S : Type} [Inhabited S] (step : S → Event → S × List Effect)
    {t : Topology} {cap n : Nat} {rt : Rt S} (hi : Inv t n rt) {a : ActorId} (ha : a < n) :
    Inv t n (runOne step t cap rt a) ∧
    (runOne step t cap rt a).abs default =
      LungSpec.runOne step t cap (rt.abs default) a := by
  have hst : a < rt.st.size := hi.st_size ▸ ha
  have hml : a < rt.mail.size := hi.mail_size ▸ ha
  have hsy : a < rt.sys.size := hi.sys_size ▸ ha
  have hs : rt.st[a]! = rt.st.getD a default := by simp [getElem!_pos, hst]
  have hm' : (rt.abs default).mail a = rt.mail.getD a [] := rfl
  have hy' : (rt.abs default).sys a = rt.sys.getD a [] := rfl
  have hs' : (rt.abs default).state a = rt.st.getD a default := rfl
  have hc' : (rt.abs default).cancel a = rt.cancel.getD a false := rfl
  have hcl : a < rt.cancel.size := hi.cancel_size ▸ ha
  unfold runOne LungSpec.runOne
  rw [hc', hy', hm']
  by_cases hcn : rt.cancel.getD a false = true
  · simp only [hcn, ite_true, hs, hs']
    have hi1 : Inv t n { rt with st := rt.st.set! a (step (rt.st.getD a default) .cancel).1,
                                 cancel := rt.cancel.set! a false } :=
      ⟨by simpa [Array.set!_eq_setIfInBounds] using hi.st_size, hi.mail_size, hi.sys_size,
       hi.llm_size, by simpa [Array.set!_eq_setIfInBounds] using hi.cancel_size, hi.range⟩
    have key := foldl_refines (default : S) (cap := cap) ha
      (step (rt.st.getD a default) .cancel).2 hi1
    refine ⟨key.1, ?_⟩
    rw [key.2]
    have habs : Rt.abs default { rt with
          st := rt.st.set! a (step (rt.st.getD a default) .cancel).1,
          cancel := rt.cancel.set! a false } =
        ({ rt.abs default with
            state := upd (rt.abs default).state a (step (rt.st.getD a default) .cancel).1,
            cancel := upd (rt.abs default).cancel a false } : World S) := by
      simp only [Rt.abs, World.mk.injEq, true_and]
      constructor
      · funext j; rw [getD_set _ _ _ _ _ hst]; simp [upd]
      · funext j; rw [getD_set _ _ _ _ _ hcl]; simp [upd]
    rw [habs]
  simp only [hcn, Bool.false_eq_true, ite_false]
  rcases hY : rt.sys.getD a [] with _ | ⟨y, ys⟩
  · rcases hL : rt.mail.getD a [] with _ | ⟨e, rest⟩
    · exact ⟨hi, rfl⟩
    · simp only [hs, hs']
      have hi1 : Inv t n { rt with st := rt.st.set! a (step (rt.st.getD a default) (.deliver e)).1,
                                   mail := rt.mail.set! a rest } :=
        ⟨by simpa [Array.set!_eq_setIfInBounds] using hi.st_size,
         by simpa [Array.set!_eq_setIfInBounds] using hi.mail_size,
         hi.sys_size, hi.llm_size, hi.cancel_size, hi.range⟩
      have key := foldl_refines (default : S) (cap := cap) ha
        (step (rt.st.getD a default) (.deliver e)).2 hi1
      refine ⟨key.1, ?_⟩
      rw [key.2]
      have habs : Rt.abs default { rt with
            st := rt.st.set! a (step (rt.st.getD a default) (.deliver e)).1,
            mail := rt.mail.set! a rest } =
          ({ rt.abs default with
              state := upd (rt.abs default).state a
                (step (rt.st.getD a default) (.deliver e)).1,
              mail := upd (rt.abs default).mail a rest } : World S) := by
        simp only [Rt.abs, World.mk.injEq, and_true]
        constructor
        · funext j; rw [getD_set _ _ _ _ _ hst]; simp [upd]
        · funext j; rw [getD_set _ _ _ _ _ hml]; simp [upd]
      rw [habs]
  · simp only [hs, hs']
    have hi1 : Inv t n { rt with st := rt.st.set! a (step (rt.st.getD a default) (.sys y)).1,
                                 sys := rt.sys.set! a ys } :=
      ⟨by simpa [Array.set!_eq_setIfInBounds] using hi.st_size, hi.mail_size,
       by simpa [Array.set!_eq_setIfInBounds] using hi.sys_size, hi.llm_size, hi.cancel_size, hi.range⟩
    have key := foldl_refines (default : S) (cap := cap) ha
      (step (rt.st.getD a default) (.sys y)).2 hi1
    refine ⟨key.1, ?_⟩
    rw [key.2]
    have habs : Rt.abs default { rt with
          st := rt.st.set! a (step (rt.st.getD a default) (.sys y)).1,
          sys := rt.sys.set! a ys } =
        ({ rt.abs default with
            state := upd (rt.abs default).state a
              (step (rt.st.getD a default) (.sys y)).1,
            sys := upd (rt.abs default).sys a ys } : World S) := by
      simp only [Rt.abs, World.mk.injEq, and_true]
      constructor
      · funext j; rw [getD_set _ _ _ _ _ hst]; simp [upd]
      · refine ⟨trivial, ?_⟩
        funext j; rw [getD_set _ _ _ _ _ hsy]; simp [upd]
    rw [habs]

/-- External injection (mirrors `LungSpec.inject`). -/
def inject {S : Type} (t : Topology) (cap : Nat) (rt : Rt S) (a : ActorId) (e : Envelope) :
    Rt S :=
  if MayTalk t e.sender a ∧ (rt.mail.getD a []).length < cap then
    { rt with mail := rt.mail.modify a (· ++ [e]) }
  else rt

def applyAction {S : Type} [Inhabited S] (step : S → Event → S × List Effect) (t : Topology)
    (cap : Nat) (rt : Rt S) : Action → Rt S
  | .run a => runOne step t cap rt a
  | .complete a r => llmComplete cap rt a r
  | .inject a e => inject t cap rt a e
  | .cancel a => requestCancel rt a

def replay {S : Type} [Inhabited S] (step : S → Event → S × List Effect) (t : Topology)
    (cap : Nat) (rt : Rt S) (log : List Action) : Rt S :=
  log.foldl (applyAction step t cap) rt

theorem requestCancel_inv {S : Type} {t : Topology} {n : Nat} {rt : Rt S} (hi : Inv t n rt)
    (a : ActorId) : Inv t n (requestCancel rt a) :=
  ⟨hi.st_size, hi.mail_size, hi.sys_size, hi.llm_size,
   by simpa [requestCancel, Array.set!_eq_setIfInBounds] using hi.cancel_size, hi.range⟩

theorem requestCancel_refines {S : Type} (d : S) {n : Nat} {t : Topology} {rt : Rt S}
    (hi : Inv t n rt) {a : ActorId} (ha : a < n) :
    (requestCancel rt a).abs d = LungSpec.requestCancel (rt.abs d) a := by
  have hcl : a < rt.cancel.size := hi.cancel_size ▸ ha
  simp only [requestCancel, LungSpec.requestCancel, Rt.abs, World.mk.injEq, true_and]
  funext j
  rw [getD_set _ _ _ _ _ hcl]
  simp [upd]

theorem inject_inv {S : Type} {t : Topology} {cap n : Nat} {rt : Rt S} (hi : Inv t n rt)
    (a : ActorId) (e : Envelope) : Inv t n (inject t cap rt a e) := by
  unfold inject
  split
  · exact ⟨hi.st_size, by simpa [Array.size_modify] using hi.mail_size, hi.sys_size,
      hi.llm_size, hi.cancel_size, hi.range⟩
  · exact hi

theorem inject_refines {S : Type} (d : S) {t : Topology} {cap n : Nat} {rt : Rt S}
    (hi : Inv t n rt) (a : ActorId) (e : Envelope) :
    (inject t cap rt a e).abs d = LungSpec.inject t cap (rt.abs d) a e := by
  by_cases h : MayTalk t e.sender a ∧ (rt.mail.getD a []).length < cap
  · have ha : a < rt.mail.size := hi.mail_size ▸ hi.range _ _ h.1
    simp only [inject, LungSpec.inject, h, ite_true, Rt.abs, World.mk.injEq, true_and,
      and_true]
    funext j
    rw [getD_modify _ _ _ _ _ ha]
    simp [upd]
  · have h' : ¬ (MayTalk t e.sender a ∧ ((rt.abs d).mail a).length < cap) := h
    simp only [inject, LungSpec.inject, h, h', ite_false]

theorem applyAction_refines {S : Type} [Inhabited S] (step : S → Event → S × List Effect)
    {t : Topology} {cap n : Nat} {rt : Rt S} (hi : Inv t n rt) (x : Action)
    (hx : x.actor < n) :
    Inv t n (applyAction step t cap rt x) ∧
    (applyAction step t cap rt x).abs default =
      LungSpec.applyAction step t cap (rt.abs default) x := by
  cases x with
  | run a => exact runOne_refines step hi hx
  | complete a r => exact ⟨llmComplete_inv hi a r, llmComplete_refines default hi hx r⟩
  | inject a e => exact ⟨inject_inv hi a e, inject_refines default hi a e⟩
  | cancel a => exact ⟨requestCancel_inv hi a, requestCancel_refines default hi hx⟩

/-- **Recovery.** Replaying a journal on the array runtime yields exactly the spec's replayed
world. So crash recovery in the implementation is the verified recovery of the spec. -/
theorem replay_refines {S : Type} [Inhabited S] (step : S → Event → S × List Effect)
    {t : Topology} {cap n : Nat} (log : List Action) :
    ∀ {rt : Rt S}, Inv t n rt → (∀ x ∈ log, x.actor < n) →
    Inv t n (replay step t cap rt log) ∧
    (replay step t cap rt log).abs default =
      LungSpec.replay step t cap (rt.abs default) log := by
  induction log with
  | nil => intro rt hi _; exact ⟨hi, rfl⟩
  | cons x rest ih =>
    intro rt hi hall
    have h1 := applyAction_refines step (cap := cap) hi x (hall x (List.mem_cons_self ..))
    have h2 := ih h1.1 (fun y hy => hall y (List.mem_cons_of_mem _ hy))
    refine ⟨h2.1, ?_⟩
    simp only [replay, LungSpec.replay, List.foldl_cons] at h2 ⊢
    rw [h2.2, h1.2]

end Lung
