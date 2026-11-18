/-! # Parallel: lower bounds on the makespan of work with dependencies on m machines (decision 0059, principle 4)

A steward that has work with dependencies and `m` machines is bounded below by two things, whatever it does: the LONGEST CHAIN of dependencies must run in sequence, and the TOTAL WORK
must be done by `m` machines, each doing at most `makespan` units. This module states both and proves them (decision 0059 principle 4: when the chain binds, more capacity buys nothing, so the
steward FACTORS the work for independence, decision 0047, instead of adding hosts; when the work binds, keep the fleet full). **Nothing imports it**: it is unwired.

The model. A `Task` has an `id`, a duration `p` and the ids it `deps` on. A `Placed` row puts the task of that id on a `machine` at a `start`. `Valid m ts ps` says: the tasks have distinct ids; every
task is placed exactly once and nothing else is placed; every machine is below `m`; two rows on one machine never overlap in time; every task starts no earlier than every dependency finishes.
`makespan` is the latest finish, `work` the sum of `p`, `criticalPath` the longest chain of dependencies by total `p` (structural, with fuel the task count: no well-founded recursion).
`Acyclic ts` says the dependency graph has a rank that strictly drops along every dependency.

Proved (each with a non-vacuity witness over small literals beside it): `makespan_ge_criticalPath` (every valid schedule, whatever `m`: the chain runs in sequence; it needs no acyclicity,
so it is stated without it, which is the stronger form); `makespan_ge_work_div` (`work ts ≤ m * makespan ts ps`, no division: the intervals on one machine are disjoint inside `[0, makespan]`);
`makespan_ge_max` (their conjunction, `max (criticalPath ts) ((work ts + m - 1) / m) ≤ makespan ts ps`); `one_machine_is_work` (with `m = 1` the makespan is at least the work, and a back-to-back
schedule in a topological order has exactly that makespan: the witness `oneMachineWitness`); `chain_binds` (a pure chain has `criticalPath = work`, so a second machine lowers nothing: the
bound stays whatever `m` is); `parallel_binds` (independent unit tasks on `m` machines have the bound `ceil(n/m)`, and a schedule that meets it). `criticalPath_le_work` (under `Acyclic`, the
longest chain never exceeds the work: the fuel is enough, and the chain is a real path) shows what `Acyclic` buys; `acyclic_witness` and `cyclic_not_acyclic` show it can and cannot hold.

What is NOT proved: that a greedy list schedule is within Graham's bound of these (the upper bound, a later module); that the model's durations are known (they are an estimate: decision 0059
principle 8). -/
namespace LungSpec.Parallel

/-- A unit of work: its name, its duration, and the names of the tasks that must finish before it starts. -/
structure Task where
  /-- The task's name. -/
  id : String
  /-- The task's duration. -/
  p : Nat
  /-- The names of the tasks it depends on. -/
  deps : List String
  deriving Repr, DecidableEq

/-- A placement: the task of that name runs on `machine`, from `start` for as long as the task's `p`. -/
structure Placed where
  /-- The placed task's name. -/
  id : String
  /-- The machine it runs on. -/
  machine : Nat
  /-- The time it starts. -/
  start : Nat
  deriving Repr, DecidableEq

/-- The first task of that name, if any. -/
def findTask : List Task → String → Option Task
  | [], _ => none
  | t :: ts, i => if t.id = i then some t else findTask ts i

/-- The duration of the task of that name (zero for an unknown name). -/
def pOf (ts : List Task) (i : String) : Nat :=
  match findTask ts i with
  | some t => t.p
  | none => 0

/-- When a placement finishes. -/
def finish (ts : List Task) (q : Placed) : Nat := q.start + pOf ts q.id

/-- A schedule on `m` machines: distinct task names; each task placed exactly once and nothing else; machines below `m`; no overlap on one machine; every task starts after each dependency finishes. -/
def Valid (m : Nat) (ts : List Task) (ps : List Placed) : Prop :=
  (ts.map Task.id).Nodup ∧
  (ps.map Placed.id).Nodup ∧
  (∀ t ∈ ts, ∃ q ∈ ps, q.id = t.id) ∧
  (∀ q ∈ ps, ∃ t ∈ ts, t.id = q.id) ∧
  (∀ q ∈ ps, q.machine < m) ∧
  ps.Pairwise (fun a b => a.machine = b.machine →
    a.start + pOf ts a.id ≤ b.start ∨ b.start + pOf ts b.id ≤ a.start) ∧
  (∀ a ∈ ps, ∀ b ∈ ps, ∀ t ∈ ts, t.id = a.id → ∀ d ∈ t.deps, b.id = d → b.start + pOf ts d ≤ a.start)

instance (m : Nat) (ts : List Task) (ps : List Placed) : Decidable (Valid m ts ps) := by
  unfold Valid; infer_instance

/-- The latest finish. -/
def makespan (ts : List Task) (ps : List Placed) : Nat := (ps.map (finish ts)).foldr max 0

/-- The total work. -/
def work (ts : List Task) : Nat := (ts.map Task.p).sum

/-- The longest chain of dependencies that starts (backwards) at the task of that name, by total `p`, with `f` links of fuel. -/
def chain (ts : List Task) : Nat → String → Nat
  | 0, _ => 0
  | f + 1, i =>
    match findTask ts i with
    | none => 0
    | some t => t.p + (t.deps.map (chain ts f)).foldr max 0

/-- The longest chain of dependencies by total `p`; the fuel is the task count. -/
def criticalPath (ts : List Task) : Nat := (ts.map (fun t => chain ts ts.length t.id)).foldr max 0

/-- The dependency graph is acyclic: some rank strictly drops along every dependency. -/
def Acyclic (ts : List Task) : Prop := ∃ rank : String → Nat, ∀ t ∈ ts, ∀ d ∈ t.deps, rank d < rank t.id

/-! ## The maximum of a list -/

theorem foldr_max_le {l : List Nat} {B : Nat} (h : ∀ x ∈ l, x ≤ B) : l.foldr max 0 ≤ B := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons a l ih =>
    simp only [List.foldr_cons]
    exact Nat.max_le.mpr ⟨h a (List.mem_cons_self), ih (fun x hx => h x (List.mem_cons_of_mem _ hx))⟩

theorem le_foldr_max {l : List Nat} {x : Nat} (h : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => cases h
  | cons a l ih =>
    simp only [List.foldr_cons]
    cases List.mem_cons.mp h with
    | inl e => subst e; exact Nat.le_max_left _ _
    | inr h' => exact Nat.le_trans (ih h') (Nat.le_max_right _ _)

/-! ## Lookup -/

theorem findTask_some {ts : List Task} {i : String} {t : Task} (h : findTask ts i = some t) :
    t ∈ ts ∧ t.id = i := by
  induction ts with
  | nil => simp [findTask] at h
  | cons a ts ih =>
    unfold findTask at h
    by_cases e : a.id = i
    · simp only [e, ite_true, Option.some.injEq] at h
      subst h; exact ⟨List.mem_cons_self, e⟩
    · simp only [e, ite_false] at h
      obtain ⟨h1, h2⟩ := ih h
      exact ⟨List.mem_cons_of_mem _ h1, h2⟩

theorem findTask_none {ts : List Task} {i : String} (h : findTask ts i = none) : ∀ t ∈ ts, t.id ≠ i := by
  induction ts with
  | nil => intro t ht; cases ht
  | cons a ts ih =>
    unfold findTask at h
    by_cases e : a.id = i
    · simp [e] at h
    · simp only [e, ite_false] at h
      intro t ht
      cases List.mem_cons.mp ht with
      | inl x => subst x; exact e
      | inr x => exact ih h t x

theorem findTask_of_mem {ts : List Task} {t : Task} (h : t ∈ ts) : ∃ u, findTask ts t.id = some u := by
  cases hf : findTask ts t.id with
  | some u => exact ⟨u, rfl⟩
  | none => exact absurd rfl (findTask_none hf t h)

/-- With distinct names, the lookup of a task's own name finds it. -/
theorem pOf_self {ts : List Task} (hn : (ts.map Task.id).Nodup) {t : Task} (h : t ∈ ts) : pOf ts t.id = t.p := by
  induction ts with
  | nil => cases h
  | cons a ts ih =>
    rw [List.map_cons, List.nodup_cons] at hn
    unfold pOf findTask
    by_cases e : a.id = t.id
    · simp only [e, ite_true]
      cases List.mem_cons.mp h with
      | inl x => subst x; rfl
      | inr x => exact absurd (List.mem_map.mpr ⟨t, x, rfl⟩) (e ▸ hn.1)
    · simp only [e, ite_false]
      cases List.mem_cons.mp h with
      | inl x => subst x; exact absurd rfl e
      | inr x => exact ih hn.2 x

theorem pOf_of_find {ts : List Task} {i : String} {t : Task} (h : findTask ts i = some t) : pOf ts i = t.p := by
  unfold pOf; rw [h]

/-! ## Every finish is at most the makespan -/

theorem finish_le_makespan {ts : List Task} {ps : List Placed} {q : Placed} (h : q ∈ ps) :
    finish ts q ≤ makespan ts ps :=
  le_foldr_max (List.mem_map.mpr ⟨q, h, rfl⟩)

/-! ## The critical path -/

/-- Along every chain of `f` links, the finish of the last task is at least the chain's length. -/
theorem chain_le_finish {m : Nat} {ts : List Task} {ps : List Placed} (hv : Valid m ts ps) :
    ∀ (f : Nat) (i : String) (q : Placed), q ∈ ps → q.id = i → chain ts f i ≤ finish ts q := by
  obtain ⟨hn, _, hp1, hp2, _, _, hdep⟩ := hv
  intro f
  induction f with
  | zero => intro i q _ _; exact Nat.zero_le _
  | succ f ih =>
    intro i q hq hqi
    unfold chain
    cases hf : findTask ts i with
    | none => exact Nat.zero_le _
    | some t =>
      obtain ⟨htm, hti⟩ := findTask_some hf
      have hpt : pOf ts i = t.p := pOf_of_find hf
      have hdeps : (t.deps.map (chain ts f)).foldr max 0 ≤ q.start := by
        apply foldr_max_le
        intro x hx
        obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx
        cases hfd : findTask ts d with
        | none => unfold chain; cases f <;> simp [hfd]
        | some u =>
          obtain ⟨hum, hui⟩ := findTask_some hfd
          obtain ⟨b, hb, hbi⟩ := hp1 u hum
          have h1 := ih d b hb (hbi.trans hui)
          have h2 := hdep q hq b hb t htm (hti.trans hqi.symm) d hd (hbi.trans hui)
          have h3 : finish ts b = b.start + pOf ts d := by
            unfold finish; rw [hbi.trans hui]
          omega
      unfold finish
      rw [hqi, hpt]
      show t.p + (t.deps.map (chain ts f)).foldr max 0 ≤ q.start + t.p
      omega

/-- The longest dependency chain must run in sequence: on any number of machines the makespan is at least the critical path. -/
theorem makespan_ge_criticalPath {m : Nat} {ts : List Task} {ps : List Placed} (hv : Valid m ts ps) :
    criticalPath ts ≤ makespan ts ps := by
  apply foldr_max_le
  intro x hx
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
  obtain ⟨q, hq, hqi⟩ := hv.2.2.1 t ht
  exact Nat.le_trans (chain_le_finish hv _ _ q hq hqi) (finish_le_makespan hq)

/-! ## The work over the machines -/

/-- Pairwise disjoint intervals `(start, length)`. -/
def Disj (a b : Nat × Nat) : Prop := a.1 + a.2 ≤ b.1 ∨ b.1 + b.2 ≤ a.1

theorem Disj.symm {a b : Nat × Nat} (h : Disj a b) : Disj b a := by
  unfold Disj at *; omega

theorem exists_max_fst : ∀ L : List (Nat × Nat), L ≠ [] → ∃ x ∈ L, ∀ y ∈ L, y.1 ≤ x.1 := by
  intro L
  induction L with
  | nil => intro h; exact absurd rfl h
  | cons a l ih =>
    intro _
    by_cases hl : l = []
    · subst hl
      exact ⟨a, List.mem_cons_self, fun y hy => by cases List.mem_cons.mp hy with
        | inl e => subst e; exact Nat.le_refl _
        | inr e => cases e⟩
    · obtain ⟨x, hx, hmax⟩ := ih hl
      by_cases hax : a.1 ≤ x.1
      · refine ⟨x, List.mem_cons_of_mem _ hx, fun y hy => ?_⟩
        cases List.mem_cons.mp hy with
        | inl e => subst e; exact hax
        | inr e => exact hmax y e
      · refine ⟨a, List.mem_cons_self, fun y hy => ?_⟩
        cases List.mem_cons.mp hy with
        | inl e => subst e; exact Nat.le_refl _
        | inr e => have := hmax y e; omega

/-- Disjoint intervals that all end by `B` have a total length of at most `B`. -/
theorem sum_le_of_disjoint : ∀ (n : Nat) (L : List (Nat × Nat)), L.length = n → L.Pairwise Disj →
    ∀ B : Nat, (∀ x ∈ L, x.1 + x.2 ≤ B) → (L.map Prod.snd).sum ≤ B := by
  intro n
  induction n with
  | zero =>
    intro L hl _ B _
    have : L = [] := List.length_eq_zero_iff.mp hl
    subst this; simp
  | succ n ih =>
    intro L hl hp B hB
    have hne : L ≠ [] := by intro e; subst e; simp at hl
    obtain ⟨x, hx, hmax⟩ := exists_max_fst L hne
    have hperm : L.Perm (x :: L.erase x) := List.perm_cons_erase hx
    have hp' : (x :: L.erase x).Pairwise Disj := (hperm.pairwise_iff Disj.symm).mp hp
    rw [List.pairwise_cons] at hp'
    have hlen : (L.erase x).length = n := by
      rw [List.length_erase_of_mem hx]; omega
    have hmem : ∀ y ∈ L.erase x, y ∈ L := fun y hy => (List.erase_subset hy)
    have hsum : (L.map Prod.snd).sum = x.2 + ((L.erase x).map Prod.snd).sum := by
      have := (hperm.map Prod.snd).sum_nat
      rw [this]; simp
    rw [hsum]
    by_cases h0 : x.2 = 0
    · have := ih (L.erase x) hlen hp'.2 B (fun y hy => hB y (hmem y hy))
      omega
    · have hbefore : ∀ y ∈ L.erase x, y.1 + y.2 ≤ x.1 := by
        intro y hy
        have hd := hp'.1 y hy
        have hy1 := hmax y (hmem y hy)
        unfold Disj at hd
        omega
      have := ih (L.erase x) hlen hp'.2 x.1 hbefore
      have hx' := hB x hx
      omega

/-- The sum of a list splits by a predicate. -/
theorem sum_filter_split {α : Type} (f : α → Nat) (p : α → Bool) (l : List α) :
    (l.map f).sum = ((l.filter p).map f).sum + ((l.filter (fun a => !p a)).map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases h : p a = true
    · simp [h, ih]; omega
    · have h' : p a = false := by simpa using h
      simp [h', ih]; omega

/-- Over `m` machines, rows with pairwise-disjoint time on each machine, all ending by `B`, do at most `m * B` work between them. -/
theorem sum_le_machines (d : Placed → Nat) : ∀ (m : Nat) (ps : List Placed),
    (∀ q ∈ ps, q.machine < m) →
    ps.Pairwise (fun a b => a.machine = b.machine → a.start + d a ≤ b.start ∨ b.start + d b ≤ a.start) →
    ∀ B : Nat, (∀ q ∈ ps, q.start + d q ≤ B) → (ps.map d).sum ≤ m * B := by
  intro m
  induction m with
  | zero =>
    intro ps hm _ B _
    cases ps with
    | nil => simp
    | cons q ps => have := hm q List.mem_cons_self; omega
  | succ m ih =>
    intro ps hm hp B hB
    have hsplit := sum_filter_split d (fun q => q.machine == m) ps
    have hA : ((ps.filter (fun q => q.machine == m)).map d).sum ≤ B := by
      let A := ps.filter (fun q => q.machine == m)
      have hAp : A.Pairwise (fun a b => a.machine = b.machine →
          a.start + d a ≤ b.start ∨ b.start + d b ≤ a.start) := hp.sublist (List.filter_sublist)
      have hAm : ∀ q ∈ A, q.machine = m := by
        intro q hq; have := (List.mem_filter.mp hq).2; simpa using this
      have hpair : (A.map (fun q => (q.start, d q))).Pairwise Disj := by
        rw [List.pairwise_map]
        refine List.Pairwise.imp_of_mem ?_ hAp
        intro a b ha hb h
        exact h ((hAm a ha).trans (hAm b hb).symm)
      have := sum_le_of_disjoint _ _ rfl hpair B (by
        intro x hx
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
        exact hB q (List.mem_filter.mp hq).1)
      simpa [List.map_map, Function.comp_def] using this
    have hC : ((ps.filter (fun q => !(q.machine == m))).map d).sum ≤ m * B := by
      apply ih
      · intro q hq
        obtain ⟨h1, h2⟩ := List.mem_filter.mp hq
        have := hm q h1
        have : q.machine ≠ m := by simpa using h2
        omega
      · exact hp.sublist (List.filter_sublist)
      · intro q hq; exact hB q (List.mem_filter.mp hq).1
    rw [hsplit, Nat.succ_mul]
    omega

/-- A valid schedule's rows carry exactly the work. -/
theorem sum_rows_eq_work {m : Nat} {ts : List Task} {ps : List Placed} (hv : Valid m ts ps) :
    (ps.map (fun q => pOf ts q.id)).sum = work ts := by
  obtain ⟨hn, hpn, hp1, hp2, _⟩ := hv
  have hperm : (ps.map Placed.id).Perm (ts.map Task.id) := by
    rw [List.perm_ext_iff_of_nodup hpn hn]
    intro a
    constructor
    · intro ha
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ha
      obtain ⟨t, ht, e⟩ := hp2 q hq
      exact List.mem_map.mpr ⟨t, ht, e⟩
    · intro ha
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ha
      obtain ⟨q, hq, e⟩ := hp1 t ht
      exact List.mem_map.mpr ⟨q, hq, e⟩
  have h1 : (ps.map (fun q => pOf ts q.id)) = (ps.map Placed.id).map (pOf ts) := by
    rw [List.map_map]; rfl
  have h2 : ((ts.map Task.id).map (pOf ts)) = ts.map Task.p := by
    rw [List.map_map]
    apply List.map_congr_left
    intro t ht
    exact pOf_self hn ht
  unfold work
  rw [h1, (hperm.map (pOf ts)).sum_nat, h2]

/-- Each machine does at most `makespan` work, so the total work is at most `m * makespan` (no division). -/
theorem makespan_ge_work_div {m : Nat} {ts : List Task} {ps : List Placed} (hv : Valid m ts ps) :
    work ts ≤ m * makespan ts ps := by
  rw [← sum_rows_eq_work hv]
  exact sum_le_machines (fun q => pOf ts q.id) m ps hv.2.2.2.2.1 hv.2.2.2.2.2.1 (makespan ts ps)
    (fun q hq => finish_le_makespan hq)

/-- Both bounds at once: the larger of the critical path and the work over `m` (rounded up) is at most the makespan. -/
theorem makespan_ge_max {m : Nat} {ts : List Task} {ps : List Placed} (hv : Valid m ts ps) :
    max (criticalPath ts) ((work ts + m - 1) / m) ≤ makespan ts ps := by
  apply Nat.max_le.mpr
  refine ⟨makespan_ge_criticalPath hv, ?_⟩
  have hw := makespan_ge_work_div hv
  cases m with
  | zero => simp
  | succ k =>
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul (Nat.succ_pos k)).mpr
    have e : (makespan ts ps).succ * (k + 1).succ.pred = (k + 1) * makespan ts ps + (k + 1) := by
      rw [Nat.succ_mul, Nat.mul_comm]; rfl
    show _ < (makespan ts ps).succ * (k + 1).succ.pred
    omega

/-- On one machine the makespan is at least the whole work. -/
theorem one_machine_is_work {ts : List Task} {ps : List Placed} (hv : Valid 1 ts ps) :
    work ts ≤ makespan ts ps := by
  have := makespan_ge_work_div hv
  omega

/-! ## What `Acyclic` buys: the longest chain is a real path, so it never exceeds the work -/

/-- The work of the tasks ranked below `r`. -/
def workBelow (rank : String → Nat) (ts : List Task) (r : Nat) : Nat :=
  ((ts.filter (fun t => rank t.id < r)).map Task.p).sum

theorem workBelow_mono (rank : String → Nat) {r r' : Nat} (h : r ≤ r') :
    ∀ ts : List Task, workBelow rank ts r ≤ workBelow rank ts r' := by
  intro ts
  induction ts with
  | nil => simp [workBelow]
  | cons a ts ih =>
    unfold workBelow at *
    by_cases h1 : rank a.id < r
    · have h2 : rank a.id < r' := by omega
      simp [h1, h2]; omega
    · by_cases h2 : rank a.id < r'
      · simp [h1, h2]; omega
      · simp [h1, h2]; omega

theorem workBelow_le_work (rank : String → Nat) (r : Nat) :
    ∀ ts : List Task, workBelow rank ts r ≤ work ts := by
  intro ts
  induction ts with
  | nil => simp [workBelow, work]
  | cons a ts ih =>
    unfold workBelow work at *
    by_cases h1 : rank a.id < r
    · simp [h1]; omega
    · simp [h1]; omega

/-- A task of rank `r` adds its own duration when the bound passes from `r` to `r + 1`. -/
theorem workBelow_step (rank : String → Nat) {t : Task} :
    ∀ ts : List Task, t ∈ ts → workBelow rank ts (rank t.id) + t.p ≤ workBelow rank ts (rank t.id + 1) := by
  intro ts
  induction ts with
  | nil => intro h; cases h
  | cons a ts ih =>
    intro h
    have hm := workBelow_mono rank (Nat.le_add_right (rank t.id) 1) ts
    unfold workBelow at *
    cases List.mem_cons.mp h with
    | inl e =>
      have h1 : ¬ rank a.id < rank t.id := by rw [e]; exact Nat.lt_irrefl _
      have h2 : rank a.id < rank t.id + 1 := by rw [e]; exact Nat.lt_succ_self _
      have hp : a.p = t.p := by rw [e]
      simp [h1, h2]; omega
    | inr e =>
      have ih' := ih e
      by_cases h1 : rank a.id < rank t.id
      · have h2 : rank a.id < rank t.id + 1 := by omega
        simp [h1, h2]; omega
      · by_cases h2 : rank a.id < rank t.id + 1
        · simp [h1, h2]; omega
        · simp [h1, h2]; omega

theorem chain_le_workBelow {ts : List Task} (rank : String → Nat)
    (hr : ∀ t ∈ ts, ∀ d ∈ t.deps, rank d < rank t.id) :
    ∀ (f : Nat) (i : String), chain ts f i ≤ workBelow rank ts (rank i + 1) := by
  intro f
  induction f with
  | zero => intro i; unfold chain; exact Nat.zero_le _
  | succ f ih =>
    intro i
    unfold chain
    cases hf : findTask ts i with
    | none => exact Nat.zero_le _
    | some t =>
      obtain ⟨htm, hti⟩ := findTask_some hf
      subst hti
      have hd : (t.deps.map (chain ts f)).foldr max 0 ≤ workBelow rank ts (rank t.id) := by
        apply foldr_max_le
        intro x hx
        obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx
        exact Nat.le_trans (ih d) (workBelow_mono rank (hr t htm d hd) ts)
      have := workBelow_step rank ts htm
      show t.p + (t.deps.map (chain ts f)).foldr max 0 ≤ workBelow rank ts (rank t.id + 1)
      omega

/-- In an acyclic graph the longest chain never exceeds the total work. -/
theorem criticalPath_le_work {ts : List Task} (h : Acyclic ts) : criticalPath ts ≤ work ts := by
  obtain ⟨rank, hr⟩ := h
  apply foldr_max_le
  intro x hx
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
  exact Nat.le_trans (chain_le_workBelow rank hr _ _) (workBelow_le_work rank _ ts)

/-! ## Witnesses -/

/-- A diamond: `a`, then `b` and `c` in parallel, then `d`. -/
def diamond : List Task :=
  [⟨"a", 2, []⟩, ⟨"b", 3, ["a"]⟩, ⟨"c", 1, ["a"]⟩, ⟨"d", 2, ["b", "c"]⟩]

/-- Two machines: `b` and `c` side by side. -/
def diamondPlan : List Placed :=
  [⟨"a", 0, 0⟩, ⟨"b", 0, 2⟩, ⟨"c", 1, 2⟩, ⟨"d", 0, 5⟩]

/-- Non-vacuity of `Valid` (and of every theorem that assumes it). -/
theorem diamond_valid : Valid 2 diamond diamondPlan := by decide +kernel

theorem diamond_criticalPath : criticalPath diamond = 7 := by decide +kernel
theorem diamond_work : work diamond = 8 := by decide +kernel
theorem diamond_makespan : makespan diamond diamondPlan = 7 := by decide +kernel

/-- `makespan_ge_criticalPath`, applied: the hypothesis holds, and the bound is tight here. -/
theorem diamond_ge_criticalPath : criticalPath diamond ≤ makespan diamond diamondPlan :=
  makespan_ge_criticalPath diamond_valid

/-- `makespan_ge_work_div`, applied. -/
theorem diamond_ge_work : work diamond ≤ 2 * makespan diamond diamondPlan :=
  makespan_ge_work_div diamond_valid

/-- `makespan_ge_max`, applied: `max 7 4 ≤ 7`. -/
theorem diamond_ge_max : max (criticalPath diamond) ((work diamond + 2 - 1) / 2) ≤ makespan diamond diamondPlan :=
  makespan_ge_max diamond_valid

theorem diamond_max : max (criticalPath diamond) ((work diamond + 2 - 1) / 2) = 7 := by decide +kernel

/-- Non-vacuity of `Acyclic`. -/
theorem acyclic_witness : Acyclic diamond :=
  ⟨fun s => if s = "a" then 0 else if s = "d" then 2 else 1, by decide +kernel⟩

/-- `criticalPath_le_work`, applied. -/
theorem diamond_criticalPath_le_work : criticalPath diamond ≤ work diamond :=
  criticalPath_le_work acyclic_witness

/-- A two-task cycle is not acyclic: the hypothesis is not trivially true. -/
theorem cyclic_not_acyclic : ¬ Acyclic [⟨"a", 1, ["b"]⟩, ⟨"b", 1, ["a"]⟩] := by
  intro ⟨rank, hr⟩
  have h1 := hr ⟨"a", 1, ["b"]⟩ (by simp) "b" (by simp)
  have h2 := hr ⟨"b", 1, ["a"]⟩ (by simp) "a" (by simp)
  simp only at h1 h2
  omega

/-- One machine, tasks back to back in a topological order (`a`, `b`, `c`, `d`). -/
def oneMachinePlan : List Placed :=
  [⟨"a", 0, 0⟩, ⟨"b", 0, 2⟩, ⟨"c", 0, 5⟩, ⟨"d", 0, 6⟩]

theorem oneMachine_valid : Valid 1 diamond oneMachinePlan := by decide +kernel

/-- With one machine the makespan is at least the work, and the back-to-back schedule has exactly the work as its makespan. -/
theorem oneMachineWitness :
    work diamond ≤ makespan diamond oneMachinePlan ∧ makespan diamond oneMachinePlan = work diamond :=
  ⟨one_machine_is_work oneMachine_valid, by decide +kernel⟩

/-- A pure chain of four tasks. -/
def chain4 : List Task :=
  [⟨"t1", 2, []⟩, ⟨"t2", 3, ["t1"]⟩, ⟨"t3", 1, ["t2"]⟩, ⟨"t4", 4, ["t3"]⟩]

/-- A chain runs on two machines no faster than on one: here everything is placed back to back, the second machine idle. -/
def chain4Plan : List Placed := [⟨"t1", 0, 0⟩, ⟨"t2", 1, 2⟩, ⟨"t3", 0, 5⟩, ⟨"t4", 1, 6⟩]

/-- A pure chain has `criticalPath = work`: the bound is the same for every number of machines, so extra machines lower nothing. -/
theorem chain_binds :
    criticalPath chain4 = work chain4 ∧ Valid 2 chain4 chain4Plan ∧ makespan chain4 chain4Plan = work chain4 ∧
    (∀ m ps, Valid m chain4 ps → work chain4 ≤ makespan chain4 ps) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro m ps hv
  have h1 := makespan_ge_criticalPath hv
  have h2 : criticalPath chain4 = work chain4 := by decide +kernel
  omega

/-- Seven independent unit tasks. -/
def units7 : List Task :=
  [⟨"u1", 1, []⟩, ⟨"u2", 1, []⟩, ⟨"u3", 1, []⟩, ⟨"u4", 1, []⟩, ⟨"u5", 1, []⟩, ⟨"u6", 1, []⟩, ⟨"u7", 1, []⟩]

/-- Three machines, three time steps. -/
def units7Plan : List Placed :=
  [⟨"u1", 0, 0⟩, ⟨"u2", 1, 0⟩, ⟨"u3", 2, 0⟩, ⟨"u4", 0, 1⟩, ⟨"u5", 1, 1⟩, ⟨"u6", 2, 1⟩, ⟨"u7", 0, 2⟩]

/-- `n` independent unit tasks on `m` machines: the chain bound is 1, the work bound is `ceil(n/m)` (here `ceil(7/3) = 3`), every valid schedule is at least 3, and one valid schedule reaches 3. -/
theorem parallel_binds :
    criticalPath units7 = 1 ∧ (work units7 + 3 - 1) / 3 = 3 ∧ Valid 3 units7 units7Plan ∧
    makespan units7 units7Plan = 3 ∧ (∀ ps, Valid 3 units7 ps → 3 ≤ makespan units7 ps) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro ps hv
  have h := makespan_ge_max hv
  have h2 : (work units7 + 3 - 1) / 3 = 3 := by decide +kernel
  omega

end LungSpec.Parallel
