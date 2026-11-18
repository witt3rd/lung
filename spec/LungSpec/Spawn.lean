/-! # Spawn: an instance when work arrives (decision 0057, "why not spawn a worker on demand")

STATUS: unwired. No `impl/` module imports it; no hook, executor or timer calls it yet.

Work arrives in the queue. A SPAWNER hears of it (a hook), accepts or refuses, and asks an EXECUTOR for one instance per item with an IDEMPOTENT spawn key; the instance CLAIMS its item
through the fenced SQL claim (lease and fencing, `pool/sql/lung.sql`) and runs it to its end, then exits. **Correctness never depends on the spawn**: a duplicate instance finds nothing to
claim, and a lost spawn is caught by the RECONCILER, the only timer, a safety net and not the hot path. This module states the spawner's rule and the reconciler's, as total functions of
typed facts. Nothing here names a provider, a host, a vendor or a tenant.

* **Facts** (`Facts`): the ready items, the instances the executor knows, the free slots the executor can start now (`freeSlots`, supplied by a port, never a number chosen here), the project's
  budget verdict per tenant (`mayFeed`: a PARAMETER; the charter's `mayFeed` over the spend window is what a driver passes, `LungSpec.Charter` is not imported so that this module
  stays unwired and independent), and the queue's delivery counter per item (`delivery`, the claim's attempt count; an addition to the item's list of facts: the key needs it).
  `Wake`, `Lanes`, `Pace` and `Tenant` are not imported either: the lane and the tenant are carried as the item's own fields and the caps arrive as `freeSlots`.
* **The hook** (`onReady`): one item became ready. Refuse `alreadyLive` when an instance for it is live; `noBudget` when `mayFeed` refuses its budget key; `noCapacity` when `freeSlots = 0`;
  else spawn with `spawnKey item delivery`. The hook is told the item is ready; the item's own `ready` flag is the reconciler's filter, not the hook's.
* **The reconciler** (`reconcile`): a decision for EVERY ready item that has no live instance, in item-id order, never more spawns than `freeSlots`. A queue's item ids are unique; if a
  list ever repeated an id, both copies would carry the same key, which the executor's idempotency collapses.
* **Ending** (`onInstanceEnd`): the instance leaves the list when its item finishes or its lease is lost.

Theorems: `spawnKey_injective`, `onReady_idempotent`, `onReady_respects_budget`, `onReady_respects_capacity`, `reconcile_bounded`, `reconcile_covers`, `reconcile_never_live`,
`reconcile_ordered`, `onInstanceEnd_removes_only_item`, `hook_optional`, each with a witness over small concrete facts.

What is NOT proved: that an executor starts what it is told, that the claim finds nothing for a duplicate (that is the queue's fencing, its own conformance suite), the clock of the reconciler. -/
namespace LungSpec.Spawn

/-! ## The idempotency key -/

/-- Binary digits of `n`, least significant first, over the characters `0` and `1`; structural on the fuel (`encNat` gives the fuel `n`, always enough). -/
def encFuel : Nat → Nat → List Char
  | 0, _ => []
  | f + 1, n => if n = 0 then [] else (if n % 2 = 1 then '1' else '0') :: encFuel f (n / 2)

def encNat (n : Nat) : List Char := encFuel n n

def decNat : List Char → Nat
  | [] => 0
  | c :: cs => (if c = '1' then 1 else 0) + 2 * decNat cs

theorem decNat_encFuel : ∀ (f n : Nat), n ≤ f → decNat (encFuel f n) = n := by
  intro f
  induction f with
  | zero => intro n h; have : n = 0 := by omega
            subst this; simp [encFuel, decNat]
  | succ f ih =>
    intro n h
    by_cases h0 : n = 0
    · subst h0; simp [encFuel, decNat]
    · have ih' := ih (n / 2) (by omega)
      by_cases hm : n % 2 = 1
      · simp [encFuel, h0, hm, decNat, ih']; omega
      · simp [encFuel, h0, hm, decNat, ih']; omega

theorem decNat_encNat (n : Nat) : decNat (encNat n) = n := decNat_encFuel n n (Nat.le_refl n)

theorem encFuel_no_bar : ∀ (f n : Nat) (c : Char), c ∈ encFuel f n → c ≠ '|' := by
  intro f
  induction f with
  | zero => intro n c h; simp [encFuel] at h
  | succ f ih =>
    intro n c h
    by_cases h0 : n = 0
    · simp [encFuel, h0] at h
    · simp only [encFuel, h0, ite_false, List.mem_cons] at h
      rcases h with h | h
      · subst h; split <;> decide
      · exact ih _ c h

theorem split_bar : ∀ (a b x y : List Char), (∀ c ∈ a, c ≠ '|') → (∀ c ∈ b, c ≠ '|') →
    a ++ '|' :: x = b ++ '|' :: y → a = b ∧ x = y := by
  intro a
  induction a with
  | nil =>
    intro b x y _ hb h
    cases b with
    | nil => simpa using h
    | cons d bs => simp at h; exact absurd h.1.symm (hb d (by simp))
  | cons c as ih =>
    intro b x y ha hb h
    cases b with
    | nil => simp at h; exact absurd h.1 (ha c (by simp))
    | cons d bs =>
      simp only [List.cons_append, List.cons.injEq] at h
      have := ih bs x y (fun e he => ha e (by simp [he])) (fun e he => hb e (by simp [he])) h.2
      exact ⟨by rw [h.1, this.1], this.2⟩

/-- The spawn key: the delivery in binary, a bar, then the item id. The digits hold no bar, so the first bar ends the delivery and the rest is the id (`spawnKey_injective`). -/
def spawnKey (item : String) (delivery : Nat) : String :=
  String.ofList (encNat delivery ++ '|' :: item.toList)

/-- **The key names its item and its delivery and nothing else**: two keys are equal exactly when both are. A hook delivered twice gives the same key, and two different deliveries never share one. -/
theorem spawnKey_injective {a b : String} {m n : Nat} (h : spawnKey a m = spawnKey b n) : a = b ∧ m = n := by
  have h1 := String.ofList_injective h
  have h2 := split_bar _ _ _ _ (fun c hc => encFuel_no_bar _ _ c hc) (fun c hc => encFuel_no_bar _ _ c hc) h1
  refine ⟨?_, ?_⟩
  · exact String.toList_injective h2.2
  · have := congrArg decNat h2.1
    unfold encNat at this
    rwa [decNat_encFuel _ _ (Nat.le_refl _), decNat_encFuel _ _ (Nat.le_refl _)] at this

example : spawnKey "job" 1 ≠ spawnKey "job" 2 := by decide +kernel
example : spawnKey "a" 3 ≠ spawnKey "b" 3 := by decide +kernel
example : spawnKey "7|x" 1 ≠ spawnKey "x" 15 := by decide +kernel
example : spawnKey "job" 2 = spawnKey "job" 2 := rfl

/-! ## Facts and decisions -/

structure Item where
  id : String
  lane : String
  tenant : Option String
  ready : Bool
  deriving DecidableEq, Repr

structure Instance where
  item : String
  delivery : Nat
  alive : Bool
  deriving DecidableEq, Repr

structure Facts where
  ready : List Item
  live : List Instance
  freeSlots : Nat
  mayFeed : String → Bool
  delivery : String → Nat

inductive Why | noBudget | noCapacity | alreadyLive
  deriving DecidableEq, Repr

inductive Decision
  | spawn (key : String) (item : String)
  | refuse (item : String) (why : Why)
  deriving DecidableEq, Repr

def Decision.item : Decision → String
  | .spawn _ i => i
  | .refuse i _ => i

def Decision.isSpawn : Decision → Bool
  | .spawn _ _ => true
  | .refuse _ _ => false

/-- An instance of the item is alive. -/
def isLive (live : List Instance) (id : String) : Bool := live.any (fun x => x.item == id && x.alive)

/-- The budget key of an item: its tenant, or `""` (the project's own budget) when it has none. -/
def budgetKey (i : Item) : String := i.tenant.getD ""

/-! ## The hook -/

def onReady (f : Facts) (item : Item) : Decision :=
  if isLive f.live item.id then .refuse item.id .alreadyLive
  else if f.mayFeed (budgetKey item) then
    (if f.freeSlots = 0 then .refuse item.id .noCapacity else .spawn (spawnKey item.id (f.delivery item.id)) item.id)
  else .refuse item.id .noBudget

/-- The instances a list of decisions starts, in order. -/
def started (f : Facts) (ds : List Decision) : List Instance :=
  ds.filterMap (fun d => match d with
    | .spawn _ i => some { item := i, delivery := f.delivery i, alive := true }
    | .refuse _ _ => none)

/-- The facts after the executor performed the spawns among `ds`: the new instances are live and the slots they took are gone. -/
def applyAll (f : Facts) (ds : List Decision) : Facts :=
  { f with live := started f ds ++ f.live, freeSlots := f.freeSlots - (ds.filter Decision.isSpawn).length }

/-- **A duplicate hook never makes two instances**: after the first spawn is performed, the same hook gives `refuse alreadyLive`. -/
theorem onReady_idempotent (f : Facts) (item : Item) {k : String} {i : String} (h : onReady f item = .spawn k i) :
    onReady (applyAll f [onReady f item]) item = .refuse item.id .alreadyLive := by
  have hi : i = item.id := by
    unfold onReady at h
    by_cases h1 : isLive f.live item.id = true
    · simp [h1] at h
    · by_cases h2 : f.mayFeed (budgetKey item) = true
      · by_cases h3 : f.freeSlots = 0
        · simp [h1, h2, h3] at h
        · simp [h1, h2, h3] at h; exact h.2.symm
      · simp [h1, h2] at h
  subst hi
  rw [h]
  simp [onReady, applyAll, started, isLive, List.filter]

example : onReady { ready := [], live := [], freeSlots := 1, mayFeed := fun _ => true, delivery := fun _ => 0 }
    ⟨"a", "l", none, true⟩ = .spawn (spawnKey "a" 0) "a" := by decide +kernel

example : onReady (applyAll { ready := [], live := [], freeSlots := 1, mayFeed := fun _ => true, delivery := fun _ => 0 }
    [.spawn (spawnKey "a" 0) "a"]) ⟨"a", "l", none, true⟩ = .refuse "a" .alreadyLive := by decide +kernel

/-- **A refused budget never spawns.** -/
theorem onReady_respects_budget (f : Facts) (item : Item) (h : f.mayFeed (budgetKey item) = false) (k i : String) :
    onReady f item ≠ .spawn k i := by
  unfold onReady
  by_cases h1 : isLive f.live item.id = true <;> simp [h1, h]

example : onReady { ready := [], live := [], freeSlots := 1, mayFeed := fun _ => false, delivery := fun _ => 0 }
    ⟨"a", "l", some "t", true⟩ = .refuse "a" .noBudget := by decide +kernel

/-- **No free slot, no spawn.** -/
theorem onReady_respects_capacity (f : Facts) (item : Item) (h : f.freeSlots = 0) (k i : String) :
    onReady f item ≠ .spawn k i := by
  unfold onReady
  by_cases h1 : isLive f.live item.id = true <;> by_cases h2 : f.mayFeed (budgetKey item) = true <;> simp [h1, h2, h]

example : onReady { ready := [], live := [], freeSlots := 0, mayFeed := fun _ => true, delivery := fun _ => 0 }
    ⟨"a", "l", none, true⟩ = .refuse "a" .noCapacity := by decide +kernel

/-! ## The reconciler -/

/-- Insertion into a list sorted by item id (structural). -/
def insertItem (x : Item) : List Item → List Item
  | [] => [x]
  | y :: ys => if x.id ≤ y.id then x :: y :: ys else y :: insertItem x ys

def sortItems : List Item → List Item
  | [] => []
  | x :: xs => insertItem x (sortItems xs)

theorem mem_insertItem (a : Item) : ∀ (l : List Item) (x : Item), x ∈ insertItem a l ↔ x = a ∨ x ∈ l := by
  intro l x
  induction l with
  | nil => simp [insertItem]
  | cons y ys ih =>
    unfold insertItem
    split
    · simp
    · simp [ih]
      exact ⟨fun h => by rcases h with h | h | h <;> simp [h], fun h => by rcases h with h | h | h <;> simp [h]⟩

theorem mem_sortItems : ∀ (l : List Item) (x : Item), x ∈ sortItems l ↔ x ∈ l := by
  intro l x
  induction l with
  | nil => simp [sortItems]
  | cons y ys ih => simp [sortItems, mem_insertItem, ih]

theorem sorted_insertItem (a : Item) : ∀ (l : List Item), List.Pairwise (fun x y : Item => x.id ≤ y.id) l →
    List.Pairwise (fun x y : Item => x.id ≤ y.id) (insertItem a l) := by
  intro l
  induction l with
  | nil => intro _; simp [insertItem]
  | cons y ys ih =>
    intro h
    rw [List.pairwise_cons] at h
    unfold insertItem
    split
    · rename_i hle
      rw [List.pairwise_cons, List.pairwise_cons]
      refine ⟨?_, h.1, h.2⟩
      intro z hz
      rcases List.mem_cons.mp hz with hz | hz
      · rw [hz]; exact hle
      · exact String.le_trans hle (h.1 z hz)
    · rename_i hlt
      rw [List.pairwise_cons]
      refine ⟨?_, ih h.2⟩
      intro z hz
      rcases (mem_insertItem a ys z).mp hz with hz | hz
      · rw [hz]
        rcases String.le_total a.id y.id with h1 | h1
        · exact absurd h1 hlt
        · exact h1
      · exact h.1 z hz

theorem sorted_sortItems : ∀ (l : List Item), List.Pairwise (fun x y : Item => x.id ≤ y.id) (sortItems l) := by
  intro l
  induction l with
  | nil => simp [sortItems]
  | cons y ys ih => exact sorted_insertItem y _ ih

/-- The items the reconciler must answer for: ready and with no live instance, in item-id order. -/
def pending (f : Facts) : List Item :=
  sortItems (f.ready.filter (fun i => i.ready && !isLive f.live i.id))

/-- One decision per item, in the list's order, with `slots` left: a budget refusal first, then a capacity refusal, else a spawn that takes a slot. -/
def plan (f : Facts) : Nat → List Item → List Decision
  | _, [] => []
  | slots, i :: is =>
    if f.mayFeed (budgetKey i) then
      (if slots = 0 then .refuse i.id .noCapacity :: plan f 0 is
       else .spawn (spawnKey i.id (f.delivery i.id)) i.id :: plan f (slots - 1) is)
    else .refuse i.id .noBudget :: plan f slots is

def reconcile (f : Facts) : List Decision := plan f f.freeSlots (pending f)

theorem plan_bounded (f : Facts) : ∀ (is : List Item) (slots : Nat), ((plan f slots is).filter Decision.isSpawn).length ≤ slots := by
  intro is
  induction is with
  | nil => intro s; simp [plan]
  | cons i is ih =>
    intro s
    unfold plan
    by_cases hb : f.mayFeed (budgetKey i) = true
    · by_cases hs : s = 0
      · subst hs; simp only [hb, ite_true, ite_true, List.filter, Decision.isSpawn]; exact ih 0
      · simp only [hb, hs, ite_true, ite_false, List.filter, Decision.isSpawn, List.length_cons]
        have := ih (s - 1); omega
    · simp only [hb]; exact ih s

/-- **Never more spawns than the executor can start now.** -/
theorem reconcile_bounded (f : Facts) : ((reconcile f).filter Decision.isSpawn).length ≤ f.freeSlots :=
  plan_bounded f (pending f) f.freeSlots

theorem plan_items (f : Facts) : ∀ (is : List Item) (slots : Nat), (plan f slots is).map Decision.item = is.map Item.id := by
  intro is
  induction is with
  | nil => intro s; simp [plan]
  | cons i is ih =>
    intro s
    unfold plan
    by_cases hb : f.mayFeed (budgetKey i) = true
    · by_cases hs : s = 0
      · simp [hb, hs, Decision.item, ih]
      · simp [hb, hs, Decision.item, ih]
    · simp [hb, Decision.item, ih]

theorem plan_covers (f : Facts) : ∀ (is : List Item) (slots : Nat) (i : Item), i ∈ is →
    ∃ d ∈ plan f slots is, d.item = i.id ∧
      ((∃ k, d = .spawn k i.id) ∨ d = .refuse i.id .noBudget ∨ d = .refuse i.id .noCapacity) := by
  intro is
  induction is with
  | nil => intro s i h; simp at h
  | cons j is ih =>
    intro s i h
    unfold plan
    by_cases hb : f.mayFeed (budgetKey j) = true
    · by_cases hs : s = 0
      · simp only [hb, hs, ite_true]
        rcases List.mem_cons.mp h with h | h
        · subst h; exact ⟨_, List.mem_cons_self, rfl, Or.inr (Or.inr rfl)⟩
        · obtain ⟨d, hd, hr⟩ := ih 0 i h
          exact ⟨d, List.mem_cons_of_mem _ hd, hr⟩
      · simp only [hb, hs, ite_true, ite_false]
        rcases List.mem_cons.mp h with h | h
        · subst h; exact ⟨_, List.mem_cons_self, rfl, Or.inl ⟨_, rfl⟩⟩
        · obtain ⟨d, hd, hr⟩ := ih (s - 1) i h
          exact ⟨d, List.mem_cons_of_mem _ hd, hr⟩
    · simp only [hb]
      rcases List.mem_cons.mp h with h | h
      · subst h; exact ⟨_, List.mem_cons_self, rfl, Or.inr (Or.inl rfl)⟩
      · obtain ⟨d, hd, hr⟩ := ih s i h
        exact ⟨d, List.mem_cons_of_mem _ hd, hr⟩

theorem mem_pending (f : Facts) (i : Item) : i ∈ pending f ↔ i ∈ f.ready ∧ i.ready = true ∧ isLive f.live i.id = false := by
  unfold pending
  rw [mem_sortItems, List.mem_filter]
  simp

/-- **Nothing is silently dropped, with no hook at all**: every ready item without a live instance gets a decision, a spawn or a refusal with a stated reason (`noBudget`, `noCapacity`). -/
theorem reconcile_covers (f : Facts) (i : Item) (hm : i ∈ f.ready) (hr : i.ready = true) (hl : isLive f.live i.id = false) :
    ∃ d ∈ reconcile f, d.item = i.id ∧
      ((∃ k, d = .spawn k i.id) ∨ d = .refuse i.id .noBudget ∨ d = .refuse i.id .noCapacity) :=
  plan_covers f (pending f) f.freeSlots i ((mem_pending f i).mpr ⟨hm, hr, hl⟩)

/-- **No spawn, and no decision at all, for an item that has a live instance.** -/
theorem reconcile_never_live (f : Facts) (d : Decision) (hd : d ∈ reconcile f) : isLive f.live d.item = false := by
  have hmem : d.item ∈ (reconcile f).map Decision.item := List.mem_map_of_mem hd
  unfold reconcile at hmem
  rw [plan_items] at hmem
  obtain ⟨i, hi, he⟩ := List.mem_map.mp hmem
  have := ((mem_pending f i).mp hi).2.2
  rw [he] at this
  exact this

/-- **Two reconcilers agree on the order**: the decisions' item ids are in non-decreasing order. -/
theorem reconcile_ordered (f : Facts) : List.Pairwise (fun a b => a ≤ b) ((reconcile f).map Decision.item) := by
  unfold reconcile
  rw [plan_items]
  unfold pending
  rw [List.pairwise_map]
  exact sorted_sortItems _

section Witness
private def wf : Facts :=
  { ready := [⟨"b", "l", none, true⟩, ⟨"a", "l", none, true⟩, ⟨"c", "l", some "t", true⟩, ⟨"d", "l", none, true⟩]
    live := [⟨"d", 1, true⟩]
    freeSlots := 1
    mayFeed := fun t => t != "t"
    delivery := fun _ => 0 }

example : reconcile wf = [.spawn (spawnKey "a" 0) "a", .refuse "b" .noCapacity, .refuse "c" .noBudget] := by decide +kernel
example : (reconcile wf).map Decision.item = ["a", "b", "c"] := by decide +kernel
example : ((reconcile wf).filter Decision.isSpawn).length ≤ wf.freeSlots := by decide +kernel
end Witness

/-! ## The end of an instance -/

/-- The instance of `item` leaves the list: its item finished or its lease was lost. -/
def onInstanceEnd (live : List Instance) (item : String) : List Instance := live.filter (fun x => x.item != item)

/-- **Only that item's instances go**: nothing of it remains, every other instance stays, and nothing is added. -/
theorem onInstanceEnd_removes_only_item (live : List Instance) (item : String) :
    (∀ x ∈ onInstanceEnd live item, x.item ≠ item) ∧ (∀ x ∈ live, x.item ≠ item → x ∈ onInstanceEnd live item) ∧
    (∀ x ∈ onInstanceEnd live item, x ∈ live) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx; simpa [onInstanceEnd] using (List.mem_filter.mp hx).2
  · intro x hx hne; simpa [onInstanceEnd, hx] using hne
  · intro x hx; exact (List.mem_filter.mp hx).1

example : onInstanceEnd [⟨"a", 1, true⟩, ⟨"b", 1, true⟩, ⟨"a", 2, false⟩] "a" = [⟨"b", 1, true⟩] := by decide +kernel

/-! ## The hook is optional -/

theorem plan_spawns_first (f : Facts) : ∀ (is : List Item) (slots : Nat), 0 < slots → (∃ i ∈ is, f.mayFeed (budgetKey i) = true) →
    ∃ d ∈ plan f slots is, d.isSpawn = true := by
  intro is
  induction is with
  | nil => intro s _ h; simp at h
  | cons j is ih =>
    intro s hs h
    unfold plan
    by_cases hb : f.mayFeed (budgetKey j) = true
    · have hs' : ¬ s = 0 := by omega
      simp only [hb, hs', ite_true, ite_false]
      exact ⟨_, List.mem_cons_self, rfl⟩
    · obtain ⟨i, hi, hfi⟩ := h
      rcases List.mem_cons.mp hi with hi | hi
      · subst hi; exact absurd hfi hb
      · simp only [hb]
        obtain ⟨d, hd, hdd⟩ := ih s hs ⟨i, hi, hfi⟩
        exact ⟨d, List.mem_cons_of_mem _ hd, hdd⟩

theorem plan_all_spawn (f : Facts) : ∀ (is : List Item) (slots : Nat), is.length ≤ slots → (∀ i ∈ is, f.mayFeed (budgetKey i) = true) →
    ∀ i ∈ is, ∃ k, Decision.spawn k i.id ∈ plan f slots is := by
  intro is
  induction is with
  | nil => intro s _ _ i h; simp at h
  | cons j is ih =>
    intro s hl hf i hi
    have hj := hf j List.mem_cons_self
    have hs : ¬ s = 0 := by simp at hl; omega
    unfold plan
    simp only [hj, hs, ite_true, ite_false]
    rcases List.mem_cons.mp hi with hi | hi
    · subst hi; exact ⟨_, List.mem_cons_self⟩
    · obtain ⟨k, hk⟩ := ih (s - 1) (by simp at hl; omega) (fun x hx => hf x (List.mem_cons_of_mem _ hx)) i hi
      exact ⟨k, List.mem_cons_of_mem _ hk⟩

/-- **With no hook at all, the reconciler alone makes progress** (one step; repeating it is the liveness argument, and no event or timer other than the reconciler is used). When a slot is free and
some pending item may be fed, the reconciler spawns; and when there is room for every pending item and every one may be fed, EVERY pending item gets its spawn in this one pass. -/
theorem hook_optional (f : Facts) :
    ((0 < f.freeSlots ∧ ∃ i ∈ pending f, f.mayFeed (budgetKey i) = true) → ∃ d ∈ reconcile f, d.isSpawn = true) ∧
    (((pending f).length ≤ f.freeSlots ∧ ∀ i ∈ pending f, f.mayFeed (budgetKey i) = true) →
      ∀ i ∈ pending f, ∃ k, Decision.spawn k i.id ∈ reconcile f) :=
  ⟨fun h => plan_spawns_first f (pending f) f.freeSlots h.1 h.2, fun h => plan_all_spawn f (pending f) f.freeSlots h.1 h.2⟩

section Progress
private def pf : Facts :=
  { ready := [⟨"b", "l", none, true⟩, ⟨"a", "l", none, true⟩], live := [], freeSlots := 2, mayFeed := fun _ => true, delivery := fun _ => 0 }

example : reconcile pf = [.spawn (spawnKey "a" 0) "a", .spawn (spawnKey "b" 0) "b"] := by decide +kernel
example : 0 < pf.freeSlots ∧ ∃ i ∈ pending pf, pf.mayFeed (budgetKey i) = true :=
  ⟨by decide, ⟨⟨"a", "l", none, true⟩, by decide +kernel, rfl⟩⟩
example : (pending pf).length ≤ pf.freeSlots := by decide +kernel
end Progress

end LungSpec.Spawn
