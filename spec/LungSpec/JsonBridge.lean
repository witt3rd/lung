import Lean.Data.Json
import LeanJson.Compat
import Std.Data.TreeMap.Raw.WF
import Std.Data.TreeMap.Raw.Lemmas
/-! # LungSpec.JsonBridge: temporary AST bridge between `Lean.Json` and `LeanJson.Compat.Json`

TEMPORARY(until: all `Lean.Data.Json` importers migrate to `LeanJson.Compat` per `docs/studies/binary-diet/replan.md`).
Converts between `Lean.Json` / `Lean.JsonNumber` and `LeanJson.Compat.Json` / `LeanJson.Compat.JsonNumber`.
Deleted in the final Binary diet cleanup slice. -/
namespace LungSpec.JsonBridge

/-- Convert `Lean.JsonNumber` to `LeanJson.Compat.JsonNumber`. -/
def numOfLean (n : Lean.JsonNumber) : LeanJson.Compat.JsonNumber :=
  ⟨n.mantissa, n.exponent⟩

/-- Convert `LeanJson.Compat.JsonNumber` to `Lean.JsonNumber`. -/
def numToLean (n : LeanJson.Compat.JsonNumber) : Lean.JsonNumber :=
  ⟨n.mantissa, n.exponent⟩

mutual
def ofLean : Lean.Json → LeanJson.Compat.Json
  | .null => .null
  | .bool b => .bool b
  | .num n => .num (numOfLean n)
  | .str s => .str s
  | .arr a => .arr (ofLeanArr a.toList)
  | .obj m => .mkObj (ofLeanImpl m.inner.inner)
termination_by j => sizeOf j
decreasing_by
  · cases a; simp; omega
  · cases m with | mk inner => cases inner with | mk impl => simp; omega

def ofLeanArr : List Lean.Json → Array LeanJson.Compat.Json
  | [] => #[]
  | x :: xs => #[ofLean x] ++ ofLeanArr xs
termination_by l => sizeOf l

def ofLeanImpl : Std.DTreeMap.Internal.Impl String (fun _ => Lean.Json) → List (String × LeanJson.Compat.Json)
  | .leaf => []
  | .inner _ k v l r => ofLeanImpl l ++ (k, ofLean v) :: ofLeanImpl r
termination_by t => sizeOf t
end

mutual
/-- Convert `LeanJson.Compat.Json` to `Lean.Json`. -/
def toLean : LeanJson.Compat.Json → Lean.Json
  | .null => .null
  | .bool b => .bool b
  | .num n => .num (numToLean n)
  | .str s => .str s
  | .arr a => .arr (toLeanArr a.toList)
  | .obj m => .mkObj (toLeanObj m.entries)
termination_by j => sizeOf j
decreasing_by
  · cases a; simp; omega
  · cases m; simp; omega

def toLeanArr : List LeanJson.Compat.Json → Array Lean.Json
  | [] => #[]
  | x :: xs => #[toLean x] ++ toLeanArr xs
termination_by l => sizeOf l

def toLeanObj : List (String × LeanJson.Compat.Json) → List (String × Lean.Json)
  | [] => []
  | (k, v) :: xs => (k, toLean v) :: toLeanObj xs
termination_by l => sizeOf l
end

theorem ofLeanImpl_eq_toList (t : Std.DTreeMap.Internal.Impl String (fun _ => Lean.Json)) :
    ofLeanImpl t = (Std.DTreeMap.Internal.Impl.Const.toList t).map (fun p => (p.1, ofLean p.2)) := by
  have hfold : ∀ (t : Std.DTreeMap.Internal.Impl String (fun _ => Lean.Json)) (acc : List (String × Lean.Json)),
      ofLeanImpl t ++ acc.map (fun p => (p.1, ofLean p.2)) =
      (Std.DTreeMap.Internal.Impl.foldr (fun k v l => (k, v) :: l) acc t).map (fun p => (p.1, ofLean p.2)) := by
    intro t
    induction t with
    | leaf => intro acc; simp [ofLeanImpl, Std.DTreeMap.Internal.Impl.foldr, Std.DTreeMap.Internal.Impl.foldrM]
    | inner sz k v l r ihl ihr =>
      intro acc
      simp only [ofLeanImpl, Std.DTreeMap.Internal.Impl.foldr, Std.DTreeMap.Internal.Impl.foldrM, Id.run_bind, Id.run_pure, List.append_assoc, List.cons_append]
      rw [ihr acc]
      simpa [Std.DTreeMap.Internal.Impl.foldr, List.map_cons] using ihl ((k, v) :: Std.DTreeMap.Internal.Impl.foldr (fun k v l => (k, v) :: l) acc r)
  simpa [Std.DTreeMap.Internal.Impl.Const.toList] using hfold t []

private theorem lookup_insertEntry_ne {α : Type} {k k' : String} {v : α} (hne : k ≠ k') :
    ∀ l : List (String × α), LeanJson.Compat.SMap.lookup k (LeanJson.Compat.SMap.insertEntry k' v l) = LeanJson.Compat.SMap.lookup k l
  | [] => by simp [LeanJson.Compat.SMap.insertEntry, LeanJson.Compat.SMap.lookup, hne]
  | (k'', v'') :: t => by
    unfold LeanJson.Compat.SMap.insertEntry
    split
    · simp [LeanJson.Compat.SMap.lookup, hne]
    · split
      · rename_i heq; subst heq; simp [LeanJson.Compat.SMap.lookup, hne]
      · by_cases h1 : k = k''
        · subst h1; simp [LeanJson.Compat.SMap.lookup]
        · simp [LeanJson.Compat.SMap.lookup, h1, lookup_insertEntry_ne hne t]

private theorem get?_ofList_of_nodup {α : Type} (l : List (String × α)) (k : String) (v : α)
    (hnd : (l.map Prod.fst).Nodup) (hm : (k, v) ∈ l) : (LeanJson.Compat.SMap.ofList l).get? k = some v := by
  have key : ∀ (m : LeanJson.Compat.SMap α) (rest : List (String × α)),
      (rest.map Prod.fst).Nodup → (∀ p ∈ rest, p.1 ≠ k) →
      (rest.foldl (fun acc p => acc.insert p.1 p.2) m).get? k = m.get? k := by
    intro m rest
    induction rest generalizing m with
    | nil => intro _ _; rfl
    | cons p t ih =>
      intro hnd' hne
      rw [List.foldl_cons, ih _ (List.nodup_cons.1 hnd').2 (fun q hq => hne q (List.mem_cons_of_mem _ hq))]
      exact lookup_insertEntry_ne (Ne.symm (hne p (List.mem_cons_self ..))) m.entries
  have go : ∀ (m : LeanJson.Compat.SMap α) (rest : List (String × α)),
      (rest.map Prod.fst).Nodup → (k, v) ∈ rest →
      (rest.foldl (fun acc p => acc.insert p.1 p.2) m).get? k = some v := by
    intro m rest hnd' hm'
    induction rest generalizing m with
    | nil => simp at hm'
    | cons p t ih =>
      rw [List.map_cons, List.nodup_cons] at hnd'
      rcases List.mem_cons.1 hm' with rfl | ht
      · rw [List.foldl_cons, key _ t hnd'.2 (fun q hq hqk => hnd'.1 (List.mem_map.2 ⟨q, hq, hqk⟩))]
        exact LeanJson.Compat.SMap.get?_insert m k v
      · exact ih _ hnd'.2 ht
  exact go LeanJson.Compat.SMap.empty l hnd hm

theorem ofLean_getObjVal?_of_wf (m : Std.TreeMap.Raw String Lean.Json) (hwf : m.WF) (k : String) (v : Lean.Json)
    (hget : m[k]? = some v) : (ofLean (.obj m)).getObjVal? k = .ok (ofLean v) := by
  rw [ofLean, ofLeanImpl_eq_toList]
  have hmem : (k, v) ∈ m.toList := (Std.TreeMap.Raw.mem_toList_iff_getElem?_eq_some hwf).2 hget
  have hdist := Std.TreeMap.Raw.distinct_keys_toList hwf
  have hnd : (m.toList.map Prod.fst).Nodup := by
    unfold List.Nodup
    rw [List.pairwise_map]
    exact hdist.imp (fun {a b} hab heq => hab (by simp [heq]))
  have hnd2 : ((m.toList.map (fun p => (p.1, ofLean p.2))).map Prod.fst).Nodup := by
    rw [List.map_map]
    exact hnd
  have hmem2 : (k, ofLean v) ∈ m.toList.map (fun p => (p.1, ofLean p.2)) :=
    List.mem_map.2 ⟨(k, v), hmem, rfl⟩
  exact LeanJson.Compat.Json.getObjVal?_obj _ _ _ (get?_ofList_of_nodup _ k (ofLean v) hnd2 hmem2)

theorem ofLean_mkObj_get (l : List (String × Lean.Json)) (k : String) (v : Lean.Json)
    (distinct : l.Pairwise (fun a b => ¬ compare a.1 b.1 = .eq)) (mem : (k, v) ∈ l) :
    (ofLean (Lean.Json.mkObj l)).getObjVal? k = .ok (ofLean v) :=
  ofLean_getObjVal?_of_wf (Std.TreeMap.Raw.ofList l compare) Std.TreeMap.Raw.WF.ofList k v
    (Std.TreeMap.Raw.getElem?_ofList_of_mem (k := k) (k' := k) (by simp) distinct mem)

private theorem lookup_mem {α : Type} {k : String} {v : α} :
    ∀ {xs : List (String × α)}, LeanJson.Compat.SMap.lookup k xs = some v → (k, v) ∈ xs
  | [] => by simp [LeanJson.Compat.SMap.lookup]
  | (k', v') :: t => by
    unfold LeanJson.Compat.SMap.lookup
    split
    · intro h; simp at h; rcases h with rfl; simp_all
    · intro h; exact List.mem_cons_of_mem _ (lookup_mem h)

theorem toLean_getObjVal?_of_wf (m : LeanJson.Compat.SMap LeanJson.Compat.Json) (hwf : m.WF) (k : String) (v : LeanJson.Compat.Json)
    (hget : m.get? k = some v) : (toLean (.obj m)).getObjVal? k = .ok (toLean v) := by
  have hmem : (k, v) ∈ m.entries := lookup_mem hget
  have hmem2 : (k, toLean v) ∈ toLeanObj m.entries := by
    clear hget hwf
    generalize m.entries = es at hmem ⊢
    induction es with
    | nil => simp at hmem
    | cons p t ih =>
      rcases List.mem_cons.1 hmem with rfl | ht
      · rw [toLeanObj.eq_def]; exact List.mem_cons_self ..
      · rw [toLeanObj.eq_def]; exact List.mem_cons_of_mem _ (ih ht)
  have hkeys : (toLeanObj m.entries).map Prod.fst = m.entries.map Prod.fst := by
    clear hget hwf hmem hmem2
    generalize m.entries = es
    induction es with
    | nil => rw [toLeanObj.eq_def]; rfl
    | cons p t ih => rw [toLeanObj.eq_def]; simp [ih]
  have hdist : (toLeanObj m.entries).Pairwise (fun a b => ¬ compare a.1 b.1 = .eq) := by
    have hnd : (m.entries.map Prod.fst).Nodup := LeanJson.Compat.SMap.keys_nodup hwf
    rw [← hkeys] at hnd
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map] at hnd
    exact hnd.imp fun h hc => h (Std.compare_eq_iff_eq.mp hc)
  have hget2 := Std.TreeMap.Raw.getElem?_ofList_of_mem (cmp := compare) (k := k) (k' := k) (by simp) hdist hmem2
  simp only [toLean, Lean.Json.mkObj, Lean.Json.getObjVal?]
  have hget3 : (Std.TreeMap.Raw.ofList (toLeanObj m.entries) compare).get? k = some (toLean v) := hget2
  rw [hget3]; rfl

theorem toLean_ofLean_mkObj_get (l : List (String × Lean.Json)) (k : String) (v : Lean.Json)
    (distinct : l.Pairwise (fun a b => ¬ compare a.1 b.1 = .eq)) (mem : (k, v) ∈ l) :
    (toLean (ofLean (Lean.Json.mkObj l))).getObjVal? k = .ok (toLean (ofLean v)) := by
  rw [Lean.Json.mkObj, ofLean, ofLeanImpl_eq_toList]
  have hwf : (Std.TreeMap.Raw.ofList l (compare : String → String → Ordering)).WF := Std.TreeMap.Raw.WF.ofList
  have hget : (Std.TreeMap.Raw.ofList l compare)[k]? = some v :=
    Std.TreeMap.Raw.getElem?_ofList_of_mem (k := k) (k' := k) (by simp) distinct mem
  have hmem : (k, v) ∈ (Std.TreeMap.Raw.ofList l compare).toList := (Std.TreeMap.Raw.mem_toList_iff_getElem?_eq_some hwf).2 hget
  have hdist := Std.TreeMap.Raw.distinct_keys_toList hwf
  have hnd : ((Std.TreeMap.Raw.ofList l compare).toList.map Prod.fst).Nodup := by
    unfold List.Nodup
    rw [List.pairwise_map]
    exact hdist.imp (fun {a b} hab heq => hab (by simp [heq]))
  have hnd2 : (((Std.TreeMap.Raw.ofList l compare).toList.map (fun p => (p.1, ofLean p.2))).map Prod.fst).Nodup := by
    rw [List.map_map]
    exact hnd
  have hmem2 : (k, ofLean v) ∈ (Std.TreeMap.Raw.ofList l compare).toList.map (fun p => (p.1, ofLean p.2)) :=
    List.mem_map.2 ⟨(k, v), hmem, rfl⟩
  exact toLean_getObjVal?_of_wf _ (LeanJson.Compat.SMap.wf_ofList _) k (ofLean v) (get?_ofList_of_nodup _ k (ofLean v) hnd2 hmem2)

theorem toLean_mkObj_get (l : List (String × LeanJson.Compat.Json)) (ks : List String) (hk : l.map Prod.fst = ks) (hl : ks.Nodup)
    {k : String} {v : LeanJson.Compat.Json} (hm : (k, v) ∈ l) :
    (toLean (LeanJson.Compat.Json.mkObj l)).getObjVal? k = .ok (toLean v) :=
  toLean_getObjVal?_of_wf _ (LeanJson.Compat.SMap.wf_ofList l) k v (get?_ofList_of_nodup l k v (hk ▸ hl) hm)

theorem toLeanArr_map_str (l : List String) :
    toLeanArr (l.map LeanJson.Compat.Json.str) = (l.map Lean.Json.str).toArray := by
  induction l with
  | nil => rw [List.map_nil, toLeanArr.eq_1]; rfl
  | cons x xs ih =>
    rw [List.map_cons, toLeanArr.eq_2, ih, toLean.eq_4]
    simp [List.map_cons]

end LungSpec.JsonBridge

namespace LungSpec.LeanRecords

/-- A string field, `""` if it is missing or not a string (temporary `Lean.Json` copy for unmigrated callers). -/
def jstr (j : Lean.Json) (k : String) : String := ((j.getObjVal? k).toOption.bind (·.getStr?.toOption)).getD ""

/-- A natural-number field, `0` if it is missing or not a natural number (temporary `Lean.Json` copy for unmigrated callers). -/
def jnat (j : Lean.Json) (k : String) : Nat := ((j.getObjVal? k).toOption.bind (·.getNat?.toOption)).getD 0

/-- A boolean field, `false` if it is missing or not a boolean (temporary `Lean.Json` copy for unmigrated callers). -/
def jbool (j : Lean.Json) (k : String) : Bool := ((j.getObjVal? k).toOption.bind (·.getBool?.toOption)).getD false

/-- A required natural-number field (temporary `Lean.Json` copy for unmigrated callers). -/
def jreq (j : Lean.Json) (k : String) : Option Nat := (j.getObjVal? k).toOption.bind (·.getNat?.toOption)

theorem getNat_coe (n : Nat) : (n : Lean.Json).getNat? = .ok n := by unfold Lean.Json.getNat?; rfl

theorem mkObj_get (l : List (String × Lean.Json)) (ks : List String) (hk : l.map Prod.fst = ks) (hl : ks.Nodup)
    {k : String} {v : Lean.Json} (hm : (k, v) ∈ l) : (Lean.Json.mkObj l).getObjVal? k = .ok v := by
  have hp : l.Pairwise (fun a b => ¬ compare a.1 b.1 = .eq) := by
    subst hk
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map] at hl
    exact hl.imp fun h hc => h (Std.compare_eq_iff_eq.mp hc)
  have := Std.TreeMap.Raw.getElem?_ofList_of_mem (cmp := compare) (k := k) (k' := k) (by simp) hp hm
  simp only [Lean.Json.mkObj, Lean.Json.getObjVal?]
  have h2 : (Std.TreeMap.Raw.ofList l compare).get? k = some v := this
  rw [h2]; rfl

theorem jstr_of {j : Lean.Json} {k s : String} (h : j.getObjVal? k = .ok (Lean.Json.str s)) : jstr j k = s := by
  simp [jstr, h, Lean.Json.getStr?, Except.toOption, pure, Except.pure]

theorem jnat_of {j : Lean.Json} {k : String} {n : Nat} (h : j.getObjVal? k = .ok (n : Lean.Json)) : jnat j k = n := by
  simp [jnat, h, getNat_coe, Except.toOption]

theorem jbool_of {j : Lean.Json} {k : String} {b : Bool} (h : j.getObjVal? k = .ok (Lean.Json.bool b)) : jbool j k = b := by
  simp [jbool, h, Lean.Json.getBool?, Except.toOption, pure, Except.pure]

theorem jreq_of {j : Lean.Json} {k : String} {n : Nat} (h : j.getObjVal? k = .ok (n : Lean.Json)) : jreq j k = some n := by
  simp [jreq, h, getNat_coe, Except.toOption]

end LungSpec.LeanRecords
