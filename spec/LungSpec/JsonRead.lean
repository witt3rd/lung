module

public import LeanJson.Compat

@[expose] public section

/-! # Reading JSON objects field by field: generic readers for any record the agent persists

Moved from `LungSpec.Records` unchanged (the names too), so that the core reads its own records without importing the fleet's. -/
open LeanJson.Compat

namespace LungSpec

/-! ### Reading a JSON object field by field

The decoders are lenient exactly where the journal always was: a missing or mistyped *optional* field reads as its default (`""`, `0`, `false`);
the identifying field and (since this module) the stage are required. These helpers are the reads. -/

/-- A string field, `""` if it is missing or not a string. -/
def jstr (j : Json) (k : String) : String := ((j.getObjVal? k).toOption.bind (·.getStr?.toOption)).getD ""

/-- A natural-number field, `0` if it is missing or not a natural number. -/
def jnat (j : Json) (k : String) : Nat := ((j.getObjVal? k).toOption.bind (·.getNat?.toOption)).getD 0

/-- A boolean field, `false` if it is missing or not a boolean. -/
def jbool (j : Json) (k : String) : Bool := ((j.getObjVal? k).toOption.bind (·.getBool?.toOption)).getD false

/-- A required natural-number field. -/
def jreq (j : Json) (k : String) : Option Nat := (j.getObjVal? k).toOption.bind (·.getNat?.toOption)

theorem getNat_coe (n : Nat) : (n : Json).getNat? = .ok n := rfl

namespace Records

private theorem lookup_insertEntry_ne {α : Type} {k k' : String} {v : α} (hne : k ≠ k') :
    ∀ l : List (String × α), SMap.lookup k (SMap.insertEntry k' v l) = SMap.lookup k l
  | [] => by simp +decide [SMap.insertEntry, SMap.lookup, hne]
  | (k'', v'') :: t => by
    unfold SMap.insertEntry
    split
    · simp [SMap.lookup, hne]
    · split
      · rename_i heq; subst heq; simp [SMap.lookup, hne]
      · by_cases h1 : k = k''
        · subst h1; simp [SMap.lookup]
        · simp [SMap.lookup, h1, lookup_insertEntry_ne hne t]

/-- A key of an object built by `Json.mkObj` reads back its value, when the keys are distinct. (Proved once, for every key, so that no
record's round trip has to evaluate the map of keys.) -/
theorem mkObj_get (l : List (String × Json)) (ks : List String) (hk : l.map Prod.fst = ks) (hl : ks.Nodup)
    {k : String} {v : Json} (hm : (k, v) ∈ l) : (Json.mkObj l).getObjVal? k = .ok v := by
  have hnd : (l.map Prod.fst).Nodup := hk ▸ hl
  have key : ∀ (m : SMap Json) (rest : List (String × Json)),
      (rest.map Prod.fst).Nodup → (∀ p ∈ rest, p.1 ≠ k) →
      (rest.foldl (fun acc p => acc.insert p.1 p.2) m).get? k = m.get? k := by
    intro m rest
    induction rest generalizing m with
    | nil => intro _ _; rfl
    | cons p t ih =>
      intro hnd' hne
      rw [List.foldl_cons, ih _ (List.nodup_cons.1 hnd').2 (fun q hq => hne q (List.mem_cons_of_mem _ hq))]
      exact lookup_insertEntry_ne (Ne.symm (hne p (List.mem_cons_self ..))) m.entries
  have go : ∀ (m : SMap Json) (rest : List (String × Json)),
      (rest.map Prod.fst).Nodup → (k, v) ∈ rest →
      (rest.foldl (fun acc p => acc.insert p.1 p.2) m).get? k = some v := by
    intro m rest hnd' hm'
    induction rest generalizing m with
    | nil => simp at hm'
    | cons p t ih =>
      rw [List.map_cons, List.nodup_cons] at hnd'
      rcases List.mem_cons.1 hm' with rfl | ht
      · rw [List.foldl_cons, key _ t hnd'.2 (fun q hq hqk => hnd'.1 (List.mem_map.2 ⟨q, hq, hqk⟩))]
        exact SMap.get?_insert m k v
      · exact ih _ hnd'.2 ht
  exact Json.getObjVal?_obj _ k v (go SMap.empty l hnd hm)

theorem jstr_of {j : Json} {k s : String} (h : j.getObjVal? k = .ok (Json.str s)) : jstr j k = s := by
  simp [jstr, h, Json.getStr?, Except.toOption, pure, Except.pure]

theorem jnat_of {j : Json} {k : String} {n : Nat} (h : j.getObjVal? k = .ok (n : Json)) : jnat j k = n := by
  simp [jnat, h, getNat_coe, Except.toOption]

theorem jbool_of {j : Json} {k : String} {b : Bool} (h : j.getObjVal? k = .ok (Json.bool b)) : jbool j k = b := by
  simp [jbool, h, Json.getBool?, Except.toOption, pure, Except.pure]

theorem jreq_of {j : Json} {k : String} {n : Nat} (h : j.getObjVal? k = .ok (n : Json)) : jreq j k = some n := by
  simp [jreq, h, getNat_coe, Except.toOption]

end Records

end LungSpec

end
