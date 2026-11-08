import Lean.Data.Json
import Std.Data.TreeMap.Raw.Lemmas
/-! # Reading JSON objects field by field: generic readers for any record the agent persists

Moved from `LungSpec.Records` unchanged (the names too), so that the core reads its own records without importing the fleet's. -/
open Lean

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

theorem getNat_coe (n : Nat) : (n : Json).getNat? = .ok n := by unfold Json.getNat?; rfl

namespace Records

/-- A key of an object built by `Json.mkObj` reads back its value, when the keys are distinct. (Proved once, for every key, so that no
record's round trip has to evaluate Lean's tree of keys.) -/
theorem mkObj_get (l : List (String × Json)) (ks : List String) (hk : l.map Prod.fst = ks) (hl : ks.Nodup)
    {k : String} {v : Json} (hm : (k, v) ∈ l) : (Json.mkObj l).getObjVal? k = .ok v := by
  have hp : l.Pairwise (fun a b => ¬ compare a.1 b.1 = .eq) := by
    subst hk
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map] at hl
    exact hl.imp fun h hc => h (Std.compare_eq_iff_eq.mp hc)
  have := Std.TreeMap.Raw.getElem?_ofList_of_mem (cmp := compare) (k := k) (k' := k) (by simp) hp hm
  simp only [Json.mkObj, Json.getObjVal?]
  have h2 : (Std.TreeMap.Raw.ofList l compare).get? k = some v := this
  rw [h2]; rfl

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
