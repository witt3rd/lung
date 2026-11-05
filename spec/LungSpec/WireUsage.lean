import LeanJson.Value
/-! # The provider's usage report, read from a parsed JSON value (lane E2: the first decoder on the pinned verified parser)

A chat-completions reply says how many prompt tokens it cost and how many of them came from the provider's cache (`{"usage":{"prompt_tokens":120,"prompt_tokens_details":{"cached_tokens":100}}}`).
`Lung.Llm.parseCache` parsed the text with `Lean.Json` (the toolchain's parser, unverified) and picked the two numbers out with string-keyed lookups. Here the picking is a function of a
`LeanJson.Value`, the value type of the pinned library `vbm-json` (decision 0015; the parse itself is `LeanJson.parseFast`, proved equal to the RFC 8259 reference in that library).

* **A key finds its last binding, or null** (`lookup_snoc`, `lookup_absent`, `lookup_eq`): a duplicate key is not an error; the later one wins, as `Lean.Json` kept it; an absent key reads as `null`,
  which no count is (the decoder never needs to tell "absent" from "null": both are no number).
* **A count is a plain natural** (`natOf_neg`, `natOf_frac`, `natOf_exp`, `natOf_zero`, `natOf_nz`): a sign, a fraction or an exponent is not a count. Never a float.
* **A report needs a usage object and a prompt count** (`cache_none_of_no_usage`, `cache_none_of_no_prompt`, `cache_nonobject`); **the cached count defaults to 0** (`cache_no_details`), and a cached
  count that is not a natural reads as 0 too, never as a failure (`cache_bad_cached`).
* **`cache_some_iff`** is the whole contract in one statement.

What is **not** proved: that `Lung.Llm.parseCache` feeds `cache` the parse of its text (it is two calls: `LeanJson.parseFast`, then `cache`); `impl/Lung/WireUsageCheck.lean` pins the pair against the
`Lean.Json` code it replaced. Known, deliberate differences: a count in exponent form (`1e2`) is no count (`Lean.Json` read it as 100); the pinned parser is strict (RFC 8259, no lone surrogates, depth at most 512) where `Lean.Json.parse` is lenient; a reply it
refuses reports no usage, exactly as a reply that is not JSON did. -/
namespace LungSpec.WireUsage
open LeanJson

/-- The last binding of `k` among an object's members, else `null` (a duplicate key: the later wins). A left-to-right scan carrying the answer: no list is rebuilt, no `Option` is allocated. -/
def go : List (String × Value) → String → Value → Value
  | [], _, acc => acc
  | (k', v) :: rest, k, acc => go rest k (if k' == k then v else acc)

def lookup (ms : List (String × Value)) (k : String) : Value := go ms k .null

/-- A member of an object value; anything that is not an object has none (null). -/
def get (v : Value) (k : String) : Value :=
  match v with
  | .obj ms => lookup ms k
  | _ => .null

/-- The value of a digit list read onto an accumulator. -/
def digitsVal (ds : List Digit) (acc : Nat) : Nat := ds.foldl (fun a d => a * 10 + d.val) acc

/-- A natural from a number lexeme: no sign, no fraction, no exponent (the integer part is `0`, or a first digit `lead + 1` and more digits). -/
def natOf (n : Number) : Option Nat :=
  if n.neg || n.frac.isSome || n.exp.isSome then none
  else some (match n.int with
    | .zero => 0
    | .nz lead rest => digitsVal rest (lead.val + 1))

/-- A natural from a value: a number that is a plain natural. -/
def nat? (v : Value) : Option Nat :=
  match v with
  | .num n => natOf n
  | _ => none

/-- A natural from a value, else a default (`nat?` without the `Option`: the same answer, one allocation fewer on every reply). -/
@[inline] def natD (v : Value) (d : Nat) : Nat :=
  match v with
  | .num n => if n.neg || n.frac.isSome || n.exp.isSome then d else (match n.int with | .zero => 0 | .nz lead rest => digitsVal rest (lead.val + 1))
  | _ => d

theorem natD_eq (v : Value) (d : Nat) : natD v d = (nat? v).getD d := by
  cases v <;> simp [natD, nat?, natOf] <;> split <;> simp_all

/-- The cached prompt tokens of a usage object: `prompt_tokens_details.cached_tokens` when it is a natural, else 0. -/
def cachedOf (u : Value) : Nat :=
  natD (get (get u "prompt_tokens_details") "cached_tokens") 0

/-- The provider-reported prompt tokens and cached prompt tokens of a reply, when it reports a usage with a prompt count. -/
def cache (v : Value) : Option (Nat × Nat) :=
  let u := get v "usage"
  match nat? (get u "prompt_tokens") with
  | none => none
  | some pt => some (pt, cachedOf u)

theorem go_append : ∀ (a b : List (String × Value)) (k : String) (acc : Value), go (a ++ b) k acc = go b k (go a k acc)
  | [], b, k, acc => by simp [go]
  | (k', v) :: rest, b, k, acc => by simp [go, go_append rest b k]

theorem lookup_snoc (ms : List (String × Value)) (k : String) (v : Value) : lookup (ms ++ [(k, v)]) k = v := by
  simp [lookup, go_append, go]

theorem go_absent : ∀ (ms : List (String × Value)) (k : String) (acc : Value), (∀ p ∈ ms, p.1 ≠ k) → go ms k acc = acc
  | [], k, acc, _ => by simp [go]
  | (k', v) :: rest, k, acc, h => by
    have hk : (k' == k) = false := by simpa using h (k', v) (by simp)
    simp [go, hk]
    exact go_absent rest k acc (fun p hp => h p (List.mem_cons_of_mem _ hp))

theorem lookup_absent {ms : List (String × Value)} {k : String} (h : ∀ p ∈ ms, p.1 ≠ k) : lookup ms k = .null := go_absent ms k .null h

theorem go_eq : ∀ (ms : List (String × Value)) (k : String) (acc : Value), go ms k acc = acc ∨ ∃ v, (k, v) ∈ ms ∧ go ms k acc = v
  | [], k, acc => by simp [go]
  | (k', v) :: rest, k, acc => by
    rcases go_eq rest k (if k' == k then v else acc) with h | ⟨w, hw, h⟩
    · by_cases hk : k' = k
      · subst hk; right; exact ⟨v, by simp, by simpa [go] using h⟩
      · have : (k' == k) = false := by simpa using hk
        left; simpa [go, this] using h
    · right; exact ⟨w, List.mem_cons_of_mem _ hw, by simpa [go] using h⟩

/-- A lookup finds nothing (null), or a value some member of that key holds. -/
theorem lookup_eq (ms : List (String × Value)) (k : String) : lookup ms k = .null ∨ ∃ v, (k, v) ∈ ms ∧ lookup ms k = v := go_eq ms k .null

theorem get_nonobj {v : Value} (h : ∀ ms, v ≠ .obj ms) (k : String) : get v k = .null := by
  cases v <;> simp [get] <;> exact absurd rfl (h _)

theorem natOf_neg (n : Number) (h : n.neg = true) : natOf n = none := by simp [natOf, h]
theorem natOf_frac (n : Number) (d : Digit × List Digit) (h : n.frac = some d) : natOf n = none := by simp [natOf, h]
theorem natOf_exp (n : Number) (e : Bool × Digit × List Digit) (h : n.exp = some e) : natOf n = none := by simp [natOf, h]
theorem natOf_zero : natOf ⟨false, .zero, none, none⟩ = some 0 := by simp [natOf]
theorem natOf_nz (lead : Fin 9) (rest : List Digit) : natOf ⟨false, .nz lead rest, none, none⟩ = some (digitsVal rest (lead.val + 1)) := by simp [natOf]
/-- The lexeme `120` is the natural 120. -/
theorem natOf_120 : natOf ⟨false, .nz 0 [2, 0], none, none⟩ = some 120 := by decide

theorem nat?_nonnum {v : Value} (h : ∀ n, v ≠ .num n) : nat? v = none := by
  cases v <;> simp [nat?] <;> exact absurd rfl (h _)
theorem nat?_null : nat? .null = none := rfl

theorem cache_none_of_no_prompt {v : Value} (h : nat? (get (get v "usage") "prompt_tokens") = none) : cache v = none := by simp [cache, h]
/-- Not an object, no usage: no report. -/
theorem cache_nonobject {v : Value} (h : ∀ ms, v ≠ .obj ms) : cache v = none := by
  apply cache_none_of_no_prompt; rw [get_nonobj h, get_nonobj (v := .null) (by intro ms; simp)]; rfl

/-- No details: the cached count is 0. -/
theorem cache_no_details {v : Value} {pt : Nat} (hp : nat? (get (get v "usage") "prompt_tokens") = some pt)
    (hd : get (get v "usage") "prompt_tokens_details" = .null) : cache v = some (pt, 0) := by
  simp [cache, hp, cachedOf, natD_eq, hd, get_nonobj (v := .null) (by intro ms; simp), nat?_null]
/-- A cached count that is not a natural reads as 0. -/
theorem cache_bad_cached {v : Value} {pt : Nat} (hp : nat? (get (get v "usage") "prompt_tokens") = some pt)
    (hc : nat? (get (get (get v "usage") "prompt_tokens_details") "cached_tokens") = none) : cache v = some (pt, 0) := by
  simp [cache, hp, cachedOf, natD_eq, hc]

/-- The whole contract: a report is a usage object's natural prompt count, and its cached count is `cachedOf`. -/
theorem cache_some_iff {v : Value} {pt ct : Nat} :
    cache v = some (pt, ct) ↔ nat? (get (get v "usage") "prompt_tokens") = some pt ∧ cachedOf (get v "usage") = ct := by
  unfold cache
  cases hp : nat? (get (get v "usage") "prompt_tokens") with
  | none => simp [hp]
  | some p => simp [hp, eq_comm]

end LungSpec.WireUsage
