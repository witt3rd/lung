/-! # ScopeMinimal: exact secret-name check for a host's scope binding

Companion to `docs/decisions/0072-per-project-provider-profile.md` (§5.2, §7 slice 6)
and `docs/studies/provider-profile/fallbacks.md` (§8 slice 3).
Unwired spec module: imported by nothing in `impl/`.

`scopeOk names requiredKeys` holds iff `names` is a permutation of `requiredKeys`:
no missing key and no extra key (e.g., a scope holding `OPENROUTER_API_KEY` and nothing else).
-/
namespace LungSpec
namespace ScopeMinimal

/-- `scopeOk names requiredKeys` is true iff `names` has the exact same multiset of keys as
`requiredKeys` (no missing keys, no extra keys, no duplicates). -/
def scopeOk (names requiredKeys : List String) : Bool :=
  names.length == requiredKeys.length &&
  requiredKeys.all (fun k => names.contains k) &&
  names.all (fun k => requiredKeys.contains k) &&
  names.eraseDups.length == names.length &&
  requiredKeys.eraseDups.length == requiredKeys.length

/-- **Exactness**: if `scopeOk names requiredKeys = true`, then every required key is in `names`
and every name in `names` is a required key. -/
theorem scopeOk_iff_exact (names requiredKeys : List String)
    (h : scopeOk names requiredKeys = true) :
    (∀ k ∈ requiredKeys, k ∈ names) ∧ (∀ k ∈ names, k ∈ requiredKeys) := by
  simp only [scopeOk, Bool.and_eq_true, List.all_eq_true, List.elem_eq_mem,
    decide_eq_true_eq, beq_iff_eq] at h
  exact ⟨fun k hk => by simpa using h.1.1.1.2 k hk,
         fun k hk => by simpa using h.1.1.2 k hk⟩

/-- **Rejects extra**: if `names` contains a key not in `requiredKeys`, `scopeOk` is `false`. -/
theorem scopeOk_rejects_extra (names requiredKeys : List String) (extra : String)
    (he : extra ∈ names) (hne : extra ∉ requiredKeys) :
    scopeOk names requiredKeys = false := by
  cases h : scopeOk names requiredKeys with
  | false => rfl
  | true => exact absurd ((scopeOk_iff_exact names requiredKeys h).2 extra he) hne

/-- **Rejects missing**: if a required key is absent from `names`, `scopeOk` is `false`. -/
theorem scopeOk_rejects_missing (names requiredKeys : List String) (missing : String)
    (hm : missing ∈ requiredKeys) (hne : missing ∉ names) :
    scopeOk names requiredKeys = false := by
  cases h : scopeOk names requiredKeys with
  | false => rfl
  | true => exact absurd ((scopeOk_iff_exact names requiredKeys h).1 missing hm) hne

/-! ## Non-vacuity witnesses (with OpenRouter `dev_work` key `OPENROUTER_API_KEY`) -/

example : scopeOk ["OPENROUTER_API_KEY"] ["OPENROUTER_API_KEY"] = true := by decide

example : scopeOk ["OPENROUTER_API_KEY", "EXTRA_SECRET"] ["OPENROUTER_API_KEY"] = false := by decide

example : scopeOk [] ["OPENROUTER_API_KEY"] = false := by decide

end ScopeMinimal
end LungSpec
