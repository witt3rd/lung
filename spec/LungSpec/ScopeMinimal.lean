import LungSpec.HostCredentials

/-! # ScopeMinimal: exact secret-name check for a host's scope binding

Companion to `docs/decisions/0072-per-project-provider-profile.md` (§5.2, §7 slice 6)
and `docs/studies/provider-profile/fallbacks.md` (§8 slice 3).

`scopeOk names requiredKeys` holds iff `names` is a permutation of `requiredKeys`:
no missing key and no extra key (e.g., a scope holding `OPENROUTER_API_KEY` and nothing else).
Also provides pure helpers for parsing scope `names` stdout (`parseNamesStdout`), extracting
`.scope` bindings from `HostCredentials.HostFacts` (`scopeCommandsOf`), and building the
`String → Option (List String)` lookup (`lookupScopeNames`).
-/
namespace LungSpec
namespace ScopeMinimal

open LungSpec.HostCredentials (HostFacts)

/-- `scopeOk names requiredKeys` is true iff `names` has the exact same multiset of keys as
`requiredKeys` (no missing keys, no extra keys, no duplicates). -/
def scopeOk (names requiredKeys : List String) : Bool :=
  names.length == requiredKeys.length &&
  requiredKeys.all (fun k => names.contains k) &&
  names.all (fun k => requiredKeys.contains k) &&
  names.eraseDups.length == names.length &&
  requiredKeys.eraseDups.length == requiredKeys.length

/-- Parse stdout of a scope `names` command into trimmed, non-empty secret names. -/
def parseNamesStdout (stdout : String) : List String :=
  stdout.splitOn "\n"
    |>.map (fun line => line.trimAscii.toString)
    |>.filter (fun line => !line.isEmpty)

/-- Extract `(binding.ref, namesCmd)` pairs for every `.scope` credential binding in `host`. -/
def scopeCommandsOf (host : HostFacts) : List (String × List String) :=
  host.credentials.filterMap fun b =>
    match b.kind with
    | .scope _ namesCmd => some (b.ref, namesCmd)
    | _ => none

/-- Build a lookup function `String → Option (List String)` from collected `(ref, names)` pairs. -/
def lookupScopeNames (entries : List (String × Option (List String))) (ref : String) :
    Option (List String) :=
  (entries.find? (fun kv => kv.1 == ref)).bind (·.2)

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

/-- Every entry returned by `parseNamesStdout` is non-empty. -/
theorem parseNamesStdout_nonempty (stdout : String) :
    ∀ s ∈ parseNamesStdout stdout, !s.isEmpty = true := by
  intro s hs
  simp only [parseNamesStdout, List.mem_filter] at hs
  exact hs.2

/-- Every pair in `scopeCommandsOf host` comes from a `.scope` binding in `host.credentials`. -/
theorem scopeCommandsOf_mem (host : HostFacts) (ref : String) (cmd : List String)
    (h : (ref, cmd) ∈ scopeCommandsOf host) :
    ∃ b ∈ host.credentials, b.ref = ref ∧ ∃ l, b.kind = .scope l cmd := by
  simp only [scopeCommandsOf, List.mem_filterMap] at h
  obtain ⟨b, hb, hmatch⟩ := h
  cases hk : b.kind with
  | scope l namesCmd =>
    rw [hk] at hmatch
    simp only [Option.some.injEq, Prod.mk.injEq] at hmatch
    exact ⟨b, hb, hmatch.1, l, hmatch.2 ▸ hk⟩
  | login _ => simp [hk] at hmatch
  | broker _ _ => simp [hk] at hmatch

/-- `lookupScopeNames` returns `none` when `entries` is empty. -/
theorem lookupScopeNames_nil (ref : String) :
    lookupScopeNames [] ref = none := rfl

/-- `lookupScopeNames` returns `v` when `(ref, v)` is at the head of `entries`. -/
theorem lookupScopeNames_cons_eq (ref : String) (v : Option (List String))
    (rest : List (String × Option (List String))) :
    lookupScopeNames ((ref, v) :: rest) ref = v := by
  simp [lookupScopeNames]

/-! ## Non-vacuity witnesses (with OpenRouter `dev_work` key `OPENROUTER_API_KEY`) -/

example : scopeOk ["OPENROUTER_API_KEY"] ["OPENROUTER_API_KEY"] = true := by decide

example : scopeOk ["OPENROUTER_API_KEY", "EXTRA_SECRET"] ["OPENROUTER_API_KEY"] = false := by decide

example : scopeOk [] ["OPENROUTER_API_KEY"] = false := by decide

example : "OPENROUTER_API_KEY" ∈ ["OPENROUTER_API_KEY"] := by decide

example : lookupScopeNames [("s1", some ["OPENROUTER_API_KEY"])] "s1" = some ["OPENROUTER_API_KEY"] := by decide

example : (scopeCommandsOf {
    repos := ["lung"], defaultLauncher := none,
    credentials :=
      [ { ref := "s1", project := "lung", kind := .scope ["doppler"] ["doppler", "secrets"] }
      , { ref := "l1", project := "lung", kind := .login "codex" } ]
  }) = [("s1", ["doppler", "secrets"])] := by decide

end ScopeMinimal
end LungSpec
