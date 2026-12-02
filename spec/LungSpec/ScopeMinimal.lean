import LungSpec.HostCredentials

/-! # ScopeMinimal: exact secret-name check for a host's scope binding

Companion to `docs/decisions/0072-per-project-provider-profile.md` (§5.2, §7 slice 6)
and `docs/studies/provider-profile/fallbacks.md` (§8 slice 3).

`scopeOk names requiredKeys` holds iff `names` is a permutation of `requiredKeys`:
no missing key and no extra key (e.g., a scope holding `OPENROUTER_API_KEY` and nothing else).
Also provides pure helpers for parsing scope `names` stdout (`parseNamesStdout`), planning
`IO.Process.SpawnArgs` (`namesSpawnArgs?`), interpreting command output (`namesFromOutput`),
checking scope minimalism from optional names (`scopeOkOpt`), extracting `.scope` bindings
from `HostCredentials.HostFacts` (`scopeCommandsOf`), building the
`String → Option (List String)` lookup (`lookupScopeNames`), and formatting minted key files
(`keyFilePath`, `keyFileParent?`, `keyFileContents`, `keyFileRights`).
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

/-- Build `IO.Process.SpawnArgs` for a non-empty scope `names` command, or `none` when empty. -/
def namesSpawnArgs? (namesCmd : List String) : Option IO.Process.SpawnArgs :=
  match namesCmd with
  | [] => none
  | cmd :: args => some { cmd := cmd, args := args.toArray }

/-- Decode process output of a scope `names` command: `none` on non-zero exit, otherwise
`some (parseNamesStdout out.stdout)`. -/
def namesFromOutput (out : IO.Process.Output) : Option (List String) :=
  if out.exitCode != 0 then none else some (parseNamesStdout out.stdout)

/-- Check `scopeOk` against an optional names list, failing closed (`false`) on `none`. -/
def scopeOkOpt (names? : Option (List String)) (requiredKeys : List String) : Bool :=
  match names? with
  | none => false
  | some names => scopeOk names requiredKeys

/-- Convert a raw key file path string into a `System.FilePath`. -/
def keyFilePath (path : String) : System.FilePath := path

/-- Return the parent directory of a key file path, if any. -/
def keyFileParent? (path : String) : Option System.FilePath :=
  (keyFilePath path).parent

/-- Format a minted secret key for writing to a key file (trailing newline). -/
def keyFileContents (secret : String) : String :=
  secret ++ "\n"

/-- Owner-only `0600` access rights for a minted key file. -/
def keyFileRights : IO.FileRight :=
  { user := { read := true, write := true } }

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

theorem namesSpawnArgs?_nil : namesSpawnArgs? [] = none := rfl

theorem namesSpawnArgs?_cons (cmd : String) (args : List String) :
    namesSpawnArgs? (cmd :: args) = some { cmd := cmd, args := args.toArray } := rfl

theorem namesFromOutput_zero (out err : String) :
    namesFromOutput ⟨0, out, err⟩ = some (parseNamesStdout out) := rfl

theorem namesFromOutput_nonzero (c : UInt32) (out err : String) (h : c ≠ 0) :
    namesFromOutput ⟨c, out, err⟩ = none := by
  simp [namesFromOutput, h]

theorem scopeOkOpt_none (requiredKeys : List String) :
    scopeOkOpt none requiredKeys = false := rfl

theorem scopeOkOpt_some (names requiredKeys : List String) :
    scopeOkOpt (some names) requiredKeys = scopeOk names requiredKeys := rfl

theorem keyFileContents_eq (secret : String) :
    keyFileContents secret = secret ++ "\n" := rfl

theorem keyFileRights_owner_only :
    keyFileRights = { user := { read := true, write := true } } := rfl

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

example : namesSpawnArgs? [] = none := rfl

example : (namesSpawnArgs? ["doppler", "secrets"]).isSome = true := rfl

example : namesFromOutput ⟨0, "OPENROUTER_API_KEY\n", ""⟩ = some (parseNamesStdout "OPENROUTER_API_KEY\n") := rfl

example : namesFromOutput ⟨1, "OPENROUTER_API_KEY\n", "err"⟩ = none := by decide

example : scopeOkOpt none ["OPENROUTER_API_KEY"] = false := rfl

example : scopeOkOpt (some ["OPENROUTER_API_KEY"]) ["OPENROUTER_API_KEY"] = true := by decide

example : keyFileContents "sk-test" = "sk-test\n" := rfl

end ScopeMinimal
end LungSpec
