/-! # HostCredentials: host-side credential bindings and safe launcher words

Companion to `docs/decisions/0072-per-project-provider-profile.md` (§2, §5, §7 slice 2)
and `docs/studies/provider-profile/fallbacks.md` (§5, §8 slice 3).
Unwired spec module: imported by nothing in `impl/`.

A host profile carries only host facts: `default_launcher` (for legacy unprofiled projects)
and `credentials` (a map from credential reference to binding: `scope`, `login`, or `broker`),
scoped to `repos`. Every launcher word must belong to the safe character set (no space, quote,
or shell metacharacter). No feature flags: when wiring lands, host `model`/`classes` are deleted.
-/
namespace LungSpec
namespace HostCredentials

/-- Safe identifier / word character set (letters, digits, `-`, `_`, `.`, `/`, `:`).
No whitespace, quote, or shell metacharacter (`;`, `&`, `|`, `$`, `` ` ``, etc.). -/
def isSafeWordChar (c : Char) : Bool :=
  ('a' ≤ c ∧ c ≤ 'z') || ('A' ≤ c ∧ c ≤ 'Z') || ('0' ≤ c ∧ c ≤ '9') ||
  c == '-' || c == '_' || c == '.' || c == '/' || c == ':'

/-- A word is safe iff it is non-empty and every character is in `isSafeWordChar`. -/
def isSafeWord (w : String) : Bool :=
  !w.isEmpty && w.toList.all isSafeWordChar

/-- A launcher command is safe iff it is non-empty and every word is safe. -/
def launcherSafe (words : List String) : Bool :=
  !words.isEmpty && words.all isSafeWord

/-- Kind of credential delivery on a host. -/
inductive BindingKind where
  | scope (launcher : List String) (names : List String)
  | login (store : String)
  | broker (endpoint : String) (identity : String)
  deriving DecidableEq, Repr

/-- One host credential binding (`credentials.<ref>`). -/
structure CredentialBinding where
  ref     : String
  project : String
  kind    : BindingKind
  deriving DecidableEq, Repr

/-- Host facts relevant to provider resolution (no model/class overrides). -/
structure HostFacts where
  repos           : List String
  defaultLauncher : Option (List String)
  credentials     : List CredentialBinding
  deriving DecidableEq, Repr

/-- Lookup a credential binding by its reference. -/
def HostFacts.findBinding (h : HostFacts) (ref : String) : Option CredentialBinding :=
  h.credentials.find? (fun b => b.ref == ref)

/-- Well-formedness of a single credential binding against the host's `repos`. -/
def CredentialBinding.wellFormed (repos : List String) (b : CredentialBinding) : Bool :=
  isSafeWord b.ref &&
  b.project ∈ repos &&
  match b.kind with
  | .scope launcher names => launcherSafe launcher && launcherSafe names
  | .login store => !store.isEmpty
  | .broker endpoint identity => !endpoint.isEmpty && isSafeWord identity

/-- Well-formedness of `HostFacts`: all bindings are well-formed (and default launcher if any is safe). -/
def HostFacts.wellFormed (h : HostFacts) : Bool :=
  (match h.defaultLauncher with | none => true | some l => launcherSafe l) &&
  h.credentials.all (CredentialBinding.wellFormed h.repos)

/-- Every word in a safe launcher satisfies `isSafeWord`. -/
theorem launcher_words_safe (words : List String) (h : launcherSafe words = true)
    (w : String) (hw : w ∈ words) : isSafeWord w = true := by
  simp only [launcherSafe, Bool.and_eq_true, List.all_eq_true] at h
  exact h.2 w hw

/-- Every binding in a well-formed `HostFacts` serves a project in `h.repos`. -/
theorem binding_project_in_repos (h : HostFacts) (hwf : h.wellFormed = true)
    (b : CredentialBinding) (hb : b ∈ h.credentials) : b.project ∈ h.repos := by
  simp only [HostFacts.wellFormed, Bool.and_eq_true, List.all_eq_true] at hwf
  have hbw := hwf.2 b hb
  simp only [CredentialBinding.wellFormed, Bool.and_eq_true, decide_eq_true_eq] at hbw
  exact hbw.1.2

/-! ## Non-vacuity witnesses -/

/-- Well-formed host serving `lung` and `vbm` with Copilot login + OpenRouter `dev_work` scope. -/
def ownerHost : HostFacts :=
  { repos := ["lung", "vbm"]
  , defaultLauncher := some ["doppler", "run", "-p", "fleet", "-c", "dev_work", "--"]
  , credentials :=
      [ ⟨"copilot-sub", "lung", .login "/var/lib/lung/copilot-oauth"⟩
      , ⟨"openrouter-dev-work", "lung",
          .scope ["doppler", "run", "-p", "fleet", "-c", "dev_work", "--"]
                 ["doppler", "secrets", "names", "-p", "fleet", "-c", "dev_work"]⟩
      ] }

example : ownerHost.wellFormed = true := by decide

-- Binding for a project not in `repos` fails well-formedness.
example : ({ repos := ["lung"], defaultLauncher := none,
             credentials := [⟨"openrouter-dev-work", "other",
               .scope ["doppler", "run"] ["doppler", "names"]⟩] } : HostFacts).wellFormed = false := by decide

-- Launcher word with a space fails `launcherSafe`.
example : launcherSafe ["doppler", "bad word"] = false := by decide

end HostCredentials
end LungSpec
