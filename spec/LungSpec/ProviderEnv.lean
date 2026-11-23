import LungSpec.WorkEnv
import LungSpec.ProviderResolve
import LungSpec.Jail
/-! # ProviderEnv: environment construction from a resolved provider (isolation I6, I8)

Companion to `docs/decisions/0072-per-project-provider-profile.md` (§3, §4 I6, I8, §7 slice 5)
and `docs/studies/provider-profile/fallbacks.md` (§8 slice 3).
Unwired spec module: imported by nothing in `impl/`.

Builds the agent environment from `ProviderResolve.ResolvedProvider` while:
1. Dropping any host `agent_env` entry whose key is in `r.credentialKeys` (`env_no_credential_key`, I6);
2. Passing `LUNG_OAUTH_DIR` for `login` bindings or `LUNG_CREDENTIAL_FILE` for `broker` bindings;
3. Preserving `WorkEnv.agentEnv` byte-for-byte on the legacy path (`profile_absent_unchanged`);
4. Proving `Jail.envOps` carries no credential key or credential-file path (`tool_env_no_credential`, I8).
-/
namespace LungSpec
namespace ProviderEnv

open ProviderResolve

/-- Filter host `agent_env` entries so no credential key of the resolved provider can sneak in. -/
def filterCredentialKeys (credKeys : List String) (entries : List (String × String)) :
    List (String × String) :=
  entries.filter (fun kv => !(kv.1 ∈ credKeys))

/-- Credential-delivery member for `login` (OAuth store dir) or `broker` (per-run key file path);
empty for `scope` (delivered by launcher injection). -/
def bindingMembers (r : ResolvedProvider) : List (String × String) :=
  match r.binding with
  | .scope _ _ => []
  | .login dir => if dir.isEmpty then [] else [(WorkEnv.oauthKey, dir)]
  | .broker endpoint _ => if endpoint.isEmpty then [] else [("LUNG_CREDENTIAL_FILE", endpoint)]

/-- Build the agent environment for a resolved provider:
filters `i.profile.agentEnv` against `r.credentialKeys`, builds `WorkEnv.agentEnv` with the
resolved route (`r.model`, `r.reasoning`, `r.cache`), and appends `bindingMembers r`. -/
def agentEnvWith (resolved : Option ResolvedProvider) (i : WorkEnv.Input) :
    List (String × String) :=
  match resolved with
  | none => WorkEnv.agentEnv i
  | some r =>
    let filteredProfile : WorkEnv.Profile :=
      { i.profile with
        model := r.model
        agentEnv := filterCredentialKeys r.credentialKeys i.profile.agentEnv
        oauthDir := none }
    let resolvedRoute : WorkEnv.Route :=
      { model := r.model, reasoning := r.reasoning, cache := r.cache }
    let i' : WorkEnv.Input :=
      { i with profile := filteredProfile, route := some resolvedRoute }
    WorkEnv.agentEnv i' ++ bindingMembers r

/-- **`profile_absent_unchanged`**: with no resolved provider (`legacy`), `agentEnvWith none i`
equals `WorkEnv.agentEnv i` byte-for-byte for all inputs `i`. -/
theorem profile_absent_unchanged (i : WorkEnv.Input) :
    agentEnvWith none i = WorkEnv.agentEnv i := rfl

/-- **`route_model_from_project`**: with a resolved provider `r`, `WorkEnv.resolve` for `LUNG_MODEL`
returns `some r.model`. -/
theorem route_model_from_project (r : ResolvedProvider) (i : WorkEnv.Input)
    (hbind : ∀ kv ∈ bindingMembers r, kv.1 ≠ "LUNG_MODEL") :
    WorkEnv.resolve (agentEnvWith (some r) i) "LUNG_MODEL" = some r.model := by
  simp only [agentEnvWith]
  have h1 : ∀ l, WorkEnv.resolve (l ++ bindingMembers r) "LUNG_MODEL" = WorkEnv.resolve l "LUNG_MODEL" := by
    intro l
    unfold WorkEnv.resolve
    rw [List.foldl_append]
    have hf : ∀ (init : Option String) (xs : List (String × String)),
        (∀ kv ∈ xs, kv.1 ≠ "LUNG_MODEL") →
        xs.foldl (fun acc kv => if kv.1 = "LUNG_MODEL" then some kv.2 else acc) init = init := by
      intro init xs hxs
      induction xs generalizing init with
      | nil => rfl
      | cons x xs ih =>
        simp only [List.foldl_cons]
        have hx : x.1 ≠ "LUNG_MODEL" := hxs x (by simp)
        simp only [hx, ↓reduceIte]
        exact ih init (fun q hq => hxs q (List.mem_cons_of_mem _ hq))
    exact hf _ _ hbind
  rw [h1]
  exact WorkEnv.route_model_wins _ { model := r.model, reasoning := r.reasoning, cache := r.cache } rfl

/-- **I6 (`env_no_credential_key`)**: no member of `filterCredentialKeys r.credentialKeys ae`
has a key in `r.credentialKeys`. -/
theorem env_no_credential_key (credKeys : List String) (ae : List (String × String))
    (kv : String × String) (h : kv ∈ filterCredentialKeys credKeys ae) :
    kv.1 ∉ credKeys := by
  simp only [filterCredentialKeys, List.mem_filter, Bool.not_eq_true',
    decide_eq_false_iff_not] at h
  exact h.2

/-- **I8 (`tool_env_no_credential`)**: `Jail.envOps p` only ever sets its fixed 9 allow-listed
keys (`PATH`, `HOME`, `LANG`, `PYTHONUNBUFFERED`, `LUNG_PY_STORE`, `LUNG_AGENTS_SEEN`,
`GIT_CONFIG_GLOBAL`, `GIT_OPTIONAL_LOCKS`, `GIT_TERMINAL_PROMPT`), never `LUNG_OAUTH_DIR`,
`LUNG_CREDENTIAL_FILE`, or any provider API key such as `OPENROUTER_API_KEY`. -/
theorem tool_env_no_credential (p : Jail.Policy) (k v : String)
    (h : Jail.Op.setenv k v ∈ Jail.envOps p) :
    k ≠ "LUNG_OAUTH_DIR" ∧ k ≠ "LUNG_CREDENTIAL_FILE" ∧ k ≠ "OPENROUTER_API_KEY" := by
  simp only [Jail.envOps, List.mem_cons, List.not_mem_nil, or_false, Jail.Op.setenv.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ |
                ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
    exact ⟨by decide, by decide, by decide⟩

/-! ## Non-vacuity witnesses -/

-- Host `agent_env` carrying `OPENROUTER_API_KEY` is stripped; `LUNG_REASONING` is kept.
example : filterCredentialKeys ["OPENROUTER_API_KEY"]
    [("OPENROUTER_API_KEY", "sk-leak"), ("LUNG_REASONING", "low")] =
    [("LUNG_REASONING", "low")] := by decide

-- Primary Copilot `login` binding delivers `LUNG_OAUTH_DIR` and keeps `copilot:gemini-4-hydrogen`.
private def copilotResolved : ResolvedProvider :=
  { providerRef := "copilot-sub", kind := "github-copilot", model := "copilot:gemini-4-hydrogen"
  , reasoning := some "low", cache := none, credentialKeys := []
  , allowanceId := "lung-sub-credits", binding := .login "/var/lib/lung/copilot-oauth" }

private def sampleInput : WorkEnv.Input :=
  { profile := { model := "legacy-m", callsPerHour := 60, verifyRounds := 6,
                 agentEnv := [("OPENROUTER_API_KEY", "sk-leak"), ("LUNG_REASONING", "low")] }
  , tid := "t1", mesh := "m", scratch := "/tmp/s", session := false, orchestrated := false }

example : ("LUNG_OAUTH_DIR", "/var/lib/lung/copilot-oauth") ∈
    agentEnvWith (some copilotResolved) sampleInput := by decide

example : WorkEnv.resolve (agentEnvWith (some copilotResolved) sampleInput) "LUNG_MODEL" =
    some "copilot:gemini-4-hydrogen" := by decide

-- Legacy (`none`) matches `WorkEnv.agentEnv` byte-for-byte.
example : agentEnvWith none sampleInput = WorkEnv.agentEnv sampleInput := rfl

end ProviderEnv
end LungSpec
