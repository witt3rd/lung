import LungSpec.CacheMark
/-! # WorkEnv: the environment a pool worker's agent is launched with (decision 0043, slice 2)

TODAY `pool/claim` builds the agent's environment in shell: `aenv=(...)` right after the comment "TWO environments (S1 finding)", then the `LUNG_MODEL` after the worker branch, then the
router's members, the class's cache word, the session switch and the fuse members, up to `launch="env ${aenv[*]}$ltail"`. This module STATES that decision as one pure function, `agentEnv`,
over a host profile, an item, the router's answer and the two switches (session, orchestrated). **Nothing calls it**: it is unwired (decision 0043 slice 2 lands the spec first, as a module no
`impl/` imports), and the boundary check that compares it with the real shell is `Lung.WorkEnvCheck`.

The result is a LIST of key/value members in the order the shell builds them, because order is the semantics: `env A=1 A=2 cmd` runs `cmd` with `A=2`, so **a later member wins**. The route's
model therefore has to come after the profile's, and the profile's after its `agent_env`.

Deleted by the decision, and absent here: the "budget follows the route" block (`LUNG_BUDGET`, `rb`), which the orchestrated agent replaces with an exact money fuse, and the mock worker's
members (`LUNG_BASE_URL`, `LUNG_MODEL=mock`, `LUNG_API_KEY`), which are a test harness rather than this function.

* **No number is defaulted** (`Profile` carries every one: `callsPerHour`, `verifyRounds`, `window`, `fuseUsd`). The shell's `// 60`, `// 6` and `// 2` are the READER's refusals to make (a
  profile that lacks a number is a refusal with a typed reason), never numbers this function invents.
* **`fuseUsd` is carried verbatim**: decimal text, never parsed here — the member is the text the profile held.

## The members, in order

1. the base members (`base`): `LUNG_POOL=pool`, `LUNG_INSTANCE=<tid>`, `LUNG_MESH=<mesh>`, `PYTHONDONTWRITEBYTECODE=1`, `LUNG_HOME=<scratch>/home`, `LUNG_PY_STATE=<scratch>/state`,
   `LUNG_MAX_TASKS=1`, `LUNG_CALLS_PER_HOUR=<profile>`, `LUNG_VERIFY_ROUNDS=<profile>`, and `LUNG_WINDOW=<profile>` when the profile names one;
2. the profile's `agent_env` entries **that name a `LUNG_` setting** (`admitted`): the shell's test is `^LUNG_[A-Z_]+$`, run as a jq `test()` over the whole key;
3. `LUNG_MODEL=<profile.model>`;
4. with a route: `LUNG_MODEL=<route.model>`, then `LUNG_REASONING=<r>` when the route names one, then `LUNG_CACHE=breakpoint` exactly when the class entry's word is `breakpoint`;
5. with the session switch: `LUNG_SESSION=1`;
6. with the orchestrated switch: `LUNG_SPEND=1`, `LUNG_ALLOWANCE_USD=<fuseUsd>`, `LUNG_FUSE_USD=<fuseUsd>`, then `LUNG_PRICE_IN` / `LUNG_PRICE_CACHED` / `LUNG_PRICE_OUT` for each price the
   profile names.

## The harness-only keys: a latent bug in the shell, closed here

`LUNG_TASK_*` are the *harness's* seams (they go to `scripts/task`, never to the agent). The shell's `^LUNG_[A-Z_]+$` admits them all — `T`, `A`, `S`, `K` are capitals and `_` is in the class —
so a profile whose `agent_env` named `LUNG_TASK_OUTCOME` would have handed it to the agent. `admitted` therefore ALSO drops keys with the prefix `LUNG_TASK_`, and `no_harness_key` proves the
result carries no such key, from the filter alone (`agentEnvOf` keeps only admitted entries). That is the ONE intended difference from the shell, and `Lung.WorkEnvCheck` keeps it as an explicit
expected-difference fixture.

Proved about `agentEnv` (each with a concrete witness beside it): `no_harness_key` (no member's key starts with `LUNG_TASK_`); `route_model_wins` (with a route, the LAST `LUNG_MODEL` is the
route's model); `no_route_model` (with no route, the LAST `LUNG_MODEL` is the profile's, even when its own `agent_env` admitted a `LUNG_MODEL`); `spend_iff` (`LUNG_SPEND` is a member exactly
when the run is orchestrated); `session_iff` (`LUNG_SESSION` is a member exactly when the session switch is on); `cache_only_breakpoint` (every `LUNG_CACHE` member has the value `breakpoint`) and
`cache_breakpoint_iff` (`LUNG_CACHE=breakpoint` is a member exactly when the route's class word is `breakpoint`). The last four are conditional, not plain equivalences: the profile's own `agent_env`
is admitted by the same pattern and may itself name `LUNG_SPEND`, `LUNG_SESSION` or `LUNG_CACHE`, so each carries the hypothesis that the profile has no entry under that key.

What is **not** proved here: that `pool/claim` builds what this function says (the wiring; the boundary check is `Lung.WorkEnvCheck`, which runs a bash replica of the claim's assignment
sequence beside `agentEnv` and requires byte equality except in the one documented case), nor that jq's `test("^LUNG_[A-Z_]+$")` and Lean's `keyPattern` agree on every string the suite does
not try. -/
namespace LungSpec.WorkEnv

/-- The router's answer for an item, as `pool/claim` reads it from `lung-agent route`: the routed model, its reasoning level (when the router named one), and the class entry's `cache` word from
the host registry (`LungSpec.CacheMark.Route`), read here as the raw word so "any other word appends nothing" is this module's own rule. -/
structure Route where
  /-- `LUNG_MODEL` for the agent: the routed class's model. -/
  model : String
  /-- `LUNG_REASONING`, when the router chose a reasoning level. -/
  reasoning : Option String := none
  /-- The class entry's `cache` word: `some "breakpoint"` appends the marker, any other word appends nothing. -/
  cache : Option String := none
  deriving Repr, DecidableEq

/-- The host profile as this function reads it: the model and every number it carries. There is no default for any of them (the reader refuses a profile that lacks one). -/
structure Profile where
  /-- The profile's `model`: `LUNG_MODEL` with no router. -/
  model : String
  /-- The profile's `calls_per_hour` (the shell's `// 60` is the reader's, not this function's). -/
  callsPerHour : Nat
  /-- The profile's `verify_rounds` (the shell's `// 6` is the reader's). -/
  verifyRounds : Nat
  /-- The profile's `window`, when it names one. -/
  window : Option Nat := none
  /-- The profile's `agent_env`, UNFILTERED: which entries reach the agent is `agentEnv`'s decision. -/
  agentEnv : List (String × String) := []
  /-- The item's money fuse (`orchestrate_fuse_usd`), decimal text carried verbatim: never parsed here. -/
  fuseUsd : String := ""
  /-- The profile's `usd_per_mtok_in`, when it names one. -/
  priceIn : Option String := none
  /-- The profile's `usd_per_mtok_cached`, when it names one. -/
  priceCached : Option String := none
  /-- The profile's `usd_per_mtok_out`, when it names one. -/
  priceOut : Option String := none
  /-- The profile's `oauth_dir` (optional; `none` or the empty string = the host names no login directory): the directory of the host's model login, a PATH and never the login's contents.
  When non-empty the agent receives it as `LUNG_OAUTH_DIR` (`oauthMembers`). -/
  oauthDir : Option String := none
  deriving Repr, DecidableEq

/-- One worker's inputs: the profile, the item's identity, the scratch directory, the two switches and the router's answer. -/
structure Input where
  /-- The host profile. -/
  profile : Profile
  /-- The item's id: `LUNG_INSTANCE`. -/
  tid : String
  /-- The mesh file: `LUNG_MESH` (the shell's `:-` substitution is the CALLER's, passed here as the value). -/
  mesh : String
  /-- The run's scratch directory: `LUNG_HOME` and `LUNG_PY_STATE` live under it. -/
  scratch : String
  /-- The host profile's `sessions` switch: round 1 runs under `LUNG_SESSION=1`. -/
  session : Bool
  /-- The profile's orchestrated run: the agent runs under the money fuse. -/
  orchestrated : Bool
  /-- The router's answer, when the router ran and answered. -/
  route : Option Route := none
  deriving Repr, DecidableEq

/-! ## The key pattern: is this an agent setting (`^LUNG_[A-Z_]+$`)? -/

/-- One character of the shell's class `[A-Z_]`, tested with `=`, never matched as a literal arm (Lean 4.35.0's `Char` matching is a trap). -/
def ucOrUnderscore (c : Char) : Bool := decide ('A' ≤ c ∧ c ≤ 'Z') || c = '_'

/-- `LUNG_` as characters, at the head of a key. -/
def lungPrefix : List Char := ['L', 'U', 'N', 'G', '_']

/-- **The shell's `^LUNG_[A-Z_]+$` over the characters**: the five characters `LUNG_`, then one or more characters each in `[A-Z_]`, then the end. -/
def keyPatternChars : List Char → Bool
  | c :: cs => if c = 'L' then keyPatternChars cs else false
  | [] => false

/-- The pattern, spelled over the characters: `LUNG_` then a non-empty class tail. -/
def matchesPattern (l : List Char) : Bool := decide (l.take 5 = lungPrefix) && (l.drop 5).all ucOrUnderscore && !(l.drop 5).isEmpty

/-- **The pattern at the level this module decides it**: `LUNG_`, then one or more characters each in `[A-Z_]`, and nothing else. -/
def keyPattern (k : String) : Bool := matchesPattern k.toList

theorem keyPattern_eq (k : String) : keyPattern k = (decide (k.toList.take 5 = lungPrefix) && (k.toList.drop 5).all ucOrUnderscore && !(k.toList.drop 5).isEmpty) := rfl

/-- **`LUNG_` plus a non-empty class tail matches the pattern**: the statement the shell's `test()` makes, read over characters. -/
theorem keyPattern_of (rest : List Char) (hne : rest ≠ []) (ha : rest.all ucOrUnderscore = true) :
    keyPattern (String.ofList (lungPrefix ++ rest)) = true := by
  unfold keyPattern matchesPattern
  rw [Bool.and_eq_true_iff, Bool.and_eq_true_iff]
  have hl : lungPrefix.length = 5 := rfl
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [String.toList_ofList, ← hl, List.take_left]
    simp [lungPrefix]
  · rw [String.toList_ofList, ← hl, List.drop_left]
    exact ha
  · rw [String.toList_ofList, ← hl, List.drop_left]
    simpa using hne

/-- Prefix test on the CHARACTERS (`List.take`), so the harness rule is decided on characters, never on prose. -/
def startsWith (p k : String) : Bool := decide (k.toList.take p.length = p.toList)

/-- The harness's own prefix: a key naming one of `scripts/task`'s seams. -/
def taskPrefix : String := "LUNG_TASK_"

/-- The characters of `LUNG_TASK_`. -/
def taskChars : List Char := ['L', 'U', 'N', 'G', '_', 'T', 'A', 'S', 'K', '_']

theorem taskPrefix_chars : taskPrefix.toList = taskChars := rfl

/-- Every character of `LUNG_TASK_` is a class character: the shell's pattern admits the harness's seams (the latent bug). -/
theorem taskChars_class : taskChars.all ucOrUnderscore = true := by decide

/-- The pattern, read on a key whose characters are known: `LUNG_` then a class tail. -/
theorem keyPattern_chars (k : String) (hl : k.toList.take 5 = lungPrefix) (ha : (k.toList.drop 5).all ucOrUnderscore = true)
    (hne : (k.toList.drop 5).isEmpty = false) : keyPattern k = true := by
  unfold keyPattern matchesPattern
  rw [Bool.and_eq_true_iff, Bool.and_eq_true_iff]
  exact ⟨⟨by simp [hl], by simp [ha]⟩, by simp [hne]⟩

/-- **A `LUNG_TASK_` key passes the shell's pattern**, whatever it goes on to spell (`s` need only be class characters). So the shell handed the harness's seams to the agent: this is the
latent bug, on the prefix and on a concrete key the shell would have exported. -/
theorem task_passes_pattern : keyPattern "LUNG_TASK_OUTCOME" = true ∧ keyPattern "LUNG_TASK_LAUNCH" = true := by decide

/-- **Does the profile's entry reach the agent?** It passes the shell's `^LUNG_[A-Z_]+$` AND it is not one of the harness's `LUNG_TASK_*` keys. The second half is the ONE intended
difference from `pool/claim`: the shell's pattern admits `LUNG_TASK_*`, which would hand the harness's seams to the agent. -/
def admitted (k : String) : Bool := keyPattern k && !startsWith taskPrefix k

/-- **A `LUNG_TASK_` key is refused by `admitted`**, so the filter alone keeps the harness's seams out. -/
theorem admit_task (s : String) : admitted (taskPrefix ++ s) = false := by
  have ht : (taskPrefix ++ s).toList = taskChars ++ s.toList := by simp [taskPrefix_chars]
  unfold admitted startsWith
  rw [Bool.and_eq_false_iff]
  right
  rw [ht, taskPrefix_chars, show taskPrefix.length = taskChars.length from rfl, List.take_left]
  simp

/-- **The statement on the key the shell would have let through**: `LUNG_TASK_OUTCOME` passes the shell's pattern and `admitted` refuses it — the one intended difference. -/
theorem admit_task_witness : keyPattern "LUNG_TASK_OUTCOME" = true ∧ admitted "LUNG_TASK_OUTCOME" = false := by decide

/-- A key `admitted` accepts passes the pattern. -/
theorem admitted_pattern {k : String} (h : admitted k = true) : keyPattern k = true := by
  unfold admitted at h
  simpa using (Bool.and_eq_true_iff.1 h).1

/-- A key `admitted` accepts is not a `LUNG_TASK_` key. -/
theorem admitted_not_task {k : String} (h : admitted k = true) : startsWith taskPrefix k = false := by
  unfold admitted at h
  simpa using (Bool.and_eq_true_iff.1 h).2

/-- The admitted entries of the profile's `agent_env`, in the profile's order. -/
def agentEnvOf (p : Profile) : List (String × String) := p.agentEnv.filter (fun kv => admitted kv.1)

/-- **Every entry `agentEnvOf` keeps was admitted.** -/
theorem mem_agentEnvOf {p : Profile} {kv : String × String} (h : kv ∈ agentEnvOf p) : admitted kv.1 = true :=
  (List.mem_filter.1 h).2

/-! ## The members -/

/-- The fixed head of the base members: the shell's `aenv=(...)` line's first nine. -/
def baseHead (i : Input) : List (String × String) :=
  [("LUNG_POOL", "pool"), ("LUNG_INSTANCE", i.tid), ("LUNG_MESH", i.mesh), ("PYTHONDONTWRITEBYTECODE", "1"),
   ("LUNG_HOME", i.scratch ++ "/home"), ("LUNG_PY_STATE", i.scratch ++ "/state"), ("LUNG_MAX_TASKS", "1"),
   ("LUNG_CALLS_PER_HOUR", toString i.profile.callsPerHour), ("LUNG_VERIFY_ROUNDS", toString i.profile.verifyRounds)]

/-- `LUNG_WINDOW`, when the profile names one. -/
def windowMembers (p : Profile) : List (String × String) :=
  match p.window with | some w => [("LUNG_WINDOW", toString w)] | none => []

/-- The members that do not depend on the route or the switches, in order: the fixed head, `LUNG_WINDOW` when the profile names one, the profile's admitted `agent_env`, then `LUNG_MODEL`. -/
def base (i : Input) : List (String × String) :=
  baseHead i ++ windowMembers i.profile ++ agentEnvOf i.profile ++ [("LUNG_MODEL", i.profile.model)]

/-- `startsWith` of a literal key, decided: the five head keys that are not `LUNG_TASK_`. -/
theorem starts_lit : startsWith taskPrefix "LUNG_POOL" = false ∧ startsWith taskPrefix "LUNG_INSTANCE" = false ∧
    startsWith taskPrefix "LUNG_MESH" = false ∧ startsWith taskPrefix "PYTHONDONTWRITEBYTECODE" = false ∧
    startsWith taskPrefix "LUNG_HOME" = false ∧ startsWith taskPrefix "LUNG_PY_STATE" = false ∧
    startsWith taskPrefix "LUNG_MAX_TASKS" = false ∧ startsWith taskPrefix "LUNG_CALLS_PER_HOUR" = false ∧
    startsWith taskPrefix "LUNG_VERIFY_ROUNDS" = false ∧ startsWith taskPrefix "LUNG_MODEL" = false ∧
    startsWith taskPrefix "LUNG_SESSION" = false ∧ startsWith taskPrefix "LUNG_SPEND" = false ∧
    startsWith taskPrefix "LUNG_ALLOWANCE_USD" = false ∧ startsWith taskPrefix "LUNG_FUSE_USD" = false ∧
    startsWith taskPrefix "LUNG_PRICE_IN" = false ∧ startsWith taskPrefix "LUNG_PRICE_CACHED" = false ∧
    startsWith taskPrefix "LUNG_PRICE_OUT" = false := by decide

/-- The routed model: it comes after the profile's own, so it wins. -/
def routeModelMembers (r : Route) : List (String × String) := [("LUNG_MODEL", r.model)]

/-- `LUNG_REASONING`, when the router named a level. -/
def routeReasoningMembers (r : Route) : List (String × String) :=
  match r.reasoning with | some x => [("LUNG_REASONING", x)] | none => []

/-- `LUNG_CACHE=breakpoint` when the class entry names that word, and nothing for any other word. -/
def routeCacheMembers (r : Route) : List (String × String) :=
  match r.cache with | some w => if w = "breakpoint" then [("LUNG_CACHE", w)] else [] | none => []

/-- The members a route appends, AFTER the profile's own: the routed model, its reasoning level when it named one, and the cache word when the class entry takes the marker. -/
def routeMembers (r : Route) : List (String × String) :=
  routeModelMembers r ++ routeReasoningMembers r ++ routeCacheMembers r

/-- **No member of a route names a harness key**: each of the three pieces is a literal key. -/
theorem routeMembers_not_task (r : Route) (kv : String × String) (h : kv ∈ routeMembers r) :
    startsWith taskPrefix kv.1 = false := by
  unfold routeMembers at h
  rw [List.mem_append] at h
  rcases h with h | h
  · rw [List.mem_append] at h
    rcases h with h | h
    · unfold routeModelMembers at h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with ⟨rfl, -⟩
      exact starts_lit.2.2.2.2.2.2.2.2.2.1
    · unfold routeReasoningMembers at h
      cases hre : r.reasoning with
      | none => rw [hre] at h; simp at h
      | some v =>
        rw [hre] at h
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with ⟨-, rfl⟩
        show startsWith taskPrefix "LUNG_REASONING" = false
        decide
  · unfold routeCacheMembers at h
    cases hc : r.cache with
    | none => rw [hc] at h; simp at h
    | some w =>
      rw [hc] at h
      by_cases hw : w = "breakpoint"
      · subst hw
        simp only [ite_true, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with ⟨-, rfl⟩
        rfl
      · simp [hw] at h

/-- The session switch's member. -/
def sessionMembers (b : Bool) : List (String × String) := if b then [("LUNG_SESSION", "1")] else []

/-- The fuse itself, carried verbatim. -/
def fuseCore (i : Input) : List (String × String) :=
  [("LUNG_SPEND", "1"), ("LUNG_ALLOWANCE_USD", i.profile.fuseUsd), ("LUNG_FUSE_USD", i.profile.fuseUsd)]

/-- Each price the profile names, under its own key. -/
def priceMembers (i : Input) : List (String × String) :=
  (match i.profile.priceIn with | some v => [("LUNG_PRICE_IN", v)] | none => []) ++
  (match i.profile.priceCached with | some v => [("LUNG_PRICE_CACHED", v)] | none => []) ++
  (match i.profile.priceOut with | some v => [("LUNG_PRICE_OUT", v)] | none => [])

/-- The orchestrated run's members: the fuse, carried verbatim, and each price the profile names. -/
def fuseMembers (i : Input) : List (String × String) := fuseCore i ++ priceMembers i

/-- **The agent's environment without the login directory**: the base members (with the profile's admitted `agent_env` and its model), then, with a route, the route's members, then, with the
session switch, its member, then, orchestrated, the fuse members. A LIST in `env`'s assignment order: a later member of the same key wins. -/
def agentEnvCore (i : Input) : List (String × String) :=
  base i ++ (match i.route with | some r => routeMembers r | none => []) ++ sessionMembers i.session ++ (if i.orchestrated then fuseMembers i else [])

/-- The key of the host's login directory, as the agent reads it (`Lung.Copilot`, `LungSpec.CopilotLogin.storeDir`). -/
def oauthKey : String := "LUNG_OAUTH_DIR"

/-- **The login directory's member**: `LUNG_OAUTH_DIR=<oauth_dir>` exactly when the profile names a NON-EMPTY directory, else nothing. The value is the profile's path text and nothing read from it:
this function holds no file, so no login content can reach the environment through it. -/
def oauthMembers (p : Profile) : List (String × String) :=
  match p.oauthDir with
  | some d => if d = "" then [] else [(oauthKey, d)]
  | none => []

/-- **The agent's environment**: `agentEnvCore`, then the login directory's member LAST, so no `agent_env` entry, no route, no switch and no fuse can override it (`oauth_resolve`). A profile with no
`oauth_dir` gets exactly what it always got (`agentEnv_no_oauth`). -/
def agentEnv (i : Input) : List (String × String) := agentEnvCore i ++ oauthMembers i.profile

/-- The environment as `env` reads it: a later assignment of a key wins. -/
def resolve (env : List (String × String)) (key : String) : Option String :=
  env.foldl (fun acc kv => if kv.1 = key then some kv.2 else acc) none

/-- The last member whose key is `key`, from the BACK: a later member shadows an earlier one, which is `env`'s own rule. -/
def lastOf : List (String × String) → String → Option (String × String)
  | [], _ => none
  | kv :: rest, key => match lastOf rest key with | some x => some x | none => if kv.1 = key then some kv else none

/-- `lastOf` of the empty list. -/
theorem lastOf_nil (key : String) : lastOf [] key = none := rfl

/-- The last member of a key is a member with that key, when there is one. -/
theorem lastOf_mem : ∀ (env : List (String × String)) (key : String) (kv : String × String),
    lastOf env key = some kv → kv ∈ env ∧ kv.1 = key
  | [], key, kv, h => by simp [lastOf_nil] at h
  | x :: xs, key, kv, h => by
    have hh : (match lastOf xs key with | some y => some y | none => if x.1 = key then some x else none) = some kv := h
    cases hx : lastOf xs key with
    | some y =>
      obtain ⟨hm, hk⟩ := lastOf_mem xs key y hx
      have hy : y = kv := by rw [hx] at hh; exact Option.some.inj hh
      subst hy
      exact ⟨List.mem_cons_of_mem _ hm, hk⟩
    | none =>
      rw [hx] at hh
      by_cases h1 : x.1 = key
      · rw [ite_eq_left h1] at hh
        simp only [Option.some.injEq] at hh
        rw [← hh]; exact ⟨List.mem_cons_self, h1⟩
      · rw [ite_eq_right h1] at hh; simp at hh






/-! ## The six theorems, and a witness beside each -/

/-- The head, one member at a time. -/
theorem baseHead_spec (i : Input) (kv : String × String) (h : kv ∈ baseHead i) :
    kv = ("LUNG_POOL", "pool") ∨ kv = ("LUNG_INSTANCE", i.tid) ∨ kv = ("LUNG_MESH", i.mesh) ∨
      kv = ("PYTHONDONTWRITEBYTECODE", "1") ∨ kv = ("LUNG_HOME", i.scratch ++ "/home") ∨
      kv = ("LUNG_PY_STATE", i.scratch ++ "/state") ∨ kv = ("LUNG_MAX_TASKS", "1") ∨
      kv = ("LUNG_CALLS_PER_HOUR", toString i.profile.callsPerHour) ∨ kv = ("LUNG_VERIFY_ROUNDS", toString i.profile.verifyRounds) := by
  unfold baseHead at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  exact h

/-- The result, as the concatenation of its pieces: the base's three parts, then `LUNG_MODEL`, then the route, the session and the fuse. -/
theorem agentEnv_eq_pieces (i : Input) :
    agentEnv i = baseHead i ++ windowMembers i.profile ++ agentEnvOf i.profile ++ [("LUNG_MODEL", i.profile.model)] ++
      (match i.route with | some r => routeMembers r | none => []) ++ sessionMembers i.session ++
      (if i.orchestrated then fuseMembers i else []) ++ oauthMembers i.profile := by
  unfold agentEnv agentEnvCore base
  simp [List.append_assoc]

theorem baseHead_mem (i : Input) (kv : String × String) (h : kv ∈ baseHead i) : startsWith taskPrefix kv.1 = false := by
  unfold baseHead at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
  · exact starts_lit.1
  · exact starts_lit.2.1
  · exact starts_lit.2.2.1
  · exact starts_lit.2.2.2.1
  · show startsWith taskPrefix "LUNG_HOME" = false; exact starts_lit.2.2.2.2.1
  · show startsWith taskPrefix "LUNG_PY_STATE" = false; exact starts_lit.2.2.2.2.2.1
  · exact starts_lit.2.2.2.2.2.2.1
  · exact starts_lit.2.2.2.2.2.2.2.1
  · exact starts_lit.2.2.2.2.2.2.2.2.1

theorem windowMem (i : Input) (kv : String × String) (h : kv ∈ windowMembers i.profile) : startsWith taskPrefix kv.1 = false := by
  unfold windowMembers at h
  cases hw : i.profile.window with
  | none => simp [hw] at h
  | some w =>
    simp only [hw, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with ⟨-, rfl⟩
    show startsWith taskPrefix "LUNG_WINDOW" = false
    decide

theorem modelMem (i : Input) (kv : String × String) (h : kv ∈ [("LUNG_MODEL", i.profile.model)]) : startsWith taskPrefix kv.1 = false := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with ⟨-, rfl⟩
  show startsWith taskPrefix "LUNG_MODEL" = false
  exact starts_lit.2.2.2.2.2.2.2.2.2.1

/-- A member of the route piece (when there is a route) is no harness key. -/
theorem routeMem (i : Input) (kv : String × String) (h : kv ∈ (match i.route with | some r => routeMembers r | none => [])) :
    startsWith taskPrefix kv.1 = false := by
  cases hr : i.route with
  | none => simp [hr] at h
  | some r => simp only [hr] at h; exact routeMembers_not_task r kv h

theorem sessionMem (s : Bool) (kv : String × String) (h : kv ∈ sessionMembers s) : startsWith taskPrefix kv.1 = false := by
  unfold sessionMembers at h
  cases s <;> simp at h
  rcases h with ⟨rfl, -⟩
  decide

/-- A list of one literal key: every member is that key. -/
theorem single_not_task (key v : String) (kv : String × String) (h : kv ∈ [(key, v)]) :
    startsWith taskPrefix key = false → startsWith taskPrefix kv.1 = false := by
  intro hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl, -⟩
  exact hk

/-- **No member of a price piece names a harness key**: each piece is a one-element literal list when the profile names that price. -/
theorem priceSingle (key : String) (hk : startsWith taskPrefix key = false) (v : String) (kv : String × String)
    (h : kv ∈ [(key, v)]) : startsWith taskPrefix kv.1 = false := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl, -⟩
  exact hk

theorem fuseMembers_not_task (i : Input) (kv : String × String) (h : kv ∈ fuseMembers i) :
    startsWith taskPrefix kv.1 = false := by
  unfold fuseMembers at h
  rcases List.mem_append.1 h with h | h
  · unfold fuseCore at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
    · show startsWith taskPrefix "LUNG_SPEND" = false; decide
    · show startsWith taskPrefix "LUNG_ALLOWANCE_USD" = false; decide
    · show startsWith taskPrefix "LUNG_FUSE_USD" = false; decide
  · unfold priceMembers at h
    rcases List.mem_append.1 h with h | h
    · rcases List.mem_append.1 h with h | h
      · cases hx : i.profile.priceIn with
        | none => rw [hx] at h; simp at h
        | some v =>
          rw [hx] at h
          exact priceSingle "LUNG_PRICE_IN" (by show startsWith taskPrefix "LUNG_PRICE_IN" = false; decide) v kv h
      · cases hx : i.profile.priceCached with
        | none => rw [hx] at h; simp at h
        | some v =>
          rw [hx] at h
          exact priceSingle "LUNG_PRICE_CACHED" (by show startsWith taskPrefix "LUNG_PRICE_CACHED" = false; decide) v kv h
    · cases hx : i.profile.priceOut with
      | none => rw [hx] at h; simp at h
      | some v =>
        rw [hx] at h
        exact priceSingle "LUNG_PRICE_OUT" (by show startsWith taskPrefix "LUNG_PRICE_OUT" = false; decide) v kv h

/-- **The login directory's member is no harness key**: its key is the literal `LUNG_OAUTH_DIR`. -/
theorem oauthMem (p : Profile) (kv : String × String) (h : kv ∈ oauthMembers p) : startsWith taskPrefix kv.1 = false := by
  unfold oauthMembers at h
  cases hd : p.oauthDir with
  | none => simp [hd] at h
  | some d =>
    by_cases he : d = ""
    · simp [hd, he] at h
    · simp only [hd, he, ite_false, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl
      show startsWith taskPrefix oauthKey = false
      decide

theorem fuseMem (i : Input) (kv : String × String) (h : kv ∈ (if i.orchestrated then fuseMembers i else [])) :
    startsWith taskPrefix kv.1 = false := by
  cases ho : i.orchestrated with
  | false => simp [ho] at h
  | true => simp only [ho, ite_true] at h; exact fuseMembers_not_task i kv h

/-- **No harness-only key reaches the agent** (`no_harness_key`). Each piece of `agentEnv` writes literal keys and none of them is a harness key; every profile entry it keeps passed
`admitted`, which refuses the prefix (`admitted_not_task`) — the shell's `^LUNG_[A-Z_]+$` would have admitted it, which is why the filter carries the second half. -/
theorem no_harness_key (i : Input) (kv : String × String) (h : kv ∈ agentEnv i) : startsWith taskPrefix kv.1 = false := by
  unfold agentEnv agentEnvCore base at h
  simp only [List.mem_append] at h
  -- the ∨ tree, left to right: head, window, agent_env, model, route, session, fuse, oauth
  rcases h with ((((((((h | h) | h) | h) | h) | h) | h)) | h)
  · exact baseHead_mem i kv h
  · exact windowMem i kv h
  · exact admitted_not_task (mem_agentEnvOf h)
  · exact modelMem i kv h
  · exact routeMem i kv h
  · exact sessionMem i.session kv h
  · exact fuseMem i kv h
  · exact oauthMem i.profile kv h

/-- **`no_harness_key`'s hypothesis can hold**: `LUNG_TASK_X` passes the shell's pattern, is dropped by the filter, and the profile's `LUNG_REASONING` still reaches the agent. -/
theorem no_harness_key_witness :
    keyPattern "LUNG_TASK_X" = true ∧
    ("LUNG_TASK_X", "1") ∉ agentEnv { profile := { model := "m", callsPerHour := 1, verifyRounds := 1,
                                                    agentEnv := [("LUNG_TASK_X", "1")] },
                                        tid := "t", mesh := "m", scratch := "s", session := false, orchestrated := false, route := none } := by
  refine ⟨by decide, ?_⟩
  intro h
  exact absurd (no_harness_key _ _ h) (by decide)

/-- `lastOf` over a two-part append, stepped: the second part's last, else the first's. -/
theorem lastOf_append_step (l : List (String × String)) (x : String × String) (key : String) :
    lastOf (l ++ [x]) key = (match lastOf [x] key with | some y => some y | none => lastOf l key) := by
  induction l with
  | nil =>
    simp only [List.nil_append]
    have hlast : lastOf [x] key = (if x.1 = key then some x else none) := by simp [lastOf]
    rw [hlast]
    by_cases hk : x.1 = key
    · rw [ite_eq_left hk]
    · rw [ite_eq_right hk]
      simp [lastOf]
  | cons h t ih =>
    rw [List.cons_append, lastOf, ih]
    cases hx : lastOf [x] key <;> simp [lastOf]

/-- **The shape `lastOf` reads**: `lastOf` over an append is the second list's last when there is one, and the first's otherwise. Recurse on the SECOND list, so the head never wins. -/
theorem lastOf_append (l1 l2 : List (String × String)) (key : String) :
    lastOf (l1 ++ l2) key = (match lastOf l2 key with | some x => some x | none => lastOf l1 key) := by
  induction l2 generalizing l1 with
  | nil => simp [lastOf]
  | cons x xs ih =>
    have hsplit : l1 ++ x :: xs = (l1 ++ [x]) ++ xs := by simp
    rw [hsplit]
    rw [ih (l1 ++ [x])]
    rw [lastOf_append_step]
    cases hx : lastOf xs key with
    | some y =>
      have h' : lastOf (x :: xs) key = some y := by rw [lastOf, hx]
      rw [h']
    | none =>
      have h' : lastOf (x :: xs) key = (if x.1 = key then some x else none) := by rw [lastOf, hx]
      rw [h']
      have hs : lastOf [x] key = (if x.1 = key then some x else none) := by simp [lastOf]
      rw [hs]

/-- `lastOf` on a one-member list: the member, when the key matches. -/
theorem lastOf_single (kv : String × String) (key : String) :
    lastOf [kv] key = if kv.1 = key then some kv else none := by
  simp [lastOf]

/-- **The base's model member is the last of the base**: the model member is the base's last piece. -/
theorem lastOf_base (i : Input) : lastOf (base i) "LUNG_MODEL" = some ("LUNG_MODEL", i.profile.model) := by
  unfold base
  rw [lastOf_append]
  rw [lastOf_append]
  simp [lastOf]

/-- **`lastOf` of the profile's model chain**: with no route, no session and no fuse, the base's own model member is the last of the result. -/
theorem lastOf_base_chain (i : Input) (rest : List (String × String)) (h : rest = []) :
    lastOf (base i ++ rest) "LUNG_MODEL" = some ("LUNG_MODEL", i.profile.model) := by
  subst h
  simp [List.append_nil, lastOf_base]

/-- **A tail that does not name the key is no tail at all**: `lastOf` of an append whose second part lacks the key is the first part's answer. -/
theorem lastOf_append_of_none (l1 l2 : List (String × String)) (key : String) (h : lastOf l2 key = none) :
    lastOf (l1 ++ l2) key = lastOf l1 key := by
  rw [lastOf_append, h]

/-- **A head whose key is the one sought wins over a tail that does not name it.** -/
theorem lastOf_cons_of_none (kv : String × String) (rest : List (String × String)) (key : String)
    (h : lastOf rest key = none) (hk : kv.1 = key) : lastOf (kv :: rest) key = some kv := by
  rw [lastOf, h]
  rw [ite_eq_left hk]

/-- The login directory's member never names `LUNG_MODEL`, so it cannot change what `resolve` says of it. -/
theorem resolve_model_oauth (l : List (String × String)) (p : Profile) :
    resolve (l ++ oauthMembers p) "LUNG_MODEL" = resolve l "LUNG_MODEL" := by
  unfold oauthMembers
  cases p.oauthDir with
  | none => simp
  | some d => by_cases he : d = "" <;> simp [he, resolve, oauthKey, List.foldl]

set_option linter.unusedSimpArgs false in
/-- **`route_model_wins`**: with a route, the LAST `LUNG_MODEL` member carries the route's model — the profile's own member comes before the route's, so `env` gives the route's value. -/
theorem route_model_wins (i : Input) (r : Route) (hr : i.route = some r) :
    resolve (agentEnv i) "LUNG_MODEL" = some r.model := by
  unfold agentEnv
  rw [resolve_model_oauth]
  unfold agentEnvCore base resolve
  rw [hr]
  unfold routeMembers routeModelMembers routeReasoningMembers routeCacheMembers sessionMembers fuseMembers fuseCore priceMembers
  cases hr2 : r.reasoning <;> cases hs : i.session <;> cases ho : i.orchestrated <;>
    cases hp1 : i.profile.priceIn <;> cases hp2 : i.profile.priceCached <;> cases hp3 : i.profile.priceOut <;>
    cases hw : i.profile.window <;> cases hc : r.cache <;>
    simp only [hr2, hs, ho, hp1, hp2, hp3, hw, hc, List.nil_append, List.append_nil, ite_true, ite_false]
  all_goals
    (try (by_cases hb : ‹String› = "breakpoint"))
    all_goals simp_all [List.foldl]

set_option linter.unusedSimpArgs false in
/-- **`no_route_model`**: with no route, the LAST `LUNG_MODEL` is the profile's model, even when its own `agent_env` admitted a `LUNG_MODEL` (the model member comes after `agentEnvOf`). -/
theorem no_route_model (i : Input) (hn : i.route = none) :
    resolve (agentEnv i) "LUNG_MODEL" = some i.profile.model := by
  unfold agentEnv
  rw [resolve_model_oauth]
  unfold agentEnvCore base resolve
  rw [hn]
  unfold windowMembers sessionMembers fuseMembers fuseCore priceMembers agentEnvOf
  cases hs : i.session <;> cases ho : i.orchestrated <;>
    cases hp1 : i.profile.priceIn <;> cases hp2 : i.profile.priceCached <;> cases hp3 : i.profile.priceOut <;>
    cases hw : i.profile.window <;>
    simp only [hs, ho, hp1, hp2, hp3, hw, List.nil_append, List.append_nil, ite_true, ite_false, List.foldl,
      List.foldl_append] <;>
    simp_all

/-- **`no_route_model`'s hypothesis can hold**: a profile whose `agent_env` admits `LUNG_MODEL=prof-env` still runs under its own `model`. -/
theorem no_route_model_witness :
    resolve (agentEnv { profile := { model := "p", callsPerHour := 1, verifyRounds := 1,
                                     agentEnv := [("LUNG_MODEL", "prof-env")] },
                        tid := "t", mesh := "m", scratch := "s", session := false, orchestrated := false, route := none }) "LUNG_MODEL"
      = some "p" :=
  no_route_model _ rfl

/-- **`route_model_wins`'s hypothesis can hold**: a route naming `routed` beats the model its profile and its own `agent_env` carry. -/
theorem route_model_wins_witness :
    resolve (agentEnv { profile := { model := "p", callsPerHour := 1, verifyRounds := 1,
                                     agentEnv := [("LUNG_MODEL", "prof-env")] },
                        tid := "t", mesh := "m", scratch := "s", session := false, orchestrated := false,
                        route := some ⟨"routed", none, none⟩ }) "LUNG_MODEL"
      = some "routed" :=
  route_model_wins _ ⟨"routed", none, none⟩ rfl

/-! ## The three conditional theorems: `LUNG_SPEND`, `LUNG_SESSION`, `LUNG_CACHE`

The profile's own `agent_env` is admitted by the same key pattern, so each statement needs the hypothesis that the profile carries no entry under that key. -/

/-- A key the profile does not carry is not a key of its admitted entries. -/
theorem agentEnvOf_key_not_mem (p : Profile) (k : String) (h : ∀ kv ∈ p.agentEnv, kv.1 ≠ k) :
    k ∉ (agentEnvOf p).map Prod.fst := by
  intro hm
  obtain ⟨kv, hkv, hk⟩ := List.mem_map.1 hm
  exact h kv (List.mem_filter.1 hkv).1 hk

/-- The base head names none of the three keys. -/
theorem baseHead_keys_ne (i : Input) :
    "LUNG_SPEND" ∉ (baseHead i).map Prod.fst ∧ "LUNG_SESSION" ∉ (baseHead i).map Prod.fst ∧
      "LUNG_CACHE" ∉ (baseHead i).map Prod.fst := by
  simp [baseHead]

/-- `LUNG_WINDOW` is none of the three keys. -/
theorem window_keys_ne (p : Profile) :
    "LUNG_SPEND" ∉ (windowMembers p).map Prod.fst ∧ "LUNG_SESSION" ∉ (windowMembers p).map Prod.fst ∧
      "LUNG_CACHE" ∉ (windowMembers p).map Prod.fst := by
  unfold windowMembers
  cases p.window <;> simp

/-- A route never names `LUNG_SPEND` or `LUNG_SESSION`; it names `LUNG_CACHE` exactly when the class word is `breakpoint`, and then with that value. -/
theorem route_keys (r : Route) :
    "LUNG_SPEND" ∉ (routeMembers r).map Prod.fst ∧ "LUNG_SESSION" ∉ (routeMembers r).map Prod.fst ∧
      (∀ v, ("LUNG_CACHE", v) ∈ routeMembers r ↔ r.cache = some "breakpoint" ∧ v = "breakpoint") := by
  unfold routeMembers routeModelMembers routeReasoningMembers routeCacheMembers
  cases hre : r.reasoning <;> cases hc : r.cache
  all_goals first
    | (simp; done)
    | (rename_i w
       by_cases hw : w = "breakpoint"
       · subst hw; simp
       · simp [hw])

/-- The session piece names `LUNG_SESSION` exactly when the switch is on, and no other of the three. -/
theorem session_keys (b : Bool) :
    "LUNG_SPEND" ∉ (sessionMembers b).map Prod.fst ∧ "LUNG_CACHE" ∉ (sessionMembers b).map Prod.fst ∧
      ("LUNG_SESSION" ∈ (sessionMembers b).map Prod.fst ↔ b = true) := by
  unfold sessionMembers
  cases b <;> simp

/-- The fuse piece names `LUNG_SPEND` exactly when orchestrated, and neither of the other two. -/
theorem fuse_keys (i : Input) :
    "LUNG_SESSION" ∉ ((if i.orchestrated then fuseMembers i else []) : List (String × String)).map Prod.fst ∧
    "LUNG_CACHE" ∉ ((if i.orchestrated then fuseMembers i else []) : List (String × String)).map Prod.fst ∧
      ("LUNG_SPEND" ∈ ((if i.orchestrated then fuseMembers i else []) : List (String × String)).map Prod.fst ↔ i.orchestrated = true) := by
  unfold fuseMembers fuseCore priceMembers
  cases i.orchestrated <;> cases i.profile.priceIn <;> cases i.profile.priceCached <;> cases i.profile.priceOut <;> simp

/-- The login directory's member names none of the three keys. -/
theorem oauth_keys_ne (p : Profile) :
    "LUNG_SPEND" ∉ (oauthMembers p).map Prod.fst ∧ "LUNG_SESSION" ∉ (oauthMembers p).map Prod.fst ∧
      "LUNG_CACHE" ∉ (oauthMembers p).map Prod.fst := by
  unfold oauthMembers
  cases p.oauthDir with
  | none => simp
  | some d => by_cases he : d = "" <;> simp [he, oauthKey]

/-- A member's key is among the keys. -/
theorem key_mem_of_mem {l : List (String × String)} {kv : String × String} (h : kv ∈ l) : kv.1 ∈ l.map Prod.fst :=
  List.mem_map.2 ⟨kv, h, rfl⟩

/-- **`LUNG_SPEND` is a member exactly when the run is orchestrated** (conditional: the profile's own `agent_env` must not carry the key, since `admitted` would let it through). -/
theorem spend_iff (i : Input) (h : ∀ kv ∈ i.profile.agentEnv, kv.1 ≠ "LUNG_SPEND") :
    ("LUNG_SPEND" ∈ (agentEnv i).map Prod.fst) ↔ i.orchestrated = true := by
  have hb := (baseHead_keys_ne i).1
  have hw := (window_keys_ne i.profile).1
  have ha := agentEnvOf_key_not_mem i.profile "LUNG_SPEND" h
  have hs := (session_keys i.session).1
  have hf := (fuse_keys i).2.2
  have hr : "LUNG_SPEND" ∉ ((match i.route with | some r => routeMembers r | none => []) : List (String × String)).map Prod.fst := by
    cases hrt : i.route with
    | none => simp
    | some r => simpa using (route_keys r).1
  rw [agentEnv_eq_pieces]
  have ho := oauth_keys_ne i.profile
  simp only [List.map_append, List.mem_append]
  constructor
  · rintro ((((((((h1 | h1) | h1) | h1) | h1) | h1) | h1) | h1))
    · exact absurd h1 hb
    · exact absurd h1 hw
    · exact absurd h1 ha
    · simp at h1
    · exact absurd h1 hr
    · exact absurd h1 hs
    · exact hf.1 h1
    · exact absurd h1 ho.1
  · intro hoc
    exact Or.inl (Or.inr (hf.2 hoc))

/-- A concrete input for the witnesses: a profile whose own `agent_env` names none of `LUNG_SPEND`, `LUNG_SESSION`, `LUNG_CACHE`. -/
def witnessInput (session orchestrated : Bool) (route : Option Route) : Input :=
  { profile := { model := "m", callsPerHour := 1, verifyRounds := 1, agentEnv := [("LUNG_REASONING", "x")] },
    tid := "t", mesh := "m", scratch := "s", session := session, orchestrated := orchestrated, route := route }

/-- **`spend_iff`'s hypothesis can hold**: a profile with no `LUNG_SPEND` entry, orchestrated, carries `LUNG_SPEND`; the same input not orchestrated does not. -/
theorem spend_iff_witness :
    ("LUNG_SPEND" ∈ (agentEnv (witnessInput false true (none))).map Prod.fst) ∧
    ("LUNG_SPEND" ∉ (agentEnv (witnessInput false false (none))).map Prod.fst) := by
  constructor
  · exact (spend_iff _ (by decide)).2 rfl
  · intro hm
    have := (spend_iff _ (by decide)).1 hm
    exact absurd this (by decide)

/-- **`LUNG_SESSION` is a member exactly when the session switch is on** (conditional on the profile not carrying that key). -/
theorem session_iff (i : Input) (h : ∀ kv ∈ i.profile.agentEnv, kv.1 ≠ "LUNG_SESSION") :
    ("LUNG_SESSION" ∈ (agentEnv i).map Prod.fst) ↔ i.session = true := by
  have hb := (baseHead_keys_ne i).2.1
  have hw := (window_keys_ne i.profile).2.1
  have ha := agentEnvOf_key_not_mem i.profile "LUNG_SESSION" h
  have hs := (session_keys i.session).2.2
  have hf := (fuse_keys i).1
  have hr : "LUNG_SESSION" ∉ ((match i.route with | some r => routeMembers r | none => []) : List (String × String)).map Prod.fst := by
    cases hrt : i.route with
    | none => simp
    | some r => simpa using (route_keys r).2.1
  rw [agentEnv_eq_pieces]
  have ho := oauth_keys_ne i.profile
  simp only [List.map_append, List.mem_append]
  constructor
  · rintro ((((((((h1 | h1) | h1) | h1) | h1) | h1) | h1) | h1))
    · exact absurd h1 hb
    · exact absurd h1 hw
    · exact absurd h1 ha
    · simp at h1
    · exact absurd h1 hr
    · exact hs.1 h1
    · exact absurd h1 hf
    · exact absurd h1 ho.2.1
  · intro hi
    exact Or.inl (Or.inl (Or.inr (hs.2 hi)))

/-- **`session_iff`'s hypothesis can hold**: a profile with no `LUNG_SESSION` entry carries `LUNG_SESSION` with the switch on, and not with it off. -/
theorem session_iff_witness :
    ("LUNG_SESSION" ∈ (agentEnv (witnessInput true false (none))).map Prod.fst) ∧
    ("LUNG_SESSION" ∉ (agentEnv (witnessInput false false (none))).map Prod.fst) := by
  constructor
  · exact (session_iff _ (by decide)).2 rfl
  · intro hm
    have := (session_iff _ (by decide)).1 hm
    exact absurd this (by decide)

/-- **`LUNG_CACHE` with the value `breakpoint`, exactly when the route's class word is `breakpoint`** (conditional on the profile not carrying that key). -/
theorem cache_breakpoint_iff (i : Input) (h : ∀ kv ∈ i.profile.agentEnv, kv.1 ≠ "LUNG_CACHE") :
    ("LUNG_CACHE", "breakpoint") ∈ agentEnv i ↔ ∃ r, i.route = some r ∧ r.cache = some "breakpoint" := by
  have hb := (baseHead_keys_ne i).2.2
  have hw := (window_keys_ne i.profile).2.2
  have ha := agentEnvOf_key_not_mem i.profile "LUNG_CACHE" h
  have hs := (session_keys i.session).2.1
  have hf := (fuse_keys i).2.1
  rw [agentEnv_eq_pieces]
  have ho := oauth_keys_ne i.profile
  simp only [List.mem_append]
  constructor
  · rintro ((((((((h1 | h1) | h1) | h1) | h1) | h1) | h1) | h1))
    · exact absurd (key_mem_of_mem h1) hb
    · exact absurd (key_mem_of_mem h1) hw
    · exact absurd (key_mem_of_mem h1) ha
    · simp at h1
    · cases hrt : i.route with
      | none => simp [hrt] at h1
      | some r =>
        rw [hrt] at h1
        exact ⟨r, rfl, ((route_keys r).2.2 "breakpoint").1 h1 |>.1⟩
    · exact absurd (key_mem_of_mem h1) hs
    · exact absurd (key_mem_of_mem h1) hf
    · exact absurd (key_mem_of_mem h1) ho.2.2
  · rintro ⟨r, hr, hc⟩
    refine Or.inl (Or.inl (Or.inl (Or.inr ?_)))
    rw [hr]
    exact ((route_keys r).2.2 "breakpoint").2 ⟨hc, rfl⟩

/-- **`LUNG_CACHE` only ever carries `breakpoint`** (conditional on the profile not carrying that key). -/
theorem cache_only_breakpoint (i : Input) (h : ∀ kv ∈ i.profile.agentEnv, kv.1 ≠ "LUNG_CACHE") :
    ∀ v, ("LUNG_CACHE", v) ∈ agentEnv i → v = "breakpoint" := by
  intro v hv
  have hb := (baseHead_keys_ne i).2.2
  have hw := (window_keys_ne i.profile).2.2
  have ha := agentEnvOf_key_not_mem i.profile "LUNG_CACHE" h
  have hs := (session_keys i.session).2.1
  have hf := (fuse_keys i).2.1
  rw [agentEnv_eq_pieces] at hv
  have ho := oauth_keys_ne i.profile
  simp only [List.mem_append] at hv
  rcases hv with ((((((((h1 | h1) | h1) | h1) | h1) | h1) | h1) | h1))
  · exact absurd (key_mem_of_mem h1) hb
  · exact absurd (key_mem_of_mem h1) hw
  · exact absurd (key_mem_of_mem h1) ha
  · simp at h1
  · cases hrt : i.route with
    | none => simp [hrt] at h1
    | some r =>
      rw [hrt] at h1
      exact (((route_keys r).2.2 v).1 h1).2
  · exact absurd (key_mem_of_mem h1) hs
  · exact absurd (key_mem_of_mem h1) hf
  · exact absurd (key_mem_of_mem h1) ho.2.2

/-- **The cache theorems' hypothesis can hold**: a profile with no `LUNG_CACHE` entry and a route whose class word is `breakpoint` carries `LUNG_CACHE=breakpoint`; with the word `other` it carries no `LUNG_CACHE`. -/
theorem cache_witness :
    ("LUNG_CACHE", "breakpoint") ∈ agentEnv (witnessInput false false (some ⟨"r", none, some "breakpoint"⟩)) ∧
    ("LUNG_CACHE", "breakpoint") ∉ agentEnv (witnessInput false false (some ⟨"r", none, some "other"⟩)) := by
  constructor
  · exact (cache_breakpoint_iff _ (by decide)).2 ⟨⟨"r", none, some "breakpoint"⟩, rfl, rfl⟩
  · intro hm
    obtain ⟨r, hr, hc⟩ := (cache_breakpoint_iff _ (by decide)).1 hm
    have hr' : r = ⟨"r", none, some "other"⟩ := (Option.some.inj hr).symm
    subst hr'
    exact absurd hc (by decide)

/-! ## The login directory (`oauth_dir`): `LUNG_OAUTH_DIR`

A login is per host, not per task: the host profile's optional `oauth_dir` names the directory the agent's core reads the model login from (`LungSpec.CopilotLogin.storeDir`). The member is the PATH only;
nothing here reads the login's file, so no login content can reach the environment through this function. -/

/-- The login directory's member is exactly `(LUNG_OAUTH_DIR, d)` for a non-empty `d` the profile names. -/
theorem oauth_member_iff (p : Profile) (d : String) :
    (oauthKey, d) ∈ oauthMembers p ↔ p.oauthDir = some d ∧ d ≠ "" := by
  unfold oauthMembers
  cases hd : p.oauthDir with
  | none => simp
  | some e =>
    by_cases he : e = ""
    · subst he; simp
    · simp only [he, ite_false, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, true_and, Option.some.injEq]
      constructor
      · intro h; exact ⟨h.symm, h ▸ he⟩
      · intro h; exact h.1.symm

/-- **The member is in the agent's environment when the profile names a non-empty directory.** -/
theorem oauth_present (i : Input) (d : String) (hd : i.profile.oauthDir = some d) (hne : d ≠ "") : (oauthKey, d) ∈ agentEnv i := by
  unfold agentEnv
  exact List.mem_append.2 (Or.inr ((oauth_member_iff _ d).2 ⟨hd, hne⟩))

/-- **With no directory, or an empty one, the profile adds no member**: the environment is the core's, byte for byte (what every profile without `oauth_dir` always got). -/
theorem agentEnv_no_oauth (i : Input) (h : i.profile.oauthDir = none ∨ i.profile.oauthDir = some "") : agentEnv i = agentEnvCore i := by
  unfold agentEnv oauthMembers
  rcases h with h | h <;> simp [h]

/-- **Nothing overrides it** (`oauth_resolve`): when the profile names a non-empty directory `d`, the value `env` gives `LUNG_OAUTH_DIR` is `d`, whatever the profile's own `agent_env` admitted: the member is
the LAST of the list, after the `agent_env`, the route, the switches and the fuse. -/
theorem oauth_resolve (i : Input) (d : String) (hd : i.profile.oauthDir = some d) (hne : d ≠ "") :
    resolve (agentEnv i) oauthKey = some d := by
  unfold agentEnv oauthMembers resolve
  simp [hd, hne, List.foldl_append, List.foldl]

/-- **The login directory is never a harness key**: its member's key is not `LUNG_TASK_…` (and `no_harness_key` holds for the whole list). -/
theorem oauth_not_task (p : Profile) : ∀ kv ∈ oauthMembers p, startsWith taskPrefix kv.1 = false := oauthMem p

/-- A route's members never name `LUNG_OAUTH_DIR`. -/
theorem route_oauth_ne (r : Route) : oauthKey ∉ (routeMembers r).map Prod.fst := by
  unfold routeMembers routeModelMembers routeReasoningMembers routeCacheMembers
  cases hre : r.reasoning <;> cases hc : r.cache <;> simp [oauthKey]

/-- The core names `LUNG_OAUTH_DIR` only through the profile's own `agent_env`. -/
theorem core_oauth_key_ne (i : Input) (h : ∀ kv ∈ i.profile.agentEnv, kv.1 ≠ oauthKey) : oauthKey ∉ (agentEnvCore i).map Prod.fst := by
  have hb : oauthKey ∉ (baseHead i).map Prod.fst := by simp [baseHead, oauthKey]
  have hw : oauthKey ∉ (windowMembers i.profile).map Prod.fst := by
    unfold windowMembers; cases i.profile.window <;> simp [oauthKey]
  have ha := agentEnvOf_key_not_mem i.profile oauthKey h
  have hr : oauthKey ∉ ((match i.route with | some r => routeMembers r | none => []) : List (String × String)).map Prod.fst := by
    cases i.route with
    | none => simp
    | some r => exact route_oauth_ne r
  have hs : oauthKey ∉ (sessionMembers i.session).map Prod.fst := by
    unfold sessionMembers; cases i.session <;> simp [oauthKey]
  have hf : oauthKey ∉ ((if i.orchestrated then fuseMembers i else []) : List (String × String)).map Prod.fst := by
    unfold fuseMembers fuseCore priceMembers
    cases i.orchestrated <;> cases i.profile.priceIn <;> cases i.profile.priceCached <;> cases i.profile.priceOut <;> simp [oauthKey]
  unfold agentEnvCore base
  simp only [List.map_append, List.mem_append, not_or]
  refine ⟨⟨⟨⟨⟨⟨hb, hw⟩, ha⟩, ?_⟩, hr⟩, hs⟩, hf⟩
  simp [oauthKey]

/-- **`oauth_iff`: `LUNG_OAUTH_DIR` is a member exactly when the profile names a non-empty directory** (conditional: the profile's own `agent_env` must not carry the key, since `admitted` would let it through),
and then it is that directory. -/
theorem oauth_iff (i : Input) (h : ∀ kv ∈ i.profile.agentEnv, kv.1 ≠ oauthKey) :
    (oauthKey ∈ (agentEnv i).map Prod.fst) ↔ ∃ d, i.profile.oauthDir = some d ∧ d ≠ "" := by
  have hc := core_oauth_key_ne i h
  unfold agentEnv
  rw [List.map_append, List.mem_append]
  constructor
  · rintro (h1 | h1)
    · exact absurd h1 hc
    · obtain ⟨kv, hkv, hk⟩ := List.mem_map.1 h1
      obtain ⟨k, v⟩ := kv
      have hk' : k = oauthKey := hk
      subst hk'
      exact ⟨v, (oauth_member_iff _ _).1 hkv⟩
  · rintro ⟨d, hd, hne⟩
    exact Or.inr (List.mem_map.2 ⟨(oauthKey, d), (oauth_member_iff _ _).2 ⟨hd, hne⟩, rfl⟩)

/-- A concrete input for the login-directory witnesses: no `LUNG_OAUTH_DIR` of its own in `agent_env`, and the given `oauth_dir`. -/
def oauthInput (d : Option String) : Input :=
  { profile := { model := "m", callsPerHour := 1, verifyRounds := 1, agentEnv := [("LUNG_REASONING", "x")], oauthDir := d },
    tid := "t", mesh := "m", scratch := "s", session := false, orchestrated := false, route := none }

/-- **`oauth_iff`'s hypothesis can hold**: a profile with no `LUNG_OAUTH_DIR` entry of its own carries the member when `oauth_dir` is `/o`, and none when it is absent or empty; and with the member present,
`resolve` gives `/o` even over an `agent_env` entry that names another. -/
theorem oauth_witness :
    (oauthKey ∈ (agentEnv (oauthInput (some "/o"))).map Prod.fst) ∧
    (oauthKey ∉ (agentEnv (oauthInput none)).map Prod.fst) ∧
    (oauthKey ∉ (agentEnv (oauthInput (some ""))).map Prod.fst) ∧
    resolve (agentEnv { oauthInput (some "/o") with profile := { (oauthInput (some "/o")).profile with agentEnv := [("LUNG_OAUTH_DIR", "/theirs")] } }) oauthKey = some "/o" := by
  have hn : ∀ d, ∀ kv ∈ (oauthInput d).profile.agentEnv, kv.1 ≠ oauthKey := by intro d; simp [oauthInput, oauthKey]
  refine ⟨(oauth_iff _ (hn _)).2 ⟨"/o", rfl, by decide⟩, fun hm => ?_, fun hm => ?_, oauth_resolve _ "/o" rfl (by decide)⟩
  · obtain ⟨d, hd, _⟩ := (oauth_iff _ (hn _)).1 hm
    simp [oauthInput] at hd
  · obtain ⟨d, hd, hne⟩ := (oauth_iff _ (hn _)).1 hm
    have : "" = d := by simpa [oauthInput] using hd
    exact hne this.symm

end LungSpec.WorkEnv
