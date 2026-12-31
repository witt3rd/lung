import LungSpec.WorkEnv
import LungSpec.VerificationPlan
import LungSpec.Salvage
import LungSpec.WorkPrompt
import LungSpec.MemoryBanks
import LeanJson.Compat
/-! # WorkProfile: the numbers a worker takes from the host profile, with NO defaults (decision 0043, slice 2; roadmap section 3)

TODAY `pool/claim` defaults numbers silently, in `jq` reads of the host profile (`~/.lung/host.json`), inside the orchestrated path:

* the class fuse: `(.classes[$c].fuse_usd // .orchestrate_fuse_usd // 2)` and then `[ -n "$fuse_usd" ] || fuse_usd=2` (line 399): a profile with no fuse runs under a fuse of 2 dollars nobody chose;
* `LUNG_CALLS_PER_HOUR="$(p '.calls_per_hour // 60')"` and `LUNG_VERIFY_ROUNDS="$(p '.verify_rounds // 6')"` (line 318): the call breaker and the verify rounds of a worker nobody set;
* `owall=$(p '.orchestrate_wall_s // 21600')` (the item's wall; lines 171 and 423) and `"$(p '.wall_s // 900')"` (the agent's wall; lines 424 and 451);
* the ones outside the worker's own numbers, listed so they are not forgotten: `prep_s // 900` and `build_s // 900` (prep and prebuild), `pressureCeil // 250`,
  `memCeil // 750`, `memFloorGB // 8`, `diskFloorGB // 20` (the headroom guard), `LUNG_POOL_LEASE:-120`, `LUNG_POOL_BEAT:-30`, `LUNG_PATIENCE:-120`, `LUNG_QUANTUM:-600` (the dispatcher's), `LUNG_MOCK_BUDGET:-100000`
  (the mock worker's).

The rule (AGENTS.md "No caps, no limits of our own" and decision 0043): **every number a worker uses is the host profile's, and a missing one is a typed refusal, never a guessed default.** This module
STATES the reading of the profile that keeps the rule. **Nothing calls it** (decision 0043 slice 2 lands the spec first; no `impl/` imports it); the boundary check against the real `jq` reads is
`Lung.WorkProfileCheck`.

* `profileOf` reads `LungSpec.WorkEnv.Profile` from the profile JSON. REQUIRED: `model`, `calls_per_hour`, `verify_rounds` and the fuse; OPTIONAL: `window`, `agent_env`, `oauth_dir` (text, the empty one too: the host's login directory), `usd_per_mtok_in`, `usd_per_mtok_cached`,
  `usd_per_mtok_out` (an absent optional is `none`, never a number). The first missing required key, in that order, is the refusal.
* `fuseOf` is the fuse of a routed class: the class's own `classes.<c>.fuse_usd`, else the host's `orchestrate_fuse_usd`, else the refusal `missing "orchestrate_fuse_usd"`. There is NO default.
* **The fuse is DECIMAL TEXT carried verbatim** (never parsed here): a JSON string is kept byte for byte; a JSON number is rendered by Lean's `JsonNumber.toString`, which canonicalises a trailing zero
  (`2.50` becomes `2.5`; `jq` 1.8 prints the literal `2.50`). A profile that wants the exact text writes the fuse as a JSON string.
* A JSON `null` is an absent key (the reading `jq`'s `//` has); an empty fuse text is refused (the shell's `[ -n "$fuse_usd" ] || fuse_usd=2` made it 2).
* The order of `agent_env` entries is the key order of the decoded object (sorted), where `jq`'s `to_entries` keeps the file's order: the keys are distinct, so the set of members is the same and only their
  order in the list differs (the check compares in sorted order).

Proved: `fuseOf_class_wins`, `fuseOf_host_when_class_has_none`, `fuseOf_refuses_when_neither` (the old default 2 is gone), `profileOf_refuses_missing_calls_per_hour`, `profileOf_carries_model`; each has a
concrete non-vacuity witness beside it (`fuseOf_class_wins_witness`, `fuseOf_host_when_class_has_none_witness`, `fuseOf_refuses_when_neither_witness`,
`profileOf_refuses_missing_calls_per_hour_witness`, `profileOf_carries_model_witness`). What is NOT proved: that `jq` and `Lean.Json` read every profile alike (the suite tries a fixed corpus). -/
open LeanJson.Compat

namespace LungSpec.WorkProfile

/-- Why a profile is refused: a typed reason, never a guessed number. -/
inductive Refusal where
  /-- A required key is absent (or `null`). -/
  | missing (key : String)
  /-- A key holds a value of the wrong JSON type (a number that is not a natural number, a fuse that is not text or a number). -/
  | wrongType (key : String)
  /-- A text that must not be empty is empty (the fuse). -/
  | empty (key : String)
  /-- Soft allowance exceeds hard fuse, or either is not a valid positive decimal dollar amount. -/
  | badBudget (allowance fuse : String)
  deriving Repr, DecidableEq

/-- A key of an object, when it is present and not `null` (`jq`'s `//` treats `null` as absent). -/
def fieldOf (j : Json) (k : String) : Option Json :=
  match j.getObjVal? k with
  | .ok Json.null => none
  | .ok v => some v
  | .error _ => none

/-- A required natural number. -/
def natField (j : Json) (k : String) : Except Refusal Nat :=
  match fieldOf j k with
  | none => .error (.missing k)
  | some v => match v.getNat? with
    | .ok n => .ok n
    | .error _ => .error (.wrongType k)

/-- A decimal text carried verbatim: a string as it is, a number as Lean renders it; the empty text is refused and no other type is text. -/
def textOf (k : String) (v : Json) : Except Refusal String :=
  match v with
  | .str s => if s.isEmpty then .error (.empty k) else .ok s
  | .num n => .ok n.toString
  | _ => .error (.wrongType k)

/-- An optional natural number: absent is `none`. -/
def optNat (j : Json) (k : String) : Except Refusal (Option Nat) :=
  match fieldOf j k with
  | none => .ok none
  | some v => match v.getNat? with
    | .ok n => .ok (some n)
    | .error _ => .error (.wrongType k)

/-- An optional decimal text: absent is `none`. -/
def optText (j : Json) (k : String) : Except Refusal (Option String) :=
  match fieldOf j k with
  | none => .ok none
  | some v => (textOf k v).map some

/-- An optional text, the empty one included (the host's `oauth_dir`: empty means none is named, which `WorkEnv.oauthMembers` decides): absent or `null` is `none`, a string is itself, any other type is refused. -/
def optStr (j : Json) (k : String) : Except Refusal (Option String) :=
  match fieldOf j k with
  | none => .ok none
  | some (.str s) => .ok (some s)
  | some _ => .error (.wrongType k)

/-- The profile's `agent_env`, unfiltered, as text members in the object's key order; absent is the empty list. -/
def agentEnvOf (j : Json) : Except Refusal (List (String × String)) :=
  match fieldOf j "agent_env" with
  | none => .ok []
  | some v => match v.getObj? with
    | .error _ => .error (.wrongType "agent_env")
    | .ok o => o.toList.mapM (fun kv => (textOf "agent_env" kv.2).map (fun s => (kv.1, s)))

/-- The class's own fuse entry, when the item was routed to a class that names one: `classes.<cls>.fuse_usd`. -/
def classFuse (j : Json) (cls : Option String) : Option Json :=
  match cls with
  | none => none
  | some c => ((fieldOf j "classes").bind (fun cs => fieldOf cs c)).bind (fun e => fieldOf e "fuse_usd")

/-- **The fuse**: the class's own `fuse_usd`, else the host's `orchestrate_fuse_usd`, else a refusal. There is no default (the shell's `// 2` and `fuse_usd=2` are gone). Carried as text, never parsed. -/
def fuseOf (j : Json) (cls : Option String) : Except Refusal String :=
  match classFuse j cls with
  | some v => textOf "fuse_usd" v
  | none => match fieldOf j "orchestrate_fuse_usd" with
    | some v => textOf "orchestrate_fuse_usd" v
    | none => .error (.missing "orchestrate_fuse_usd")

/-- The class's own soft allowance entry, when the item was routed to a class that names one: `classes.<cls>.allowance_usd`. -/
def classAllowance (j : Json) (cls : Option String) : Option Json :=
  match cls with
  | none => none
  | some c => ((fieldOf j "classes").bind (fun cs => fieldOf cs c)).bind (fun e => fieldOf e "allowance_usd")

/-- **The soft allowance**: the class's own `allowance_usd`, else the host's `orchestrate_allowance_usd`, else `none` (when neither is configured, callers fall back to the fuse). -/
def allowanceOf (j : Json) (cls : Option String) : Except Refusal (Option String) :=
  match classAllowance j cls with
  | some v => (textOf "allowance_usd" v).map some
  | none => match fieldOf j "orchestrate_allowance_usd" with
    | some v => (textOf "orchestrate_allowance_usd" v).map some
    | none => .ok none

/-- Check `0 < allowance ≤ fuse` in exact picodollars; fail closed (`badBudget`) when either is unparseable, `allowance = 0`, or `allowance > fuse`. -/
def checkBudget (allowance fuse : String) : Except Refusal Unit :=
  match WorkPrompt.picoOfUsd allowance, WorkPrompt.picoOfUsd fuse with
  | some a, some f => if 0 < a ∧ a ≤ f then .ok () else .error (.badBudget allowance fuse)
  | _, _ => .error (.badBudget allowance fuse)

/-- **Candidate, not spending authority.** Resolve per-task + class + host budgets, enforcing `0 < allowance ≤ fuse` in picodollars.
Precedence: item `allowance_usd` / `fuse_usd` > class `allowance_usd` / `fuse_usd` > host `orchestrate_allowance_usd` / `orchestrate_fuse_usd`.
When no soft allowance is configured anywhere, it falls back to the resolved fuse (preserving legacy profiles). -/
def budgetOf (item prof : Json) (cls : Option String) : Except Refusal (String × String) := do
  let itemFuse ← optText item "fuse_usd"
  let fuse ← match itemFuse with
    | some f => pure f
    | none => fuseOf prof cls
  let itemAllowance ← optText item "allowance_usd"
  let allowanceOpt ← match itemAllowance with
    | some a => pure (some a)
    | none => allowanceOf prof cls
  let allowance := allowanceOpt.getD fuse
  let _ ← checkBudget allowance fuse
  pure (allowance, fuse)

/-- The profile, given the fuse its caller chose (the class's or the host's): the required keys in the order `model`, `calls_per_hour`, `verify_rounds`, then the optional ones. -/
def profileWith (j : Json) (fuse : String) : Except Refusal WorkEnv.Profile :=
  match fieldOf j "model" with
  | none => .error (.missing "model")
  | some mv =>
    match mv with
    | .str m =>
      match natField j "calls_per_hour" with
      | .error r => .error r
      | .ok calls =>
        match natField j "verify_rounds" with
        | .error r => .error r
        | .ok rounds =>
          match optNat j "window" with
          | .error r => .error r
          | .ok w =>
            match agentEnvOf j with
            | .error r => .error r
            | .ok ae =>
              match optText j "usd_per_mtok_in" with
              | .error r => .error r
              | .ok pin =>
                match optText j "usd_per_mtok_cached" with
                | .error r => .error r
                | .ok pc =>
                  match optText j "usd_per_mtok_out" with
                  | .error r => .error r
                  | .ok pout =>
                    match optStr j "oauth_dir" with
                    | .error r => .error r
                    | .ok od =>
                      .ok { model := m, callsPerHour := calls, verifyRounds := rounds, window := w, agentEnv := ae,
                            fuseUsd := fuse, priceIn := pin, priceCached := pc, priceOut := pout, oauthDir := od }
    | _ => .error (.wrongType "model")

/-- **The profile for a routed class**: the class's fuse if it names one, else the host's; a missing fuse is the refusal (after `model`, `calls_per_hour` and `verify_rounds`, in the order of the list of required keys). -/
def profileOfClass (j : Json) (cls : Option String) : Except Refusal WorkEnv.Profile :=
  match fuseOf j cls with
  | .ok f => profileWith j f
  | .error r =>
    match profileWith j "" with
    | .error r' => .error r'
    | .ok _ => .error r

/-- **The host profile**: every required key (`model`, `calls_per_hour`, `verify_rounds`, the host's `orchestrate_fuse_usd`) or a refusal naming the first one missing. -/
def profileOf (j : Json) : Except Refusal WorkEnv.Profile := profileOfClass j none

/-! ## The fuse -/

/-- **The class's own fuse wins**: when the class names one that is valid text, it is the fuse, whatever the host says. -/
theorem fuseOf_class_wins (j : Json) (cls : Option String) (v : Json) (s : String)
    (hc : classFuse j cls = some v) (hv : textOf "fuse_usd" v = .ok s) : fuseOf j cls = .ok s := by
  unfold fuseOf; rw [hc]; exact hv

/-- **With no class fuse, the host's is the fuse.** -/
theorem fuseOf_host_when_class_has_none (j : Json) (cls : Option String) (v : Json) (s : String)
    (hc : classFuse j cls = none) (hh : fieldOf j "orchestrate_fuse_usd" = some v)
    (hv : textOf "orchestrate_fuse_usd" v = .ok s) : fuseOf j cls = .ok s := by
  unfold fuseOf; rw [hc]; simp only [hh]; exact hv

/-- **With neither, a refusal, never a default**: the old `// 2` is gone. -/
theorem fuseOf_refuses_when_neither (j : Json) (cls : Option String)
    (hc : classFuse j cls = none) (hh : fieldOf j "orchestrate_fuse_usd" = none) :
    fuseOf j cls = .error (.missing "orchestrate_fuse_usd") := by
  unfold fuseOf; rw [hc]; simp only [hh]

/-- A profile for the witnesses: a host fuse of `5` (text) and a class `deep` with its own `"7.5"`; the class `plain` names none. -/
def witnessProfile : Json :=
  Json.mkObj [("orchestrate_fuse_usd", Json.str "5"),
              ("classes", Json.mkObj [("deep", Json.mkObj [("fuse_usd", Json.str "7.5")]), ("plain", Json.mkObj [])])]

/-- **`fuseOf_class_wins` can apply**: the class `deep` has its own fuse and gets it, not the host's `5`. -/
theorem fuseOf_class_wins_witness : fuseOf witnessProfile (some "deep") = .ok "7.5" :=
  fuseOf_class_wins _ _ (Json.str "7.5") "7.5" rfl rfl

/-- **`fuseOf_host_when_class_has_none` can apply**: the class `plain` names no fuse, so it gets the host's `5`; so does an unrouted item. -/
theorem fuseOf_host_when_class_has_none_witness :
    fuseOf witnessProfile (some "plain") = .ok "5" ∧ fuseOf witnessProfile none = .ok "5" :=
  ⟨fuseOf_host_when_class_has_none _ _ (Json.str "5") "5" rfl rfl rfl,
   fuseOf_host_when_class_has_none _ _ (Json.str "5") "5" rfl rfl rfl⟩

/-- **`fuseOf_refuses_when_neither` can apply**: a profile with no fuse anywhere is refused (it would have run under 2). -/
theorem fuseOf_refuses_when_neither_witness :
    fuseOf (Json.mkObj [("model", Json.str "m")]) (some "plain") = .error (.missing "orchestrate_fuse_usd") :=
  fuseOf_refuses_when_neither _ _ rfl rfl

/-! ## The profile -/

/-- **A profile without `calls_per_hour` is refused** (the shell's `// 60` is gone): when the model is present and `calls_per_hour` is not, the refusal names `calls_per_hour`, whatever follows. -/
theorem profileOf_refuses_missing_calls_per_hour (j : Json) (m : String)
    (hm : fieldOf j "model" = some (Json.str m)) (hc : fieldOf j "calls_per_hour" = none) :
    profileOf j = .error (.missing "calls_per_hour") := by
  have key : ∀ f : String, profileWith j f = .error (.missing "calls_per_hour") := by
    intro f
    unfold profileWith natField
    rw [hm]
    simp only [hc]
  unfold profileOf profileOfClass
  rcases hf : fuseOf j none with r | f
  · simp only []
    rw [key ""]
  · simp only []
    exact key f

/-- **`profileOf_refuses_missing_calls_per_hour` can apply**: a profile that names a model and nothing else is refused for the missing `calls_per_hour`. -/
theorem profileOf_refuses_missing_calls_per_hour_witness :
    profileOf (Json.mkObj [("model", Json.str "m"), ("orchestrate_fuse_usd", Json.str "5")]) = .error (.missing "calls_per_hour") :=
  profileOf_refuses_missing_calls_per_hour _ "m" rfl rfl

/-- A profile that `profileWith` read has the model the JSON names. -/
theorem profileWith_model (j : Json) (f : String) (p : WorkEnv.Profile) (h : profileWith j f = .ok p) :
    fieldOf j "model" = some (Json.str p.model) := by
  unfold profileWith at h
  cases hm : fieldOf j "model" with
  | none => simp [hm] at h
  | some mv =>
    rw [hm] at h
    cases mv with
    | str m =>
      simp only [] at h
      repeat' split at h
      all_goals first | (cases h; done) | (injection h with h; subst h; rfl) | skip
    | _ => simp at h

/-- **The profile carries its model**: a profile that was read has the model the JSON names, text for text. -/
theorem profileOf_carries_model (j : Json) (p : WorkEnv.Profile) (h : profileOf j = .ok p) :
    fieldOf j "model" = some (Json.str p.model) := by
  unfold profileOf profileOfClass at h
  rcases hf : fuseOf j none with r | f
  · simp only [hf] at h
    split at h <;> simp at h
  · simp only [hf] at h
    exact profileWith_model j f p h

/-- **`profileOf_carries_model` can apply**: a complete profile is read, and its model is the one written. -/
theorem profileOf_carries_model_witness :
    ∃ p, profileOf (Json.mkObj [("model", Json.str "m"), ("calls_per_hour", (60 : Nat)), ("verify_rounds", (6 : Nat)),
                                ("orchestrate_fuse_usd", Json.str "5")]) = .ok p ∧ p.model = "m" := by
  refine ⟨{ model := "m", callsPerHour := 60, verifyRounds := 6, fuseUsd := "5" }, rfl, rfl⟩

/-! ## The memory rule (`memory`, slice 10 of the Prospecta-as-memory plan, decision 0073)

The host profile may carry ONE optional object `memory` (`LungSpec.MemoryBanks.Rule`): `url`, `token_env` (the NAME of the variable that holds the bearer), `timeout_ms` (optional), `zdr`, `profile`, `class_prefix`,
`domain_prefix`, `identity_bank` (optional), plus S10/S11 optional keys `recall`, `retain_auto`, `retain_tool` (booleans), `projects` (array of `{project, identity_bank?, zdr?, visibility?}` where absent `visibility` defaults to `private`, and unknown `visibility` is refused), and I-23 optional keys `static_docs` and `dynamic_docs` (string arrays of document paths). **Absent (or `null`) is no memory at all** (`memoryOf_absent`): nothing in the worker's environment changes. Present, every key but the optional ones is required (no default of ours:
a default would be a policy), a wrong type is `wrongType "memory.<key>"`, a text that is not usable (`MemoryBanks.Rule.ok`) is `wrongType` of the first key at fault, and the object itself not an object is `wrongType "memory"`. -/

/-- A required text of the memory object. -/
def memStr (m : Json) (k : String) : Except Refusal String :=
  match fieldOf m k with
  | none => .error (.missing ("memory." ++ k))
  | some (.str s) => .ok s
  | some _ => .error (.wrongType ("memory." ++ k))

/-- An optional text of the memory object. -/
def memOptStr (m : Json) (k : String) : Except Refusal (Option String) :=
  match fieldOf m k with
  | none => .ok none
  | some (.str s) => .ok (some s)
  | some _ => .error (.wrongType ("memory." ++ k))

/-- An optional boolean of the memory object. -/
def memOptBool (m : Json) (k : String) : Except Refusal (Option Bool) :=
  match fieldOf m k with
  | none => .ok none
  | some (.bool b) => .ok (some b)
  | some _ => .error (.wrongType ("memory." ++ k))

/-- Decode an optional `visibility` string (`public | private | confidential`); absent or `null` defaults to `privateVis` (the safe side for retention), and any unknown word or non-string is refused. -/
def visibilityOf (j : Json) (k : String := "visibility") (errKey : String := "memory.projects.visibility") : Except Refusal MemoryBanks.Visibility :=
  match fieldOf j k with
  | none => .ok .privateVis
  | some (.str s) =>
    match MemoryBanks.Visibility.ofString? s with
    | some v => .ok v
    | none => .error (.wrongType errKey)
  | some _ => .error (.wrongType errKey)

/-- A per-project entry of `memory.projects`: `project` (required string), optional `identity_bank`, optional `zdr`, and optional `visibility` (absent is `private`). -/
def projectRuleOf (row : Json) : Except Refusal MemoryBanks.ProjectRule := do
  match row with
  | .obj _ =>
    let project ← match fieldOf row "project" with
      | none => .error (.missing "memory.projects.project")
      | some (.str s) => .ok s
      | some _ => .error (.wrongType "memory.projects.project")
    let identity ← match fieldOf row "identity_bank" with
      | none => .ok none
      | some (.str s) => .ok (some s)
      | some _ => .error (.wrongType "memory.projects.identity_bank")
    let zdr ← match fieldOf row "zdr" with
      | none => .ok none
      | some (.bool b) => .ok (some b)
      | some _ => .error (.wrongType "memory.projects.zdr")
    let visibility ← visibilityOf row "visibility" "memory.projects.visibility"
    pure { project, identity, zdr, visibility }
  | _ => .error (.wrongType "memory.projects")

/-- The optional `projects` allow-list of the memory object: absent or `null` is `none`, an array decodes each `ProjectRule`, any other type is refused. -/
def memProjectsOf (m : Json) : Except Refusal (Option (List MemoryBanks.ProjectRule)) :=
  match fieldOf m "projects" with
  | none => .ok none
  | some (.arr xs) => (xs.toList.mapM projectRuleOf).map some
  | some _ => .error (.wrongType "memory.projects")

/-- An optional list of strings of the memory object (`static_docs`, `dynamic_docs`): absent or `null` is `none`, an array of strings decodes to `some xs`, any other type or non-string element is `wrongType "memory.<k>"`. -/
def memOptStrList (m : Json) (k : String) : Except Refusal (Option (List String)) :=
  match fieldOf m k with
  | none => .ok none
  | some (.arr xs) =>
    let dec : Json → Except Refusal String
      | .str s => .ok s
      | _ => .error (.wrongType ("memory." ++ k))
    (xs.toList.mapM dec).map some
  | some _ => .error (.wrongType ("memory." ++ k))

/-- The keys of the memory object, read in the order `url`, `token_env`, `timeout_ms`, `zdr`, `profile`, `class_prefix`, `domain_prefix`, `identity_bank`, `recall`, `retain_auto`, `retain_tool`, `projects`, `static_docs`, `dynamic_docs`; the first wrong one is the refusal. -/
def memoryFieldsOf (m : Json) : Except Refusal MemoryBanks.Rule := do
  let url ← memStr m "url"
  let tokenEnv ← memStr m "token_env"
  let timeoutMs ← (match fieldOf m "timeout_ms" with
    | none => .ok none
    | some v => match v.getNat? with
      | .ok n => .ok (some n)
      | .error _ => .error (.wrongType "memory.timeout_ms"))
  let zdr ← (match fieldOf m "zdr" with
    | none => .error (.missing "memory.zdr")
    | some (.bool b) => .ok b
    | some _ => .error (.wrongType "memory.zdr"))
  let profile ← memStr m "profile"
  let classPrefix ← memStr m "class_prefix"
  let domainPrefix ← memStr m "domain_prefix"
  let identity ← memOptStr m "identity_bank"
  let recallOn ← memOptBool m "recall"
  let retainAuto ← memOptBool m "retain_auto"
  let retainTool ← memOptBool m "retain_tool"
  let projects ← memProjectsOf m
  let staticDocs ← memOptStrList m "static_docs"
  let dynamicDocs ← memOptStrList m "dynamic_docs"
  pure { url, tokenEnv, timeoutMs, zdr, profile, classPrefix, domainPrefix, identity,
         recallOn, retainAuto, retainTool, projects, staticDocs, dynamicDocs }

/-- A rule is kept only when it is usable (`MemoryBanks.Rule.ok`); else the refusal names the first key at fault. -/
def memoryRuleOf (r : MemoryBanks.Rule) : Except Refusal (Option MemoryBanks.Rule) :=
  if r.ok then .ok (some r) else .error (.wrongType r.badKey)

/-- **The memory rule of a host profile**: none when the key is absent, else the typed rule or the first refusal. -/
def memoryOf (j : Json) : Except Refusal (Option MemoryBanks.Rule) :=
  match fieldOf j "memory" with
  | none => .ok none
  | some (.obj o) => (memoryFieldsOf (.obj o)).bind memoryRuleOf
  | some _ => .error (.wrongType "memory")

/-- **No `memory` key, no memory**: the reading is `none` and nothing is refused, whatever else the profile holds. -/
theorem memoryOf_absent (j : Json) (h : fieldOf j "memory" = none) : memoryOf j = .ok none := by
  unfold memoryOf; rw [h]

theorem memoryRuleOf_ok (r r' : MemoryBanks.Rule) (h : memoryRuleOf r = .ok (some r')) : r'.ok = true := by
  unfold memoryRuleOf at h
  split at h
  · rename_i hr; cases h; exact hr
  · cases h

/-- **A rule that was read is usable**: every text well formed, the prefixes unrelated. -/
theorem memoryOf_ok (j : Json) (r : MemoryBanks.Rule) (h : memoryOf j = .ok (some r)) : r.ok = true := by
  unfold memoryOf at h
  cases hf : fieldOf j "memory" with
  | none => rw [hf] at h; cases h
  | some v =>
    rw [hf] at h
    cases v with
    | obj o =>
      cases hm : memoryFieldsOf (.obj o) with
      | error e => simp [hm, Except.bind] at h
      | ok r0 => simp only [hm, Except.bind] at h; exact memoryRuleOf_ok _ _ h
    | _ => simp at h

/-- The good memory object of the documentation (commented in `docs/pool-hosts.md`; no profile of the repository carries it). -/
def witnessMemory : Json :=
  Json.mkObj [("url", Json.str "http://memory:8080/memory"), ("token_env", Json.str "MEMORY_TOKEN"), ("timeout_ms", (30000 : Nat)), ("zdr", Json.bool true), ("profile", Json.str "coder"),
              ("class_prefix", Json.str "lung-class-"), ("domain_prefix", Json.str "lung-domain-")]

example : memoryOf (Json.mkObj [("model", Json.str "m")]) = .ok none := by rfl
example : memoryOf (Json.mkObj [("memory", Json.null)]) = .ok none := by rfl
example : memoryOf (Json.mkObj [("memory", witnessMemory)]) = .ok (some MemoryBanks.witnessRule) := by rfl
-- no default: a missing `zdr` and a missing `url` are refusals; so are a token that is a value, a non-object, and related prefixes
example : memoryOf (Json.mkObj [("memory", Json.mkObj [("url", Json.str "u")])]) = .error (.missing "memory.token_env") := by rfl
example : memoryOf (Json.mkObj [("memory", Json.mkObj [("url", Json.str "u"), ("token_env", Json.str "T"), ("profile", Json.str "p"), ("class_prefix", Json.str "c-"), ("domain_prefix", Json.str "d-")])])
    = .error (.missing "memory.zdr") := by rfl
example : memoryOf (Json.mkObj [("memory", Json.mkObj [("url", Json.str "u"), ("token_env", Json.str "sk-secret-value"), ("zdr", Json.bool false), ("profile", Json.str "p"), ("class_prefix", Json.str "c-"), ("domain_prefix", Json.str "d-")])])
    = .error (.wrongType "memory.token_env") := by rfl
example : memoryOf (Json.mkObj [("memory", Json.mkObj [("url", Json.str "u"), ("token_env", Json.str "T"), ("zdr", Json.bool false), ("profile", Json.str "p"), ("class_prefix", Json.str "c-"), ("domain_prefix", Json.str "c-d-")])])
    = .error (.wrongType "memory.domain_prefix") := by rfl
example : memoryOf (Json.mkObj [("memory", Json.str "on")]) = .error (.wrongType "memory") := by rfl

/-- **Absent `visibility` defaults to `privateVis`** (the safe side for retention), and unknown words fail closed with a typed refusal. -/
theorem visibilityOf_absent_private (j : Json) (k errKey : String) (h : fieldOf j k = none) :
    visibilityOf j k errKey = .ok .privateVis := by
  unfold visibilityOf; rw [h]

/-- **S10/S11 memory parsing**: capabilities (`recall`, `retain_auto`, `retain_tool`), `projects` allow-list with `visibility` (`public`, `private`, `confidential`, absent = `private`), and typed refusals on malformed keys. -/
def witnessMemoryS10 : Json :=
  Json.mkObj [
    ("url", Json.str "http://memory:8080/memory"),
    ("token_env", Json.str "MEMORY_TOKEN"),
    ("timeout_ms", (30000 : Nat)),
    ("zdr", Json.bool false),
    ("profile", Json.str "coder"),
    ("class_prefix", Json.str "lung-class-"),
    ("domain_prefix", Json.str "lung-domain-"),
    ("identity_bank", Json.str "cookie"),
    ("recall", Json.bool true),
    ("retain_auto", Json.bool false),
    ("retain_tool", Json.bool false),
    ("projects", Json.arr #[
      Json.mkObj [("project", Json.str "secret-proj"), ("zdr", Json.bool true), ("visibility", Json.str "confidential")],
      Json.mkObj [("project", Json.str "open-proj"), ("identity_bank", Json.str "forge"), ("visibility", Json.str "public")],
      Json.mkObj [("project", Json.str "default-vis")]
    ])
  ]

example : visibilityOf (Json.mkObj []) "visibility" "memory.projects.visibility" = .ok .privateVis :=
  visibilityOf_absent_private _ _ _ rfl
example : memoryOf (Json.mkObj [("memory", witnessMemoryS10)]) =
    .ok (some {
      MemoryBanks.witnessRule with
      zdr := false
      identity := some "cookie"
      recallOn := some true
      retainAuto := some false
      retainTool := some false
      projects := some [
        { project := "secret-proj", identity := none, zdr := some true, visibility := .confidential },
        { project := "open-proj", identity := some "forge", zdr := none, visibility := .publicVis },
        { project := "default-vis", identity := none, zdr := none, visibility := .privateVis }
      ] }) := by rfl
-- S10/S11 typed refusals: bad recall type, bad retain_auto type, bad retain_tool type, bad projects type, missing project name, bad visibility, bad project name characters
example : memoryOf (Json.mkObj [("memory", Json.mkObj [("url", Json.str "u"), ("token_env", Json.str "T"), ("zdr", Json.bool false), ("profile", Json.str "p"), ("class_prefix", Json.str "c-"), ("domain_prefix", Json.str "d-"), ("recall", Json.str "yes")])])
    = .error (.wrongType "memory.recall") := by rfl
example : memoryOf (Json.mkObj [("memory", Json.mkObj [("url", Json.str "u"), ("token_env", Json.str "T"), ("zdr", Json.bool false), ("profile", Json.str "p"), ("class_prefix", Json.str "c-"), ("domain_prefix", Json.str "d-"), ("retain_auto", (1 : Nat))])])
    = .error (.wrongType "memory.retain_auto") := by rfl
example : memoryOf (Json.mkObj [("memory", Json.mkObj [("url", Json.str "u"), ("token_env", Json.str "T"), ("zdr", Json.bool false), ("profile", Json.str "p"), ("class_prefix", Json.str "c-"), ("domain_prefix", Json.str "d-"), ("retain_tool", Json.str "no")])])
    = .error (.wrongType "memory.retain_tool") := by rfl
example : memoryOf (Json.mkObj [("memory", Json.mkObj [("url", Json.str "u"), ("token_env", Json.str "T"), ("zdr", Json.bool false), ("profile", Json.str "p"), ("class_prefix", Json.str "c-"), ("domain_prefix", Json.str "d-"), ("projects", Json.str "lung")])])
    = .error (.wrongType "memory.projects") := by rfl
example : memoryOf (Json.mkObj [("memory", Json.mkObj [("url", Json.str "u"), ("token_env", Json.str "T"), ("zdr", Json.bool false), ("profile", Json.str "p"), ("class_prefix", Json.str "c-"), ("domain_prefix", Json.str "d-"), ("projects", Json.arr #[Json.mkObj [("zdr", Json.bool true)]])])])
    = .error (.missing "memory.projects.project") := by rfl
example : memoryOf (Json.mkObj [("memory", Json.mkObj [("url", Json.str "u"), ("token_env", Json.str "T"), ("zdr", Json.bool false), ("profile", Json.str "p"), ("class_prefix", Json.str "c-"), ("domain_prefix", Json.str "d-"), ("projects", Json.arr #[Json.mkObj [("project", Json.str "p"), ("visibility", Json.str "internal")]])])])
    = .error (.wrongType "memory.projects.visibility") := by rfl
example : memoryOf (Json.mkObj [("memory", Json.mkObj [("url", Json.str "u"), ("token_env", Json.str "T"), ("zdr", Json.bool false), ("profile", Json.str "p"), ("class_prefix", Json.str "c-"), ("domain_prefix", Json.str "d-"), ("projects", Json.arr #[Json.mkObj [("project", Json.str "bad proj")]])])])
    = .error (.wrongType "memory.projects") := by rfl

/-- **Absent `static_docs` or `dynamic_docs` decodes to `none`**: legacy profiles without doc keys are unchanged. -/
theorem memOptStrList_absent (m : Json) (k : String) (h : fieldOf m k = none) :
    memOptStrList m k = .ok none := by
  unfold memOptStrList; rw [h]

/-- **Accepted `static_docs` and `dynamic_docs` are valid doc paths**: when `memoryOf` succeeds, every path in `staticDocs` and `dynamicDocs` satisfies `MemoryBanks.docPathOk`. -/
theorem memoryOf_docs_ok (j : Json) (r : MemoryBanks.Rule) (h : memoryOf j = .ok (some r)) :
    (match r.staticDocs with | none => true | some ds => ds.all MemoryBanks.docPathOk) = true ∧
    (match r.dynamicDocs with | none => true | some ds => ds.all MemoryBanks.docPathOk) = true := by
  have hok := memoryOf_ok j r h
  unfold MemoryBanks.Rule.ok at hok
  simp only [Bool.and_eq_true] at hok
  exact ⟨hok.1.2, hok.2⟩

/-- **I-23 `static_docs` / `dynamic_docs` decoding**: optional string lists decoded in `memoryFieldsOf`, `null` = `none`, and typed refusals on non-array, non-string element, or invalid doc path. -/
def witnessMemoryDocs : Json :=
  Json.mkObj [
    ("url", Json.str "http://memory:8080/memory"),
    ("token_env", Json.str "MEMORY_TOKEN"),
    ("timeout_ms", (30000 : Nat)),
    ("zdr", Json.bool true),
    ("profile", Json.str "coder"),
    ("class_prefix", Json.str "lung-class-"),
    ("domain_prefix", Json.str "lung-domain-"),
    ("static_docs", Json.arr #[Json.str "AGENTS.md", Json.str "docs/arch.md"]),
    ("dynamic_docs", Json.arr #[Json.str "STATUS.md"])
  ]

theorem memoryOf_docs_ok_witness :
    ∃ r, memoryOf (Json.mkObj [("memory", witnessMemoryDocs)]) = .ok (some r) ∧
      r.staticDocs = some ["AGENTS.md", "docs/arch.md"] ∧
      r.dynamicDocs = some ["STATUS.md"] :=
  ⟨{ MemoryBanks.witnessRule with staticDocs := some ["AGENTS.md", "docs/arch.md"], dynamicDocs := some ["STATUS.md"] }, rfl, rfl, rfl⟩

example : memOptStrList (Json.mkObj [("static_docs", Json.null)]) "static_docs" = .ok none :=
  memOptStrList_absent _ _ rfl
example : memoryOf (Json.mkObj [("memory", Json.mkObj [("url", Json.str "u"), ("token_env", Json.str "T"), ("zdr", Json.bool false), ("profile", Json.str "p"), ("class_prefix", Json.str "c-"), ("domain_prefix", Json.str "d-"), ("static_docs", Json.null), ("dynamic_docs", Json.null)])])
    = .ok (some { url := "u", tokenEnv := "T", zdr := false, profile := "p", classPrefix := "c-", domainPrefix := "d-" }) := by rfl
-- I-23 typed refusals: non-array, non-string element, empty/whitespace doc path for `static_docs` and `dynamic_docs`
example : memoryOf (Json.mkObj [("memory", Json.mkObj [("url", Json.str "u"), ("token_env", Json.str "T"), ("zdr", Json.bool false), ("profile", Json.str "p"), ("class_prefix", Json.str "c-"), ("domain_prefix", Json.str "d-"), ("static_docs", Json.str "AGENTS.md")])])
    = .error (.wrongType "memory.static_docs") := by rfl
example : memoryOf (Json.mkObj [("memory", Json.mkObj [("url", Json.str "u"), ("token_env", Json.str "T"), ("zdr", Json.bool false), ("profile", Json.str "p"), ("class_prefix", Json.str "c-"), ("domain_prefix", Json.str "d-"), ("static_docs", Json.arr #[(1 : Nat)])])])
    = .error (.wrongType "memory.static_docs") := by rfl
example : memoryOf (Json.mkObj [("memory", Json.mkObj [("url", Json.str "u"), ("token_env", Json.str "T"), ("zdr", Json.bool false), ("profile", Json.str "p"), ("class_prefix", Json.str "c-"), ("domain_prefix", Json.str "d-"), ("static_docs", Json.arr #[Json.str ""])])])
    = .error (.wrongType "memory.static_docs") := by rfl
example : memoryOf (Json.mkObj [("memory", Json.mkObj [("url", Json.str "u"), ("token_env", Json.str "T"), ("zdr", Json.bool false), ("profile", Json.str "p"), ("class_prefix", Json.str "c-"), ("domain_prefix", Json.str "d-"), ("static_docs", Json.arr #[Json.str "bad doc"])])])
    = .error (.wrongType "memory.static_docs") := by rfl
example : memoryOf (Json.mkObj [("memory", Json.mkObj [("url", Json.str "u"), ("token_env", Json.str "T"), ("zdr", Json.bool false), ("profile", Json.str "p"), ("class_prefix", Json.str "c-"), ("domain_prefix", Json.str "d-"), ("dynamic_docs", Json.bool true)])])
    = .error (.wrongType "memory.dynamic_docs") := by rfl
example : memoryOf (Json.mkObj [("memory", Json.mkObj [("url", Json.str "u"), ("token_env", Json.str "T"), ("zdr", Json.bool false), ("profile", Json.str "p"), ("class_prefix", Json.str "c-"), ("domain_prefix", Json.str "d-"), ("dynamic_docs", Json.arr #[Json.null])])])
    = .error (.wrongType "memory.dynamic_docs") := by rfl
example : memoryOf (Json.mkObj [("memory", Json.mkObj [("url", Json.str "u"), ("token_env", Json.str "T"), ("zdr", Json.bool false), ("profile", Json.str "p"), ("class_prefix", Json.str "c-"), ("domain_prefix", Json.str "d-"), ("dynamic_docs", Json.arr #[Json.str ""])])])
    = .error (.wrongType "memory.dynamic_docs") := by rfl
example : memoryOf (Json.mkObj [("memory", Json.mkObj [("url", Json.str "u"), ("token_env", Json.str "T"), ("zdr", Json.bool false), ("profile", Json.str "p"), ("class_prefix", Json.str "c-"), ("domain_prefix", Json.str "d-"), ("dynamic_docs", Json.arr #[Json.str "bad doc"])])])
    = .error (.wrongType "memory.dynamic_docs") := by rfl

/-! ## The kept host ceilings and the call-breaker setting (caps audit, slice 3)

The kept mechanisms (`orchestrate_wall_s`, `fetch_s`, `clone_s`, `evidence_keep`, `lease_s`, `beat_s`) are required host-profile data, and an unset `LUNG_CALLS_PER_HOUR` is a refusal naming the key. No number is defaulted here. -/

/-- The six kept host-profile ceilings, in the order `ceilingsOf` reads them. -/
structure Ceilings where
  /-- Item wall (`orchestrate_wall_s`, seconds). -/
  orchestrateWallS : Nat
  /-- Git fetch timeout (`fetch_s`, seconds). -/
  fetchS : Nat
  /-- Git clone timeout (`clone_s`, seconds). -/
  cloneS : Nat
  /-- Kept evidence count (`evidence_keep`, runs). -/
  evidenceKeep : Nat
  /-- Queue lease (`lease_s`, seconds). -/
  leaseS : Nat
  /-- Lease heartbeat (`beat_s`, seconds). -/
  beatS : Nat
  deriving Repr, DecidableEq

/-- **The kept ceilings of a host profile**: every key is required (`orchestrate_wall_s`, `fetch_s`, `clone_s`, `evidence_keep`, `lease_s`, `beat_s`); the first missing or ill-typed key is the refusal. -/
def ceilingsOf (j : Json) : Except Refusal Ceilings :=
  match natField j "orchestrate_wall_s" with
  | .error r => .error r
  | .ok orchestrateWallS =>
    match natField j "fetch_s" with
    | .error r => .error r
    | .ok fetchS =>
      match natField j "clone_s" with
      | .error r => .error r
      | .ok cloneS =>
        match natField j "evidence_keep" with
        | .error r => .error r
        | .ok evidenceKeep =>
          match natField j "lease_s" with
          | .error r => .error r
          | .ok leaseS =>
            match natField j "beat_s" with
            | .error r => .error r
            | .ok beatS => .ok { orchestrateWallS, fetchS, cloneS, evidenceKeep, leaseS, beatS }

/-- **The call-breaker cap from `LUNG_CALLS_PER_HOUR`**: unset, empty or non-natural is a refusal naming `LUNG_CALLS_PER_HOUR`, never a default of ours. -/
def breakerCapOf (env : Option String) : Except Refusal Nat :=
  match env with
  | none => .error (.missing "LUNG_CALLS_PER_HOUR")
  | some s =>
    if s.isEmpty then .error (.empty "LUNG_CALLS_PER_HOUR")
    else match s.toNat? with
      | some n => .ok n
      | none => .error (.wrongType "LUNG_CALLS_PER_HOUR")

/-- The refusal's key name. -/
def Refusal.key : Refusal → String
  | .missing k => k
  | .wrongType k => k
  | .empty k => k
  | .badBudget _ _ => "allowance_usd"

/-- **A profile missing `orchestrate_wall_s` is refused naming it.** -/
theorem ceilingsOf_refuses_missing_wall (j : Json) (h : fieldOf j "orchestrate_wall_s" = none) :
    ceilingsOf j = .error (.missing "orchestrate_wall_s") := by
  unfold ceilingsOf natField
  rw [h]

/-- **`ceilingsOf_refuses_missing_wall` can apply**: an empty profile is refused naming `orchestrate_wall_s`. -/
theorem ceilingsOf_refuses_missing_wall_witness :
    ceilingsOf (Json.mkObj []) = .error (.missing "orchestrate_wall_s") :=
  ceilingsOf_refuses_missing_wall _ rfl

/-- **A profile accepted by `ceilingsOf` has every one of the six keys as a natural number matching its field.** -/
theorem ceilingsOf_carries (j : Json) (c : Ceilings) (h : ceilingsOf j = .ok c) :
    natField j "orchestrate_wall_s" = .ok c.orchestrateWallS ∧
    natField j "fetch_s" = .ok c.fetchS ∧
    natField j "clone_s" = .ok c.cloneS ∧
    natField j "evidence_keep" = .ok c.evidenceKeep ∧
    natField j "lease_s" = .ok c.leaseS ∧
    natField j "beat_s" = .ok c.beatS := by
  unfold ceilingsOf at h
  rcases h1 : natField j "orchestrate_wall_s" with r | w
  · simp [h1] at h
  · rcases h2 : natField j "fetch_s" with r | f
    · simp [h1, h2] at h
    · rcases h3 : natField j "clone_s" with r | cl
      · simp [h1, h2, h3] at h
      · rcases h4 : natField j "evidence_keep" with r | ek
        · simp [h1, h2, h3, h4] at h
        · rcases h5 : natField j "lease_s" with r | ls
          · simp [h1, h2, h3, h4, h5] at h
          · rcases h6 : natField j "beat_s" with r | bs
            · simp [h1, h2, h3, h4, h5, h6] at h
            · simp [h1, h2, h3, h4, h5, h6] at h
              cases h
              exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A complete ceilings object for the witnesses. -/
def witnessCeilings : Json :=
  Json.mkObj [("orchestrate_wall_s", (21600 : Nat)), ("fetch_s", (120 : Nat)), ("clone_s", (900 : Nat)),
              ("evidence_keep", (60 : Nat)), ("lease_s", (120 : Nat)), ("beat_s", (30 : Nat))]

/-- **`ceilingsOf_carries` can apply**: a profile with all six keys is read and carries each value. -/
theorem ceilingsOf_carries_witness :
    ∃ c, ceilingsOf witnessCeilings = .ok c ∧
      c = { orchestrateWallS := 21600, fetchS := 120, cloneS := 900, evidenceKeep := 60, leaseS := 120, beatS := 30 } :=
  ⟨_, rfl, rfl⟩

/-- **An unset `LUNG_CALLS_PER_HOUR` is refused naming it.** -/
theorem breakerCapOf_missing (env : Option String) (h : env = none) :
    breakerCapOf env = .error (.missing "LUNG_CALLS_PER_HOUR") := by
  subst h; rfl

/-- **Any refused `breakerCapOf` names `LUNG_CALLS_PER_HOUR`.** -/
theorem breakerCapOf_refusal_names (env : Option String) (r : Refusal) (h : breakerCapOf env = .error r) :
    r.key = "LUNG_CALLS_PER_HOUR" := by
  unfold breakerCapOf at h
  cases env with
  | none => cases h; rfl
  | some s =>
    by_cases he : s.isEmpty
    · simp [he] at h; cases h; rfl
    · simp only [he] at h
      cases hn : s.toNat? <;> simp [hn] at h
      cases h; rfl

/-- **A valid natural number in `LUNG_CALLS_PER_HOUR` is accepted.** -/
theorem breakerCapOf_ok (s : String) (n : Nat) (hne : s.isEmpty = false) (hn : s.toNat? = some n) :
    breakerCapOf (some s) = .ok n := by
  unfold breakerCapOf
  simp [hne, hn]

/-- **`breakerCapOf` witnesses**: unset and empty are refused naming `LUNG_CALLS_PER_HOUR`, and any string whose `toNat?` is `some 300` is accepted. -/
theorem breakerCapOf_witness (s : String) (hne : s.isEmpty = false) (hn : s.toNat? = some 300) :
    breakerCapOf none = .error (.missing "LUNG_CALLS_PER_HOUR") ∧
    (∃ r, breakerCapOf (some "") = .error r ∧ r.key = "LUNG_CALLS_PER_HOUR") ∧
    breakerCapOf (some s) = .ok 300 :=
  ⟨breakerCapOf_missing none rfl,
   ⟨.empty "LUNG_CALLS_PER_HOUR", rfl, breakerCapOf_refusal_names (some "") (.empty "LUNG_CALLS_PER_HOUR") rfl⟩,
   breakerCapOf_ok s 300 hne hn⟩

/-! ## Per-task and soft/hard budget invariants -/

/-- **A checked budget has `0 < allowance ≤ fuse` in exact picodollars**: `checkBudget` never accepts an unparseable amount, a zero allowance, or `allowance > fuse`. -/
theorem checkBudget_ok (a f : String) (h : checkBudget a f = .ok ()) :
    ∃ pa pf, WorkPrompt.picoOfUsd a = some pa ∧ WorkPrompt.picoOfUsd f = some pf ∧ 0 < pa ∧ pa ≤ pf := by
  unfold checkBudget at h
  cases ha : WorkPrompt.picoOfUsd a with
  | none => simp [ha] at h
  | some pa =>
    cases hf : WorkPrompt.picoOfUsd f with
    | none => simp [ha, hf] at h
    | some pf =>
      simp only [ha, hf] at h
      split at h
      · rename_i hle
        exact ⟨pa, pf, rfl, rfl, hle.1, hle.2⟩
      · cases h

/-- **Every budget accepted by `budgetOf` satisfies `0 < allowance ≤ fuse` in picodollars.** -/
theorem budgetOf_le (item prof : Json) (cls : Option String) (a f : String)
    (h : budgetOf item prof cls = .ok (a, f)) :
    ∃ pa pf, WorkPrompt.picoOfUsd a = some pa ∧ WorkPrompt.picoOfUsd f = some pf ∧ 0 < pa ∧ pa ≤ pf := by
  unfold budgetOf at h
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at h
  split at h
  · cases h
  · split at h
    · rename_i fv _
      split at h
      · cases h
      · split at h
        · rename_i av _
          split at h
          · cases h
          · cases h; exact checkBudget_ok _ _ (by assumption)
        · split at h
          · cases h
          · split at h
            · cases h
            · cases h; exact checkBudget_ok _ _ (by assumption)
    · split at h
      · cases h
      · split at h
        · cases h
        · split at h
          · rename_i av _
            split at h
            · cases h
            · cases h; exact checkBudget_ok _ _ (by assumption)
          · split at h
            · cases h
            · split at h
              · cases h
              · cases h; exact checkBudget_ok _ _ (by assumption)

/-- **An item's `allowance_usd` and `fuse_usd` override both class and host values.** -/
theorem budgetOf_item_wins (item prof : Json) (cls : Option String) (a f : String)
    (ha : optText item "allowance_usd" = .ok (some a)) (hf : optText item "fuse_usd" = .ok (some f))
    (hc : checkBudget a f = .ok ()) : budgetOf item prof cls = .ok (a, f) := by
  unfold budgetOf
  simp [Bind.bind, Except.bind, Pure.pure, Except.pure, ha, hf, hc]

/-- **Non-vacuity witnesses for `budgetOf` and `checkBudget_ok`**:
1. Item overrides beat class and host (`"2"` and `"25"` over class `"7.5"` and host `"5"`).
2. Class soft/hard values beat host when item has none.
3. Allowance exceeding fuse (`"10"` > `"5"`) is refused (`badBudget`). -/
theorem budgetOf_witness :
    let prof := Json.mkObj [
      ("orchestrate_allowance_usd", Json.str "1"),
      ("orchestrate_fuse_usd", Json.str "5"),
      ("classes", Json.mkObj [("deep", Json.mkObj [("allowance_usd", Json.str "3"), ("fuse_usd", Json.str "10")])])
    ]
    let item := Json.mkObj [("allowance_usd", Json.str "2"), ("fuse_usd", Json.str "25")]
    budgetOf item prof (some "deep") = .ok ("2", "25") ∧
    budgetOf (Json.mkObj []) prof (some "deep") = .ok ("3", "10") ∧
    budgetOf (Json.mkObj [("allowance_usd", Json.str "10")]) prof none = .error (.badBudget "10" "5") := by
  refine ⟨?_, ?_, ?_⟩
  · exact budgetOf_item_wins _ _ (some "deep") "2" "25" rfl rfl (by
      have h1 : WorkPrompt.picoOfUsd "2" = some 2000000000000 := by decide +kernel
      have h2 : WorkPrompt.picoOfUsd "25" = some 25000000000000 := by decide +kernel
      simp [checkBudget, h1, h2])
  · rfl
  · rfl

/-- Pool deliveries 7836/7837: a task names a smaller fuse, never a grant to
    raise the routed operator ceiling. Budgeted tasks use the supplied class or
    project default rather than paying a separate classifier before admission. -/
def hasTaskBudget (item : Json) : Bool :=
  (item.getObjVal? "allowance_usd").isOk || (item.getObjVal? "fuse_usd").isOk

/-- The same authorized profile supplies the orchestrator, broker and agent.
    A present null is not permission to fall back to a larger default. -/
def profileForTask (item prof : Json) (cls : Option String) : Except Refusal WorkEnv.Profile := do
  let p ← profileOfClass prof cls
  if (item.getObjVal? "fuse_usd").toOption == some .null || (item.getObjVal? "allowance_usd").toOption == some .null then
    throw (.wrongType "task budget")
  let (a, f) ← budgetOf item prof cls
  let _ ← checkBudget f p.fuseUsd
  return { p with allowanceUsd := a, fuseUsd := f }

/-- An accepted launch uses the resolved pair verbatim, and even explicit
    item values cannot authorize exposure above the operator's routed fuse. -/
theorem profileForTask_bound (item prof : Json) (cls : Option String) (p : WorkEnv.Profile)
    (h : profileForTask item prof cls = .ok p) :
    budgetOf item prof cls = .ok (p.allowanceUsd, p.fuseUsd) ∧
    ∃ op f cap, profileOfClass prof cls = .ok op ∧ WorkPrompt.picoOfUsd p.fuseUsd = some f ∧
      WorkPrompt.picoOfUsd op.fuseUsd = some cap ∧ 0 < f ∧ f ≤ cap := by
  unfold profileForTask at h
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at h
  split at h
  · cases h
  · rename_i op hop
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i pair hp
        cases pair with
        | mk a f =>
          split at h
          · cases h
          · rename_i _ hc
            cases h
            obtain ⟨x,y,hx,hy,pos,le⟩ := checkBudget_ok _ _ hc
            exact ⟨hp, op, x, y, hop, hx, hy, pos, le⟩

private def taskBudgetSample (f : String) := Json.mkObj
  [("allowance_usd", .str "0.40"), ("fuse_usd", .str f)]

private def operatorSample := Json.mkObj [("model", .str "m"), ("calls_per_hour", (60 : Nat)),
  ("verify_rounds", (6 : Nat)), ("orchestrate_fuse_usd", .str "25")]

example : (profileForTask (taskBudgetSample "0.75") operatorSample none).toOption.map
    (fun p => (p.allowanceUsd, p.fuseUsd)) = some ("0.40", "0.75") := by decide +kernel
example : (profileForTask (taskBudgetSample "25.01") operatorSample none).isOk = false := by decide +kernel

/-- Story 2.2.2: a project spending window is not authority to spend it on
    one job. Only the operator's explicit task pair may fund a steward send. -/
def commissionTerms (row : Json) : Option (String × String) := do
  let terms ← (row.getObjVal? "task_budget").toOption
  let a ← (terms.getObjValAs? String "allowance_usd").toOption
  let f ← (terms.getObjValAs? String "fuse_usd").toOption
  match checkBudget a f with
  | .ok () => some (a, f)
  | .error _ => none

theorem commissionTerms_valid (row : Json) (a f : String)
    (ok : commissionTerms row = some (a, f)) :
    ∃ pa pf, WorkPrompt.picoOfUsd a = some pa ∧ WorkPrompt.picoOfUsd f = some pf ∧ 0 < pa ∧ pa ≤ pf := by
  unfold commissionTerms at ok
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · cases h; exact checkBudget_ok _ _ (by assumption)
  · contradiction

example : commissionTerms (Json.mkObj [("task_budget", taskBudgetSample "0.75")]) = some ("0.40", "0.75") := by decide +kernel
example : commissionTerms operatorSample = none := by decide +kernel
example : commissionTerms (Json.mkObj [("task_budget", taskBudgetSample "0.01")]) = none := by decide +kernel

/-- Apply only operator-sourced amounts to the outgoing message. -/
def commissionBody (row body : Json) : Option Json := do
  let (a, f) ← commissionTerms row
  let .obj fields := body | none
  return .obj ((fields.insert "allowance_usd" (.str a)).insert "fuse_usd" (.str f))

theorem no_terms_no_send (row body : Json) (h : commissionTerms row = none) :
    commissionBody row body = none := by simp [commissionBody, h]

example : commissionBody operatorSample (Json.mkObj []) = none := by decide +kernel

/-- Supervised LAN commissioning (USER_STORIES 2.3.2). A per-job fuse is
    not a fresh grant for every successor. The existing pool send key consumes
    each named assignment once; its lease must not fund another delivery. -/
def assignments (row : Json) : Option Json := do
  let terms ← (row.getObjVal? "task_budget").toOption
  (terms.getObjVal? "assignments").toOption

/-- A standing budget can fund mechanical remediation. A named grant cannot. -/
def mayRemediate (row : Json) : Bool :=
  (assignments row).isNone && (commissionTerms row).isSome

/-- The operator supplies the exact project, revision, purpose and amounts.
    Implementation grants match the DB item binding, not a model's title. -/
def fundedBody (row : Json) (queue id : String) (target : Option String) (body : Json) : Option Json := do
  let some grants := assignments row | commissionBody row body
  guard (queue == "pool" && !id.isEmpty)
  let grant ← (grants.getObjVal? id).toOption
  let text := fun (j : Json) (k : String) => (j.getObjValAs? String k).toOption
  let project ← text grant "project"
  let rev ← text grant "criterion_revision"
  guard (!project.isEmpty && !rev.isEmpty && text body "project" == some project &&
    text body "criterion_revision" == some rev)
  match text grant "kind" with
  | some "direction" =>
    let pid ← text grant "project_id"
    guard (!pid.isEmpty && text body "project_id" == some pid && id == s!"direction-{pid}-{rev}" &&
      text body "task_kind" == some "report" && text body "deliverable" == some "finding" &&
      target.isNone && (body.getObjVal? "retry_of").toOption.isNone)
  | some "verify_outcome" =>
    let pid ← text body "project_id"
    let iid ← text body "initiative_id"
    guard (VerificationPlan.accepts ⟨project,pid,iid,rev⟩ queue id grant &&
      WorkItem.delivery body == .report && target.isNone && (body.getObjVal? "retry_of").toOption.isNone)
  | some "plan_wave" => guard (text body "task_kind" == some "plan_wave")
  | some "impl" | some "salvage" =>
    let d ← text grant "deliverable_id"
    guard (!d.isEmpty && target == some d && (body.getObjVal? "task_kind").toOption.isNone &&
      (body.getObjVal? "retry_of").toOption.isNone)
  | _ => none
  let authorized ← Salvage.bindGrant grant body
  let funded ← commissionBody (Json.mkObj [("task_budget", grant)]) authorized
  return funded.setObjVal! "retries" (toJson (0 : Nat))

theorem unlisted_refused (row grants body : Json) (q id : String) (d : Option String)
    (h : assignments row = some grants) (miss : (grants.getObjVal? id).toOption = none) :
    fundedBody row q id d body = none := by
  simp [fundedBody, h, miss, guard]

theorem named_no_remediation (row grants : Json) (h : assignments row = some grants) :
    mayRemediate row = false := by simp [mayRemediate, h]

private def pilotBody := Json.mkObj [("project", .str "p"), ("criterion_revision", .str "r")]
private def pilotGrant := Json.mkObj [("task_budget", Json.mkObj [("assignments", Json.mkObj
  [("a", Json.mkObj [("kind", .str "impl"), ("deliverable_id", .str "d"), ("project", .str "p"),
    ("criterion_revision", .str "r"), ("allowance_usd", .str "0.40"), ("fuse_usd", .str "0.75")])])])]
#guard (assignments pilotGrant).isSome && !mayRemediate pilotGrant
#guard (fundedBody pilotGrant "pool" "a" (some "d") pilotBody).isSome
#guard (fundedBody pilotGrant "pool" "a-retry" (some "d") pilotBody).isNone
#guard (fundedBody pilotGrant "pool" "a" (some "other") pilotBody).isNone
#guard (fundedBody pilotGrant "pool" "a" (some "d") (pilotBody.setObjVal! "criterion_revision" (.str "new"))).isNone

end LungSpec.WorkProfile
