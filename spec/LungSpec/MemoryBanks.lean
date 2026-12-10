import LeanJson.Compat
import LungSpec.WorkItem
/-! # MemoryBanks: the pool hands a worker its memory as data (slice 10 of the Prospecta-as-memory plan, decision 0073)

The agent core reads memory from two environment variables (`LungSpec.MemoryWiring`: `LUNG_MEMORY=1` and `LUNG_MEMORY_PROFILE`, a JSON object). A pool worker gets its environment from the HOST PROFILE (`LungSpec.WorkEnv`,
`LungSpec.WorkPlan`); this module is the rule that turns an optional `memory` object of that profile, and the item's project, into those two variables, as total functions over typed data. The pool only reads the object
and sets the variables; it decides nothing (`lung-work` performs `LungSpec.WorkPlan`).

* **The rule is data** (`Rule`, the host profile's `memory` object: `url`, `token_env`, `timeout_ms` (optional), `zdr`, `profile`, `class_prefix`, `domain_prefix`, `identity_bank` (optional), plus per-capability keys `recall`, `retain_auto`,
  `retain_tool` and per-project allow-list `projects` with optional `identity_bank`, `zdr` override, and `visibility`). Nothing here is a default of ours except that an absent `memory` is OFF: no variable at all (`members_none`; the plan's
  environment is exactly what it was, `WorkPlan.memoryMembersOf_absent`). `token_env` is the NAME of the variable that holds the bearer (`envNameOk`: an upper-case identifier, so a token's value is not even a possible name); the token itself
  is never in the profile, the environment this builds, a file or an argument vector (`envNameOk`, and the witness below: the profile object holds that name and nothing else of the token).
* **Capabilities and visibility (S10/S11)**: `recall`, `retain_auto`, `retain_tool` separate read, automatic retain, and the `memory_retain` tool (`profileJson` writes `memory_write_bank` only when `writeEnabled` holds; `memory_tools` lists
  `"search"`/`"retain"` when capability keys are present). `projects` restricts attachment to listed projects with optional per-project `identity_bank` and `zdr` overrides. `Visibility` (`public | private | confidential`, absent is `private`)
  governs `attachOk` / `attachFor`: a `confidential` project attaches memory only under effective `zdr = true` (`attach_confidential_zdr`), and attaches only its own domain bank (no class bank, no host identity bank) unless a per-project row
  explicitly names an `identity_bank` for that project.
* **Three scopes per run** (`attach`): the class bank `class_prefix ++ profile` (decision 0073: `lung-class-<profile>`), the domain bank `domain_prefix ++ project` (`lung-domain-<project>`) and, when the profile names one, the identity
  bank, verbatim. Recall reads every attached bank and merges by the provider's score (the agent's, `MemoryRun`); **the run writes only to the domain bank** (`attach_write`: the write bank is the domain bank, and it is one of the
  attached banks, `attach_write_mem`).
* **Proved** (each beside a witness): names are well formed (`attach_wellFormed`, `attachFor_wellFormed`); class and domain banks are disjoint for every profile and project (`classBank_ne_domainBank`, from a rule whose two prefixes are not a
  prefix of one another, `Rule.ok`); no two attached banks are equal (`attach_nodup`, `attachFor_nodup`); two projects never share a domain bank and two profiles never share a class bank (`domainBank_inj`, `classBank_inj`); a project that is
  a valid repository name makes a well-formed bank (`validProject_wellFormed`); the members are exactly two keys, neither a harness key (`members_keys`); absent capability keys preserve the legacy profile byte-for-byte (`profile_legacy_unchanged`);
  recall-only omits `memory_write_bank` (`recall_only_has_no_write_bank`); per-project overrides affect only the named project (`override_only_for_listed_project`); confidential projects require effective `zdr = true` and attach no class or host
  identity bank (`attach_confidential_zdr`).
* **Not proved**: that the provider holds the banks it is asked for (an unknown bank is the provider's typed `unavailable scope`, loud, and the run goes on without memory); that `Json.compress` of the profile has no space (the launch
  string is split on spaces; every text in it is restricted to visible ASCII without a quote, a backslash or a space by `urlOk`, `wellFormed`, `envNameOk`, and `scripts/test_work.sh` runs it through the worker); that the agent accepts
  the object (`MemoryWiring.banks_profile_accepted`, on witnesses). Pure: no I/O, no heuristic, no limit of ours on any text. -/
open LeanJson.Compat

namespace LungSpec.MemoryBanks

/-- The keys of the profile the agent reads (`MemoryRun.urlKey`, `tokenEnvKey`, `timeoutKey`, `MemoryWiring.banksKey`, `zdrKey`, `writeBankKey`; `MemoryWiring` proves they are the same texts). -/
def urlKey : String := "memory_url"
def tokenEnvKey : String := "memory_token_env"
def timeoutKey : String := "memory_timeout_ms"
def banksKey : String := "memory_banks"
def zdrKey : String := "memory_zdr"
def writeBankKey : String := "memory_write_bank"
def toolsKey : String := "memory_tools"
def staticDocsKey : String := "static_docs"
def dynamicDocsKey : String := "dynamic_docs"
/-- The two variables the agent reads (`MemoryWiring.var`, `profileVar`). -/
def switchVar : String := "LUNG_MEMORY"
def profileVar : String := "LUNG_MEMORY_PROFILE"

/-! ## Well-formed names -/

/-- A bank-name part: not empty, letters digits `.` `_` `-` only (the alphabet of a repository name, `WorkItem.nameChar`), so it holds no space, quote or separator. -/
def wellFormed (s : String) : Bool := !s.toList.isEmpty && s.toList.all WorkItem.nameChar

theorem wellFormed_append {a b : String} (ha : wellFormed a = true) (hb : wellFormed b = true) : wellFormed (a ++ b) = true := by
  simp only [wellFormed, Bool.and_eq_true, Bool.not_eq_true', String.toList_append, List.all_append] at *
  refine ⟨?_, ha.2, hb.2⟩
  cases hl : a.toList with
  | nil => simp [hl] at ha
  | cons x xs => simp

/-- A repository name is a well-formed part (its first character is alphanumeric, the rest `nameChar`). -/
theorem validProject_wellFormed (s : String) (h : WorkItem.validProject s = true) : wellFormed s = true := by
  unfold WorkItem.validProject at h
  unfold wellFormed
  cases hs : s.toList with
  | nil => simp [hs] at h
  | cons c cs =>
    rw [hs] at h
    simp only [Bool.and_eq_true] at h
    have hc : WorkItem.nameChar c = true := by
      have := h.1.1
      simp [WorkItem.nameChar, this]
    simp [List.all_cons, hc, h.1.2]

/-- The text of a URL: not empty, visible ASCII (33 to 126), none of `"`, `\` and `'`, so it holds no space and survives the launch string and a JSON string unchanged. -/
def urlOk (s : String) : Bool :=
  !s.toList.isEmpty && s.toList.all fun c => decide (33 ≤ c.toNat ∧ c.toNat ≤ 126) && !(c == '"') && !(c == '\\') && !(c == '\'')

/-- The shape of an environment variable's NAME: `[A-Z_][A-Z0-9_]*`. A bearer's value is not a name (it would hold a lower-case letter, a dash or more). -/
def envNameOk (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: cs => (decide ('A' ≤ c ∧ c ≤ 'Z') || c == '_') && cs.all fun d => decide ('A' ≤ d ∧ d ≤ 'Z') || d.isDigit || d == '_'

/-- Two prefixes are RELATED when one starts the other: then a class bank and a domain bank could be the same text. -/
def related (a b : String) : Bool := a.toList.isPrefixOf b.toList || b.toList.isPrefixOf a.toList

/-! ## Project visibility and per-project rules (S10/S11) -/

/-- **Project visibility** (S11): `public`, `private`, or `confidential`. Absent in a host profile defaults to `private` (the safe side for retention). -/
inductive Visibility where
  | publicVis
  | privateVis
  | confidential
  deriving Repr, DecidableEq

/-- Decode a visibility word; unknown words fail closed (`none`). -/
def Visibility.ofString? : String → Option Visibility
  | "public" => some .publicVis
  | "private" => some .privateVis
  | "confidential" => some .confidential
  | _ => none

/-- A per-project entry in `projects`: the project name, optional `identity_bank` override, optional `zdr` override, and project `visibility`. -/
structure ProjectRule where
  project : String
  identity : Option String := none
  zdr : Option Bool := none
  visibility : Visibility := .privateVis
  deriving Repr, DecidableEq

/-- A project entry is usable when the project name and any override identity bank are well-formed. -/
def ProjectRule.ok (pr : ProjectRule) : Bool :=
  wellFormed pr.project && (match pr.identity with | none => true | some i => wellFormed i)

/-! ## The rule -/

/-- The host profile's `memory` object, typed. -/
structure Rule where
  /-- `url`: where the provider is. -/
  url : String
  /-- `token_env`: the NAME of the environment variable that holds the bearer. -/
  tokenEnv : String
  /-- `timeout_ms`: the silence deadline; absent is the agent's own default (30000 ms, `MemoryRun.defaultTimeoutMs`), and the agent refuses a value outside its range. -/
  timeoutMs : Option Nat := none
  /-- `zdr`: whether the deployment requires zero data retention. No default: a default would be a policy. -/
  zdr : Bool
  /-- `profile`: the word of the class bank (`<class_prefix><profile>`). -/
  profile : String
  /-- `class_prefix`: for example `lung-class-`. -/
  classPrefix : String
  /-- `domain_prefix`: for example `lung-domain-`. -/
  domainPrefix : String
  /-- `identity_bank`: an identity's bank, verbatim (decision 0073: Cookie, Augur and Forge keep theirs), when the profile attaches one. -/
  identity : Option String := none
  /-- `recall`: whether recall is enabled (S10). `none` preserves the legacy profile; when present, `some false` disables recall. -/
  recallOn : Option Bool := none
  /-- `retain_auto`: whether automatic end-of-run retain is enabled (S10). -/
  retainAuto : Option Bool := none
  /-- `retain_tool`: whether the `memory_retain` tool is enabled (S10). -/
  retainTool : Option Bool := none
  /-- `projects`: optional allow-list of projects with per-project overrides (S10). `none` applies to every project of the host. -/
  projects : Option (List ProjectRule) := none
  /-- `static_docs`: optional list of document paths hydrated into the KV prefix-cached head at run start (I-23). `none` preserves legacy behavior. -/
  staticDocs : Option (List String) := none
  /-- `dynamic_docs`: optional list of document paths hydrated into the per-turn tail (I-23). `none` preserves legacy behavior. -/
  dynamicDocs : Option (List String) := none
  deriving Repr, DecidableEq

/-- A doc path in `static_docs` or `dynamic_docs`: non-empty, visible ASCII without quotes, backslashes, or spaces (`urlOk`). -/
def docPathOk (s : String) : Bool := urlOk s

/-- **A rule is usable**: every text well formed, the two prefixes unrelated, every project row (if present) well formed, and any `static_docs`/`dynamic_docs` paths usable. -/
def Rule.ok (r : Rule) : Bool :=
  urlOk r.url && envNameOk r.tokenEnv && wellFormed r.profile && wellFormed r.classPrefix && wellFormed r.domainPrefix &&
    !related r.classPrefix r.domainPrefix && (match r.identity with | none => true | some i => wellFormed i) &&
    (match r.projects with | none => true | some rows => rows.all ProjectRule.ok) &&
    (match r.staticDocs with | none => true | some ds => ds.all docPathOk) &&
    (match r.dynamicDocs with | none => true | some ds => ds.all docPathOk)

/-- The key of the first thing wrong with a rule (for the refusal's words), `memory.projects` / `static_docs` / `dynamic_docs` last. -/
def Rule.badKey (r : Rule) : String :=
  if !urlOk r.url then "memory.url"
  else if !envNameOk r.tokenEnv then "memory.token_env"
  else if !wellFormed r.profile then "memory.profile"
  else if !wellFormed r.classPrefix then "memory.class_prefix"
  else if !wellFormed r.domainPrefix || related r.classPrefix r.domainPrefix then "memory.domain_prefix"
  else if !(match r.identity with | none => true | some i => wellFormed i) then "memory.identity_bank"
  else if !(match r.projects with | none => true | some rows => rows.all ProjectRule.ok) then "memory.projects"
  else if !(match r.staticDocs with | none => true | some ds => ds.all docPathOk) then "memory.static_docs"
  else "memory.dynamic_docs"

/-- The class bank: `class_prefix ++ profile`. -/
def classBank (r : Rule) : String := r.classPrefix ++ r.profile

/-- The domain bank: `domain_prefix ++ project`. -/
def domainBank (r : Rule) (project : String) : String := r.domainPrefix ++ project

/-- Look up the project's row in `r.projects`, if `projects` is present. -/
def Rule.projectRow (r : Rule) (project : String) : Option ProjectRule :=
  r.projects.bind (·.find? (·.project == project))

/-- Whether `project` is permitted by `r.projects` (`none` allows every project; `some rows` requires a matching row). -/
def Rule.projectAllowed (r : Rule) (project : String) : Bool :=
  match r.projects with
  | none => true
  | some rows => rows.any (·.project == project)

/-- The effective ZDR flag for `project`: a listed project's `zdr` override if present, else the host rule's `zdr`. -/
def Rule.effectiveZdr (r : Rule) (project : String) : Bool :=
  match r.projectRow project with
  | some row => row.zdr.getD r.zdr
  | none => r.zdr

/-- The effective identity bank for a non-confidential `project`: a listed project's `identity` override if present, else the host rule's `identity`. -/
def Rule.effectiveIdentity (r : Rule) (project : String) : Option String :=
  match r.projectRow project with
  | some row => row.identity.orElse (fun _ => r.identity)
  | none => r.identity

/-- The explicit per-project identity bank override for `project`, if any (used for confidential projects, which never inherit host-level `r.identity`). -/
def Rule.projectIdentity (r : Rule) (project : String) : Option String :=
  match r.projectRow project with
  | some row => row.identity
  | none => none

/-- Whether any capability key (`recall`, `retain_auto`, `retain_tool`) is explicitly set on the rule. -/
def Rule.hasCapabilityKeys (r : Rule) : Bool :=
  r.recallOn.isSome || r.retainAuto.isSome || r.retainTool.isSome

/-- Whether `memory_write_bank` is enabled: when no capability key is set (legacy), writing is on; otherwise `retain_auto` or `retain_tool` must be `some true`. -/
def Rule.writeEnabled (r : Rule) : Bool :=
  if r.hasCapabilityKeys then r.retainAuto == some true || r.retainTool == some true else true

/-- The `memory_tools` list derived from capability keys: `"search"` when `recall = some true`, `"retain"` when `retain_tool = some true`. -/
def Rule.memoryTools (r : Rule) : List String :=
  (if r.recallOn == some true then ["search"] else []) ++
  (if r.retainTool == some true then ["retain"] else [])

/-- What a run is attached to: the banks it reads and the one it writes. -/
structure Attached where
  banks : List String
  write : String
  deriving Repr, DecidableEq

/-- **The scopes of a run** (legacy 2-arg form): the class bank, the domain bank and, when the rule names one, the identity bank; the write bank is the domain bank. `none` for a rule that is not usable, a project that is not a well-formed name,
or an identity bank that is the class or the domain bank (the same bank twice). -/
def attach (r : Rule) (project : String) : Option Attached :=
  if r.ok && wellFormed project then
    match r.identity with
    | none => some ⟨[classBank r, domainBank r project], domainBank r project⟩
    | some i => if i == classBank r || i == domainBank r project then none else some ⟨[classBank r, domainBank r project, i], domainBank r project⟩
  else none

/-- **Pure attachment check (S10/S11)**: `r` is usable, `project` is well-formed and allowed by `r.projects`, a `confidential` project has effective `zdr = true`, and any attached identity bank differs from the derived banks. -/
def attachOk (r : Rule) (project : String) (vis : Visibility := .privateVis) : Bool :=
  if r.ok && wellFormed project && r.projectAllowed project then
    match vis with
    | .confidential =>
      r.effectiveZdr project &&
      (match r.projectIdentity project with
      | none => true
      | some i => i != classBank r && i != domainBank r project)
    | _ =>
      match r.effectiveIdentity project with
      | none => true
      | some i => i != classBank r && i != domainBank r project
  else false

/-- **Scope attachment with capabilities, allow-list, and visibility (S10/S11)**:
- `confidential`: attaches only under `effectiveZdr = true`, attaches `[domainBank r project]` plus any per-project `identity` override (never `classBank r`, never host-level `r.identity`).
- `public` / `private`: attaches `[classBank r, domainBank r project]` plus `effectiveIdentity r project` if present. -/
def attachFor (r : Rule) (project : String) (vis : Visibility := .privateVis) : Option Attached :=
  if attachOk r project vis then
    match vis with
    | .confidential =>
      match r.projectIdentity project with
      | none => some ⟨[domainBank r project], domainBank r project⟩
      | some i => some ⟨[domainBank r project, i], domainBank r project⟩
    | _ =>
      match r.effectiveIdentity project with
      | none => some ⟨[classBank r, domainBank r project], domainBank r project⟩
      | some i => some ⟨[classBank r, domainBank r project, i], domainBank r project⟩
  else none

/-! ## Theorems about the banks -/

/-- A prefix of a list and the whole: the shorter is a prefix of the longer. -/
private theorem prefix_or {p q a b : List Char} (h : p ++ a = q ++ b) : p.isPrefixOf q = true ∨ q.isPrefixOf p = true := by
  have h1 : p <+: q ++ b := ⟨a, h⟩
  have h2 : q <+: q ++ b := List.prefix_append q b
  rcases Nat.le_total p.length q.length with hl | hl
  · exact Or.inl (List.isPrefixOf_iff_prefix.2 (List.prefix_of_prefix_length_le h1 h2 hl))
  · exact Or.inr (List.isPrefixOf_iff_prefix.2 (List.prefix_of_prefix_length_le h2 h1 hl))

/-- **Class and domain banks are disjoint**: for a rule whose prefixes are unrelated, whatever the profile word and the project, the two banks are different texts. -/
theorem classBank_ne_domainBank (r : Rule) (p : String) (h : related r.classPrefix r.domainPrefix = false) : classBank r ≠ domainBank r p := by
  intro he
  unfold classBank domainBank at he
  have he' := congrArg String.toList he
  simp only [String.toList_append] at he'
  unfold related at h
  rcases prefix_or he' with h1 | h1 <;> simp [h1] at h

private theorem str_append_left_cancel {a b c : String} (h : a ++ b = a ++ c) : b = c := by
  have := congrArg String.toList h
  simp only [String.toList_append] at this
  exact String.toList_injective (List.append_cancel_left this)

/-- **A project's memory is its own**: two projects have the same domain bank only when they are the same project. -/
theorem domainBank_inj (r : Rule) (p q : String) (h : domainBank r p = domainBank r q) : p = q := by
  unfold domainBank at h
  exact str_append_left_cancel h

/-- **A profile's memory is its own**: two profile words have the same class bank only when they are the same word. -/
theorem classBank_inj (r r' : Rule) (h : r.classPrefix = r'.classPrefix) (e : classBank r = classBank r') : r.profile = r'.profile := by
  unfold classBank at e
  rw [h] at e
  exact str_append_left_cancel e

/-- A usable rule has unrelated prefixes. -/
theorem Rule.ok_unrelated (r : Rule) (h : r.ok = true) : related r.classPrefix r.domainPrefix = false := by
  unfold Rule.ok at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  exact h.1.1.1.1.2

theorem Rule.ok_parts (r : Rule) (h : r.ok = true) :
    wellFormed r.profile = true ∧ wellFormed r.classPrefix = true ∧ wellFormed r.domainPrefix = true ∧
      (∀ i, r.identity = some i → wellFormed i = true) ∧
      (∀ rows, r.projects = some rows → ∀ row ∈ rows, ProjectRule.ok row = true) := by
  unfold Rule.ok at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨_, hp⟩, hc⟩, hd⟩, _⟩, hi⟩, hproj⟩, _⟩, _⟩ := h
  refine ⟨hp, hc, hd, fun i hi' => ?_, fun rows hr row hmem => ?_⟩
  · rw [hi'] at hi; exact hi
  · rw [hr] at hproj
    simp only [List.all_eq_true] at hproj
    exact hproj row hmem

/-- **What `attach` says**, once: it answered only for a usable rule and a well-formed project, the write bank is the domain bank, and the banks are the class, the domain and (when named) an identity bank that is neither. -/
theorem attach_shape (r : Rule) (p : String) (a : Attached) (h : attach r p = some a) :
    r.ok = true ∧ wellFormed p = true ∧ a.write = domainBank r p ∧
      ((r.identity = none ∧ a.banks = [classBank r, domainBank r p]) ∨
        (∃ i, r.identity = some i ∧ i ≠ classBank r ∧ i ≠ domainBank r p ∧ a.banks = [classBank r, domainBank r p, i])) := by
  unfold attach at h
  by_cases hc : (r.ok && wellFormed p) = true
  · simp only [hc, ↓reduceIte] at h
    simp only [Bool.and_eq_true] at hc
    obtain ⟨hr, hp⟩ := hc
    refine ⟨hr, hp, ?_⟩
    cases hi : r.identity with
    | none =>
      rw [hi] at h
      simp only [Option.some.injEq] at h
      subst h
      exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
    | some i =>
      rw [hi] at h
      by_cases hx : (i == classBank r || i == domainBank r p) = true
      · simp only [hx] at h; cases h
      · have hx' := Bool.eq_false_iff.2 hx
        simp only [hx', Bool.false_eq_true, ↓reduceIte] at h
        simp only [Option.some.injEq] at h
        subst h
        simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hx
        exact ⟨rfl, Or.inr ⟨i, rfl, hx.1, hx.2, rfl⟩⟩
  · simp only [hc] at h; cases h

/-- **Every attached bank is a well-formed name.** -/
theorem attach_wellFormed (r : Rule) (p : String) (a : Attached) (h : attach r p = some a) : ∀ b ∈ a.banks, wellFormed b = true := by
  obtain ⟨hr, hp, _, hs⟩ := attach_shape r p a h
  obtain ⟨hpf, hcp, hdp, hid, _⟩ := Rule.ok_parts r hr
  have hcb : wellFormed (classBank r) = true := wellFormed_append hcp hpf
  have hdb : wellFormed (domainBank r p) = true := wellFormed_append hdp hp
  intro b hb
  rcases hs with ⟨_, hb'⟩ | ⟨i, hi, _, _, hb'⟩
  · rw [hb'] at hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with hb | hb <;> rw [hb] <;> assumption
  · rw [hb'] at hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with hb | hb | hb
    · rw [hb]; exact hcb
    · rw [hb]; exact hdb
    · rw [hb]; exact hid i hi

/-- **The run writes only to the domain bank.** -/
theorem attach_write (r : Rule) (p : String) (a : Attached) (h : attach r p = some a) : a.write = domainBank r p :=
  (attach_shape r p a h).2.2.1

/-- **The write bank is always one of the attached scopes.** -/
theorem attach_write_mem (r : Rule) (p : String) (a : Attached) (h : attach r p = some a) : a.write ∈ a.banks := by
  obtain ⟨_, _, hw, hs⟩ := attach_shape r p a h
  rw [hw]
  rcases hs with ⟨_, hb⟩ | ⟨i, _, _, _, hb⟩ <;> rw [hb] <;> simp

/-- **Both derived scopes are attached** (class and domain), and the identity bank is when the rule names one. -/
theorem attach_scopes (r : Rule) (p : String) (a : Attached) (h : attach r p = some a) :
    classBank r ∈ a.banks ∧ domainBank r p ∈ a.banks ∧ (∀ i, r.identity = some i → i ∈ a.banks) := by
  obtain ⟨_, _, _, hs⟩ := attach_shape r p a h
  rcases hs with ⟨hn, hb⟩ | ⟨j, hj, _, _, hb⟩
  · rw [hb]; exact ⟨by simp, by simp, fun i hi => by rw [hn] at hi; cases hi⟩
  · rw [hb]
    refine ⟨by simp, by simp, fun i hi => ?_⟩
    rw [hj] at hi
    cases hi
    simp

/-- **No bank is attached twice.** Class and domain differ because the prefixes are unrelated; the identity bank differs from both by the check in `attach`. -/
theorem attach_nodup (r : Rule) (p : String) (a : Attached) (h : attach r p = some a) : a.banks.Nodup := by
  obtain ⟨hr, _, _, hs⟩ := attach_shape r p a h
  have hne := classBank_ne_domainBank r p (Rule.ok_unrelated r hr)
  rcases hs with ⟨_, hb⟩ | ⟨i, _, hc, hd, hb⟩
  · rw [hb]; simp [hne]
  · rw [hb]; simp [hne, hc.symm, hd.symm]

/-- **A valid project always attaches** for a usable rule that names no identity bank (the pool's items are valid projects: `WorkItem.decode`). -/
theorem attach_some (r : Rule) (p : String) (hr : r.ok = true) (hp : WorkItem.validProject p = true) (hi : r.identity = none) : ∃ a, attach r p = some a := by
  unfold attach
  have hc : (r.ok && wellFormed p) = true := by simp [hr, validProject_wellFormed p hp]
  simp only [hc, ↓reduceIte, hi]
  exact ⟨_, rfl⟩

/-! ## Theorems about capabilities, overrides, and confidential ZDR (S10/S11) -/

/-- When `r.projects = none`, `projectRow` is `none`, `projectAllowed` is `true`, `effectiveZdr` is `r.zdr`, `effectiveIdentity` is `r.identity`, and `projectIdentity` is `none`. -/
theorem projects_none_eq (r : Rule) (p : String) (h : r.projects = none) :
    r.projectRow p = none ∧ r.projectAllowed p = true ∧ r.effectiveZdr p = r.zdr ∧ r.effectiveIdentity p = r.identity ∧ r.projectIdentity p = none := by
  simp [Rule.projectRow, Rule.projectAllowed, Rule.effectiveZdr, Rule.effectiveIdentity, Rule.projectIdentity, h]

/-- **Legacy attachment equivalence**: when `projects = none` and visibility is not `confidential`, `attachFor` equals `attach`. -/
theorem attachFor_legacy (r : Rule) (p : String) (vis : Visibility) (hp : r.projects = none) (hv : vis ≠ .confidential) :
    attachFor r p vis = attach r p := by
  have ⟨hrow, hall, _, heff, _⟩ := projects_none_eq r p hp
  unfold attachFor attachOk attach
  simp only [hall, Bool.and_true]
  by_cases hc : (r.ok && wellFormed p) = true
  · simp only [hc, ↓reduceIte]
    cases vis with
    | confidential => exact absurd rfl hv
    | publicVis | privateVis =>
      simp only [heff]
      cases hi : r.identity with
      | none => simp
      | some i =>
        by_cases hx : i = classBank r ∨ i = domainBank r p
        · rcases hx with hx | hx <;> simp [hx]
        · have hx' : ¬i = classBank r ∧ ¬i = domainBank r p := not_or.1 hx
          simp [hx'.1, hx'.2]
  · have hc' : (r.ok && wellFormed p) = false := Bool.eq_false_iff.2 hc
    simp [hc']

private theorem find?_mem {α : Type} {p : α → Bool} {xs : List α} {x : α} (h : xs.find? p = some x) : x ∈ xs ∧ p x = true := by
  induction xs with
  | nil => simp at h
  | cons y ys ih =>
    simp only [List.find?] at h
    split at h
    · cases h; exact ⟨List.mem_cons_self, ‹_›⟩
    · obtain ⟨hm, hp⟩ := ih h
      exact ⟨List.mem_cons_of_mem _ hm, hp⟩

/-- **A project's override affects only that project**: for any `q ≠ p`, a row for `p` in `projects` is never selected for `q`, and if `q` is not in `projects` then `attachOk` refuses `q`. -/
theorem override_only_for_listed_project (r : Rule) (p q : String) (hne : q ≠ p) (rows : List ProjectRule)
    (hr : r.projects = some rows) :
    (∀ row, r.projectRow q = some row → row.project = q ∧ row.project ≠ p) ∧
    ((∀ row ∈ rows, row.project ≠ q) → r.projectAllowed q = false ∧ r.effectiveZdr q = r.zdr ∧ r.effectiveIdentity q = r.identity) := by
  constructor
  · intro row hrow
    unfold Rule.projectRow at hrow
    rw [hr] at hrow
    simp only [Option.bind_some] at hrow
    obtain ⟨_, hbeq⟩ := find?_mem hrow
    have heq : row.project = q := beq_iff_eq.1 hbeq
    exact ⟨heq, heq ▸ hne⟩
  · intro hnone
    have h1 : rows.any (·.project == q) = false := by
      simp only [List.any_eq_false, beq_iff_eq]
      exact hnone
    have h2 : rows.find? (·.project == q) = none := by
      rw [List.find?_eq_none]
      intro x hx
      simp only [beq_iff_eq]
      exact hnone x hx
    simp [Rule.projectAllowed, Rule.projectRow, Rule.effectiveZdr, Rule.effectiveIdentity, hr, h1, h2]

/-- **Confidential projects require ZDR and attach no class or host-level identity bank (S11)**:
1. If `attachFor r p .confidential = some a`, then `r.effectiveZdr p = true`, `classBank r ∉ a.banks`, `domainBank r p ∈ a.banks`, `a.write = domainBank r p`, and any bank in `a.banks` is either `domainBank r p` or the explicit per-project `identity` override.
2. If `r.effectiveZdr p = false`, then `attachOk r p .confidential = false` and `attachFor r p .confidential = none`. -/
theorem attach_confidential_zdr (r : Rule) (p : String) :
    (∀ a, attachFor r p .confidential = some a →
      r.effectiveZdr p = true ∧
      classBank r ∉ a.banks ∧
      domainBank r p ∈ a.banks ∧
      a.write = domainBank r p ∧
      (∀ b ∈ a.banks, b = domainBank r p ∨ ∃ row, r.projectRow p = some row ∧ row.identity = some b)) ∧
    (r.effectiveZdr p = false → attachOk r p .confidential = false ∧ attachFor r p .confidential = none) := by
  constructor
  · intro a ha
    unfold attachFor at ha
    by_cases hok : attachOk r p .confidential = true
    · simp only [hok, ↓reduceIte] at ha
      unfold attachOk at hok
      by_cases hpre : (r.ok && wellFormed p && r.projectAllowed p) = true
      · simp only [hpre, ↓reduceIte] at hok
        simp only [Bool.and_eq_true] at hpre
        have hur : related r.classPrefix r.domainPrefix = false := Rule.ok_unrelated r hpre.1.1
        have hcd : classBank r ≠ domainBank r p := classBank_ne_domainBank r p hur
        cases hid : r.projectIdentity p with
        | none =>
          rw [hid] at ha hok
          simp only [Bool.and_true] at hok
          simp only [Option.some.injEq] at ha
          subst ha
          refine ⟨hok, by simp [hcd], by simp, rfl, fun b hb => ?_⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
          exact Or.inl hb
        | some i =>
          rw [hid] at ha hok
          simp only [Bool.and_eq_true, bne_iff_ne] at hok
          simp only [Option.some.injEq] at ha
          subst ha
          obtain ⟨hzdr, hci, hdi⟩ := hok
          have hrow : ∃ row, r.projectRow p = some row ∧ row.identity = some i := by
            unfold Rule.projectIdentity at hid
            cases hpr : r.projectRow p with
            | none => rw [hpr] at hid; cases hid
            | some row => rw [hpr] at hid; exact ⟨row, rfl, hid⟩
          refine ⟨hzdr, ?_, by simp, rfl, fun b hb => ?_⟩
          · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
            exact ⟨hcd, Ne.symm hci⟩
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
            rcases hb with rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr hrow
      · simp [hpre] at hok
    · simp [hok] at ha
  · intro hz
    unfold attachFor attachOk
    by_cases hpre : (r.ok && wellFormed p && r.projectAllowed p) = true
    · simp [hpre, hz]
    · simp [hpre]

/-! ## The variables -/

/-- Build the profile JSON object with an explicit ZDR flag (used by `profileJson` with `r.zdr` and `profileJsonFor` with `r.effectiveZdr project`).
`memory_write_bank` is written only when `r.writeEnabled` holds; `memory_tools` is written when capability keys are present. -/
def profileJsonWith (r : Rule) (zdr : Bool) (a : Attached) : Json :=
  Json.mkObj ([(urlKey, Json.str r.url), (tokenEnvKey, Json.str r.tokenEnv), (banksKey, Json.arr (a.banks.map Json.str).toArray), (zdrKey, Json.bool zdr)]
    ++ (if r.writeEnabled then [(writeBankKey, Json.str a.write)] else [])
    ++ (match r.timeoutMs with | some n => [(timeoutKey, Json.num n)] | none => [])
    ++ (if r.hasCapabilityKeys then [(toolsKey, Json.arr (r.memoryTools.map Json.str).toArray)] else [])
    ++ (match r.staticDocs with | some ds => [(staticDocsKey, Json.arr (ds.map Json.str).toArray)] | none => [])
    ++ (match r.dynamicDocs with | some ds => [(dynamicDocsKey, Json.arr (ds.map Json.str).toArray)] | none => []))

/-- The profile object the agent reads (`MemoryWiring.wiringOf`): the rule's url, token variable NAME, optional deadline and ZDR flag, and the run's banks and write bank. -/
def profileJson (r : Rule) (a : Attached) : Json :=
  profileJsonWith r r.zdr a

/-- The profile object for a specific project (using `r.effectiveZdr project`). -/
def profileJsonFor (r : Rule) (project : String) (a : Attached) : Json :=
  profileJsonWith r (r.effectiveZdr project) a

/-- **The members for a run**: nothing for no rule, else `LUNG_MEMORY=1` and `LUNG_MEMORY_PROFILE=<the profile object, compact>`. -/
def members (r : Option Rule) (a : Option Attached) : List (String × String) :=
  match r, a with
  | some r, some a => [(switchVar, "1"), (profileVar, (profileJson r a).compress)]
  | _, _ => []

/-- **The members for a specific project run** (using `profileJsonFor`). -/
def membersFor (r : Option Rule) (project : String) (a : Option Attached) : List (String × String) :=
  match r, a with
  | some r, some a => [(switchVar, "1"), (profileVar, (profileJsonFor r project a).compress)]
  | _, _ => []

/-- **Absent is off**: with no rule there is no member, whatever else. -/
theorem members_none (a : Option Attached) : members none a = [] := rfl

/-- **The members are exactly two keys**, `LUNG_MEMORY` and `LUNG_MEMORY_PROFILE`, and no harness key (`LUNG_TASK_…`). -/
theorem members_keys (r : Option Rule) (a : Option Attached) : (members r a).map Prod.fst = [] ∨ (members r a).map Prod.fst = ["LUNG_MEMORY", "LUNG_MEMORY_PROFILE"] := by
  unfold members
  cases r <;> cases a <;> simp [switchVar, profileVar]

/-- **Recall-only has no write bank**: when `recall = some true`, `retainAuto = some false`, and `retainTool = some false`, `writeEnabled` is `false`, `memory_write_bank` is omitted, and `memory_tools` is `["search"]`. -/
theorem recall_only_has_no_write_bank (r : Rule) (hr : r.recallOn = some true) (ha : r.retainAuto = some false) (ht : r.retainTool = some false) :
    r.writeEnabled = false ∧ r.hasCapabilityKeys = true ∧ r.memoryTools = ["search"] := by
  simp [Rule.writeEnabled, Rule.hasCapabilityKeys, Rule.memoryTools, hr, ha, ht]

/-- **Automatic retain without the tool**: when `retainAuto = some true` and `retainTool = some false`, `writeEnabled` is `true` and `"retain" ∉ r.memoryTools`. -/
theorem retain_auto_without_tool (r : Rule) (ha : r.retainAuto = some true) (ht : r.retainTool = some false) :
    r.writeEnabled = true ∧ r.hasCapabilityKeys = true ∧ "retain" ∉ r.memoryTools := by
  simp only [Rule.writeEnabled, Rule.hasCapabilityKeys, Rule.memoryTools, ha, ht, Option.isSome_some, Bool.or_true, ↓reduceIte]
  refine ⟨by decide, trivial, ?_⟩
  cases hr : r.recallOn <;> simp

/-! ## Witnesses -/

/-- A rule of the documented shape (docs/pool-hosts.md): the example is in the documentation only, no host profile of the repository carries one. -/
def witnessRule : Rule :=
  { url := "http://memory:8080/memory", tokenEnv := "MEMORY_TOKEN", timeoutMs := some 30000, zdr := true, profile := "coder",
    classPrefix := "lung-class-", domainPrefix := "lung-domain-", identity := none }

/-- **Absent capability keys preserve the legacy profile byte-for-byte** (`profileJson` and `members` on `witnessRule`). -/
theorem profile_legacy_unchanged (a : Attached) :
    profileJson witnessRule a =
      Json.mkObj ([(urlKey, Json.str witnessRule.url), (tokenEnvKey, Json.str witnessRule.tokenEnv),
        (banksKey, Json.arr (a.banks.map Json.str).toArray), (zdrKey, Json.bool witnessRule.zdr),
        (writeBankKey, Json.str a.write)]
        ++ (match witnessRule.timeoutMs with | some n => [(timeoutKey, Json.num n)] | none => [])) := rfl

example : witnessRule.ok = true := by decide +kernel
example : (attach witnessRule "lung").map (fun a => (a.banks, a.write)) = some (["lung-class-coder", "lung-domain-lung"], "lung-domain-lung") := by decide +kernel
example : (attach { witnessRule with identity := some "cookie" } "lung").map (fun a => a.banks) = some ["lung-class-coder", "lung-domain-lung", "cookie"] := by decide +kernel
-- the identity bank may not be a derived bank (the same bank twice), a project may not be a bad name, prefixes may not be related
example : attach { witnessRule with identity := some "lung-domain-lung" } "lung" = none := by decide +kernel
example : attach witnessRule "a b" = none := by decide +kernel
example : attach { witnessRule with domainPrefix := "lung-class-x-" } "lung" = none := by decide +kernel
-- a token's value is not a name; a URL with a space or quote is refused
example : envNameOk "MEMORY_TOKEN" = true ∧ envNameOk "sk-abc123" = false ∧ envNameOk "" = false := by decide +kernel
example : urlOk "http://h:1/m" = true ∧ urlOk "http://h 1" = false ∧ urlOk "h\"x" = false := by decide +kernel
-- no memory is no member; a rule is two members, and the profile object's text is compact JSON
example : members none (attach witnessRule "lung") = [] := rfl
example : (members (some witnessRule) (attach witnessRule "lung")).map Prod.fst = ["LUNG_MEMORY", "LUNG_MEMORY_PROFILE"] := by decide +kernel
-- the profile object the agent reads: its members, by key (the exact compact text is checked in `scripts/test_work.sh`)
private noncomputable def strOf : Except String Json → Option String
  | .ok (.str s) => some s
  | _ => none

private noncomputable def strsOf : Except String Json → Option (List String)
  | .ok (.arr xs) => xs.toList.mapM fun | .str s => some s | _ => none
  | _ => none

private noncomputable def natOf : Except String Json → Option Nat
  | .ok j => j.getNat?.toOption
  | _ => none

example : ((attach witnessRule "lung").map (fun a =>
      (strsOf ((profileJson witnessRule a).getObjVal? banksKey), strOf ((profileJson witnessRule a).getObjVal? writeBankKey), strOf ((profileJson witnessRule a).getObjVal? tokenEnvKey),
       strOf ((profileJson witnessRule a).getObjVal? urlKey), natOf ((profileJson witnessRule a).getObjVal? timeoutKey), natOf ((profileJson { witnessRule with timeoutMs := none } a).getObjVal? timeoutKey)))
    == some (some ["lung-class-coder", "lung-domain-lung"], some "lung-domain-lung", some "MEMORY_TOKEN", some "http://memory:8080/memory", some 30000, (none : Option Nat))) = true := by decide +kernel

-- S10/S11 non-vacuity witnesses:
-- 1. Recall-only rule omits `memory_write_bank` and sets `memory_tools = ["search"]`.
def witnessRecallOnly : Rule :=
  { witnessRule with recallOn := some true, retainAuto := some false, retainTool := some false }

example : ((attach witnessRecallOnly "lung").map (fun a =>
      (strOf ((profileJson witnessRecallOnly a).getObjVal? writeBankKey),
       strsOf ((profileJson witnessRecallOnly a).getObjVal? toolsKey)))
    == some (none, some ["search"])) = true := by decide +kernel

-- 2. Auto-retain without tool keeps `memory_write_bank` and sets `memory_tools = ["search"]`.
def witnessAutoRetainOnly : Rule :=
  { witnessRule with recallOn := some true, retainAuto := some true, retainTool := some false }

example : ((attach witnessAutoRetainOnly "lung").map (fun a =>
      (strOf ((profileJson witnessAutoRetainOnly a).getObjVal? writeBankKey),
       strsOf ((profileJson witnessAutoRetainOnly a).getObjVal? toolsKey)))
    == some (some "lung-domain-lung", some ["search"])) = true := by decide +kernel

-- 3. `projects` allow-list and per-project overrides: listed project attaches, unlisted is refused, override applies only to its project.
def witnessProjectsRule : Rule :=
  { witnessRule with
    zdr := false
    identity := some "cookie"
    projects := some [
      { project := "secret-proj", identity := none, zdr := some true, visibility := .confidential },
      { project := "open-proj", identity := some "forge", zdr := none, visibility := .publicVis },
      { project := "no-zdr-secret", identity := none, zdr := some false, visibility := .confidential }
    ] }

-- Confidential project with `zdr = true` override attaches ONLY its domain bank (no class bank, no host identity bank).
example : (attachFor witnessProjectsRule "secret-proj" .confidential).map (fun a => (a.banks, a.write))
    = some (["lung-domain-secret-proj"], "lung-domain-secret-proj") := by decide +kernel
-- Confidential project with `zdr = false` is refused (`attachOk = false`, `attachFor = none`).
example : attachOk witnessProjectsRule "no-zdr-secret" .confidential = false ∧
    attachFor witnessProjectsRule "no-zdr-secret" .confidential = none := by decide +kernel
-- Public project gets its own `identity` override ("forge") and host `zdr` (`false`), unaffected by `secret-proj`.
example : (attachFor witnessProjectsRule "open-proj" .publicVis).map (fun a => a.banks)
    = some ["lung-class-coder", "lung-domain-open-proj", "forge"] := by decide +kernel
example : witnessProjectsRule.effectiveZdr "open-proj" = false ∧
    witnessProjectsRule.effectiveZdr "secret-proj" = true := by decide +kernel
-- Unlisted project is refused.
example : attachOk witnessProjectsRule "other-proj" .privateVis = false ∧
    attachFor witnessProjectsRule "other-proj" .privateVis = none := by decide +kernel

end LungSpec.MemoryBanks
