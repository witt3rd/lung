import LungSpec.Redact
/-! # Policies that were code (decision 0007: the decisions leave the handlers)

Small pure decisions the agent makes, with the properties it relies on:
the machine-wide **call breaker** (a hard ceiling on model calls), the **cost weighting** of a model call, the **derived limits**
(admission cap, excerpt size, final-call reserve) and the precedence of where a window comes from, **which model** a role runs
(precedence of the settings, the provider prefix, the drift comparison), and **redaction** of credential-looking words.
Each was a function with a theorem in `impl/`; here the function the agent runs is the one proved.
Every conditional theorem has a concrete non-vacuity witness at the bottom of the file. -/
namespace LungSpec.Policy

/-! ## The call breaker -/

/-- Calls recorded in the window `[now - window, now]`. -/
def recent (log : List Nat) (now window : Nat) : Nat := (log.filter fun t => now ≤ t + window).length

/-- A call is allowed only while the window holds fewer than `cap` calls. -/
def allow (log : List Nat) (now window cap : Nat) : Bool := decide (recent log now window < cap)

/-- **Bounded**: admitting a call keeps the window at most `cap`. -/
theorem allow_bounded (log : List Nat) (now window cap : Nat) (h : allow log now window cap = true) :
    recent (now :: log) now window ≤ cap := by
  simp only [allow, decide_eq_true_eq] at h
  simp only [recent, List.filter_cons] at *
  split <;> simp_all <;> omega

/-- With a cap of zero nothing is ever allowed. -/
theorem allow_zero_cap (log : List Nat) (now window : Nat) : allow log now window 0 = false := by
  simp [allow]

/-! ## Cost weighting (decision 0002) -/

/-- What a cached prompt token costs, per mille of an uncached one, when the run does not say (`LUNG_COST_CACHED_PERMILLE`). -/
def cachedPerMilleDefault : Nat := 100

/-- What a completion token costs, per mille of an uncached prompt token, when the run does not say (`LUNG_COST_OUTPUT_PERMILLE`). -/
def outputPerMilleDefault : Nat := 4000

/-- The old weights as the defaults spell them: 1/10 in per mille, 4 in per mille. -/
theorem cachedPerMilleDefault_eq : cachedPerMilleDefault = 100 := rfl
theorem outputPerMilleDefault_eq : outputPerMilleDefault = 4000 := rfl

/-- The cost of a call in cost units (a unit is one uncached prompt token): uncached prompt tokens 1000 per mille, cached ones `cachedPerMille` (rounded up, so a cached token costs
something), completion tokens `outputPerMille` each. `cached` is clamped to `prompt`; the weights are the run's (`LungSpec.RunLimits.Limits.cachedPerMille`, `outputPerMille`). -/
def weightedCost (cachedPerMille outputPerMille prompt cached completion : Nat) : Nat :=
  let c := min cached prompt
  (prompt - c) + (c * cachedPerMille + 999) / 1000 + completion * outputPerMille / 1000

/-- **The defaults are the weights that were there**: at 100 and 4000 every input costs what the invented weights charged, so a run that sets nothing is unchanged. -/
theorem weightedCost_default (prompt cached completion : Nat) :
    weightedCost cachedPerMilleDefault outputPerMilleDefault prompt cached completion =
      (prompt - min cached prompt) + (min cached prompt + 9) / 10 + 4 * completion := by
  have h : ∀ c : Nat, (c * 100 + 999) / 1000 = (c + 9) / 10 := by intro c; omega
  simp only [weightedCost, cachedPerMilleDefault, outputPerMilleDefault, h]
  omega

/-- More of the same prompt served from cache never costs more, while a cached token is not dearer than an uncached one. -/
theorem cost_cached_mono (w o p c1 c2 k : Nat) (hw : w ≤ 1000) (h : c1 ≤ c2) (hp : c2 ≤ p) :
    weightedCost w o p c2 k ≤ weightedCost w o p c1 k := by
  -- a cached token never costs more than an uncached one: `c` cached tokens sell for a unit each, so their weight is at most `c`
  have key : ∀ c : Nat, (c * w + 999) / 1000 ≤ c := by
    intro c
    have hmul : c * w ≤ c * 1000 := Nat.mul_le_mul_left c hw
    have hdiv : (c * w + 999) / 1000 ≤ (c * 1000 + 999) / 1000 := Nat.div_le_div_right (Nat.add_le_add_right hmul 999)
    have hone : (c * 1000 + 999) / 1000 = c := by omega
    omega
  have hle : c1 * w ≤ c2 * w := Nat.mul_le_mul_right w h
  have hd : (c1 * w + 999) / 1000 ≤ (c2 * w + 999) / 1000 := Nat.div_le_div_right (Nat.add_le_add_right hle 999)
  have hp1 : min c1 p = c1 := Nat.min_eq_left (Nat.le_trans h hp)
  have hp2 : min c2 p = c2 := Nat.min_eq_left hp
  have hsplit : p - c1 = (p - c2) + (c2 - c1) := by omega
  -- what the tokens a cache added weigh is at most what the same tokens cost uncached: by way of `w ≤ 1000` and 999 < 1000 per token
  have hstep : (c2 * w + 999) / 1000 - (c1 * w + 999) / 1000 ≤ c2 - c1 := by
    obtain ⟨d1, hd1⟩ : ∃ d1, (c1 * w + 999) / 1000 = d1 := ⟨_, rfl⟩
    obtain ⟨d2, hd2⟩ : ∃ d2, (c2 * w + 999) / 1000 = d2 := ⟨_, rfl⟩
    have e1 : d1 * 1000 ≤ c1 * w + 999 := by omega
    have e2 : c2 * w ≤ d2 * 1000 := by omega
    have hm : (c2 - c1) * w ≤ (c2 - c1) * 1000 := Nat.mul_le_mul_left (c2 - c1) hw
    have hs : (c2 - c1) * w + c1 * w = c2 * w := by rw [Nat.sub_mul, Nat.sub_add_cancel hle]
    omega
  have hx : (c2 * w + 999) / 1000 ≤ (c1 * w + 999) / 1000 + (c2 - c1) := by omega
  simp only [weightedCost, hp1, hp2, hsplit]
  omega

theorem weightedCost_zero (w o : Nat) : weightedCost w o 0 0 0 = 0 := by simp [weightedCost]

/-! ## Context reduction: fixed budgets, the window only a ceiling (the captain's order, 2026-11-07)

What a reduction saves is saved whatever the model's window is, so nothing that reduces the context reads the window except as a ceiling. The numbers that decide when and how much are
**fixed config values with defaults**: the bytes one tool output may show before the rest is spilled out of line (`VbmContext.excerptBytes`, 8192), and the working-context budget in tokens
(`ctxBudgetDefault`, 40000) past which old blocks are elided. Everything the machine derives from "the limit" (the elision point, the compaction high-water mark, the note, the kept tail) is derived from
`ctxLimitOf`, which is the window only when the window is smaller than twice the budget (`ctxLimitOf_window_free`). -/


/-- The prompt limit the machine works under: twice the working budget (the elision point is the budget, the compaction high-water mark three quarters of this limit). The model's window is only a ceiling over it. -/
def ctxLimitOf (budget window : Nat) : Nat := min window (2 * budget)

theorem ctxLimitOf_le_window (budget window : Nat) : ctxLimitOf budget window ≤ window := by unfold ctxLimitOf; omega

/-- **The window is not read** once it is above the ceiling: every window of at least twice the budget gives the same limit. -/
theorem ctxLimitOf_window_free (budget w1 w2 : Nat) (h1 : 2 * budget ≤ w1) (h2 : 2 * budget ≤ w2) :
    ctxLimitOf budget w1 = ctxLimitOf budget w2 := by unfold ctxLimitOf; omega

/-- Where elision starts: half the limit, which is the working budget. -/
def elideAtOf (limit : Nat) : Nat := limit / 2

/-- **The one size estimate**, in the unit the handler sizes a text in: UTF-8 **bytes** (3 per token, rounded up, deliberately high).
`Lung.Llm.estimateTokens` is this applied to `String.utf8ByteSize`; nothing else estimates a size (decision 0008, report Q7). -/
def estimateTokens (bytes : Nat) : Nat := (bytes + 2) / 3

/-- The most bytes the estimate still puts within `tokens`: the estimate's own inverse, so a byte limit is derived from a token cap, never typed. -/
def bytesForTokens (tokens : Nat) : Nat := 3 * tokens

theorem estimateTokens_le_iff (n t : Nat) : estimateTokens n ≤ t ↔ n ≤ bytesForTokens t := by
  unfold estimateTokens bytesForTokens; omega

/-- Room kept for the note that replaces the cut middle (the "[... omitted; kept as handle N ...]" line). -/
def noteBytes : Nat := 300

/-- The largest single input the agent admits, in tokens: a quarter of the limit (the commission, a steer, a tool result: anything over it is refused as `oversized`; a tool result never gets near it, it is
excerpted to the fixed budget first). Derived from the limit, so a small window stays small and a large one changes nothing. -/
def admitCapOf (limit : Nat) : Nat := limit / 4

/-- The most bytes of head and tail an excerpt keeps: the fixed budget, less what a small limit cannot hold (the admission cap, less room for the note). -/
def excerptBytesOf (excerptBudget limit : Nat) : Nat := min excerptBudget (bytesForTokens (admitCapOf limit) - noteBytes)

/-- Reserve kept for the final call. -/
def reserveOf (budget : Nat) : Nat := budget / 10

/-- The kept bytes of an excerpt fit the admission cap, in the unit the handler measures (bytes). -/
theorem excerpt_fits (excerptBudget limit : Nat) : estimateTokens (excerptBytesOf excerptBudget limit) ≤ admitCapOf limit := by
  unfold excerptBytesOf admitCapOf estimateTokens noteBytes bytesForTokens; omega

/-- Kept bytes plus a note of at most `noteBytes` fit the cap too, once the limit leaves room for a note (at least 400). -/
theorem excerpt_note_fits (excerptBudget limit n : Nat) (hw : 400 ≤ limit) (hn : n ≤ excerptBytesOf excerptBudget limit + noteBytes) :
    estimateTokens n ≤ admitCapOf limit := by
  unfold excerptBytesOf admitCapOf estimateTokens noteBytes bytesForTokens at *; omega

/-- **Fixed, not derived from the window**: for every window above the ceiling the admission cap and the excerpt are the same numbers. -/
theorem admit_window_free (budget excerptBudget w1 w2 : Nat) (h1 : 2 * budget ≤ w1) (h2 : 2 * budget ≤ w2) :
    admitCapOf (ctxLimitOf budget w1) = admitCapOf (ctxLimitOf budget w2) ∧
    excerptBytesOf excerptBudget (ctxLimitOf budget w1) = excerptBytesOf excerptBudget (ctxLimitOf budget w2) := by
  rw [ctxLimitOf_window_free budget w1 w2 h1 h2]; exact ⟨rfl, rfl⟩

theorem reserve_le_budget (budget : Nat) : reserveOf budget ≤ budget := by unfold reserveOf; omega

/-- Where the window comes from: the environment first, then what the provider says; unknown if neither names one. -/
inductive WindowFrom | env | provider
  deriving DecidableEq

def windowChoice (env provider : Option Nat) : Option (Nat × WindowFrom) :=
  match env with
  | some w => some (w, .env)
  | none => match provider with
    | some w => some (w, .provider)
    | none => none

theorem windowChoice_env (w : Nat) (p : Option Nat) : windowChoice (some w) p = some (w, .env) := rfl

theorem windowChoice_provider (w : Nat) : windowChoice none (some w) = some (w, .provider) := rfl

theorem windowChoice_unknown : windowChoice none none = none := rfl

/-! ## Which model a role runs (rung-fleet props 9) -/

inductive Kind | chief | steward | crew | validator | solo
  deriving DecidableEq

def Kind.name : Kind → String
  | .chief => "chief" | .steward => "steward" | .crew => "crew" | .validator => "validator" | .solo => "solo"

def Kind.envSuffix : Kind → String
  | .chief => "CHIEF" | .steward => "STEWARD" | .crew => "CREW" | .validator => "VALIDATOR" | .solo => "SOLO"

def Kind.ofString : String → Kind
  | "chief" => .chief | "steward" => .steward | "crew" => .crew | "validator" => .validator | _ => .solo

/-- Every kind names itself and reads back as itself. -/
theorem Kind.ofString_name (k : Kind) : Kind.ofString k.name = k := by cases k <;> rfl

/-- Split `provider:model`. Only `copilot` and `openrouter` are providers; anything else (a model id with a colon) is a model. -/
def splitSpec (spec : String) : Option String × String :=
  if spec.startsWith "copilot:" then (some "copilot", (spec.drop 8).toString)
  else if spec.startsWith "openrouter:" then (some "openrouter", (spec.drop 11).toString)
  else (none, spec)

/-- The setting that decides the model: the per-role override, then the fleet default, then the house default. -/
inductive ModelFrom | role | fleet | house
  deriving DecidableEq

def modelChoice (perRole fleet : Option String) : Option String × ModelFrom :=
  match perRole, fleet with
  | some s, _ => (some s, .role)
  | none, some s => (some s, .fleet)
  | none, none => (none, .house)

theorem modelChoice_role_wins (s : String) (f : Option String) : modelChoice (some s) f = (some s, .role) := rfl
theorem modelChoice_fleet_over_house (s : String) : modelChoice none (some s) = (some s, .fleet) := rfl

/-- Is the model the provider says it served the one that was configured? Aliases resolve (`~vendor/x-latest` answers as a dated id), so
compare after dropping a leading `~` and a trailing `-latest`, accepting a prefix either way. An unreported model is not drift. -/
def sameModel (configured served : String) : Bool :=
  let norm (x : String) : String :=
    let x := if x.startsWith "~" then (x.drop 1).toString else x
    if x.endsWith "-latest" then (x.dropEnd 7).toString else x
  let c := norm configured
  let v := norm served
  served.isEmpty || c == v || v.startsWith c || c.startsWith v

theorem sameModel_refl (m : String) : sameModel m m = true := by
  unfold sameModel; simp

theorem sameModel_unreported (m : String) : sameModel m "" = true := by
  unfold sameModel; simp

/-! ## Redaction of credential-looking words -/

def mask : String := "[REDACTED]"

def hasSub (w pre : String) : Bool := (w.splitOn pre).length > 1

/-- A credential-looking word. The mask is not one (`mask_clean`). -/
def secretWord (w : String) : Bool :=
  w.length ≥ 20 && (hasSub w "sk-" || hasSub w "ghp_" || hasSub w "AKIA" || hasSub w "xox" || hasSub w "eyJ" ||
    hasSub w "gho_" || hasSub w "ghu_" || hasSub w "ghs_" || hasSub w "ghr_" || hasSub w "github_pat_" ||
    hasSub w "tid=")   -- GitHub tokens and a minted Copilot token (`tid=…;exp=…;…`)

theorem mask_clean : secretWord mask = false := by decide

def redactText (t : String) : String :=
  " ".intercalate (LungSpec.redact secretWord mask (t.splitOn " "))

/-! ## Which model each kind of agent runs, from the environment's words (decision 0007; glue E1)

`Lung.Models.thisKind` and `resolve` read the environment and, in between, decided: which role names count (`LUNG_ROLE` only for a chief or a steward, else `LUNG_AGENT_KIND`, else
solo), which variables name the settings, whether the route is Copilot (the prefix of the model, else the provider's name) and which profile it uses, the model (the house default for
an empty one) and which setting decided it. All of that is here, over the values the environment holds; the handler reads the variables.

Precedence, most specific first: `LUNG_MODEL_<KIND>`, then `LUNG_MODEL`, then the house default for the route (`LungSpec.Policy.modelChoice`).

* `kindOf_role`: a role other than chief and steward is solo whatever the agent kind says; `kindOf_chief`, `kindOf_steward`: those two name themselves.
* `routeOf_role_wins`, `routeOf_fleet`, `routeOf_house`: the setting that decided is named, per-role first.
* `routeOf_model_nonempty`: a route always has a model; `routeOf_copilot_prefix`, `routeOf_openrouter_prefix`: a `copilot:` prefix is the Copilot route and an `openrouter:` one is not,
  whatever the provider's name says.

What is **not** proved: that the environment holds what the operator meant; the model's name is not checked against any provider. -/

/-- Which model an agent runs and how it reaches it. -/
structure Route where
  copilot : Option String     -- the profile, when the route is GitHub Copilot
  model   : String
  source  : String            -- which setting decided it
  cache   : Option String := none  -- the cache marker setting (`breakpoint` or `none`, `LungSpec.CacheMark`)

/-- The variables the settings are read from. -/
def roleVar : String := "LUNG_ROLE"
def agentKindVar : String := "LUNG_AGENT_KIND"
def profileVar : String := "LUNG_AUTH_PROFILE"
def providerVar : String := "LUNG_PROVIDER"
def modelVar : String := "LUNG_MODEL"
@[inline] def modelVarOf (k : Kind) : String := s!"LUNG_MODEL_{k.envSuffix}"

/-- The kind of this process, from `LUNG_ROLE` and `LUNG_AGENT_KIND`: a chief or a steward is named by the role, any other role is solo, no role is the agent kind (solo if unset or unknown). -/
@[inline] def kindOf (role agentKind : Option String) : Kind :=
  match role with
  | some r => if r == "chief" || r == "steward" then Kind.ofString r else .solo
  | none => Kind.ofString (agentKind.getD "")

/-- The house default model for a route (Copilot preferred, else OpenRouter). -/
@[inline] def houseDefault (copilot : Bool) : String :=
  if copilot then "claude-sonnet-5.5" else "deepseek/deepseek-v4.1-flash-1017"

/-- The route of a kind, from the values of `LUNG_AUTH_PROFILE`, `LUNG_PROVIDER`, `LUNG_MODEL_<KIND>` and `LUNG_MODEL`. -/
@[inline] def routeOf (kind : Kind) (profile provider per fleet : Option String) : Route :=
  let (spec, from_) := modelChoice per fleet
  let (provSpec, model) := match spec with
    | some s => splitSpec s
    | none => (none, "")
  let copilot := match provSpec with
    | some "copilot" => true
    | some _ => false
    | none => provider == some "github-copilot"
  { copilot := if copilot then some (profile.getD "default") else none,
    model := if model.isEmpty then houseDefault copilot else model,
    source := match from_ with | .role => modelVarOf kind | .fleet => modelVar | .house => "the house default" }

/-- The route in words: the model, the way it is reached and the setting that decided it. -/
def Route.describe (r : Route) : String :=
  s!"{r.model} via {if r.copilot.isSome then "github-copilot" else "openrouter"} (from {r.source})"

/-- The five variables are five. -/
theorem vars_distinct : [roleVar, agentKindVar, profileVar, providerVar, modelVar].Nodup := by decide

theorem describe_eq (r : Route) : r.describe = s!"{r.model} via {if r.copilot.isSome then "github-copilot" else "openrouter"} (from {r.source})" := rfl

theorem kindOf_chief (a : Option String) : kindOf (some "chief") a = .chief := rfl
theorem kindOf_steward (a : Option String) : kindOf (some "steward") a = .steward := rfl

/-- **A role other than chief and steward is solo**, whatever the agent kind says. -/
theorem kindOf_role (r : String) (a : Option String) (h1 : r ≠ "chief") (h2 : r ≠ "steward") : kindOf (some r) a = .solo := by
  simp [kindOf, h1, h2]

theorem kindOf_none (a : Option String) : kindOf none a = Kind.ofString (a.getD "") := rfl

/-- **The per-role setting wins.** -/
theorem routeOf_role_wins (k : Kind) (p q : Option String) (s : String) (f : Option String) : (routeOf k p q (some s) f).source = modelVarOf k := by
  simp [routeOf, modelChoice]

theorem routeOf_fleet (k : Kind) (p q : Option String) (s : String) : (routeOf k p q none (some s)).source = modelVar := by
  simp [routeOf, modelChoice]

theorem routeOf_house (k : Kind) (p q : Option String) : (routeOf k p q none none).source = "the house default" := by
  simp [routeOf, modelChoice]

theorem houseDefault_nonempty (c : Bool) : (houseDefault c).isEmpty = false := by
  cases c <;> decide

/-- **A route always has a model**: the one asked for, or the house default for the route. -/
theorem routeOf_model_nonempty (k : Kind) (p q per f : Option String) : (routeOf k p q per f).model.isEmpty = false := by
  have key : ∀ (c : Bool) (m : String), (if m.isEmpty then houseDefault c else m).isEmpty = false := by
    intro c m
    by_cases h : m.isEmpty = true <;> simp [h, houseDefault_nonempty]
  exact key _ _

/-- A `copilot:` prefix is the Copilot route, with the profile. -/
theorem routeOf_copilot_prefix (k : Kind) (p q : Option String) (s : String) (f : Option String) (h : s.startsWith "copilot:" = true) :
    (routeOf k p q (some s) f).copilot = some (p.getD "default") := by
  simp [routeOf, modelChoice, splitSpec, h]

/-- An `openrouter:` prefix is not (and is not also a `copilot:` one), whatever the provider's name says. -/
theorem routeOf_openrouter_prefix (k : Kind) (p q : Option String) (s : String) (f : Option String) (h : s.startsWith "openrouter:" = true)
    (h2 : s.startsWith "copilot:" = false) : (routeOf k p q (some s) f).copilot = none := by
  simp [routeOf, modelChoice, splitSpec, h, h2]

/-! ## Non-vacuity witnesses -/

/-- Non-vacuity for `allow_bounded`: a log with 2 recent calls under cap 3 is allowed, and adding `now` stays ≤ 3. -/
example : allow [10, 20] 25 20 3 = true ∧ recent (25 :: [10, 20]) 25 20 ≤ 3 := by decide

/-- Non-vacuity for `cost_cached_mono`: `100 ≤ 1000`, `20 ≤ 50 ≤ 100`, and more cached tokens cost no more. -/
example : 100 ≤ 1000 ∧ 20 ≤ 50 ∧ 50 ≤ 100 ∧
    weightedCost 100 4000 100 50 10 ≤ weightedCost 100 4000 100 20 10 := by decide

/-- Non-vacuity for `ctxLimitOf_window_free` and `admit_window_free`: windows `100000` and `200000` above `2 * 40000` yield identical limits, admission caps, and excerpt budgets. -/
example : 2 * 40000 ≤ 100000 ∧ 2 * 40000 ≤ 200000 ∧
    ctxLimitOf 40000 100000 = ctxLimitOf 40000 200000 ∧
    admitCapOf (ctxLimitOf 40000 100000) = admitCapOf (ctxLimitOf 40000 200000) ∧
    excerptBytesOf 8192 (ctxLimitOf 40000 100000) = excerptBytesOf 8192 (ctxLimitOf 40000 200000) := by decide

/-- Non-vacuity for `excerpt_note_fits`: `400 ≤ 80000` and `8492 ≤ excerptBytesOf 8192 80000 + noteBytes`, and the estimated tokens fit `admitCapOf 80000`. -/
example : 400 ≤ 80000 ∧ 8492 ≤ excerptBytesOf 8192 80000 + noteBytes ∧
    estimateTokens 8492 ≤ admitCapOf 80000 := by decide

/-- Non-vacuity for `kindOf_role`: a role other than `"chief"` and `"steward"` resolves to `.solo` regardless of `agentKind`. -/
example : "worker" ≠ "chief" ∧ "worker" ≠ "steward" ∧
    kindOf (some "worker") (some "steward") = .solo := by decide

/- Non-vacuity for `routeOf_copilot_prefix` (`String.startsWith` is well-founded so `#guard` runs the compiled path):
   a `copilot:` prefix selects the Copilot route with the given profile. -/
#guard ("copilot:claude-x").startsWith "copilot:" == true
#guard (routeOf .solo (some "work") (some "openrouter") (some "copilot:claude-x") none).copilot == some "work"

/- Non-vacuity for `routeOf_openrouter_prefix`: an `openrouter:` prefix clears `copilot` even when `provider = some "github-copilot"`. -/
#guard ("openrouter:deepseek/x").startsWith "openrouter:" == true
#guard ("openrouter:deepseek/x").startsWith "copilot:" == false
#guard (routeOf .solo none (some "github-copilot") (some "openrouter:deepseek/x") none).copilot == none

end LungSpec.Policy
