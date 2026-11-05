import LungSpec.Redact
/-! # Policies that were code (decision 0007: the decisions leave the handlers)

Small pure decisions the agent makes, with the properties it relies on:
the machine-wide **call breaker** (a hard ceiling on model calls), the **cost weighting** of a model call, the **derived limits**
(admission cap, excerpt size, final-call reserve) and the precedence of where a window comes from, **which model** a role runs
(precedence of the settings, the provider prefix, the drift comparison), and **redaction** of credential-looking words.
Each was a function with a theorem in `impl/`; here the function the agent runs is the one proved. -/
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

def outputWeight : Nat := 4

/-- Uncached prompt tokens cost 1, cached 1/10 (rounded up), completion tokens 4. `cached` is clamped to `prompt`. -/
def weightedCost (prompt cached completion : Nat) : Nat :=
  let c := min cached prompt
  (prompt - c) + (c + 9) / 10 + outputWeight * completion

/-- More of the same prompt served from cache never costs more. -/
theorem cost_cached_mono (p c1 c2 o : Nat) (h : c1 ≤ c2) (hp : c2 ≤ p) :
    weightedCost p c2 o ≤ weightedCost p c1 o := by
  simp only [weightedCost, outputWeight]
  have := Nat.min_eq_left hp
  have h1 : min c1 p = c1 := Nat.min_eq_left (Nat.le_trans h hp)
  rw [h1, this]
  omega

theorem weightedCost_zero : weightedCost 0 0 0 = 0 := by simp [weightedCost, outputWeight]

/-! ## Derived limits (no cap is typed twice) -/

/-- The largest single input the agent accepts, in tokens: a quarter of the window. -/
def admitCapOf (window : Nat) : Nat := window / 4

/-- **The one size estimate**, in the unit the handler sizes a text in: UTF-8 **bytes** (3 per token, rounded up, deliberately high).
`Lung.Llm.estimateTokens` is this applied to `String.utf8ByteSize`; nothing else estimates a size (decision 0008, report Q7). -/
def estimateTokens (bytes : Nat) : Nat := (bytes + 2) / 3

/-- The most bytes the estimate still puts within `tokens`: the estimate's own inverse, so a byte limit is derived from a token cap, never typed. -/
def bytesForTokens (tokens : Nat) : Nat := 3 * tokens

theorem estimateTokens_le_iff (n t : Nat) : estimateTokens n ≤ t ↔ n ≤ bytesForTokens t := by
  unfold estimateTokens bytesForTokens; omega

/-- Room kept for the note that replaces the cut middle (the "[... omitted; saved at PATH ...]" line). -/
def noteBytes : Nat := 300

/-- The most bytes of head and tail an excerpt keeps: what the admission cap allows, less room for the note. -/
def excerptBytesOf (window : Nat) : Nat := bytesForTokens (admitCapOf window) - noteBytes

/-- Reserve kept for the final call. -/
def reserveOf (budget : Nat) : Nat := budget / 10

/-- The kept bytes of an excerpt fit the admission cap, in the unit the handler measures (bytes). -/
theorem excerpt_fits (window : Nat) : estimateTokens (excerptBytesOf window) ≤ admitCapOf window := by
  rw [estimateTokens_le_iff]; unfold excerptBytesOf; omega

/-- Kept bytes plus a note of at most `noteBytes` fit the cap too, once the cap leaves room for a note (window at least 400). -/
theorem excerpt_note_fits (window n : Nat) (hw : 400 ≤ window) (hn : n ≤ excerptBytesOf window + noteBytes) :
    estimateTokens n ≤ admitCapOf window := by
  rw [estimateTokens_le_iff]; unfold excerptBytesOf noteBytes bytesForTokens admitCapOf at *; omega

/-! ## Cutting by bytes, whole characters only -/

/-- UTF-8 bytes of a text given as characters. -/
def bytesOf (cs : List Char) : Nat := (cs.map Char.utf8Size).sum

/-- The longest prefix of whole characters within `n` bytes (it stops at the first character that does not fit, so it never splits one). -/
def headBytes : Nat → List Char → List Char
  | _, [] => []
  | n, c :: cs => if c.utf8Size ≤ n then c :: headBytes (n - c.utf8Size) cs else []

/-- The longest suffix of whole characters within `n` bytes. -/
def tailBytes (n : Nat) (cs : List Char) : List Char := (headBytes n cs.reverse).reverse

theorem headBytes_size : ∀ (n : Nat) (cs : List Char), bytesOf (headBytes n cs) ≤ n
  | _, [] => by simp [headBytes, bytesOf]
  | n, c :: cs => by
    unfold headBytes
    split
    · have := headBytes_size (n - c.utf8Size) cs
      simp only [bytesOf, List.map_cons, List.sum_cons] at *; omega
    · simp [bytesOf]

theorem headBytes_prefix : ∀ (n : Nat) (cs : List Char), headBytes n cs <+: cs
  | _, [] => by simp [headBytes]
  | n, c :: cs => by
    unfold headBytes
    split
    · obtain ⟨t, ht⟩ := headBytes_prefix (n - c.utf8Size) cs
      exact ⟨t, by simp [ht]⟩
    · exact ⟨c :: cs, rfl⟩

/-- A text that already fits is kept whole. -/
theorem headBytes_whole : ∀ (n : Nat) (cs : List Char), bytesOf cs ≤ n → headBytes n cs = cs
  | _, [], _ => by simp [headBytes]
  | n, c :: cs, h => by
    simp only [bytesOf, List.map_cons, List.sum_cons] at h
    have hc : c.utf8Size ≤ n := by omega
    simp only [headBytes, hc, ↓reduceIte]
    rw [headBytes_whole (n - c.utf8Size) cs (by simp only [bytesOf]; omega)]

/-- The size the handler reads off a string is the size the cut is proved over. -/
theorem utf8ByteSize_ofList (cs : List Char) : (String.ofList cs).utf8ByteSize = bytesOf cs := by
  have h : ∀ cs : List Char, cs.utf8Encode.size = bytesOf cs := by
    intro cs
    induction cs with
    | nil => simp [List.utf8Encode, bytesOf]
    | cons c cs ih =>
      rw [List.utf8Encode_cons, ByteArray.size_append, ih]
      simp [List.utf8Encode_singleton, bytesOf]
  rw [← String.size_toByteArray, String.toByteArray_ofList, h]

theorem bytesOf_reverse (cs : List Char) : bytesOf cs.reverse = bytesOf cs := by
  simp [bytesOf, List.map_reverse, List.sum_reverse]

theorem tailBytes_size (n : Nat) (cs : List Char) : bytesOf (tailBytes n cs) ≤ n := by
  have := headBytes_size n cs.reverse
  rw [tailBytes, bytesOf_reverse]; exact this

theorem tailBytes_suffix (n : Nat) (cs : List Char) : tailBytes n cs <:+ cs := by
  have := headBytes_prefix n cs.reverse
  obtain ⟨t, ht⟩ := this
  exact ⟨t.reverse, by rw [tailBytes, ← List.reverse_append, ht, List.reverse_reverse]⟩


/-- An excerpt: the head, the omitted middle, the tail. The head takes at most half the budget; the tail is cut from what the head left, so
the three parts are disjoint and in order. -/
def excerptCut (budget : Nat) (cs : List Char) : List Char × List Char × List Char :=
  let h := headBytes (budget / 2) cs
  let r := cs.drop h.length
  let t := tailBytes (budget / 2) r
  (h, r.take (r.length - t.length), t)

/-- Nothing is lost or reordered: head, middle and tail are the text. -/
theorem excerptCut_parts (budget : Nat) (cs : List Char) :
    (excerptCut budget cs).1 ++ (excerptCut budget cs).2.1 ++ (excerptCut budget cs).2.2 = cs := by
  simp only [excerptCut]
  obtain ⟨y, hy⟩ := headBytes_prefix (budget / 2) cs
  generalize headBytes (budget / 2) cs = h at hy ⊢
  subst hy
  rw [List.drop_left]
  obtain ⟨x, hx⟩ := tailBytes_suffix (budget / 2) y
  generalize tailBytes (budget / 2) y = t at hx ⊢
  subst hx
  simp

/-- The kept bytes (head and tail) never exceed the budget, whatever the characters' widths. -/
theorem excerptCut_size (budget : Nat) (cs : List Char) :
    bytesOf (excerptCut budget cs).1 + bytesOf (excerptCut budget cs).2.2 ≤ budget := by
  have h1 := headBytes_size (budget / 2) cs
  have h2 := tailBytes_size (budget / 2) (cs.drop (headBytes (budget / 2) cs).length)
  simp only [excerptCut]; omega

theorem reserve_le_budget (budget : Nat) : reserveOf budget ≤ budget := by unfold reserveOf; omega

/-- Where the window comes from: the environment first, then what the provider says, then the fallback. -/
inductive WindowFrom | env | provider | fallback
  deriving DecidableEq

def windowChoice (env provider : Option Nat) (fallback : Nat) : Nat × WindowFrom :=
  match env with
  | some w => (w, .env)
  | none => match provider with
    | some w => (w, .provider)
    | none => (fallback, .fallback)

theorem windowChoice_env (w : Nat) (p : Option Nat) (f : Nat) : windowChoice (some w) p f = (w, .env) := rfl

theorem windowChoice_provider (w f : Nat) : windowChoice none (some w) f = (w, .provider) := rfl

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

/-- The variables the settings are read from. -/
def roleVar : String := "LUNG_ROLE"
def agentKindVar : String := "LUNG_AGENT_KIND"
def profileVar : String := "LUNG_PROFILE"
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

/-- The route of a kind, from the values of `LUNG_PROFILE`, `LUNG_PROVIDER`, `LUNG_MODEL_<KIND>` and `LUNG_MODEL`. -/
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

end LungSpec.Policy
