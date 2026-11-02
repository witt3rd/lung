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

/-- The same in characters (3 per token, with room for the excerpt header), derived from the admission cap. -/
def excerptCharsOf (window : Nat) : Nat := 3 * admitCapOf window - 300

/-- Reserve kept for the final call. -/
def reserveOf (budget : Nat) : Nat := budget / 10

/-- An excerpt always fits the admission cap (`estimateTokens` is chars/3, rounded up). -/
theorem excerpt_fits (window : Nat) : (excerptCharsOf window + 2) / 3 ≤ admitCapOf window := by
  unfold excerptCharsOf; omega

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

end LungSpec.Policy
