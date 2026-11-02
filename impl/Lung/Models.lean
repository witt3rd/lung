/-! Which model each kind of agent runs, resolved in one place (rung-fleet props 9).

Precedence, most specific first: `LUNG_MODEL_<KIND>` (the per-role override), then `LUNG_MODEL` (the fleet-level
default), then the house default for the route. A model spec may name its provider: `copilot:claude-sonnet-5.5` or
`openrouter:deepseek/deepseek-v4.1-flash-1017`; a plain id uses `LUNG_PROVIDER` (or Copilot when a login exists and none is
set). The kind is `LUNG_ROLE` for a chief or steward, and `LUNG_AGENT_KIND` (`crew`, `validator`) for the members the
scripts start; anything else is `solo`. Because members inherit the environment, one set of `LUNG_MODEL_*` variables
configures the whole tree, and each process resolves only its own kind (handed down at start, never baked in). `lung-agent
models` prints the resolution for every kind. -/
namespace Lung.Models

inductive Kind | chief | steward | crew | validator | solo
  deriving DecidableEq

def Kind.name : Kind → String
  | .chief => "chief" | .steward => "steward" | .crew => "crew" | .validator => "validator" | .solo => "solo"

def Kind.envSuffix : Kind → String
  | .chief => "CHIEF" | .steward => "STEWARD" | .crew => "CREW" | .validator => "VALIDATOR" | .solo => "SOLO"

def Kind.ofString : String → Kind
  | "chief" => .chief | "steward" => .steward | "crew" => .crew | "validator" => .validator | _ => .solo

structure Route where
  copilot : Option String     -- the profile, when the route is GitHub Copilot
  model   : String
  source  : String            -- which setting decided it

/-- The kind of this process. -/
def thisKind : IO Kind := do
  match ← IO.getEnv "LUNG_ROLE" with
  | some r => if r == "chief" || r == "steward" then pure (Kind.ofString r) else pure .solo
  | none => pure (Kind.ofString ((← IO.getEnv "LUNG_AGENT_KIND").getD ""))

/-- The house default model for a route (Copilot preferred, else OpenRouter). -/
def houseDefault (copilot : Bool) : String :=
  if copilot then "claude-sonnet-5.5" else "deepseek/deepseek-v4.1-flash-1017"

/-- Split `provider:model`. Only `copilot` and `openrouter` are providers; anything else (a model id with a colon) is a model. -/
def splitSpec (spec : String) : Option String × String :=
  if spec.startsWith "copilot:" then (some "copilot", (spec.drop 8).toString)
  else if spec.startsWith "openrouter:" then (some "openrouter", (spec.drop 11).toString)
  else (none, spec)

def resolve (kind : Kind) : IO Route := do
  let profile := (← IO.getEnv "LUNG_PROFILE").getD "default"
  let envProvider ← IO.getEnv "LUNG_PROVIDER"
  let per ← IO.getEnv s!"LUNG_MODEL_{kind.envSuffix}"
  let fleet ← IO.getEnv "LUNG_MODEL"
  let (spec, source) := match per, fleet with
    | some s, _ => (some s, s!"LUNG_MODEL_{kind.envSuffix}")
    | none, some s => (some s, "LUNG_MODEL")
    | none, none => (none, "the house default")
  let (provSpec, model) := match spec with
    | some s => splitSpec s
    | none => (none, "")
  let copilot := match provSpec with
    | some "copilot" => true
    | some _ => false
    | none => envProvider == some "github-copilot"
  pure { copilot := if copilot then some profile else none,
         model := if model.isEmpty then houseDefault copilot else model, source }

def Route.describe (r : Route) : String :=
  s!"{r.model} via {if r.copilot.isSome then "github-copilot" else "openrouter"} (from {r.source})"

/-- Is the model the provider says it served the one that was configured? Aliases resolve (`~vendor/x-latest` answers as a dated
id), so compare after dropping a leading `~` and a trailing `-latest`, accepting a prefix either way. -/
def sameModel (configured served : String) : Bool :=
  let norm (x : String) : String :=
    let x := if x.startsWith "~" then (x.drop 1).toString else x
    if x.endsWith "-latest" then (x.dropEnd 7).toString else x
  let c := norm configured
  let v := norm served
  served.isEmpty || c == v || v.startsWith c || c.startsWith v

end Lung.Models
