import LungSpec.Policy
import LungSpec.ModelsRead
/-! Which model each kind of agent runs, resolved in one place (rung-fleet props 9).

Precedence, most specific first: `LUNG_MODEL_<KIND>` (the per-role override), then `LUNG_MODEL` (the fleet-level
default), then the house default for the route. A model spec may name its provider: `copilot:claude-sonnet-5.5` or
`openrouter:deepseek/deepseek-v4.1-flash-1017`; a plain id uses `LUNG_PROVIDER` (or Copilot when a login exists and none is
set). The kind is `LUNG_ROLE` for a chief or steward, and `LUNG_AGENT_KIND` (`crew`, `validator`) for the members the
scripts start; anything else is `solo`. Because members inherit the environment, one set of `LUNG_MODEL_*` variables
configures the whole tree, and each process resolves only its own kind (handed down at start, never baked in). `lung-agent
models` prints the resolution for every kind. -/
namespace Lung.Models

open LungSpec.Policy (Kind)

/-- Which model an agent runs and how it reaches it (`LungSpec.Policy.Route`). -/
abbrev Route := LungSpec.Policy.Route

/-- The kind of this process: delegates to `LungSpec.ModelsRead.thisKindM` over `IO.getEnv`. -/
def thisKind : IO Kind :=
  LungSpec.ModelsRead.thisKindM (fun k => (IO.getEnv k : IO (Option String)))

/-- The route of a kind: delegates to `LungSpec.ModelsRead.resolveM` over `IO.getEnv` and `get`, with `cache` attached as route data. -/
def resolve (kind : Kind) (get : String → IO (Option String) := fun k => (IO.getEnv k : IO (Option String))) (cache : Option String := none) : IO Route :=
  LungSpec.ModelsRead.resolveM (fun k => (IO.getEnv k : IO (Option String))) get kind cache

end Lung.Models
