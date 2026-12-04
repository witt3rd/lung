import LungSpec.Policy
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

/-- The kind of this process: what the two variables say is `LungSpec.Policy.kindOf`. -/
def thisKind : IO Kind := do
  pure (LungSpec.Policy.kindOf (← IO.getEnv LungSpec.Policy.roleVar) (← IO.getEnv LungSpec.Policy.agentKindVar))

/-- The route of a kind: the variables' values, resolved by `LungSpec.Policy.routeOf` (proved: the per-role setting wins, then the fleet's, then the house default), with `cache` attached as route data. -/
def resolve (kind : Kind) (get : String → IO (Option String) := fun k => (IO.getEnv k : IO (Option String))) (cache : Option String := none) : IO Route := do
  let v := LungSpec.Policy.modelVarOf kind
  let r := LungSpec.Policy.routeOf kind (← IO.getEnv LungSpec.Policy.profileVar) (← IO.getEnv LungSpec.Policy.providerVar)
    (← get v) (← get LungSpec.Policy.modelVar)
  pure { r with cache }

end Lung.Models
