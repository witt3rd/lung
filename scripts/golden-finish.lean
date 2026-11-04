import Lung.FinishCheck
/-! Prints the golden files of `Lung.FinishCheck` (run from the repo root: `lake env lean --run scripts/golden-finish.lean verifier|breaker`). They were generated
from the handlers as they stood before the deciding moved into the spec; regenerate only for a deliberate change of the model-facing words. -/
def main (args : List String) : IO UInt32 := do
  let ls ← if args.head? == some "breaker" then Lung.FinishCheck.breakerLines else Lung.FinishCheck.verifierLines
  for l in ls do IO.println l
  return 0
