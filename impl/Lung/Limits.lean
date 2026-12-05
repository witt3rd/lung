import LeanJson.Compat
import LungSpec.RunLimits
import Lung.Http
import Lung.Copilot
import Lung.CopilotNet
/-! Every limit of a run, in one place.

Principle: **lung does not limit what a model may produce or read.** There is no `max_tokens` unless one is asked for, the
context window is the *model's* (discovered from the provider, not typed in, and only a ceiling: context reduction runs on fixed budgets), and anything larger than a single input may be
(a tool result, a pasted spec) is excerpted into the context while its full text is kept and can be read back: nothing is
refused for being big. What remains are *safety* limits (a hung connection, a runaway process, a runaway spend) and they are
generous, named, and printed (`lung-agent limits`). The effective limits of a run are stored in its journal (record 1), so a
replay or a recovery uses the limits the run had.

Derived values are computed from the value they depend on, never typed twice (a hand-coupled pair once crashed a run). -/
open LeanJson.Compat

namespace Lung

/-- The limits of a run: `LungSpec.RunLimits.Limits` (the fields, their defaults, the derived values and the header's text are the spec's). -/
abbrev Limits := LungSpec.RunLimits.Limits

def Limits.toJson (l : Limits) : Json := LungSpec.RunLimits.Limits.toJson l

def Limits.ofJson (j : Json) : Option Limits := LungSpec.RunLimits.Limits.ofJson j

/-- **The money settings' line**: `LungSpec.RunLimits.Limits.describeMoney`. -/
def Limits.describeMoney (l : Limits) : String := LungSpec.RunLimits.Limits.describeMoney l

/-- **Human-readable summary of a run's limits**: `LungSpec.RunLimits.Limits.describe`. -/
def Limits.describe (l : Limits) : String := LungSpec.RunLimits.Limits.describe l

/-- The context window the provider reports for `model`, if it says: the one request `LungSpec.RunLimits.windowAsk` is, and what `discover` makes of the answer. -/
def discoverWindow (ask : LungSpec.RunLimits.WindowAsk) (base key model : String) (copilot : Option String) : IO (Option Nat) := do
  try
    let (tok, b, hdrs) ← match copilot with
      | none => pure (key, base, "")
      | some prof => do
        let (t, b) ← Lung.Copilot.bearer prof false Lung.CopilotNet.mint
        pure (t, b, Lung.Copilot.requestHeaders false)
    let body ← Lung.httpRequest "GET" (b ++ ask.path) tok hdrs "" "" (timeoutMs := ask.timeoutMs.toUInt32)
    let found := LungSpec.RunLimits.discover copilot.isSome model body
    return found.window
  catch _ => return none

/-- **A money setting that cannot be read, as the refusal it is**: the usage error's one line (`LungSpec.SpendRun.refusal`),
or `none` when the settings read (or none are supplied). The handler refuses it before a run starts — exit 2, nothing
asked — because a run under a setting nobody can read is a run under a number nobody chose. -/
def moneyRefusal (get : String → IO (Option String)) : IO (Option String) := do
  let env ← LungSpec.SpendRun.vars.mapM fun k => do pure (k, ← get k)
  pure (LungSpec.RunLimits.moneyRefusalOfEnv env)

/-- Resolve the limits of a run: the environment's overrides first, then what the provider says (`LungSpec.RunLimits.fromEnv`); the provider is asked
exactly when the environment names no window (`askProvider`), and when neither names a window `fromEnv` returns a typed refusal naming `LUNG_WINDOW`. -/
def resolveLimits (base key model : String) (copilot : Option String) (get : String → IO (Option String) := fun k => (IO.getEnv k : IO (Option String))) (cache : Option String := none) : IO (Except String Limits) := do
  let env ← LungSpec.RunLimits.vars.mapM fun k => do pure (k, ← get k)
  let provider ← match LungSpec.RunLimits.askProvider env with
    | some ask => discoverWindow ask base key model copilot
    | none => pure none
  pure (LungSpec.RunLimits.fromEnv env provider cache)

end Lung
