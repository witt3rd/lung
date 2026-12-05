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

/-- The context window the provider reports for `model`, if it says: delegates to `LungSpec.RunLimits.discoverWindowM`. -/
def discoverWindow (ask : LungSpec.RunLimits.WindowAsk) (base key model : String) (copilot : Option String) : IO (Option Nat) :=
  LungSpec.RunLimits.discoverWindowM
    (fun act => try pure (some (← act)) catch _ => pure none)
    (fun prof => Lung.Copilot.bearer prof false Lung.CopilotNet.mint)
    (Lung.Copilot.requestHeaders false)
    (fun url tok hdrs ms => Lung.httpRequest "GET" url tok hdrs "" "" (timeoutMs := ms))
    ask base key model copilot

/-- **A money setting that cannot be read, as the refusal it is**: delegates to `LungSpec.RunLimits.moneyRefusalM`. -/
def moneyRefusal (get : String → IO (Option String)) : IO (Option String) :=
  LungSpec.RunLimits.moneyRefusalM get

/-- Resolve the limits of a run: delegates to `LungSpec.RunLimits.resolveLimitsM`. -/
def resolveLimits (base key model : String) (copilot : Option String) (get : String → IO (Option String) := fun k => (IO.getEnv k : IO (Option String))) (cache : Option String := none) : IO (Except String Limits) :=
  LungSpec.RunLimits.resolveLimitsM
    (fun act => try pure (some (← act)) catch _ => pure none)
    (fun prof => Lung.Copilot.bearer prof false Lung.CopilotNet.mint)
    (Lung.Copilot.requestHeaders false)
    (fun url tok hdrs ms => Lung.httpRequest "GET" url tok hdrs "" "" (timeoutMs := ms))
    get base key model copilot cache

end Lung
