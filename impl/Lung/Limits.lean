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

abbrev Limits.toJson : Limits → Json := LungSpec.RunLimits.Limits.toJson

abbrev Limits.ofJson : Json → Option Limits := LungSpec.RunLimits.Limits.ofJson

/-- **The money settings' line**: `LungSpec.RunLimits.Limits.describeMoney`. -/
abbrev Limits.describeMoney : Limits → String := LungSpec.RunLimits.Limits.describeMoney

/-- **Human-readable summary of a run's limits**: `LungSpec.RunLimits.Limits.describe`. -/
abbrev Limits.describe : Limits → String := LungSpec.RunLimits.Limits.describe

private abbrev hooks : LungSpec.RunLimits.LimitsHooks IO :=
  LungSpec.RunLimits.ioLimitsHooks
    (fun prof force mint => Lung.Copilot.bearer prof force mint)
    Lung.CopilotNet.mint
    (Lung.Copilot.requestHeaders false)
    @Lung.httpRequest

/-- The context window the provider reports for `model`, if it says: delegates to `LungSpec.RunLimits.ioDiscoverWindow`. -/
abbrev discoverWindow : LungSpec.RunLimits.WindowAsk → String → String → String → Option String → IO (Option Nat) :=
  LungSpec.RunLimits.ioDiscoverWindow hooks

/-- **A money setting that cannot be read, as the refusal it is**: delegates to `LungSpec.RunLimits.ioMoneyRefusal`. -/
abbrev moneyRefusal : (String → IO (Option String)) → IO (Option String) :=
  LungSpec.RunLimits.ioMoneyRefusal

/-- Resolve the limits of a run: delegates to `LungSpec.RunLimits.ioResolveLimits`. -/
abbrev resolveLimits :
    String → String → String → Option String →
      optParam (String → IO (Option String)) LungSpec.RunLimits.ioGetEnv →
      optParam (Option String) none → IO (Except String Limits) :=
  @LungSpec.RunLimits.ioResolveLimits hooks

end Lung
