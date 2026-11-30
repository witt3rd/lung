import Lean.Data.Json
import LungSpec.RunLimits
import LungSpec.JsonBridge
import LungSpec.CacheMark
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
open Lean

namespace Lung

/-- The limits of a run: `LungSpec.RunLimits.Limits` (the fields, their defaults, the derived values and the header's text are the spec's). -/
abbrev Limits := LungSpec.RunLimits.Limits

def Limits.toJson (l : Limits) : Json := LungSpec.JsonBridge.toLean (LungSpec.RunLimits.Limits.toJson l)

def Limits.ofJson (j : Json) : Option Limits := LungSpec.RunLimits.Limits.ofJson (LungSpec.JsonBridge.ofLean j)

/-- **The money settings' line**: off, what the run's limit is (the cost units, unchanged), or — on — the dollar allowance,
the fuse and the route's prices, as decimals (`LungSpec.Money.toDecimal`: exact, no float), with the harm each prevents.
Decision 0032: the allowance is what a task is expected to need (a checkpoint, not a kill), the fuse is the ceiling nothing
extends, and with them on the cost units are not enforced. A price is held per token and printed per MILLION tokens, which
is the unit `LUNG_PRICE_*` is given in. -/
def Limits.describeMoney (l : Limits) : String :=
  match l.spend with
  | none => "off (no LUNG_ALLOWANCE_USD / LUNG_FUSE_USD / LUNG_PRICE_* supplied: the cost units above are the limit)"
  | some s =>
    -- a price is held in picodollars PER TOKEN (a price in micro-dollars per million tokens is numerically one in
    -- picodollars per token); the line prints the dollars per MILLION tokens, which is what the setting is given in
    let perMillion (p : Nat) : String := LungSpec.Money.toDecimal (p * 1000000)
    let prices := match s.prices with
      | none => "none given (a provider that reports no cost stops the run: unpriced)"
      | some p => s!"LUNG_PRICE_IN {perMillion p.inP}, LUNG_PRICE_CACHED {perMillion p.cachedP}, LUNG_PRICE_OUT {perMillion p.outP} per million tokens"
    s!"ON: allowance {LungSpec.Money.toDecimal s.allowance} USD (a checkpoint asks the decision model; a confident low answer stops the run), fuse {LungSpec.Money.toDecimal s.fuse} USD (nothing extends it; a call may overshoot by at most its own cost), prices {prices}; the cost units are not enforced"

def Limits.describe (l : Limits) : String :=
  let mt := match l.maxTokens with | some n => s!"{n} (LUNG_MAX_TOKENS)" | none => "none sent: the model decides"
  let rs := match l.reasoning with | some s => s!"{s} (LUNG_REASONING)" | none => "none sent: the model's own default"
  let cache := match l.cache with
    | some w => s!"{w} (LUNG_CACHE: the last markable message of each request's history carries the marker)"
    | none => "off (LUNG_CACHE unset: no request carries a cache marker)"
  s!"max output tokens : {mt}
reasoning effort  : {rs}
cache marker      : {cache}
context window    : {l.window} tokens ({l.windowFrom}); only a ceiling: nothing below is derived from it
working context   : {l.ctxBudget} tokens (LUNG_CTX_BUDGET: past it old blocks are elided to store handles; the prompt limit is {l.ctxLimit}, compaction past three quarters of it)
admission cap     : {l.admitCap} tokens per input (a quarter of the prompt limit; a tool result is excerpted to the fixed size below long before, the whole is kept)
excerpt size      : {l.excerptBytes} bytes of head and tail per tool output (LUNG_EXCERPT_BYTES, fixed; the whole is stored and read back with recall)
budget            : {l.budget} cost units, reserve {l.reserve} for the final call
money             : {l.describeMoney}
http deadline     : {l.httpMs / 1000} s per model call
python strike     : {l.pyMs / 1000} s
model calls/hour  : {l.callsPerHour} on this machine (the breaker)
follow-up queue   : {l.followCap} at once, a fixed ring (a full queue refuses with queueFull, journaled; steers have their own bound; at most {l.followCap * l.admitCap} tokens held)"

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
  let mut env : List (String × Option String) := []
  for k in LungSpec.SpendRun.vars do env := env ++ [(k, ← get k)]
  pure (match LungSpec.RunLimits.spendOfEnv env with | .error e => some e | .ok _ => none)

/-- Resolve the limits of a run: the environment's overrides first, then what the provider says, then the fallback (`LungSpec.RunLimits.fromEnv`); the provider is asked
exactly when the environment names no window (`askProvider`). -/
def resolveLimits (base key model : String) (copilot : Option String) (get : String → IO (Option String) := fun k => (IO.getEnv k : IO (Option String))) : IO Limits := do
  let env ← LungSpec.RunLimits.vars.mapM fun k => do pure (k, ← get k)
  let provider ← match LungSpec.RunLimits.askProvider env with
    | some ask => discoverWindow ask base key model copilot
    | none => pure none
  pure (LungSpec.RunLimits.fromEnv env provider)

end Lung
