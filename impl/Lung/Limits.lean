import Lean.Data.Json
import LungSpec.RunLimits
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

def Limits.toJson (l : Limits) : Json := LungSpec.RunLimits.Limits.toJson l

def Limits.ofJson (j : Json) : Option Limits := LungSpec.RunLimits.Limits.ofJson j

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
    if let some line := found.debug then
      if (← IO.getEnv "LUNG_LIMITS_DEBUG").isSome then IO.eprintln line
    return found.window
  catch _ => return none

/-- Resolve the limits of a run: the environment's overrides first, then what the provider says, then the fallback (`LungSpec.RunLimits.fromEnv`); the provider is asked
exactly when the environment names no window (`askProvider`). -/
def resolveLimits (base key model : String) (copilot : Option String) (get : String → IO (Option String) := fun k => (IO.getEnv k : IO (Option String))) : IO Limits := do
  let env ← LungSpec.RunLimits.vars.mapM fun k => do pure (k, ← get k)
  let provider ← match LungSpec.RunLimits.askProvider env with
    | some ask => discoverWindow ask base key model copilot
    | none => pure none
  pure (LungSpec.RunLimits.fromEnv env provider)

end Lung
