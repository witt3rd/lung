import LungSpec.Breaker
/-! The call breaker: a hard, machine-wide ceiling on model calls, kept outside any agent.

Why it exists: a recursive steward once made 585+ paid model calls in 33 minutes because nothing bounded the *number of
calls* (the budget bounds cost in tokens, which a stream of tiny calls barely moves, and Copilot bills per request).
Every model call, from any lung process on this machine, first appends to one shared log and is refused when the last hour
already holds `cap` calls. The decision, hook-bundle assembly, and `IO` orchestration live in `LungSpec.Breaker`; this
module only re-exports `ioLogPath`, `ioCheckAt`, and `ioCheck`. -/
namespace Lung.Breaker

abbrev logPath : IO System.FilePath :=
  LungSpec.Breaker.ioLogPath

/-- Check and record one call against the cap setting `capEnv` (the raw `LUNG_CALLS_PER_HOUR`) and the log at `path`: read the log, ask
`LungSpec.Breaker.permit`, append the line it returns. Nothing here decides. -/
abbrev checkAt : Option String → System.FilePath → IO (Except String Unit) :=
  LungSpec.Breaker.ioCheckAt

/-- Check and record one call. `Except.error` carries the refusal (never retried: it is a quota failure). -/
abbrev check : IO (Except String Unit) :=
  LungSpec.Breaker.ioCheck

end Lung.Breaker
