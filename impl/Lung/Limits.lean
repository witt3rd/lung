import Lean.Data.Json
import LungSpec.Policy
import Lung.Http
import Lung.Copilot
import Lung.CopilotNet
/-! Every limit of a run, in one place.

Principle: **lung does not limit what a model may produce or read.** There is no `max_tokens` unless one is asked for, the
context window is the *model's* (discovered from the provider, not typed in), and anything larger than a single input may be
(a tool result, a pasted spec) is excerpted into the context while its full text is kept and can be read back: nothing is
refused for being big. What remains are *safety* limits (a hung connection, a runaway process, a runaway spend) and they are
generous, named, and printed (`lung-agent limits`). The effective limits of a run are stored in its journal (record 1), so a
replay or a recovery uses the limits the run had.

Derived values are computed from the value they depend on, never typed twice (a hand-coupled pair once crashed a run). -/
open Lean

namespace Lung

structure Limits where
  /-- Output cap sent to the provider. `none` (the default) sends no `max_tokens`: the model decides. -/
  maxTokens   : Option Nat := none
  /-- The model's context window, in tokens. -/
  window      : Nat := 128000
  /-- Where `window` came from (`LUNG_WINDOW`, the provider's model list, or the fallback). -/
  windowFrom  : String := "fallback"
  /-- Cost units an agent may spend (cost-weighted tokens). Bounds a run; generous by default. -/
  budget      : Nat := 5000000
  /-- HTTP deadline per model call: a hung connection, not a long answer. -/
  httpMs      : Nat := 1800000
  /-- Python strike wall clock. -/
  pyMs        : Nat := 600000
  /-- Model calls per hour on this machine, all processes (a safety breaker, `Breaker.lean`). -/
  callsPerHour : Nat := 300
  /-- Follow-ups (input from anyone but the commissioner) an agent holds at once, in a fixed ring (decision 0009). Its own bound, separate from every other
  queue: a full ring refuses the next follow-up with the typed `queueFull`, journaled, and never blocks a steer. Memory is at most this times the admission cap. -/
  followCap   : Nat := 16
  deriving Repr

/-- The largest single input the agent admits, in tokens: a quarter of the window. Bigger inputs are excerpted
(head and tail kept, the whole stored and readable), never refused. -/
def Limits.admitCap (l : Limits) : Nat := LungSpec.Policy.admitCapOf l.window

/-- The same, in UTF-8 bytes (the unit sizes are estimated in), for text steered into the context, with room for the excerpt note.
Derived from `admitCap`, so the two cannot drift apart. -/
def Limits.excerptBytes (l : Limits) : Nat := LungSpec.Policy.excerptBytesOf l.window

/-- Reserve kept for the final call. -/
def Limits.reserve (l : Limits) : Nat := LungSpec.Policy.reserveOf l.budget

def Limits.toJson (l : Limits) : Json :=
  Json.mkObj [("window", l.window), ("window_from", l.windowFrom), ("budget", l.budget), ("http_ms", l.httpMs),
    ("py_ms", l.pyMs), ("calls_per_hour", l.callsPerHour), ("follow_cap", l.followCap),
    ("max_tokens", match l.maxTokens with | some n => Json.num n | none => Json.null)]

def Limits.ofJson (j : Json) : Option Limits := do
  let n (k : String) : Option Nat := (j.getObjVal? k).toOption.bind (·.getNat?.toOption)
  pure { window := ← n "window", windowFrom := ((j.getObjVal? "window_from").toOption.bind (·.getStr?.toOption)).getD "journal",
         budget := ← n "budget", httpMs := ← n "http_ms", pyMs := ← n "py_ms", callsPerHour := ← n "calls_per_hour", followCap := (n "follow_cap").getD 16,
         maxTokens := n "max_tokens" }

def Limits.describe (l : Limits) : String :=
  let mt := match l.maxTokens with | some n => s!"{n} (LUNG_MAX_TOKENS)" | none => "none sent: the model decides"
  s!"max output tokens : {mt}
context window    : {l.window} tokens ({l.windowFrom})
admission cap     : {l.admitCap} tokens per input (a quarter of the window; larger inputs are excerpted, the whole is kept)
excerpt size      : {l.excerptBytes} bytes (derived from the admission cap)
budget            : {l.budget} cost units, reserve {l.reserve} for the final call
http deadline     : {l.httpMs / 1000} s per model call
python strike     : {l.pyMs / 1000} s
model calls/hour  : {l.callsPerHour} on this machine (the breaker)
follow-up queue   : {l.followCap} at once, a fixed ring (a full queue refuses with queueFull, journaled; steers have their own bound; at most {l.followCap * l.admitCap} tokens held)"

/-- The context window the provider reports for `model`, if it says. -/
def discoverWindow (base key model : String) (copilot : Option String) : IO (Option Nat) := do
  try
    match copilot with
    | none =>
      let body ← Lung.httpRequest "GET" (base ++ "/models") key "" "" ""  (timeoutMs := 20000)
      let j ← IO.ofExcept (Json.parse body)
      let data := ((j.getObjVal? "data").toOption.bind (·.getArr?.toOption)).getD #[]
      for m in data do
        if ((m.getObjVal? "id").toOption.bind (·.getStr?.toOption)) == some model then
          if let some n := (m.getObjVal? "context_length").toOption.bind (·.getNat?.toOption) then return some n
      return none
    | some prof =>
      let (tok, b) ← Lung.Copilot.bearer prof false Lung.CopilotNet.mint
      let body ← Lung.httpRequest "GET" (b ++ "/models") tok (Lung.Copilot.requestHeaders false) "" "" (timeoutMs := 20000)
      let j ← IO.ofExcept (Json.parse body)
      let data := ((j.getObjVal? "data").toOption.bind (·.getArr?.toOption)).getD #[]
      for m in data do
        if ((m.getObjVal? "id").toOption.bind (·.getStr?.toOption)) == some model then
          let lim := (m.getObjVal? "capabilities").toOption.bind (·.getObjVal? "limits" |>.toOption)
          if (← IO.getEnv "LUNG_LIMITS_DEBUG").isSome then IO.eprintln s!"[limits] {model}: {(lim.map (·.compress)).getD "no limits"}"
          let ctx := lim.bind (·.getObjVal? "max_context_window_tokens" |>.toOption) |>.bind (·.getNat?.toOption)
          -- what the provider will accept as a *prompt* can be smaller than the context window (the window also
          -- holds the output): use the smaller of the two as the prompt window
          let prompt := lim.bind (·.getObjVal? "max_prompt_tokens" |>.toOption) |>.bind (·.getNat?.toOption)
          match ctx, prompt with
          | some c, some p => return some (min c p)
          | some c, none => return some c
          | none, some p => return some p
          | none, none => return none
      return none
  catch _ => return none

/-- Resolve the limits of a run: environment overrides first, then what the provider says, then the fallback. -/
def resolveLimits (base key model : String) (copilot : Option String) : IO Limits := do
  let nat (k : String) : IO (Option Nat) := do pure ((← IO.getEnv k).bind String.toNat?)
  let d : Limits := {}
  let w1 ← nat "LUNG_WINDOW"
  let w2 ← nat "LUNG_LIMIT"          -- the old name
  let winEnv := w1 <|> w2
  -- where the window comes from is `LungSpec.Policy.windowChoice`: the environment, then the provider, then the fallback
  let provider ← (if winEnv.isSome then pure none else discoverWindow base key model copilot)
  let (window, from_) := match LungSpec.Policy.windowChoice winEnv provider d.window with
    | (w, .env) => (w, "LUNG_WINDOW")
    | (w, .provider) => (w, "the provider's model list")
    | (w, .fallback) => (w, "fallback: the provider did not say")
  pure { maxTokens := ← nat "LUNG_MAX_TOKENS", window, windowFrom := from_,
         budget := (← nat "LUNG_BUDGET").getD d.budget, httpMs := (← nat "LUNG_TIMEOUT_MS").getD d.httpMs,
         pyMs := (← nat "LUNG_PY_TIMEOUT_MS").getD d.pyMs, callsPerHour := (← nat "LUNG_CALLS_PER_HOUR").getD d.callsPerHour,
         followCap := (← nat "LUNG_FOLLOW_CAP").getD d.followCap }

end Lung
