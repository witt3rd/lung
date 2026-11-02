import Lung.Interp
import Lung.Models
import Lung.Instructions
import Lung.Jnl
/-! `lung-core`: the interpreter over the proved machine, as an executable (decision 0007). One agent, one prompt, the Python
tool; no journal yet (the journal and recovery move onto the machine's effects next). Feature-flagged by being a separate
binary: `lung-agent` is unchanged. -/
open LungSpec LungSpec.System Lean

def sysText : String :=
  "You work by calling the `python` tool, which runs Python in a sandbox (your files are the working directory; the rest of the " ++
  "machine is read-only and there is no network) and returns its stdout, the value of its last expression and any error. " ++
  "Variables persist between calls. Helpers are predefined: read(path), write(path, content), edit(path, old, new), grep, find, ls, " ++
  "sh(cmd). Keep each call small. You may call several tools in one reply. When the task is done, answer in plain text.\n\n"

def openSandbox (lim : Lung.Limits) : IO Lung.Py.Sandbox := do
  let work : System.FilePath := (← IO.getEnv "LUNG_WORKDIR").getD (← IO.currentDir).toString
  let state : System.FilePath := (← IO.getEnv "LUNG_PY_STATE").getD ((← IO.getEnv "HOME").getD "." ++ "/.lung/py/core")
  Lung.Py.Sandbox.new { store := state, workdir := work, timeoutMs := lim.pyMs }

def inboxFromEnv : IO (Option Lung.InboxPort.Backend) := do
  pure ((← IO.getEnv "LUNG_INBOX").map fun d => Lung.InboxPort.dirBackend d)

def gateFromEnv (work : String) : IO (Option Lung.Verifier.Cfg × Nat) := do
  let pattern ← IO.getEnv "LUNG_REQUIRE_PATTERN"
  let verify ← IO.getEnv "LUNG_VERIFY"
  let requireChange := (← IO.getEnv "LUNG_REQUIRE_CHANGE").isSome
  if pattern.isNone && verify.isNone && !requireChange then return (none, 0)
  let rounds := ((← IO.getEnv "LUNG_VERIFY_ROUNDS").bind String.toNat?).getD 5
  pure (some { pattern, verify, requireChange, workdir := work }, rounds)

def crashAfter : IO (Option Nat) := do pure ((← IO.getEnv "LUNG_CRASH_AFTER").bind String.toNat?)

/-- `lung-core --recover JOURNAL`: replay the machine over the journal, then settle whatever was in flight at the crash. -/
def recover (path : String) : IO UInt32 := do
  let (jr, entries) ← Lung.Jnl.Journal.open (Lung.Jnl.fileLog path)
  let (lim, texts, evs, srcs) ← match Lung.Interp.rebuild entries with
    | .ok r => pure r
    | .error err => IO.eprintln s!"[recover] {err}"; return 1
  let (gateCfg, gateRounds) ← gateFromEnv ((← IO.getEnv "LUNG_WORKDIR").getD ".")
  let p := Lung.Interp.soloProfile lim gateRounds
  let t : Turn := replay (journaled turnCore) p evs
  IO.eprintln s!"[recover] {evs.length} event(s) replayed from {path}"
  let route ← Lung.Models.resolve (← Lung.Models.thisKind)
  let storeR ← IO.mkRef texts
  let callsR ← IO.mkRef #[]
  let sb ← openSandbox lim
  let countR ← IO.mkRef 0
  let seenR ← IO.mkRef srcs
  let baseUrl := (← IO.getEnv "LUNG_BASE_URL").getD "https://openrouter.ai/api/v1"
  let env : Lung.Interp.Env :=
    { store := storeR, calls := callsR, sandbox := sb, lim := lim, model := route.model, base := baseUrl, key := "",
      cp := route.copilot, sysText := texts[0]!, journal := some jr, persisted := countR,
      inbox := (← inboxFromEnv), seen := seenR, gate := gateCfg }
  let note ← Lung.Interp.put env "[interrupted: the process died while this call was in flight; it was not run again]"
  let (h, n) := match note with | .ref h n => (h, n) | .failure _ => (0, 0)
  match t.settleEvents h n with
  | [] => IO.eprintln "[recover] nothing in flight"; return 0
  | settle =>
    IO.eprintln s!"[recover] {settle.length} in-flight call(s) settled as interrupted; none is run again"
    let report ← IO.mkRef none
    let _ ← Lung.Interp.drive p env { turn := t, queue := settle.map (·, none) } report
    match ← report.get with
    | some r => IO.println s!"report from agent: {r}"; return 0
    | none => IO.eprintln "[recover] settled; no report"; return 0

def main (args : List String) : IO UInt32 := do
  if args.head? == some "--selftest" then
    let a ← Lung.Jnl.selfTest
    let b ← Lung.InboxPort.selfTest
    let c ← Lung.Verifier.selfTest
    return if a == 0 && b == 0 && c == 0 then 0 else 1
  if args.head? == some "--recover" then return ← recover (args.getD 1 "lung-core.journal")
  let prompt := args.headD "Reply with exactly one word: pong."
  let base := (← IO.getEnv "LUNG_BASE_URL").getD "https://openrouter.ai/api/v1"
  let route ← Lung.Models.resolve (← Lung.Models.thisKind)
  let key := (← IO.getEnv "LUNG_API_KEY").getD ((← IO.getEnv "OPENROUTER_API_KEY").getD "")
  IO.eprintln s!"[model] {route.describe}"
  let lim ← Lung.resolveLimits base key route.model route.copilot
  let jpath := (← IO.getEnv "LUNG_JOURNAL").getD "lung-core.journal"
  IO.FS.writeFile jpath ""
  let (jr, _) ← Lung.Jnl.Journal.open (Lung.Jnl.fileLog jpath)
  jr.append (.header lim.toJson.compress)          -- the limits first: a replay runs under the profile the run had
  let (gateCfg, gateRounds) ← gateFromEnv ((← IO.getEnv "LUNG_WORKDIR").getD ".")
  let storeR ← IO.mkRef #[]
  let callsR ← IO.mkRef #[]
  let sb ← openSandbox lim
  let countR ← IO.mkRef 0
  let seenR ← IO.mkRef []
  let crashN ← crashAfter
  let env : Lung.Interp.Env :=
    { store := storeR, calls := callsR, sandbox := sb, lim := lim, model := route.model, base := base, key := key,
      cp := route.copilot, sysText := sysText, journal := some jr, crashAfter := crashN, persisted := countR,
      inbox := (← inboxFromEnv), seen := seenR, gate := gateCfg }
  let _ ← Lung.Interp.put env sysText                 -- handle 0, the stable prefix
  let p := Lung.Interp.soloProfile lim gateRounds
  let t0 : Turn := { agent := agentInit p }
  let first ← Lung.Interp.put env prompt
  let report ← IO.mkRef none
  let _ ← Lung.Interp.drive p env { turn := t0, queue := [(.deliver .owner ⟨1, first⟩, none)] } report
  match ← report.get with
  | some r => IO.println s!"report from agent: {r}"; return 0
  | none => IO.eprintln "no report"; return 1
