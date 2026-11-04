import Lung.Interp
import Lung.Models
import Lung.Instructions
import Lung.Jnl
import Lung.Roles
import Lung.CopilotNet
import Lung.Instances
/-! `lung-agent`: the interpreter over the proved machine, as an executable (decision 0007). One agent core; a role is a profile: a
list of tool ports, a system text and a gate, chosen by `LUNG_ROLE` (`chief`, `steward`, or a solo coder). The machine is the same
for all of them. Journal, recovery, steering, the finish gate: all in the machine. This file is the command line: the subcommands and the run. -/
open LungSpec LungSpec.System Lean

/-- `lung-agent --recover JOURNAL`: replay the machine over the journal, then settle whatever was in flight at the crash. -/
def recover (path : String) : IO UInt32 := do
  let (jr, entries) ← Lung.Jnl.Journal.open (← Lung.Jnl.fileLogFenced path) (some path)
  let finish ← Lung.Instances.startBeat jr path
  let (lim, texts, evs, srcs) ← match Lung.Interp.rebuild entries with
    | .ok r => pure r
    | .error err => IO.eprintln s!"[recover] {err}"; return 1
  let route ← Lung.Models.resolve (← Lung.Models.thisKind)
  let setup ← setupFor lim
  let base := (← IO.getEnv "LUNG_BASE_URL").getD "https://openrouter.ai/api/v1"
  let (env, p) ← buildEnv lim route base "" setup texts jr path srcs none
  let t : Turn := replayHost p evs
  IO.eprintln s!"[recover] {evs.length} event(s) replayed from {path}"
  let note ← Lung.Interp.put env "[interrupted: the process died while this call was in flight; it was not run again]"
  let (h, n) := match note with | .ref h n => (h, n) | .failure _ => (0, 0)
  match t.settleEvents h n with
  | [] => finish; IO.eprintln "[recover] nothing in flight"; return 0
  | settle =>
    IO.eprintln s!"[recover] {settle.length} in-flight call(s) settled as interrupted; none is run again"
    let report ← IO.mkRef none
    let _ ← Lung.Interp.drive p env { turn := t, queue := settle.map (·, none) } report
    finish
    printMetrics env
    match ← report.get with
    | some r => IO.println s!"report from agent: {r}"; return 0
    | none => IO.eprintln "[recover] settled; no report"; return 0

/-- The principal's directory of chief state (`LUNG_CHIEF_DIR`, else under `HOME`, per project). -/
def chiefDir : IO System.FilePath := do
  let project ← natEnv "LUNG_PROJECT" 1
  pure ((← IO.getEnv "LUNG_CHIEF_DIR").getD ((← IO.getEnv "HOME").getD "." ++ s!"/.lung/chief/{project}"))

/-- The run (the default command): one prompt, to the machine, to its report. -/
def runPrompt (prompt : String) : IO UInt32 := do
  let base := (← IO.getEnv "LUNG_BASE_URL").getD "https://openrouter.ai/api/v1"
  let route ← Lung.Models.resolve (← Lung.Models.thisKind)
  let key := (← IO.getEnv "LUNG_API_KEY").getD ((← IO.getEnv "OPENROUTER_API_KEY").getD "")
  IO.eprintln s!"[model] {route.describe}"
  let lim ← Lung.resolveLimits base key route.model route.copilot
  let jpath := (← IO.getEnv "LUNG_JOURNAL").getD "lung-agent.journal"
  let (jr, _) ← Lung.Jnl.Journal.open (← Lung.Jnl.fileLogFenced jpath) (some jpath) (fresh := true)
  let finish ← Lung.Instances.startBeat jr jpath
  let _ ← Lung.Instances.register (← Lung.Instances.home) (← Lung.Models.thisKind).name jpath (jpath ++ ".inbox")
  jr.append (.header lim.toJson.compress)          -- the limits first: a replay runs under the profile the run had
  let setup ← setupFor lim
  let crashN ← crashAfter
  let (env, p) ← buildEnv lim route base key setup #[] jr jpath [] crashN
  let _ ← Lung.Interp.put env setup.sysText           -- handle 0, the stable prefix
  let t0 : Turn := { agent := agentInit p }
  let first ← Lung.Interp.put env prompt
  let report ← IO.mkRef none
  let _ ← Lung.Interp.drive p env { turn := t0, queue := [(.deliver .owner ⟨1, first⟩, none)] } report
  finish
  printMetrics env
  match ← report.get with
  | some r => IO.println s!"report from agent: {r}"; return 0
  | none => IO.eprintln "no report"; return 1

/-- `lung-agent ARGS`: the grammar is the spec's (`LungSpec.Cli.parse`: which command, its defaults, which argument must be a number or an act, and the usage of a refused line);
this performs the command it is handed. The principal's `grant` is reached only with the acts the spec parsed. -/
def run (args : List String) : IO UInt32 := do
  match LungSpec.Cli.parse args with
  | .usage u => IO.eprintln u.text; return u.exit.toUInt32
  | .recover path => recover path
  | .models =>
    for k in [LungSpec.Policy.Kind.chief, .steward, .crew, .validator, .solo] do
      IO.println s!"{k.name}: {(← Lung.Models.resolve k).describe}"
    return 0
  | .limits =>
    let routeL ← Lung.Models.resolve (← Lung.Models.thisKind)
    let baseL := (← IO.getEnv "LUNG_BASE_URL").getD "https://openrouter.ai/api/v1"
    let keyL := (← IO.getEnv "LUNG_API_KEY").getD ((← IO.getEnv "OPENROUTER_API_KEY").getD "")
    IO.println s!"model: {routeL.model} ({if routeL.copilot.isSome then "github-copilot" else baseL})"
    IO.println (← Lung.resolveLimits baseL keyL routeL.model routeL.copilot).describe
    return 0
  | .verifyJournal path =>
    -- check a journal's hash chain and its signature (fails closed); never run on a live run's journal
    let (_, entries) ← Lung.Jnl.Journal.open (Lung.Jnl.fileLog path) none (writer := false)
    let mut chain := Lung.genesis
    let mut heads : Array String := #[]
    for en in entries do
      let (_, c) := Lung.Jnl.sealRecord chain en
      chain := c; heads := heads.push c
    match ← Lung.Sign.verify path Lung.genesis heads with
    | .unsigned => IO.println s!"{path}: chain ok ({entries.size} records), UNSIGNED"; return 3
    | .signed i tail => IO.println s!"{path}: chain ok ({entries.size} records), signature ok at record {i}{if tail > 0 then s!" ({tail} unsigned after)" else ""}"; return 0
  | .ls => Lung.Instances.lsRows (← Lung.Instances.home)
  | .retire id =>
    if ← Lung.Instances.retire (← Lung.Instances.home) id then IO.println s!"retired {id}"; return 0
    IO.eprintln s!"no instance {id}"; return 1
  | .stop id why =>
    match ← Lung.Instances.stop (← Lung.Instances.home) id why with
    | .ok _ => IO.println s!"stop requested for {id}"; return 0
    | .error m => IO.eprintln m; return 1
  | .watch arg from_ =>
    -- a read-only view of a journal (no lock, never written), by instance id or path
    let path := match (← Lung.Instances.list (← Lung.Instances.home)).find? (·.1.id == arg) with | some (i, _) => i.journal | none => arg
    let (_, entries) ← Lung.Jnl.Journal.open (Lung.Jnl.fileLog path) none (writer := false)
    for h : i in [from_:entries.size] do
      let line := (LungSpec.Entry.toJson entries[i]).compress
      IO.println s!"{i}\t{line.take 200}"
    return 0
  | .auth v =>
    let prof := (← IO.getEnv "LUNG_PROFILE").getD "default"
    match v with
    | .login => Lung.CopilotNet.login prof; return 0
    | .importPi =>
      Lung.Copilot.importFromPi prof ((← IO.getEnv "HOME").getD "." ++ "/.pi/agent/auth.json")
      IO.eprintln s!"imported the GitHub token from pi into profile '{prof}' (read-only on pi's store)"
      return 0
    | .status =>
      match ← Lung.Copilot.load prof with
      | none => IO.eprintln s!"no copilot login for profile '{prof}'"; return 1
      | some l => IO.println s!"profile '{prof}': {l}"; return 0
  -- the principal's channel (never run by an agent): answer a held decision, grant authority
  | .resolve k answer => Lung.Chief.resolve (← chiefDir) k answer; IO.println s!"resolved decision {k}"; return 0
  | .away true => Lung.Chief.setAway (← chiefDir) true; IO.println "away: the chief will surface only what needs you"; return 0
  | .away false => Lung.Chief.setAway (← chiefDir) false; IO.println "back: the chief will report what happened"; return 0
  | .grant p r as =>
    Lung.Fleet.grant p r as
    IO.println s!"granted {",".intercalate (as.map LungSpec.Cli.actName)} for project {p}, request {r}"; return 0
  | .run prompt => runPrompt prompt

/-- Whatever road `run` leaves by, the heartbeat sidecar is told to end (a clean end has already written its final `ended` beat; a failure has not, and is dead). -/
def main (args : List String) : IO UInt32 := do
  try run args finally Lung.Instances.leaving.set true
