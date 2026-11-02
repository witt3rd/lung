import Lung.Interp
import Lung.Models
import Lung.Instructions
import Lung.Jnl
import Lung.Ledger
/-! `lung-core`: the interpreter over the proved machine, as an executable (decision 0007). One agent core; a role is a profile: a
list of tool ports, a system text and a gate, chosen by `LUNG_ROLE` (`chief`, `steward`, or a solo coder). The machine is the same
for all of them. Journal, recovery, steering, the finish gate: all in the machine. `lung-agent` is the older binary, being retired. -/
open LungSpec LungSpec.System Lean

def soloSysText : String :=
  "You work by calling the `python` tool, which runs Python in a sandbox (your files are the working directory; the rest of the " ++
  "machine is read-only and there is no network) and returns its stdout, the value of its last expression and any error. " ++
  "Variables persist between calls. Helpers are predefined: read(path), write(path, content), edit(path, old, new), grep, find, ls, " ++
  "sh(cmd). Keep each call small. You may call several tools in one reply. When the task is done, answer in plain text.\n\n"

/-- What a role is: its tools, its words, its members, its door for messages from outside. -/
structure Setup where
  ports   : Array Lung.Ports.ToolPort
  sysText : String
  members : Option Lung.Verifier.Members := none
  pump    : IO (List String) := pure []
  sandbox : Option Lung.Py.Sandbox := none
  spill   : System.FilePath
  roleInbox : Bool := false              -- a role with members keeps an inbox even when nobody steers it

def natEnv (k : String) (d : Nat) : IO Nat := do
  let v ← IO.getEnv k
  pure ((v.bind String.toNat?).getD d)

def setupFor (lim : Lung.Limits) : IO Setup := do
  let home := (← IO.getEnv "HOME").getD "."
  let role := (← IO.getEnv "LUNG_ROLE").getD "solo"
  let repo : System.FilePath := (← IO.getEnv "LUNG_REPO").getD (← IO.currentDir).toString
  let project ← natEnv "LUNG_PROJECT" 1
  let depth ← natEnv "LUNG_DEPTH" 0
  if role == "chief" then
    if depth ≥ 1 then throw (IO.userError "a chief cannot run below the top of the fleet (fleet depth >= 1): refusing")
    let some ledger ← Lung.Ledger.Backend.ofEnv | throw (IO.userError "chief mode needs LUNG_LEDGER=file:DIR or gh:OWNER/REPO#CHARTER")
    let cdir : System.FilePath := (← IO.getEnv "LUNG_CHIEF_DIR").getD (home ++ s!"/.lung/chief/{project}")
    let ch ← Lung.Chief.Chief.open cdir repo project (← natEnv "LUNG_MAX_ITEMS" 8) ledger
    pure { ports := Lung.Ports.chiefPorts ch, sysText := Lung.Llm.chiefPreamble, members := some (Lung.Ports.chiefMembers ch),
           pump := do pure (← ch.poll).toList, spill := cdir / "spill", roleInbox := true }
  else if role == "steward" then
    if depth ≥ 2 then throw (IO.userError "a crew member cannot be a steward (fleet depth >= 2): refusing")
    let fdir : System.FilePath := (← IO.getEnv "LUNG_FLEET_DIR").getD (home ++ s!"/.lung/fleet/{project}")
    let fl ← Lung.Fleet.Fleet.open fdir repo project (← natEnv "LUNG_REQUEST" 0) depth (← natEnv "LUNG_MAX_TASKS" 8)
    pure { ports := Lung.Ports.fleetPorts fl, sysText := Lung.Llm.stewardPreamble, members := some (Lung.Ports.fleetMembers fl),
           pump := do pure (← fl.poll).toList, spill := fdir / "spill", roleInbox := true }
  else
    let work : System.FilePath := (← IO.getEnv "LUNG_WORKDIR").getD (← IO.currentDir).toString
    let state : System.FilePath := (← IO.getEnv "LUNG_PY_STATE").getD (home ++ "/.lung/py/core")
    let sb ← Lung.Py.Sandbox.new { store := state, workdir := work, timeoutMs := lim.pyMs }
    let spill := state / "spill"
    let ex (out : String) : IO String := do
      -- the same excerpt the interpreter applies to every text that enters the context
      if out.length ≤ lim.excerptChars then return out
      IO.FS.createDirAll spill
      let path := spill / s!"out-{← IO.monoNanosNow}.txt"
      IO.FS.writeFile path out
      let half := lim.excerptChars / 2
      pure ((out.take half).toString ++ s!"\n[... {out.length - 2 * half} characters omitted; the full text ({out.length} characters) is saved at {path} ...]\n" ++ (out.drop (out.length - half)).toString)
    pure { ports := #[Lung.Ports.pythonPort sb ex], sysText := soloSysText, sandbox := some sb, spill }

/-- The verifier's checks for this run: the role's members, and whatever the environment asks for. -/
def gateFromEnv (work : String) (members : Option Lung.Verifier.Members) : IO (Option Lung.Verifier.Cfg × Nat) := do
  let pattern ← IO.getEnv "LUNG_REQUIRE_PATTERN"
  let verify ← IO.getEnv "LUNG_VERIFY"
  let requireChange := (← IO.getEnv "LUNG_REQUIRE_CHANGE").isSome
  if pattern.isNone && verify.isNone && !requireChange && members.isNone then return (none, 0)
  let rounds ← natEnv "LUNG_VERIFY_ROUNDS" (if members.isSome then 6 else 5)
  pure (some { members, pattern, verify, requireChange, workdir := work }, rounds)

def inboxFor (setup : Setup) (jpath : String) : IO (Option Lung.InboxPort.Backend) := do
  match ← IO.getEnv "LUNG_INBOX" with
  | some d => pure (some (Lung.InboxPort.dirBackend d))
  | none => pure (if setup.roleInbox then some (Lung.InboxPort.dirBackend (jpath ++ ".inbox")) else none)

def crashAfter : IO (Option Nat) := do pure ((← IO.getEnv "LUNG_CRASH_AFTER").bind String.toNat?)

def buildEnv (lim : Lung.Limits) (route : Lung.Models.Route) (base key : String) (setup : Setup) (texts : Array String)
    (jr : Lung.Jnl.Journal) (jpath : String) (seen : List String) (crashN : Option Nat) :
    IO (Lung.Interp.Env × Profile) := do
  let (gateCfg, gateRounds) ← gateFromEnv ((← IO.getEnv "LUNG_WORKDIR").getD ".") setup.members
  let env : Lung.Interp.Env :=
    { store := (← IO.mkRef texts), calls := (← IO.mkRef #[]), tools := setup.ports, sandbox := setup.sandbox, spillDir := setup.spill,
      pump := setup.pump, lim := lim, model := route.model, base := base, key := key, cp := route.copilot,
      sysText := setup.sysText, journal := some jr, crashAfter := crashN, persisted := (← IO.mkRef 0),
      inbox := (← inboxFor setup jpath), seen := (← IO.mkRef seen), gate := gateCfg }
  pure (env, Lung.Interp.profileOf lim setup.ports.size gateRounds)

/-- `lung-core --recover JOURNAL`: replay the machine over the journal, then settle whatever was in flight at the crash. -/
def recover (path : String) : IO UInt32 := do
  let (jr, entries) ← Lung.Jnl.Journal.open (Lung.Jnl.fileLog path)
  let (lim, texts, evs, srcs) ← match Lung.Interp.rebuild entries with
    | .ok r => pure r
    | .error err => IO.eprintln s!"[recover] {err}"; return 1
  let route ← Lung.Models.resolve (← Lung.Models.thisKind)
  let setup ← setupFor lim
  let base := (← IO.getEnv "LUNG_BASE_URL").getD "https://openrouter.ai/api/v1"
  let (env, p) ← buildEnv lim route base "" setup texts jr path srcs none
  let t : Turn := replay (journaled turnCore) p evs
  IO.eprintln s!"[recover] {evs.length} event(s) replayed from {path}"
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
  -- the principal's channel (never run by an agent): answer a held decision, grant authority
  if args.head? == some "resolve" then
    let project ← natEnv "LUNG_PROJECT" 1
    let cdir : System.FilePath := (← IO.getEnv "LUNG_CHIEF_DIR").getD ((← IO.getEnv "HOME").getD "." ++ s!"/.lung/chief/{project}")
    match (args.getD 1 "").toNat? with
    | some k => Lung.Chief.resolve cdir k (args.getD 2 ""); IO.println s!"resolved decision {k}"; return 0
    | none => IO.eprintln "usage: lung-core resolve KEY \"answer\""; return 2
  if args.head? == some "grant" then
    let (p, r, acts) := (args.getD 1 "", args.getD 2 "", args.getD 3 "")
    match p.toNat?, r.toNat?, (acts.splitOn ",").mapM Lung.Fleet.actOfString with
    | some p, some r, some as => Lung.Fleet.grant p r as; IO.println s!"granted {acts} for project {p}, request {r}"; return 0
    | _, _, _ => IO.eprintln "usage: lung-core grant PROJECT REQUEST merge[,discard,irreversible,security]"; return 2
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
  let setup ← setupFor lim
  let crashN ← crashAfter
  let (env, p) ← buildEnv lim route base key setup #[] jr jpath [] crashN
  let _ ← Lung.Interp.put env setup.sysText           -- handle 0, the stable prefix
  let t0 : Turn := { agent := agentInit p }
  let first ← Lung.Interp.put env prompt
  let report ← IO.mkRef none
  let _ ← Lung.Interp.drive p env { turn := t0, queue := [(.deliver .owner ⟨1, first⟩, none)] } report
  match ← report.get with
  | some r => IO.println s!"report from agent: {r}"; return 0
  | none => IO.eprintln "no report"; return 1
