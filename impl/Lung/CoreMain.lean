import Lung.Interp
import Lung.Models
import Lung.Instructions
import Lung.Jnl
import Lung.Ledger
import Lung.ClassifyTest
/-! `lung-agent`: the interpreter over the proved machine, as an executable (decision 0007). One agent core; a role is a profile: a
list of tool ports, a system text and a gate, chosen by `LUNG_ROLE` (`chief`, `steward`, or a solo coder). The machine is the same
for all of them. Journal, recovery, steering, the finish gate: all in the machine. `lung-agent` is the older binary, being retired. -/
open LungSpec LungSpec.System Lean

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
    let paths (k : String) : IO (Array System.FilePath) := do
      pure (((← IO.getEnv k).getD "").splitOn ":" |>.filter (· != "") |>.map System.FilePath.mk |>.toArray)
    let ro ← paths "LUNG_JAIL_RO"
    let prot := (← paths "LUNG_JAIL_PROTECT").map (work / ·)
    let skills ← Lung.Instructions.discoverSkills work
    let seen := (← Lung.Instructions.agentsFiles work).toList.map (·.toString)
    let cfg : Lung.Py.Config :=
      { skills := skills.map (fun k => (k.mount, k.dir)), agentsSeen := ":".intercalate seen, store := state, workdir := work,
        workReadOnly := (← IO.getEnv "LUNG_JAIL_WORK_RO").isSome, protect := prot, roExtra := ro,
        pathExtra := (← IO.getEnv "LUNG_JAIL_PATH").getD "", network := (← IO.getEnv "LUNG_JAIL_NET").isSome, timeoutMs := lim.pyMs }
    let sb ← Lung.Py.Sandbox.new cfg
    let spill := state / "spill"
    let ex (out : String) : IO String := do
      -- the same excerpt the interpreter applies to every text that enters the context
      if out.length ≤ lim.excerptChars then return out
      IO.FS.createDirAll spill
      let path := spill / s!"out-{← IO.monoNanosNow}.txt"
      IO.FS.writeFile path out
      let half := lim.excerptChars / 2
      pure ((out.take half).toString ++ s!"\n[... {out.length - 2 * half} characters omitted; the full text ({out.length} characters) is saved at {path}: read(path, offset=..) pages it ...]\n" ++ (out.drop (out.length - half)).toString)
    -- the stable prefix (decision 0002): instructions stacked in the system text, byte for byte across restarts
    let orient ← Lung.Instructions.orientation ((← IO.getEnv "LUNG_WORKDIR")) true
    pure { ports := #[Lung.Ports.pythonPort sb ex], sysText := Lung.Llm.nativePreamble ++ orient, sandbox := some sb, spill }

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

def printMetrics (env : Lung.Interp.Env) : IO Unit := do
  let x ← env.stats.get
  IO.eprintln s!"[metrics] model calls {x.calls}, prompt tokens {x.prompt}, cached {x.cached} ({if x.prompt > 0 then x.cached * 100 / x.prompt else 0}%), explicit cache breaks {x.breaks}, model drift {x.drift}, store {(← env.store.get).size} records"

def crashAfter : IO (Option Nat) := do pure ((← IO.getEnv "LUNG_CRASH_AFTER").bind String.toNat?)

def buildEnv (lim : Lung.Limits) (route : Lung.Models.Route) (base key : String) (setup : Setup) (texts : Array String)
    (jr : Lung.Jnl.Journal) (jpath : String) (seen : List String) (crashN : Option Nat) :
    IO (Lung.Interp.Env × Profile) := do
  let (gateCfg, gateRounds) ← gateFromEnv ((← IO.getEnv "LUNG_WORKDIR").getD ".") setup.members
  let storeR ← IO.mkRef texts
  let env : Lung.Interp.Env :=
    { store := storeR, calls := (← IO.mkRef #[]), tools := setup.ports.push (Lung.Ports.recallPort storeR), sandbox := setup.sandbox, spillDir := setup.spill,
      pump := setup.pump, lim := lim, model := route.model, base := base, key := key, cp := route.copilot,
      sysText := setup.sysText, journal := some jr, crashAfter := crashN, persisted := (← IO.mkRef 0), stats := (← IO.mkRef {}),
      inbox := (← inboxFor setup jpath), seen := (← IO.mkRef seen), gate := gateCfg }
  pure (env, Lung.Interp.profileOf lim (setup.ports.size + 1) gateRounds)

/-- `lung-agent --recover JOURNAL`: replay the machine over the journal, then settle whatever was in flight at the crash. -/
def recover (path : String) : IO UInt32 := do
  let (jr, entries) ← Lung.Jnl.Journal.open (Lung.Jnl.fileLog path) (some path)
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
    printMetrics env
    match ← report.get with
    | some r => IO.println s!"report from agent: {r}"; return 0
    | none => IO.eprintln "[recover] settled; no report"; return 0

def main (args : List String) : IO UInt32 := do
  if args.head? == some "--selftest" then
    let a ← Lung.Jnl.selfTest
    let b ← Lung.InboxPort.selfTest
    let c ← Lung.Verifier.selfTest
    let d ← Lung.runClassifyTests        -- provider errors classified against recorded substrate errors
    let e ← Lung.Py.selfTest
    let f ← Lung.Native.selfTest
    return if a == 0 && b == 0 && c == 0 && d == 0 && e == 0 && f == 0 then 0 else 1
  if args.head? == some "--recover" then return ← recover (args.getD 1 "lung-agent.journal")
  if args.head? == some "models" then
    for k in [Lung.Models.Kind.chief, .steward, .crew, .validator, .solo] do
      IO.println s!"{k.name}: {(← Lung.Models.resolve k).describe}"
    return 0
  if args.head? == some "limits" then
    let routeL ← Lung.Models.resolve (← Lung.Models.thisKind)
    let baseL := (← IO.getEnv "LUNG_BASE_URL").getD "https://openrouter.ai/api/v1"
    let keyL := (← IO.getEnv "LUNG_API_KEY").getD ((← IO.getEnv "OPENROUTER_API_KEY").getD "")
    IO.println s!"model: {routeL.model} ({if routeL.copilot.isSome then "github-copilot" else baseL})"
    IO.println (← Lung.resolveLimits baseL keyL routeL.model routeL.copilot).describe
    return 0
  if args.head? == some "verify-journal" then
    -- check a journal's hash chain and its signature (fails closed); never run on a live run's journal
    let path := args.getD 1 "lung-agent.journal"
    let (_, entries) ← Lung.Jnl.Journal.open (Lung.Jnl.fileLog path) none
    let mut chain := Lung.genesis
    let mut heads : Array String := #[]
    for en in entries do
      let (_, c) := Lung.Jnl.sealRecord chain en
      chain := c; heads := heads.push c
    match ← Lung.Sign.verify path Lung.genesis heads with
    | .unsigned => IO.println s!"{path}: chain ok ({entries.size} records), UNSIGNED"; return 3
    | .signed i tail => IO.println s!"{path}: chain ok ({entries.size} records), signature ok at record {i}{if tail > 0 then s!" ({tail} unsigned after)" else ""}"; return 0
  if args.head? == some "auth" then
    let prof := (← IO.getEnv "LUNG_PROFILE").getD "default"
    match args.getD 1 "" with
    | "login" => Lung.Copilot.login prof; return 0
    | "import-pi" =>
      Lung.Copilot.importFromPi prof
      IO.eprintln s!"imported the GitHub token from pi into profile '{prof}' (read-only on pi's store)"
      return 0
    | "status" =>
      match ← Lung.Copilot.load prof with
      | none => IO.eprintln s!"no copilot login for profile '{prof}'"; return 1
      | some l => IO.println s!"profile '{prof}': {l}"; return 0
    | _ => IO.eprintln "usage: lung-agent auth login|import-pi|status   (LUNG_PROFILE selects the profile)"; return 2
  -- the principal's channel (never run by an agent): answer a held decision, grant authority
  if args.head? == some "resolve" then
    let project ← natEnv "LUNG_PROJECT" 1
    let cdir : System.FilePath := (← IO.getEnv "LUNG_CHIEF_DIR").getD ((← IO.getEnv "HOME").getD "." ++ s!"/.lung/chief/{project}")
    match (args.getD 1 "").toNat? with
    | some k => Lung.Chief.resolve cdir k (args.getD 2 ""); IO.println s!"resolved decision {k}"; return 0
    | none => IO.eprintln "usage: lung-agent resolve KEY \"answer\""; return 2
  if args.head? == some "grant" then
    let (p, r, acts) := (args.getD 1 "", args.getD 2 "", args.getD 3 "")
    match p.toNat?, r.toNat?, (acts.splitOn ",").mapM Lung.Fleet.actOfString with
    | some p, some r, some as => Lung.Fleet.grant p r as; IO.println s!"granted {acts} for project {p}, request {r}"; return 0
    | _, _, _ => IO.eprintln "usage: lung-agent grant PROJECT REQUEST merge[,discard,irreversible,security]"; return 2
  let prompt := args.headD "Reply with exactly one word: pong."
  let base := (← IO.getEnv "LUNG_BASE_URL").getD "https://openrouter.ai/api/v1"
  let route ← Lung.Models.resolve (← Lung.Models.thisKind)
  let key := (← IO.getEnv "LUNG_API_KEY").getD ((← IO.getEnv "OPENROUTER_API_KEY").getD "")
  IO.eprintln s!"[model] {route.describe}"
  let lim ← Lung.resolveLimits base key route.model route.copilot
  let jpath := (← IO.getEnv "LUNG_JOURNAL").getD "lung-agent.journal"
  IO.FS.writeFile jpath ""
  IO.FS.removeFile (Lung.Sign.sigPath jpath) |>.catchExceptions fun _ => pure ()
  let (jr, _) ← Lung.Jnl.Journal.open (Lung.Jnl.fileLog jpath) (some jpath)
  jr.append (.header lim.toJson.compress)          -- the limits first: a replay runs under the profile the run had
  let setup ← setupFor lim
  let crashN ← crashAfter
  let (env, p) ← buildEnv lim route base key setup #[] jr jpath [] crashN
  let _ ← Lung.Interp.put env setup.sysText           -- handle 0, the stable prefix
  let t0 : Turn := { agent := agentInit p }
  let first ← Lung.Interp.put env prompt
  let report ← IO.mkRef none
  let _ ← Lung.Interp.drive p env { turn := t0, queue := [(.deliver .owner ⟨1, first⟩, none)] } report
  printMetrics env
  match ← report.get with
  | some r => IO.println s!"report from agent: {r}"; return 0
  | none => IO.eprintln "no report"; return 1
