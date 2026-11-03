import Lung.Interp
import Lung.Models
import Lung.Instructions
import Lung.Jnl
import Lung.Ledger
import Lung.CopilotNet
/-! # Roles are profiles (decision 0007)

What a role is, built from the environment: its tool ports, its system text, its members, its door for messages from outside, the verifier's
checks, the inbox, and the environment the interpreter runs in. A solo coder has `python`; a steward the fleet verbs; a chief the ledger
and steward verbs. The machine is the same for all of them. -/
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

/-- Open a member's queue journal: its tasks or asks (and the chief's away state), as records in a chained, signed journal with one live writer,
kept across runs. The queue is a projection of it (the last record for an id wins). -/
def openQueue (dir : System.FilePath) : IO ((String → String → IO Unit) × Array (String × String)) := do
  IO.FS.createDirAll dir
  let path := (dir / "queue.journal").toString
  let (jr, entries) ← Lung.Jnl.Journal.open (← Lung.Jnl.fileLogFenced path) (some path)
  let all := entries.filterMap fun | .record k j => some (k, j) | _ => none
  pure (fun kind j => jr.append (.record kind (LungSpec.Policy.redactText j)), all)

def ofKind (all : Array (String × String)) (kind : String) : Array String := all.filterMap fun (k, j) => if k == kind then some j else none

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
    let (rec, all) ← openQueue cdir
    let away0 := LungSpec.awayOf ((ofKind all "away").toList.map (· == "on"))
    let ch ← Lung.Chief.Chief.open cdir repo project (← natEnv "LUNG_MAX_ITEMS" 8) ledger (rec "item") (ofKind all "item") (rec "away") away0
    pure { ports := Lung.Ports.chiefPorts ch, sysText := Lung.Llm.chiefPreamble, members := some (Lung.Ports.chiefMembers ch),
           pump := do pure (← ch.poll).toList, spill := cdir / "spill", roleInbox := true }
  else if role == "steward" then
    if depth ≥ 2 then throw (IO.userError "a crew member cannot be a steward (fleet depth >= 2): refusing")
    let fdir : System.FilePath := (← IO.getEnv "LUNG_FLEET_DIR").getD (home ++ s!"/.lung/fleet/{project}")
    let (rec, all) ← openQueue fdir
    let fl ← Lung.Fleet.Fleet.open fdir repo project (← natEnv "LUNG_REQUEST" 0) depth (← natEnv "LUNG_MAX_TASKS" 8) (rec "task") (ofKind all "task")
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

def inboxFor (_setup : Setup) (jpath : String) : IO (Option Lung.InboxPort.Backend) := do
  match ← IO.getEnv "LUNG_INBOX" with
  | some d => pure (some (Lung.InboxPort.dirBackend d))
  | none => pure (some (Lung.InboxPort.dirBackend (jpath ++ ".inbox")))      -- every agent has an inbox: it is how it is steered and stopped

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

