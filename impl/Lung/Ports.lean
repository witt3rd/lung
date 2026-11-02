import Lean.Data.Json
import Lung.Native
import Lung.Python
import Lung.Fleet
import Lung.Chief
import Lung.Verifier
/-! # Tool ports (decision 0007 section 11): what a profile's tools are

A tool is a port: a name, the schema the model sees, a cheap check that the arguments fit, and a runner. The machine decides whether a
call may run (known, valid, granted, not a repeat: `refusal`); the port only runs it. A role is a profile that bundles ports: a solo
coder has `python`; a steward has the fleet verbs; a chief has the ledger and steward verbs. The fleet and chief runners are the
existing state machines (`Fleet`, `Chief`), which use the proved delegation ladder; they are unverified handlers. -/
open Lean

namespace Lung.Ports

structure ToolPort where
  name   : String
  schema : Json                          -- the provider's function declaration
  valid  : Json → Bool                   -- do the arguments fit the schema (the machine refuses a call that does not)
  run    : String → IO (Bool × String)   -- the arguments exactly as the model sent them → (it ran, the text for the model)

instance : Inhabited ToolPort := ⟨{ name := "", schema := Json.null, valid := fun _ => false, run := fun _ => pure (false, "") }⟩

def schemaName (entry : Json) : String :=
  ((entry.getObjVal? "function").toOption.bind fun f => (f.getObjVal? "name").toOption.bind (·.getStr?.toOption)).getD ""

/-- The one native tool of a coder: Python in the jail. -/
def pythonPort (sb : Lung.Py.Sandbox) (excerpt : String → IO String) : ToolPort where
  name := "python"
  schema := (Lung.Native.tools.getArr?.toOption.getD #[])[0]!
  valid j := ((j.getObjVal? "code").toOption.bind (·.getStr?.toOption)).isSome
  run args := do
    let code := ((Json.parse args).toOption.bind fun j => (j.getObjVal? "code").toOption.bind (·.getStr?.toOption)).getD ""
    let r ← sb.strike code
    let msg ← excerpt r.render
    pure (r.ok, msg)

/-- Ports for every function a verb set declares. `tag` prefixes the log line (`chief`, `fleet`). -/
def verbPorts (tag : String) (tools : Json) (call : String → String → IO String) : Array ToolPort :=
  (tools.getArr?.toOption.getD #[]).map fun entry =>
    let name := schemaName entry
    { name, schema := entry, valid := fun _ => true,
      run := fun args => do
        let msg ← call name args
        IO.eprintln s!"[{tag}] {name} -> {msg.take 110}"
        pure (true, msg) }

def fleetPorts (fl : Lung.Fleet.Fleet) : Array ToolPort := verbPorts "fleet" Lung.Fleet.tools fl.call
def chiefPorts (ch : Lung.Chief.Chief) : Array ToolPort := verbPorts "chief" Lung.Chief.tools ch.call

/-- The members' side of the verifier, and the source of completion messages. -/
def fleetMembers (fl : Lung.Fleet.Fleet) : Lung.Verifier.Members where
  awaitAll := do pure (← fl.awaitAll).toList
  unsettled := do pure ((← fl.unsettled).toList.map fun r => s!"task {r.id} is '{Lung.Fleet.stageToString r.stage}'")

def chiefMembers (ch : Lung.Chief.Chief) : Lung.Verifier.Members where
  awaitAll := do pure (← ch.awaitAll).toList
  unsettled := do pure ((← ch.unsettled).toList.map fun r => s!"#{r.issue} is '{Lung.Fleet.stageToString r.stage}'")

end Lung.Ports
