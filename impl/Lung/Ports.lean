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

/-- Read back a text that was elided from the context (decision 0004): a page of 2000 characters, with the page count. Every profile
has it: context management is part of the one core. -/
def recallPort (store : IO.Ref (Array String)) : ToolPort where
  name := "recall"
  schema := Json.mkObj [("type", "function"), ("function", Json.mkObj [
    ("name", "recall"),
    ("description", "Read back the full text of a message that was elided from your context (the marker names its handle). Returns one page of 2000 characters and the page count."),
    ("parameters", Json.mkObj [("type", "object"),
      ("properties", Json.mkObj [("handle", Json.mkObj [("type", "integer"), ("description", "The handle named in the elision marker")]),
                                 ("page", Json.mkObj [("type", "integer"), ("description", "0-based page; default 0")])]),
      ("required", Json.arr #["handle"])])])]
  valid j := ((j.getObjVal? "handle").toOption.bind (·.getNat?.toOption)).isSome
  run args := do
    let j := (Json.parse args).toOption.getD Json.null
    let h := ((j.getObjVal? "handle").toOption.bind (·.getNat?.toOption)).getD 0
    let pg := ((j.getObjVal? "page").toOption.bind (·.getNat?.toOption)).getD 0
    let st ← store.get
    match st[h]? with
    | none => pure (false, s!"[recall: there is no stored text with handle {h}]")
    | some t =>
      let pages := (t.length + 1999) / 2000
      if pg ≥ max pages 1 then pure (false, s!"[recall: handle {h} has {pages} page(s); page {pg} is past the end]")
      else pure (true, s!"[handle {h}, page {pg + 1} of {max pages 1}]\n" ++ ((t.drop (pg * 2000)).take 2000).toString)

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
