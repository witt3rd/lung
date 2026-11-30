import Lean.Data.Json
import Lung.Native
import Lung.Python
import Lung.Verifier
import LungSpec.ToolPorts
import LungSpec.ReviewTool
import LungSpec.JsonBridge
/-! # Tool ports (decision 0007 section 11): what a profile's tools are

A tool is a port: a name, the schema the model sees, a cheap check that the arguments fit, and a runner. The machine decides whether a
call may run (known, valid, granted, not a repeat: `refusal`); the port only runs it. A role is a profile that bundles ports: a solo
coder has `python`. (The steward's fleet verbs and the chief's ledger verbs were retired with their handlers: decision 0049.) -/
open Lean

namespace Lung.Ports

structure ToolPort where
  name   : String
  schema : Json                          -- the provider's function declaration
  valid  : Json → Bool                   -- do the arguments fit the schema (the machine refuses a call that does not)
  run    : String → IO (Bool × String)   -- the arguments exactly as the model sent them → (it ran, the text for the model)

instance : Inhabited ToolPort := ⟨{ name := "", schema := Json.null, valid := fun _ => false, run := fun _ => pure (false, "") }⟩

def schemaName (entry : Json) : String := LungSpec.ToolPorts.schemaName (LungSpec.JsonBridge.ofLean entry)

/-- The one native tool of a coder: Python in the jail. -/
def pythonPort (sb : Lung.Py.Sandbox) (stop : IO.Ref (Option VbmWork.Outcome)) : ToolPort where
  name := "python"
  schema := LungSpec.JsonBridge.toLean (LungSpec.ToolPorts.firstDeclared Lung.Native.tools)
  valid j := LungSpec.ToolPorts.pyValid (LungSpec.JsonBridge.ofLean j)
  run args := do
    let r ← sb.strike (LungSpec.ToolPorts.pyCode args)
    -- the first write the jail refuses, read from the strike's STRUCTURE (its uncaught exception, a failed command's output), never from text that quotes the words: the spec's report ends the run (`Interp.drive`)
    for m in LungSpec.PyStrike.Reply.writeStop (sb.cfg.protect.toList.map (·.toString)) sb.cfg.workdir.toString r do
      stop.modify (·.or (some m))
    pure (r.ok, r.render)

/-- The tool that ends a run with its typed outcome (`LungSpec.Outcome`): the arguments are the outcome; it ran, and so ends the run, iff they read and cite only calls the run made (`LungSpec.Outcome.finishRun`). -/
def finishPort (calls : IO.Ref (Array Lung.Native.Call)) : ToolPort where
  name := LungSpec.Outcome.finishName
  schema := LungSpec.JsonBridge.toLean LungSpec.Outcome.schema
  valid j := (LungSpec.Outcome.parse (LungSpec.JsonBridge.ofLean j)).isSome
  run args := do pure (LungSpec.Outcome.finishRun ((← calls.get).toList.map (·.id)) args)

/-- The tool that ends a reviewer's run with its typed result (`LungSpec.ReviewTool`, decision 0031): the arguments are a `ReviewWire` review. It ran, and so
ends the run, iff they read (`LungSpec.ReviewTool.reportRun`); an invalid report is refused **by the tool**, with the reason the wire named and the advice to
call again, so the reviewer learns what to correct and the run goes on. So the machine is not asked to refuse a call whose JSON parsed (`valid := true`): the
spec's own answer is the one the model reads. Arguments that are no JSON at all never reach it: the reply's reader stores no handle for them, and the machine
refuses the call as bad arguments (`LungSpec.Reply.callCheck`, `LungSpec.ModelPlan.callCheck_refused`). -/
def reportPort : ToolPort where
  name := LungSpec.ReviewTool.reportName
  schema := LungSpec.JsonBridge.toLean LungSpec.ReviewTool.schema
  valid := fun _ => true
  run args := do pure (LungSpec.ReviewTool.reportRun args)

/-- Read back a text that was elided from the context (decision 0004): the whole stored text, un-paged (what the model is shown of a long
one is bounded at admission, not here). Every profile has it: context management is part of the one core. What the arguments say and what
is answered is `LungSpec.ToolPorts`. -/
def recallPort (store : IO.Ref (Array String)) : ToolPort where
  name := "recall"
  schema := LungSpec.JsonBridge.toLean LungSpec.ToolPorts.recallSchema
  valid j := LungSpec.ToolPorts.recallValid (LungSpec.JsonBridge.ofLean j)
  run args := do
    let h := LungSpec.ToolPorts.recallArgs args
    pure (LungSpec.ToolPorts.readBack (← store.get) h)

/-! ## The conformance suite (the recall port; the python port is covered by the python executor's suite) -/

def selfTest : IO UInt32 := do
  let mut ok := true
  let chk (what : String) (c : Bool) : IO Bool := do
    unless c do IO.eprintln s!"[ports conformance] FAILED: {what}"
    pure c
  let long := String.ofList ((List.range 4500).map fun i => Char.ofNat (0x61 + i % 26))
  let store ← IO.mkRef #["sys", long]
  let r := recallPort store
  ok := (← chk "recall declares its own name and a handle argument" (r.name == "recall" && r.valid (Json.mkObj [("handle", 1)]) && !r.valid (Json.mkObj []))) && ok
  let (ok0, p0) ← r.run "{\"handle\":0}"
  ok := (← chk "a known handle answers its stored text" (ok0 && p0 == "sys")) && ok
  let (ok1, p1) ← r.run "{\"handle\":1}"
  ok := (← chk "a long text is answered whole, not paged" (ok1 && p1 == long && p1.length == 4500)) && ok
  let (okn, pn) ← r.run "{\"handle\":1,\"page\":2}"
  ok := (← chk "a page argument is ignored: the whole text, still" (okn && pn == long)) && ok
  let (oku, pu) ← r.run "{\"handle\":99}"
  ok := (← chk "an unknown handle is refused, naming the handle" (!oku && pu == "[recall: there is no stored text with handle 99]")) && ok
  if ok then IO.println "ports conformance: recall answers a stored text whole and refuses an unknown handle: ok"; return 0
  else return 1

end Lung.Ports
