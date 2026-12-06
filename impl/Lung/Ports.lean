import LeanJson.Compat
import Lung.Native
import Lung.Python
import Lung.Verifier
import LungSpec.ToolPorts
/-! # Tool ports (decision 0007 section 11): what a profile's tools are

A tool is a port: a name, the schema the model sees, a cheap check that the arguments fit, and a runner.
All orchestration lives in `LungSpec.ToolPorts`; this module is a thin IO binding. -/
open LeanJson.Compat

namespace Lung.Ports

abbrev ToolPort := LungSpec.ToolPorts.ToolPortM IO

abbrev schemaName : Json → String := LungSpec.ToolPorts.schemaName

private abbrev hooks :
    LungSpec.ToolPorts.ToolPortHooks IO Lung.Py.Sandbox (IO.Ref (Option VbmWork.Outcome))
      (IO.Ref (Array Lung.Native.Call)) (IO.Ref (Array String)) :=
  LungSpec.ToolPorts.ioToolPortHooks
    Lung.Native.tools
    Lung.Py.Sandbox.strike
    LungSpec.Stored.Call.id

/-- The one native tool of a coder: Python in the jail. -/
abbrev pythonPort : Lung.Py.Sandbox → IO.Ref (Option VbmWork.Outcome) → ToolPort :=
  LungSpec.ToolPorts.ioPythonPort hooks

/-- The tool that ends a run with its typed outcome (`LungSpec.Outcome`). -/
abbrev finishPort : IO.Ref (Array Lung.Native.Call) → ToolPort :=
  LungSpec.ToolPorts.ioFinishPort hooks

/-- The tool that ends a reviewer's run with its typed result (`LungSpec.ReviewTool`, decision 0031). -/
abbrev reportPort : ToolPort :=
  LungSpec.ToolPorts.ioReportPort hooks

/-- Read back a text that was elided from the context (decision 0004). -/
abbrev recallPort : IO.Ref (Array String) → ToolPort :=
  LungSpec.ToolPorts.ioRecallPort hooks

/-- Harness-mediated read-only Postgres query (`db_query`): runs `psql` on the host (never inside the offline sandbox). -/
abbrev dbQueryPort : ToolPort :=
  LungSpec.ToolPorts.ioDbQueryPort hooks

end Lung.Ports
