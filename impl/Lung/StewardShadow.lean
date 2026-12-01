import Lung.PoolQueue
import LungSpec.StewardShadow
/-! # Lung.StewardShadow: typed Postgres writer and reader for `steward_shadow_proposals` and `steward_reports` (Slice 0 part 5), **unwired**

Implements `LungSpec.StewardShadow.Ports IO` over `Lung.PoolQueue.Conn` using parameterised `psql` (`-v` variables, never spliced into SQL).
Nothing in the live steward or `lung-queue` CLI wires this yet.
-/
namespace Lung.StewardShadow
open LeanJson.Compat Lung.PoolQueue LungSpec.StewardShadow

private def parseRows {α : Type} (decode : Json → Except String α) (lines : List String) : Except String (List α) :=
  lines.mapM fun line => Json.parse line >>= decode

private def mapErr {α : Type} (r : Except Err α) : Except String α :=
  r.mapError (·.message)

/-- Write one `ShadowProposal` row to `lung.steward_shadow_proposals` (append-only). -/
def writeShadowProposal (c : Conn) (p : ShadowProposal) : IO (Except String Unit) := do
  match shadowProposalVars p with
  | .error e => pure (.error e)
  | .ok vars =>
    pure ((← run c insertProposalSql vars).map (fun _ => ()) |>.mapError (·.message))

/-- Read `ShadowProposal` rows for a project from `lung.steward_shadow_proposals`. -/
def readShadowProposals (c : Conn) (projectId : String) : IO (Except String (List ShadowProposal)) := do
  match ← run c selectProposalsSql [("project_id", projectId)] with
  | .error e => pure (.error e.message)
  | .ok out => pure (parseRows decodeShadowProposal (LungSpec.QueueCli.rows out))

/-- Write one `StewardReportRow` to `lung.steward_reports` (append-only). -/
def writeStewardReport (c : Conn) (r : StewardReportRow) : IO (Except String Unit) := do
  pure ((← run c insertReportSql (stewardReportVars r)).map (fun _ => ()) |>.mapError (·.message))

/-- Read `StewardReportRow` rows for a project from `lung.steward_reports`. -/
def readStewardReports (c : Conn) (projectId : String) : IO (Except String (List StewardReportRow)) := do
  match ← run c selectReportsSql [("project_id", projectId)] with
  | .error e => pure (.error e.message)
  | .ok out => pure (parseRows decodeStewardReport (LungSpec.QueueCli.rows out))

/-- `LungSpec.StewardShadow.Ports IO` backed by `Lung.PoolQueue.Conn`. -/
def statePorts (c : Conn) : Ports IO where
  writeShadowProposal := writeShadowProposal c
  readShadowProposals := readShadowProposals c
  writeStewardReport := writeStewardReport c
  readStewardReports := readStewardReports c

end Lung.StewardShadow
