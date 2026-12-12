import Lung.PoolQueue
import LungSpec.StewardShadow
/-! # Lung.StewardShadow: typed Postgres writer and reader for `steward_shadow_proposals` and `steward_reports` (Slice 0 part 5)

Implements `LungSpec.StewardShadow.Ports IO` over `Lung.PoolQueue.Conn` using parameterised `psql` (`-v` variables, never spliced into SQL).
Wired into `Lung.Steward.ports` (`writeShadowProposal` and `writeStewardReport`); `statePorts` bundles the full `Ports IO` record.
-/
namespace Lung.StewardShadow
open Lung.PoolQueue LungSpec.StewardShadow

/-- Write one `ShadowProposal` row to `lung.steward_shadow_proposals` (append-only). -/
def writeShadowProposal (c : Conn) (p : ShadowProposal) : IO (Except String Unit) := do
  match shadowProposalVars p with
  | .error e => pure (.error e)
  | .ok vars => pure (mapQueueWriteErr (← run c insertProposalSql vars))

/-- Read `ShadowProposal` rows for a project from `lung.steward_shadow_proposals`. -/
def readShadowProposals (c : Conn) (projectId : String) : IO (Except String (List ShadowProposal)) := do
  pure (mapQueueRows decodeShadowProposal (← run c selectProposalsSql [("project_id", projectId)]))

/-- Write one `StewardReportRow` to `lung.steward_reports` (append-only). -/
def writeStewardReport (c : Conn) (r : StewardReportRow) : IO (Except String Unit) := do
  pure (mapQueueWriteErr (← run c insertReportSql (stewardReportVars r)))

/-- Read `StewardReportRow` rows for a project from `lung.steward_reports`. -/
def readStewardReports (c : Conn) (projectId : String) : IO (Except String (List StewardReportRow)) := do
  pure (mapQueueRows decodeStewardReport (← run c selectReportsSql [("project_id", projectId)]))

/-- `LungSpec.StewardShadow.Ports IO` backed by `Lung.PoolQueue.Conn`. -/
def statePorts (c : Conn) : Ports IO where
  writeShadowProposal := writeShadowProposal c
  readShadowProposals := readShadowProposals c
  writeStewardReport := writeStewardReport c
  readStewardReports := readStewardReports c

end Lung.StewardShadow
