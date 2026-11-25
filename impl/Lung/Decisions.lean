import LungSpec.Decisions
import LungSpec.DecisionsRun
import Lung.PoolQueue
/-! # Lung.Decisions: typed Postgres reader/writer port for decision records (decision 0080)

Thin I/O boundary over `Lung.PoolQueue.Conn` (`psql` subprocess) implementing `LungSpec.DecisionsRun.Ports`:
* `readBindingDecisions`: queries `lung.decisions` where `status = 'accepted'` (for an optional project scope),
  ordered by `decision_number`, and decodes every row through `LungSpec.Decisions.decodeDecisionRecord`.
* `upsertDecisions`: validates all records/links through `encodeDecisionRecord`/`encodeDecisionLink` and executes
  the transactional, idempotent SQL produced by `LungSpec.DecisionsRun.importSql` (preserving imported numbers
  1..N and advancing `lung.decision_number_seq`).
* Fails closed on invalid records (refused before touching the DB) or unreachable DB (exit 3). -/
namespace Lung.Decisions
open Lung.PoolQueue

/-- Ports binding `LungSpec.DecisionsRun` to a Postgres connection (`Conn`). -/
abbrev ports (c : Conn) : LungSpec.DecisionsRun.Ports IO := Lung.PoolQueue.decisionsPorts c

/-- Typed reader: read and decode all binding (`status = 'accepted'`) decisions for a project (or all scopes if `none`), ordered by `decision_number`. -/
def readBindingDecisions (c : Conn) (project : Option String := none) :
    IO (Except String (List LungSpec.Decisions.DecisionRecord)) := do
  match ← (ports c).queryDecisions project with
  | .error e => pure (.error e.message)
  | .ok lines => pure (LungSpec.DecisionsRun.decodeDbRows lines)

/-- Typed writer: validate every record and link, then upsert transactionally and advance `lung.decision_number_seq`. -/
def upsertDecisions (c : Conn) (records : List LungSpec.Decisions.DecisionRecord)
    (links : List LungSpec.Decisions.DecisionLink := []) : IO (Except String Unit) := do
  for r in records do
    if let .error msg := LungSpec.Decisions.encodeDecisionRecord r then
      return .error msg
  for l in links do
    if let .error msg := LungSpec.Decisions.encodeDecisionLink l then
      return .error msg
  match ← run c (LungSpec.DecisionsRun.importSql { records, links }) [] with
  | .error e => pure (.error e.message)
  | .ok _ => pure (.ok ())

end Lung.Decisions
