import Lung.Jnl
import LungSpec.AgentEnd
/-! # The orchestrator's read-a-run's-end port: what a run ended with, and what it spent

`readEnd` opens a journal read-only (`Lung.Jnl.Journal.open`, never a writer: a harness reads the journal of a run it did not make) and calls the
spec's `LungSpec.AgentEnd.endOf` on what it holds — nothing here decides anything. The outcome selection (`LungSpec.AgentEnd.selectOutcome`) and
picodollar spend (`LungSpec.CallNumbers.spentOf` over `LungSpec.CallNumbers.recsOf`) both live in `LungSpec.AgentEnd`. No subprocess, and no text
is read for meaning: every field comes from a typed reader over the records the journal holds. -/
namespace Lung.OrchestrateEnd

abbrev End := LungSpec.AgentEnd.End

/-- **Read a run's end from its journal.** `round` chooses which end the harness asks for: `true` the run's end if present else the LAST round end of
a session, `false` the run's end only (round ends are ignored). The journal is opened read-only, exactly as `lung-agent outcome` reads it, so a live
run's journal is never locked or written. -/
def readEnd (journal : String) (round : Bool) (keyHome : Option String := none) : IO End := do
  let (_, entries) ← Lung.Jnl.Journal.open (Lung.Jnl.fileLog journal) (some journal) (writer := false) (keyHome := keyHome)
  pure (LungSpec.AgentEnd.endOf round entries.toList)

end Lung.OrchestrateEnd
