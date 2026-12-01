import Lung.Jnl
import LungSpec.CallNumbers
import LungSpec.CallTotals
import LungSpec.Outcome
import LungSpec.SessionRound
/-! # The orchestrator's read-a-run's-end port: what a run ended with, and what it spent

`readEnd` opens a journal read-only (`Lung.Jnl.Journal.open`, never a writer: a harness reads the journal of a run it did not make) and calls the
spec's own readers on what it holds — nothing here decides anything. The outcome is `LungSpec.Outcome.outcomeOf` (the run's end, the function
`--recover` decides from) or, under the session switch, `LungSpec.SessionRound.roundOutcomeOf` (the payload of the LAST round end, what a harness
that must decide an item from its last round reads). The spend is `LungSpec.CallNumbers.spentOf` over the journal's number records
(`LungSpec.CallNumbers.recsOf`): the picodollar sum, and whether that sum is all of it (`spentKnown = false` once a call that got a reply carries no
cost, so the total is a LOWER BOUND and never a guess). No subprocess, and no text is read for meaning: every field comes from a typed reader over
the records the journal holds. Not wired into `lung-agent` (nor into the orchestrator's loop): the port a later wiring slice calls. -/
namespace Lung.OrchestrateEnd

/-- What a run's journal says about its end: the typed outcome (`none`: the journal holds no end that reads — a run still going, or one killed before it
recorded its end, a defined state and not a guess), what it spent in picodollars, and whether that is all of it (else a lower bound). -/
structure End where
  outcome : Option VbmWork.Outcome
  spent : Nat
  spentKnown : Bool
  deriving Repr, DecidableEq

/-- **Read a run's end from its journal.** `round` chooses which end the harness asks for: `true` the LAST round end of a session
(`LungSpec.SessionRound.roundOutcomeOf`), `false` the run's end (`LungSpec.Outcome.outcomeOf`; a round end is not a run end, so it is ignored). The
spend is the same reading either way: every number record's cost summed, and whether every call that got a reply carried its cost. The journal is
opened read-only, exactly as `lung-agent outcome` reads it, so a live run's journal is never locked or written. -/
def readEnd (journal : String) (round : Bool) (keyHome : Option String := none) : IO End := do
  let (_, entries) ← Lung.Jnl.Journal.open (Lung.Jnl.fileLog journal) (some journal) (writer := false) (keyHome := keyHome)
  let es := entries.toList
  let (spent, spentKnown) := LungSpec.CallNumbers.spentOf (LungSpec.CallNumbers.recsOf es)
  -- a run end is FINAL whether or not rounds are one session (nothing follows it): the agent writes one itself when its money stops it (`blocked(unpriced)`, `blocked(fuse)`), and ignoring it would turn a typed stop into `noFinish`;
  -- under the session switch the last ROUND end answers when the run has not ended
  let outcome := if round then (LungSpec.Outcome.outcomeOf es <|> LungSpec.SessionRound.roundOutcomeOf es) else LungSpec.Outcome.outcomeOf es
  pure { outcome, spent, spentKnown }

end Lung.OrchestrateEnd
