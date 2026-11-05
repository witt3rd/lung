import Lung.Chief
import Lung.Instances
import Lung.Ledger
import LungSpec.Wake
import LungSpec.RoleSetup
import LungSpec.RoleQueue
/-! `lung-agent wake`: evaluate the wake policy once and say what it decides (decision 0016, slice W2; read-only, it starts nothing).

This only reads. Every decision is the spec's (`LungSpec.Wake`): which gates, which verdicts, which wants, which agent a beat belongs to, whose name a refusal carries, the words and the exit code.
The handler reads the lock, the environment, the beat and the index, the ledger, the chief's record (a bad chain throws: it fails closed) and the resolutions directory into the spec's `Reads` and
`Facts`, and prints what `Reads.report` returns. It reads the facts only when `needsFacts` says they can matter. A reader that cannot read leaves no facts: the outcome is `failed`, never a start. -/
open Lean LungSpec LungSpec.Wake

namespace Lung.Wake

/-- Run the read only when asked to (no branch on a spec value in the handler: the question is the spec's). -/
def onlyIf {α : Type} (b : Bool) (act : IO α) : IO (Option α) := if b then some <$> act else pure none

/-- The directory of lung's own state (`LUNG_HOME`, else `~/.lung`). -/
def lungHome : IO System.FilePath := do
  pure (System.FilePath.mk ((← IO.getEnv "LUNG_HOME").getD (((← IO.getEnv "HOME").getD ".") ++ "/.lung")))

/-- A path as the system names it (itself when it cannot). -/
def real (p : String) : IO String := do
  try pure (← IO.FS.realPath p).toString catch _ => pure p

/-- The chief's record, read-only (a bad chain throws): the last record per ask. -/
def readRecord (dir : System.FilePath) : IO (List LungSpec.Records.Item) := do
  let path := (dir / "queue.journal").toString
  unless ← System.FilePath.pathExists path do return []
  let (_, entries) ← Lung.Jnl.Journal.open (Lung.Jnl.fileLog path) none (writer := false)
  pure (LungSpec.ChiefEntry.queueOf (LungSpec.RoleQueue.ofKind (LungSpec.RoleQueue.records entries) "item").toList).items

/-- The facts the chief's wants read; an unreadable ledger or record throws. -/
def readFacts (ledger : Lung.Ledger.Backend) (dir : System.FilePath) (maxItems : Nat) : IO Facts := do
  let asks := (← ledger.list).toList
  let record ← readRecord dir
  let flags ← (LungSpec.ChiefEntry.wanted record).mapM fun (n, f) => do pure (n, (← Lung.Chief.readOpt (dir / "resolutions" / f)).isSome)
  pure (Facts.ofReads asks record maxItems flags)

/-- What is there of the agent's journal: its files, its beat, and every entry of the instance index with its lock and its beat. -/
def readSeen (journal : String) : IO Seen := do
  let idx ← Lung.Instances.home
  let index ← (← Lung.Instances.list idx).toList.mapM fun (i, live) => do
    pure ({ id := i.id, path := ← real i.journal, live, beat := ← Lung.Instances.readBeat i.journal,
            retired := ← (idx / LungSpec.Instances.retiredFile i.id).pathExists } : IndexEntry)
  pure { journalFile := ← System.FilePath.pathExists journal, beatFile := ← System.FilePath.pathExists (journal ++ ".beat"),
         path := ← real journal, beat := ← Lung.Instances.readBeat journal, index }

def run : IO UInt32 := do
  let env ← LungSpec.RoleSetup.vars.mapM fun k => do pure (k, ← IO.getEnv k)
  let dir : System.FilePath := LungSpec.RoleSetup.chiefDirOf env
  let maxItems := (LungSpec.RoleSetup.chiefOf env "").maxItems
  let some ledger ← Lung.Ledger.Backend.ofEnv | do IO.eprintln LungSpec.RoleSetup.chiefNeedsLedger; return 2
  let journal := (← IO.getEnv "LUNG_JOURNAL").getD (dir / "run.journal").toString
  let home ← lungHome
  let r : Reads :=
    { held := (← IO.getEnv "LUNG_WAKE_HELD").isSome, runnerLocked := ← Lung.Jnl.writerLive (dir / "runner").toString,
      queueEnv := ← IO.getEnv "LUNG_QUEUE", offFile := ← (home / "queue.off").pathExists, seen := ← readSeen journal, now := ← Lung.Instances.wallMs }
  let pol : WakePolicy := { chiefPolicy with bounds := ← Lung.Instances.bounds }
  let facts ← (do onlyIf (needsFacts pol r.inputs) (readFacts ledger dir maxItems)) <|> pure none
  let (text, code) := r.report pol (facts.bind id)
  IO.println text
  pure code.toUInt32

end Lung.Wake
