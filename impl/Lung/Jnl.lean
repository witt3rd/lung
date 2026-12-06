import LungSpec.Codec
import LungSpec.JournalDrive
import LungSpec.JournalOpen
import LungSpec.System
import VbmJournal
import Lung.Sign
/-! # The journal as a port, over the verified library (decision 0015, journal migration slice 3)

The port (decision 0007 section 11; the contract is `LungSpec.System.LogPort`): the same port as before the migration (open with write-ahead, append, the fenced writer, torn-tail recovery, the digest chain, the signed head) with the protocol
taken from `vbm-journal` (`VbmJournal.driveSigned`, proved equal to its model step for step, `impl_step_eq`), in the format lung has always written
(`Params.jsonl`: the line `{"c":digest,...}`, the chain `sha256(prev "\n" body)`, the signature file `{head,index,mac}`: every journal ever written is read as it is, no
conversion). What stays here is lung's: the record codec (the spec's `LungSpec.Entry`, a record is `Entry.body`), the label of the chain, the writer's lock (`flock`, the
host's), the key. -/
open LungSpec LungSpec.System VbmJournal

namespace Lung.Jnl

abbrev Entry := LungSpec.Entry

/-! ## The parameters: lung's chain on the library's JSON-lines format (`LungSpec.JournalOpen`) -/

abbrev asciiOf := LungSpec.JournalOpen.asciiOf

abbrev params := LungSpec.JournalOpen.params

abbrev genesis := LungSpec.JournalOpen.genesis

/-! ## The medium: the library's table of shims, and the host's lock -/

abbrev Table := Shims RealM

abbrev LogBackend := LungSpec.JournalOpen.LogBackend IO RealM

abbrev lockPath := LungSpec.JournalOpen.lockPath

abbrev heldMsg := LungSpec.JournalOpen.heldMsg

abbrev memHeldMsg := LungSpec.JournalOpen.memHeldMsg

abbrev notLiveMsg := LungSpec.JournalOpen.notLiveMsg

abbrev newlineMsg := LungSpec.JournalOpen.newlineMsg

abbrev openPlan := LungSpec.JournalOpen.openPlan

/-- A file: the library's real shims (the C shim table). -/
abbrev fileLog : String → LogBackend :=
  LungSpec.JournalOpen.ioFileLog Lung.Sign.keyFor Lung.Sign.loadKey Shims.real

/-- A file with a writer's lock: an exclusive `flock` on `<path>.lock`, held for as long as the journal is open (a dead process releases it), so
two live processes can never append to one journal and break its chain. -/
abbrev fileLogFenced : String → IO LogBackend :=
  LungSpec.JournalOpen.ioFileLogFenced Lung.Sign.keyFor Lung.Sign.loadKey Shims.real

/-- Is a writer alive on this journal? It is when its `flock` is held; a crashed or finished writer has let go (the OS releases it). Reads only. -/
abbrev writerLive : String → IO Bool :=
  LungSpec.JournalOpen.ioWriterLive Lung.Sign.keyFor Lung.Sign.loadKey Shims.real

/-! ## The journal -/

abbrev run {α : Type} : RealM α → IO α :=
  LungSpec.JournalOpen.ioRun Lung.Sign.keyFor Lung.Sign.loadKey Shims.real

abbrev ofExcept {α : Type} : Except String α → IO α :=
  LungSpec.JournalOpen.ioOfExcept Lung.Sign.keyFor Lung.Sign.loadKey Shims.real

/-- An open journal: the table, the library's writer state, and whether the head is signed (the mac is the key's). -/
abbrev Journal := LungSpec.JournalOpen.Journal IO RealM (IO.Ref St)

/-- One event of the writer, driven by the library (signed or not): the writer's new state, and the message of a failure. -/
abbrev driveIO (signed : Bool) (mac : Nat → Digest → Bytes) (sh : Table) (st : St) (ev : VbmJournal.Event) : IO (St × Option String) :=
  LungSpec.JournalOpen.ioDrive Lung.Sign.keyFor Lung.Sign.loadKey Shims.real signed mac sh st ev

/-- Open a journal over a backend: take the writer's place, drop a torn tail, verify the whole chain (fail closed), return what it holds. What opening does first,
how a record is read and what the signature's verdict means are the spec's (`LungSpec.JournalOpen`, `LungSpec.JournalDrive`); the writer's recovery and the reading are the library's. -/
abbrev Journal.open (raw : LogBackend) (signPath : Option String := none) (writer : Bool := true) (fresh : Bool := false) (requireSig : Bool := true)
    (keyHome : Option String := none) :
    IO (Journal × Array Entry) :=
  LungSpec.JournalOpen.ioJournalOpen Lung.Sign.keyFor Lung.Sign.loadKey Shims.real raw signPath writer fresh requireSig keyHome

/-- The head and the number of records of a live writer. -/
abbrev Journal.state : Journal → IO (Digest × Nat) :=
  LungSpec.JournalOpen.ioJournalState Lung.Sign.keyFor Lung.Sign.loadKey Shims.real

abbrev Journal.head : Journal → IO String :=
  LungSpec.JournalOpen.ioJournalHead Lung.Sign.keyFor Lung.Sign.loadKey Shims.real

abbrev Journal.count : Journal → IO Nat :=
  LungSpec.JournalOpen.ioJournalCount Lung.Sign.keyFor Lung.Sign.loadKey Shims.real

/-- Append a record durably and advance the head (and the signature, when the head is signed). Returns when the library has made the record, and its signature, durable. -/
abbrev Journal.append : Journal → Entry → IO Unit :=
  LungSpec.JournalOpen.ioJournalAppend Lung.Sign.keyFor Lung.Sign.loadKey Shims.real

/-- Give up the writer's place (a process that ends does it by dying). -/
abbrev Journal.release : Journal → IO Unit :=
  LungSpec.JournalOpen.ioJournalRelease

/-- `verify-journal`: the entries, and the signature's verdict as the index it was signed at and the records after it (`none`: unsigned). Never run on a live run's journal. -/
abbrev inspect : String → IO (Array Entry × Option (Nat × Nat)) :=
  LungSpec.JournalOpen.ioInspect Lung.Sign.keyFor Lung.Sign.loadKey Shims.real

/-! ## Memory, for the suites (nothing in the agent reaches it) -/

/-- The complete lines of a memory log (what a conformance suite looks at). -/
abbrev memLines : IO.Ref ByteArray → IO (Array String) :=
  LungSpec.JournalOpen.ioMemLines Lung.Sign.keyFor Lung.Sign.loadKey Shims.real

/-- Memory: a reference to the bytes. `reopen` shares the storage, as a restart of the process would find it. -/
abbrev memLog (store : IO.Ref ByteArray) (held : Option (IO.Ref Bool) := none) : LogBackend :=
  LungSpec.JournalOpen.ioMemLog Lung.Sign.keyFor Lung.Sign.loadKey Shims.real store held

end Lung.Jnl
