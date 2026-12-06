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
host's), the key.

* **The directory entry is made durable** with the first record and after every recovery (the library's `fsyncDir`): the old code synced the directory only when it
  created the file itself, so a journal created by `reset` (a fresh run) never had it synced.
* **The signature file** is replaced atomically and durably (the library's `replace`: tmp, fsync, rename, fsync the directory); the old one was a rename with no fsync.
* **A write that fails** ends the writer: the journal refuses every later append (the library's `crash`: a failed effect is a crash at that effect).
* **A line is read only in the form the writer makes** (digest first, compact JSON, keys sorted): a journal whose lines are valid but written otherwise is refused. -/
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

private abbrev hooks :
    LungSpec.JournalOpen.JnlHooks IO (IO.Ref St) (IO.Ref (Option IO.FS.Handle)) IO.FS.Handle (IO.Ref ByteArray) (IO.Ref Bool) :=
  LungSpec.JournalOpen.mkJnlHooks
    IO.mkRef
    ST.Ref.set
    (fun p => IO.FS.Handle.mk p .write)
    (fun p => IO.FS.Handle.mk p .append)
    (fun h => h.tryLock (exclusive := true))
    IO.FS.Handle.unlock
    IO.userError
    IO.FS.writeFile
    System.FilePath.pathExists
    IO.FS.removeFile
    Lung.Sign.keyFor
    Lung.Sign.loadKey
    IO.eprintln
    IO.mkRef
    ST.Ref.get
    ST.Ref.set
    Shims.real
    ST.Ref.modify
    ST.Ref.get
    ST.Ref.set
    ST.Ref.get
    ST.Ref.set

/-- A file: the library's real shims (the C shim table). -/
abbrev fileLog : String → LogBackend :=
  LungSpec.JournalOpen.fileLogH hooks

/-- A file with a writer's lock: an exclusive `flock` on `<path>.lock`, held for as long as the journal is open (a dead process releases it), so
two live processes can never append to one journal and break its chain. -/
abbrev fileLogFenced : String → IO LogBackend :=
  LungSpec.JournalOpen.fileLogFencedH hooks

/-- Is a writer alive on this journal? It is when its `flock` is held; a crashed or finished writer has let go (the OS releases it). Reads only. -/
abbrev writerLive : String → IO Bool :=
  LungSpec.JournalOpen.writerLiveH hooks

/-! ## The journal -/

abbrev run {α : Type} : RealM α → IO α :=
  hooks.runSh

abbrev ofExcept {α : Type} : Except String α → IO α :=
  hooks.liftEx

/-- An open journal: the table, the library's writer state, and whether the head is signed (the mac is the key's). -/
abbrev Journal := LungSpec.JournalOpen.Journal IO RealM (IO.Ref St)

/-- One event of the writer, driven by the library (signed or not): the writer's new state, and the message of a failure. -/
abbrev driveIO (signed : Bool) (mac : Nat → Digest → Bytes) (sh : Table) (st : St) (ev : VbmJournal.Event) : IO (St × Option String) :=
  LungSpec.JournalOpen.driveH hooks signed mac sh st ev

/-- Open a journal over a backend: take the writer's place, drop a torn tail, verify the whole chain (fail closed), return what it holds. What opening does first,
how a record is read and what the signature's verdict means are the spec's (`LungSpec.JournalOpen`, `LungSpec.JournalDrive`); the writer's recovery and the reading are the library's. -/
abbrev Journal.open (raw : LogBackend) (signPath : Option String := none) (writer : Bool := true) (fresh : Bool := false) (requireSig : Bool := true)
    (keyHome : Option String := none) :
    IO (Journal × Array Entry) :=
  LungSpec.JournalOpen.journalOpenH hooks raw signPath writer fresh requireSig keyHome

/-- The head and the number of records of a live writer. -/
abbrev Journal.state : Journal → IO (Digest × Nat) :=
  LungSpec.JournalOpen.journalStateH hooks

abbrev Journal.head : Journal → IO String :=
  LungSpec.JournalOpen.journalHeadH hooks

abbrev Journal.count : Journal → IO Nat :=
  LungSpec.JournalOpen.journalCountH hooks

/-- Append a record durably and advance the head (and the signature, when the head is signed). Returns when the library has made the record, and its signature, durable. -/
abbrev Journal.append : Journal → Entry → IO Unit :=
  LungSpec.JournalOpen.journalAppendH hooks

/-- Give up the writer's place (a process that ends does it by dying). -/
abbrev Journal.release (j : Journal) : IO Unit := j.raw.release

/-- `verify-journal`: the entries, and the signature's verdict as the index it was signed at and the records after it (`none`: unsigned). Never run on a live run's journal. -/
abbrev inspect : String → IO (Array Entry × Option (Nat × Nat)) :=
  LungSpec.JournalOpen.inspectH hooks

/-! ## Memory, for the suites (nothing in the agent reaches it) -/

/-- The complete lines of a memory log (what a conformance suite looks at). -/
abbrev memLines : IO.Ref ByteArray → IO (Array String) :=
  LungSpec.JournalOpen.memLinesH hooks

/-- Memory: a reference to the bytes. `reopen` shares the storage, as a restart of the process would find it. -/
abbrev memLog (store : IO.Ref ByteArray) (held : Option (IO.Ref Bool) := none) : LogBackend :=
  LungSpec.JournalOpen.memLogH hooks store held

end Lung.Jnl
