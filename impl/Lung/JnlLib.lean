import Lean.Data.Json
import LungSpec
import VbmJournal
import Lung.Durable
import Lung.Sign
/-! # The journal over the verified library (decision 0015, journal migration slice 3)

`Lung.Jnl`'s successor: the same port (open with write-ahead, append, the fenced writer, torn-tail recovery, the digest chain, the signed head) with the protocol
taken from `vbm-journal` (`VbmJournal.driveSigned`, proved equal to its model step for step, `impl_step_eq`), in the format lung has always written
(`Params.jsonl`: the line `{"c":digest,...}`, the chain `sha256(prev "\n" body)`, the signature file `{head,index,mac}`: every journal ever written is read as it is, no
conversion). What stays here is lung's: the record codec (the spec's `LungSpec.Entry`, a record is `Entry.body`), the label of the chain, the writer's lock (`flock`, the
host's), the key.

* **The directory entry is made durable** with the first record and after every recovery (the library's `fsyncDir`): the old code synced the directory only when it
  created the file itself, so a journal created by `reset` (a fresh run) never had it synced.
* **The signature file** is replaced atomically and durably (the library's `replace`: tmp, fsync, rename, fsync the directory); the old one was a rename with no fsync.
* **A write that fails** ends the writer: the journal refuses every later append (the library's `crash`: a failed effect is a crash at that effect).
* **A line is read only in the form the writer makes** (digest first, compact JSON, keys sorted): a journal whose lines are valid but written otherwise is refused. -/
open LungSpec LungSpec.System Lean VbmJournal

namespace Lung.JnlLib

abbrev Entry := LungSpec.Entry

/-! ## The parameters: lung's chain on the library's hosted codec -/

def asciiOf (s : String) : Bytes := s.toUTF8.toList

/-- **Lung's parameters**: the library's JSON-lines journal, its chain starting from `sha256("lung-journal-v1")`. -/
def params : Params := Params.jsonl (asciiOf "lung-journal-v1")

/-- The chain's first hash, as the hex text. -/
def genesis : String := String.fromUTF8! params.genesis.toByteArray

/-- A record as the library's entry: its compact JSON, kept as it is (the library refuses a body that holds a newline or begins with the key `vbm`: neither is a record of lung's). -/
def entryOf (e : Entry) : Option VbmJournal.Entry :=
  match params.decB e.toJson.compress.toUTF8 with
  | some x@(.body _) => some x
  | _ => none

def entryOfBody (b : ByteArray) : Except String Entry :=
  match String.fromUTF8? b with
  | none => .error "not UTF-8"
  | some s => match Json.parse s with
    | .error err => .error err
    | .ok j => Entry.ofJson j

/-- What a verified journal holds: each record's entry, or the number of the first that is not lung's. -/
def decodeAll (es : List VbmJournal.Entry) : Except String (Array Entry) :=
  go 1 es #[]
where
  go (i : Nat) : List VbmJournal.Entry → Array Entry → Except String (Array Entry)
    | [], acc => .ok acc
    | .body b :: rest, acc =>
      match entryOfBody b.bytes with
      | .ok e => go (i + 1) rest (acc.push e)
      | .error err => .error s!"journal: bad record {i} ({err})"
    | _ :: _, _ => .error s!"journal: bad record {i} (not a lung record)"

/-- The number of the first line that fails (its digest is not the chain's, or its body does not decode), for the words of a refusal (the error path only). -/
def firstBad (ls : List Bytes) : Nat :=
  go params.genesis 1 ls
where
  go (prev : Digest) (i : Nat) : List Bytes → Nat
    | [] => i
    | l :: rest =>
      match params.splitLine l with
      | none => i
      | some (d, body) =>
        if params.link prev body = d then
          match params.dec body with
          | none => i
          | some _ => go d (i + 1) rest
        else i

/-! ## The medium: the library's table of shims, and the host's lock -/

abbrev Table := Shims RealM

structure LogBackend where
  name   : String
  sh     : Table
  lines  : IO Nat                                   -- complete lines (what the file holds), for the conformance suite
  tear   : Option (IO Unit) := none                 -- test hook: leave a partial line as a crash would
  corrupt : Option (Nat → IO Unit) := none          -- test hook: alter line i in place
  fenced : Bool := false                            -- a second live writer is refused (rung-fleet `a-queue-has-one-writer`)
  acquire : IO Unit := pure ()                      -- take the writer's place; throws if another live writer holds it
  release : IO Unit := pure ()
  reset  : IO Unit := pure ()                       -- start a new, empty log (after the writer's place is taken, never before)

def countLines (b : ByteArray) : Nat := b.foldl (fun n x => if x == 10 then n + 1 else n) 0

/-- Memory: a reference to the bytes. `reopen` shares the storage, as a restart of the process would find it. -/
def memLog (store : IO.Ref ByteArray) (held : Option (IO.Ref Bool) := none) : LogBackend where
  name := "memory"
  sh :=
    { write := fun b => ExceptT.lift (store.modify (·.append b.toByteArray))
      fsync := pure ()
      fsyncDir := pure ()
      readAll := ExceptT.lift store.get
      truncate := fun n => ExceptT.lift (store.modify (·.extract 0 n))
      putSig := fun _ => throw "a memory journal has no signature file"
      getSig := pure none }
  lines := do pure (countLines (← store.get))
  fenced := held.isSome
  acquire := match held with
    | some h => do if ← h.get then throw (IO.userError "journal: another live writer holds this journal") else h.set true
    | none => pure ()
  release := match held with | some h => h.set false | none => pure ()
  reset := store.set ByteArray.empty
  corrupt := some fun i => do
    let s := String.fromUTF8! (← store.get)
    store.set (LungSpec.LogFile.corrupt s i).toUTF8

/-- A file: the library's real shims (the C shim table). -/
def fileLog (path : String) : LogBackend where
  name := "file"
  sh := Shims.real path
  lines := do
    if !(← System.FilePath.pathExists path) then return 0
    pure (countLines (← IO.FS.readBinFile path))
  tear := some do
    let h ← IO.FS.Handle.mk path .append
    h.putStr LungSpec.LogFile.tearText; h.flush
  corrupt := some fun i => do
    IO.FS.writeFile path (LungSpec.LogFile.corrupt (← IO.FS.readFile path) i)

/-- A file with a writer's lock: an exclusive `flock` on `<path>.lock`, held for as long as the journal is open (a dead process releases it), so
two live processes can never append to one journal and break its chain. -/
def fileLogFenced (path : String) : IO LogBackend := do
  let held ← IO.mkRef (none : Option IO.FS.Handle)
  pure { fileLog path with
    fenced := true
    acquire := do
      let h ← IO.FS.Handle.mk (path ++ ".lock") .write
      unless ← h.tryLock (exclusive := true) do
        throw (IO.userError s!"journal: another live process holds {path} (it is being written; recover only after it has stopped)")
      held.set (some h)
    release := do held.set none
    reset := do IO.FS.writeFile path "" }

/-- Is a writer alive on this journal? It is when its `flock` is held; a crashed or finished writer has let go (the OS releases it). Reads only. -/
def writerLive (path : String) : IO Bool := do
  unless ← System.FilePath.pathExists (path ++ ".lock") do return false
  let h ← IO.FS.Handle.mk (path ++ ".lock") .append
  if ← h.tryLock (exclusive := true) then
    h.unlock
    return false
  return true

/-! ## The journal -/

def run {α : Type} (x : RealM α) : IO α := do
  match ← x.run with
  | .ok a => pure a
  | .error e => throw (IO.userError e)

/-- An open journal: the table, the library's writer state, and whether the head is signed (the mac is the key's). -/
structure Journal where
  raw    : LogBackend
  st     : IO.Ref St
  signed : Bool
  mac    : Nat → Digest → Bytes

def brokenMsg (bytes : ByteArray) : String :=
  s!"journal: chain broken at record {firstBad (parseLines bytes.toList).1} (edited, reordered, or missing record)"

/-- Read the journal as it is: its verified entries, its head and the signature's verdict (`none` when the head is not signed here). Fails closed. -/
def readState (sh : Table) (signed : Bool) (mac : Nat → Digest → Bytes) : IO (Read × Array Entry × Option VbmJournal.Verdict) := do
  let bytes ← run sh.readAll
  match readB params bytes with
  | none => throw (IO.userError (brokenMsg bytes))
  | some r =>
    let es ← match decodeAll r.entries with
      | .ok es => pure es
      | .error e => throw (IO.userError e)
    if !signed then return (r, es, none)
    match verdict params mac r.entries (← run sh.getSig) with
    | .ok v => pure (r, es, some v)
    | .error e => throw (IO.userError e)

/-- Open a journal over a backend: take the writer's place, drop a torn tail, verify the whole chain (fail closed), return what it holds. What opening does first
and what the signature's verdict means are the spec's (`LungSpec.JournalOpen`); the writer's recovery is the library's. -/
def Journal.open (raw : LogBackend) (signPath : Option String := none) (writer : Bool := true) (fresh : Bool := false) :
    IO (Journal × Array Entry) := do
  let mode := LungSpec.JournalOpen.start writer fresh signPath.isSome
  if mode.acquire then raw.acquire        -- one live writer per journal
  if mode.reset then raw.reset            -- only after the place is ours: a refused second process must not touch the live journal
  if mode.dropSig then if let some sp := signPath then (IO.FS.removeFile (Lung.Sign.sigPath sp)).catchExceptions fun _ => pure ()
  let key ← if signPath.isSome then Lung.Sign.loadKey else pure ""
  let mac := macReal (asciiOf key)
  let signed := signPath.isSome
  let st0 := (step params St.init .takeOver).1
  let st ← if writer then do
      let (st1, err) ← run (if signed then driveSigned params mac raw.sh st0 (.recover st0.gen) else drive params raw.sh st0 (.recover st0.gen))
      if let some e := err then throw (IO.userError e)
      pure st1
    else pure st0
  let (r, es, v) ← readState raw.sh signed mac
  -- the signature must match the chain: a journal rewritten or cut back is refused (fails closed, in the library's `sigGate`)
  match LungSpec.JournalOpen.sigNote (← IO.getEnv "LUNG_REQUIRE_SIG").isSome es.size (v.bind fun | .unsigned => none | .signed i t => some (i, t)) with
  | .ok note => note.forM IO.eprintln
  | .error err => throw (IO.userError err)
  let _ := r
  pure ({ raw, st := ← IO.mkRef st, signed, mac }, es)

/-- The head and the number of records of a live writer. -/
def Journal.state (j : Journal) : IO (Digest × Nat) := do
  match (← j.st.get).mode with
  | .ready h c => pure (h, c)
  | _ => throw (IO.userError "journal: the writer is not live (an earlier write failed, or this journal was opened to read)")

def Journal.head (j : Journal) : IO String := do
  pure (String.fromUTF8! (← j.state).1.toByteArray)

def Journal.count (j : Journal) : IO Nat := do pure (← j.state).2

/-- Append a record durably and advance the head (and the signature, when the head is signed). Returns when the library has made the record, and its signature, durable. -/
def Journal.append (j : Journal) (e : Entry) : IO Unit := do
  let some b := entryOf e | throw (IO.userError "journal: a record's body holds a newline")
  let (_, c) ← j.state
  let st ← j.st.get
  let (st', err) ← run (if j.signed then driveSigned params j.mac j.raw.sh st (.append st.gen b) else drive params j.raw.sh st (.append st.gen b))
  j.st.set st'
  if let some m := err then throw (IO.userError m)
  unless (match st'.mode with | .ready _ n => n == c + 1 | _ => false) do
    throw (IO.userError "journal: the record was not appended")

/-- Give up the writer's place (a process that ends does it by dying). -/
def Journal.release (j : Journal) : IO Unit := j.raw.release

/-- `verify-journal`: the entries, and the signature's verdict as the index it was signed at and the records after it (`none`: unsigned). Never run on a live run's journal. -/
def inspect (path : String) : IO (Array Entry × Option (Nat × Nat)) := do
  let raw := fileLog path
  let hasSig ← System.FilePath.pathExists (Lung.Sign.sigPath path)
  let key ← if hasSig then Lung.Sign.loadKey else pure ""
  let (_, es, v) ← readState raw.sh true (macReal (asciiOf key))
  pure (es, v.bind fun | .unsigned => none | .signed i t => some (i, t))

/-! ## The conformance suite: what every backend must pass -/

/-- `mk` opens a fresh, empty instance of a backend and returns a function that reopens the same storage. -/
def conformance (name : String) (mk : IO (LogBackend × IO LogBackend)) (quiet : Bool := false) : IO Bool := do
  let (b, reopen) ← mk
  let mut ok := true
  let check (what : String) (c : Bool) : IO Bool := do
    unless c || quiet do IO.eprintln s!"[journal conformance] {name}: FAILED: {what}"
    pure c
  ok := (← check "an empty log reads empty" ((← b.lines) == 0)) && ok
  ok := (← check "the backend fences writers" b.fenced) && ok
  let (j, _) ← Journal.open b
  let evs : List SEvent := [.deliver .owner ⟨1, .ref 3 10⟩, .llmReply (.ref 4 5) 9 [⟨0, 1, 5⟩] false, .toolDone ⟨0, .ok 2⟩ 6 2, .gateDone false 8 3, .cancel]
  for e in evs do j.append (.ev e)
  j.append (.put 7 "text with \"quotes\" and a newline\n and unicode é")
  let h1 ← j.head
  ok := (← check "append: lines come back in order, none lost or added" ((← b.lines) == evs.length + 1)) && ok
  -- one live writer: a second opener is refused while the first holds the journal, and admitted once it lets go
  let second ← (Journal.open (← reopen)).toBaseIO
  ok := (← check "a second live writer is refused" (match second with | .error _ => true | .ok _ => false)) && ok
  j.release
  -- durability: reopening the same storage yields the same records and the same head
  let (j2, es) ← Journal.open (← reopen)
  ok := (← check "durable: a reopened journal holds every acknowledged record" (es.size == evs.length + 1)) && ok
  ok := (← check "the head is a function of the log (reopen gives the same head)" ((← j2.head) == h1)) && ok
  ok := (← check "the codec round-trips the events" (es.toList.take evs.length |>.zip evs |>.all fun (a, e) => match a with | .ev x _ => (SEvent.toJson x).compress == (SEvent.toJson e).compress | _ => false)) && ok
  ok := (← check "the text record round-trips" (match es[evs.length]? with | some (.put 7 t) => t == "text with \"quotes\" and a newline\n and unicode é" | _ => false)) && ok
  -- the head binds the prefix: one more record changes it
  j2.append (.ev (.tick 1))
  ok := (← check "the head changes with every record" ((← j2.head) != h1)) && ok
  j2.release
  -- a torn tail is dropped, never half-read
  if let some tear := b.tear then
    tear
    let (j3, es3) ← Journal.open (← reopen)
    j3.release
    ok := (← check "a torn tail is dropped, the acknowledged records survive" (es3.size == evs.length + 2)) && ok
  -- tampering fails closed
  if let some corrupt := b.corrupt then
    corrupt 1
    let r ← (Journal.open (← reopen)).toBaseIO
    if let .ok (j4, _) := r then j4.release
    ok := (← check "an altered record breaks the chain (fails closed)" (match r with | .error _ => true | .ok _ => false)) && ok
  pure ok

def selfTest : IO UInt32 := do
  let mem ← conformance "memory" do
    let store ← IO.mkRef ByteArray.empty
    let held ← IO.mkRef false
    pure (memLog store (some held), pure (memLog store (some held)))
  let file ← conformance "file" do
    let p := s!"{(← IO.getEnv "TMPDIR").getD "/tmp"}/lung-conformance-lib-{← IO.monoNanosNow}.journal"
    IO.FS.writeFile p ""
    let b ← fileLogFenced p
    pure (b, fileLogFenced p)
  -- the suite can fail: a backend that silently loses the third record, one that forgets on reopen, and one that lets two writers in
  let lossy ← conformance "lossy" (quiet := true) do
    let store ← IO.mkRef ByteArray.empty
    let held ← IO.mkRef false
    let m := memLog store (some held)
    let b := { m with sh := { m.sh with write := fun bs => do
      if (← ExceptT.lift (countLines <$> store.get)) == 2 then pure () else m.sh.write bs } }
    pure (b, pure b)
  let nodur ← conformance "forgetful" (quiet := true) do
    let store ← IO.mkRef ByteArray.empty
    let fresh ← IO.mkRef ByteArray.empty
    let held ← IO.mkRef false
    pure (memLog store (some held), pure (memLog fresh (some held)))        -- a reopen that does not find what was acknowledged
  let unfenced ← conformance "unfenced" (quiet := true) do
    let store ← IO.mkRef ByteArray.empty
    pure (memLog store, pure (memLog store))
  if lossy || nodur || unfenced then IO.eprintln "journal conformance: the suite accepted a broken backend (it cannot fail)"; return 1
  if mem && file then IO.println "journal conformance (library): memory and file backends keep the LogPort contract (order, durability, one live writer, head binding, torn tail, tamper): ok"; return 0
  else return 1

end Lung.JnlLib
