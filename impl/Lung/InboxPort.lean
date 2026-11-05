import Lung.Inbox
/-! # The inbox as a port (decision 0007 section 11; the consumer's side is `LungSpec.System.intake`)

The contract: **at least once**. An item stays in the listing until it is acknowledged; sending an id that is already there, or
already acknowledged, changes nothing (idempotent by correlation id, `Delivery.deliver_idempotent`); the listing is in id order.
Exactly-once is the consumer's job, and it is proved (`intake_idempotent`): the interpreter records the id in the journal record of the
event and acknowledges only after that record is durable.

Implementations: a directory (the layout `Lung.Inbox` already uses: `ID.msg`, acknowledged items moved to `done/`) and memory. A
queue service, a chat channel or an HTTP door is another instance of `Backend`. `conformance` is the suite every backend must pass. -/
namespace Lung.InboxPort

structure Item where
  id   : String
  text : String

structure Backend where
  name : String
  list : IO (Array Item)                 -- pending items, in id order; an item stays until acknowledged
  ack  : String → IO Unit               -- idempotent
  send : String → String → IO Bool      -- queue under an id; false when the id was ever sent

def memBackend (pending done : IO.Ref (Array Item)) : Backend where
  name := "memory"
  list := do pure ((← pending.get).qsort (·.id < ·.id))
  ack id := do
    let p ← pending.get
    match p.find? (·.id == id) with
    | some it => pending.set (p.filter (·.id != id)); done.modify (·.push it)
    | none => pure ()
  send id text := do
    if (← pending.get).any (·.id == id) || (← done.get).any (·.id == id) then return false
    pending.modify (·.push ⟨id, text⟩); return true

def dirBackend (dir : System.FilePath) : Backend where
  name := "directory"
  list := do
    unless ← dir.pathExists do return #[]
    let entries := (← Lung.Inbox.sortedEntries dir).filter fun e => LungSpec.InboxFiles.isItem e.fileName
    entries.mapM fun e => do pure ⟨LungSpec.InboxFiles.itemId e.fileName, ← IO.FS.readFile e.path⟩
  ack id := do
    let f := dir / LungSpec.InboxFiles.itemFile id
    if ← f.pathExists then
      IO.FS.createDirAll (dir / "done")
      IO.FS.rename f (dir / "done" / LungSpec.InboxFiles.itemFile id)
  send id text := Lung.Inbox.send dir id text

def conformance (name : String) (mk : IO (Backend × IO Backend)) (quiet : Bool := false) : IO Bool := do
  let (b, reopen) ← mk
  let mut ok := true
  let check (what : String) (c : Bool) : IO Bool := do
    unless c || quiet do IO.eprintln s!"[inbox conformance] {name}: FAILED: {what}"
    pure c
  ok := (← check "an empty inbox lists nothing" ((← b.list).size == 0)) && ok
  let n1 ← b.send "b" "second"; let n2 ← b.send "a" "first"; let n3 ← b.send "a" "again"
  ok := (← check "send is idempotent by id (the repeat is not queued)" (n1 && n2 && !n3)) && ok
  let l1 ← b.list
  ok := (← check "the listing is in id order, one item per id" (l1.map (·.id) == #["a", "b"])) && ok
  ok := (← check "the first text for an id is kept" (l1[0]?.map (·.text) == some "first")) && ok
  let l2 ← b.list
  ok := (← check "at least once: listing does not consume" (l2.size == 2)) && ok
  ok := (← check "durable: a reopened inbox lists the same items" ((← (← reopen).list).size == 2)) && ok
  b.ack "a"; b.ack "a"
  ok := (← check "ack removes the item, and is idempotent" ((← b.list).map (·.id) == #["b"])) && ok
  let n4 ← b.send "a" "after ack"
  ok := (← check "an acknowledged id is never queued again" (!n4 && (← b.list).size == 1)) && ok
  pure ok

def selfTest : IO UInt32 := do
  let mem ← conformance "memory" do
    let p ← IO.mkRef #[]; let d ← IO.mkRef #[]
    pure (memBackend p d, pure (memBackend p d))
  let dir ← conformance "directory" do
    let p : System.FilePath := s!"{(← IO.getEnv "TMPDIR").getD "/tmp"}/lung-inbox-conformance-{← IO.monoNanosNow}"
    IO.FS.createDirAll p
    pure (dirBackend p, pure (dirBackend p))
  -- the suite can fail: a listing that consumes (at most once), and an inbox that requeues an acknowledged id
  let consuming ← conformance "consuming" (quiet := true) do
    let p ← IO.mkRef #[]; let d ← IO.mkRef #[]
    let b := memBackend p d
    let b' := { b with list := do let l ← b.list; p.set #[]; pure l }
    pure (b', pure b')
  let requeue ← conformance "requeueing" (quiet := true) do
    let p ← IO.mkRef #[]; let d ← IO.mkRef #[]
    let b := memBackend p d
    let b' := { b with send := fun id text => do
      if (← p.get).any (·.id == id) then return false
      p.modify (·.push ⟨id, text⟩); return true }
    pure (b', pure b')
  if consuming || requeue then IO.eprintln "inbox conformance: the suite accepted a broken backend (it cannot fail)"; return 1
  if mem && dir then IO.println "inbox conformance: memory and directory backends keep the contract (idempotent send, id order, at least once, ack, durable): ok"; return 0
  else return 1

end Lung.InboxPort
