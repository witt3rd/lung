import Lung.Inbox
/-! # The inbox as a port (decision 0007 section 11; the consumer's side is `LungSpec.System.intake`)

The contract: **at least once**. An item stays in the listing until it is acknowledged; sending an id that is already there, or
already acknowledged, changes nothing (idempotent by correlation id, `Delivery.deliver_idempotent`); the listing is in id order.
Exactly-once is the consumer's job, and it is proved (`intake_idempotent`): the interpreter records the id in the journal record of the
event and acknowledges only after that record is durable.

Implementations: a directory (the layout `Lung.Inbox` already uses: `ID.msg`, acknowledged items moved to `done/`) and memory. A
queue service, a chat channel or an HTTP door is another instance of `Backend`. `Lung.InboxPortCheck.conformance` is the suite every backend must pass. -/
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

end Lung.InboxPort
