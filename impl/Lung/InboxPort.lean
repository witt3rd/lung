import Lung.Inbox
/-! # The inbox as a port (decision 0007 section 11; the consumer's side is `LungSpec.System.intake`)

The contract: **at least once**. An item stays in the listing until it is acknowledged; sending an id that is already there, or
already acknowledged, changes nothing (idempotent by correlation id, `Delivery.deliver_idempotent`); the listing is in id order.
Exactly-once is the consumer's job, and it is proved (`intake_idempotent`): the interpreter records the id in the journal record of the
event and acknowledges only after that record is durable.

Implementations: a directory (the layout `Lung.Inbox` already uses: `ID.msg`, acknowledged items moved to `done/`) and memory. A
queue service, a chat channel or an HTTP door is another instance of `Backend`. `Lung.InboxPortCheck.conformance` is the suite every backend must pass. -/
namespace Lung.InboxPort

abbrev Item := LungSpec.InboxFiles.Item

structure Backend where
  name : String
  list : IO (Array Item)                 -- pending items, in id order; an item stays until acknowledged
  ack  : String → IO Unit               -- idempotent
  send : String → String → IO Bool      -- queue under an id; false when the id was ever sent

def memBackend (pending done : IO.Ref (Array Item)) : Backend where
  name := "memory"
  list := LungSpec.InboxFiles.memListM pending.get
  ack id := LungSpec.InboxFiles.memAckM pending.get pending.set done.modify id
  send id text := LungSpec.InboxFiles.memSendM pending.get done.get pending.modify id text

def dirBackend (dir : System.FilePath) : Backend where
  name := "directory"
  list := LungSpec.InboxFiles.dirListM (·.pathExists) Lung.Inbox.sortedEntries IO.FS.readFile dir
  ack id := LungSpec.InboxFiles.dirAckM (·.pathExists) IO.FS.createDirAll IO.FS.rename dir id
  send id text := Lung.Inbox.send dir id text

end Lung.InboxPort
