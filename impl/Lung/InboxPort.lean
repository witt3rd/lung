import Lung.Inbox
import LungSpec.InboxFiles
/-! # The inbox as a port (decision 0007 section 11; the consumer's side is `LungSpec.System.intake`)

The contract: **at least once**. An item stays in the listing until it is acknowledged; sending an id that is already there, or
already acknowledged, changes nothing (idempotent by correlation id, `Delivery.deliver_idempotent`); the listing is in id order.
Exactly-once is the consumer's job, and it is proved (`intake_idempotent`): the interpreter records the id in the journal record of the
event and acknowledges only after that record is durable.

Implementations: a directory (`LungSpec.InboxFiles.ioDirBackend`: `ID.msg`, acknowledged items moved to `done/`) and memory
(`LungSpec.InboxFiles.ioMemBackend`). A queue service, a chat channel or an HTTP door is another instance of `Backend`.
`Lung.InboxPortCheck.conformance` is the suite every backend must pass. -/
namespace Lung.InboxPort

abbrev Item := LungSpec.InboxFiles.Item

abbrev Backend := LungSpec.InboxFiles.Backend

abbrev Backend.name : Backend → String := LungSpec.InboxFiles.BackendM.name
abbrev Backend.list : Backend → IO (Array Item) := LungSpec.InboxFiles.BackendM.list
abbrev Backend.ack : Backend → String → IO Unit := LungSpec.InboxFiles.BackendM.ack
abbrev Backend.send : Backend → String → String → IO Bool := LungSpec.InboxFiles.BackendM.send

abbrev memBackend : IO.Ref (Array Item) → IO.Ref (Array Item) → Backend :=
  LungSpec.InboxFiles.ioMemBackend

abbrev dirBackend : System.FilePath → Backend :=
  LungSpec.InboxFiles.ioDirBackend

end Lung.InboxPort
