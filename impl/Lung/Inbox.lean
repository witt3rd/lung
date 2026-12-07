import LungSpec.InboxFiles
/-! A member's inbox: how a parent steers a running child (rung-fleet props 5.1).

A steer is a **durable item in the target's inbox, read at the target's next boundary**, never a keystroke into a running
process. The inbox is a directory; each item is a file named by its correlation id. Delivery is idempotent by that id
(`Delivery.deliver_idempotent`): sending an id that is already there, or already consumed (`done/`), changes nothing. The
child's driver drains it at each model-reply boundary and hands the items to the agent as steers (buffered, delivered at the
next turn boundary, never lost: `pending_kept`). Orchestration lives in `LungSpec.InboxFiles`; here we bind `IO.FS`. -/
namespace Lung.Inbox
open LungSpec.InboxFiles

/-- Send `text` under correlation id `cid`. Returns whether it was newly queued. -/
abbrev send : System.FilePath → String → String → IO Bool := ioSend

/-- The entries of a directory, by file name: `readDir` is the filesystem's order, never to be relied on (scripts/lint-determinism.sh). -/
abbrev sortedEntries : System.FilePath → IO (Array IO.FS.DirEntry) := ioSortedEntries

/-- Take every pending item, oldest name first, moving each to `done/` so it is delivered once. -/
abbrev drain : System.FilePath → IO (Array String) := ioDrain

/-- How many items were ever sent (pending or done): the next sequence number (`LungSpec.InboxFiles.count` of the names in both directories). -/
abbrev count : System.FilePath → IO Nat := ioCount

end Lung.Inbox
