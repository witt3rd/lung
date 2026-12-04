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
def send (dir : System.FilePath) (cid text : String) : IO Bool :=
  sendM IO.FS.createDirAll (·.pathExists) IO.FS.writeFile IO.FS.rename dir cid text

/-- The entries of a directory, by file name: `readDir` is the filesystem's order, never to be relied on (scripts/lint-determinism.sh). -/
def sortedEntries (dir : System.FilePath) : IO (Array IO.FS.DirEntry) :=
  sortedEntriesM (·.readDir) dir

/-- Take every pending item, oldest name first, moving each to `done/` so it is delivered once. -/
def drain (dir : System.FilePath) : IO (Array String) :=
  drainM (·.pathExists) sortedEntries IO.FS.readFile IO.FS.createDirAll IO.FS.rename dir

/-- How many items were ever sent (pending or done): the next sequence number (`LungSpec.InboxFiles.count` of the names in both directories). -/
def count (dir : System.FilePath) : IO Nat :=
  countM (·.pathExists) (·.readDir) dir

end Lung.Inbox
