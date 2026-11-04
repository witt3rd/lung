/-! A member's inbox: how a parent steers a running child (rung-fleet props 5.1).

A steer is a **durable item in the target's inbox, read at the target's next boundary**, never a keystroke into a running
process. The inbox is a directory; each item is a file named by its correlation id. Delivery is idempotent by that id
(`Delivery.deliver_idempotent`): sending an id that is already there, or already consumed (`done/`), changes nothing. The
child's driver drains it at each model-reply boundary and hands the items to the agent as steers (buffered, delivered at the
next turn boundary, never lost: `pending_kept`). Unverified glue: the file operations. -/
namespace Lung.Inbox

/-- Send `text` under correlation id `cid`. Returns whether it was newly queued. -/
def send (dir : System.FilePath) (cid text : String) : IO Bool := do
  IO.FS.createDirAll (dir / "done")
  let f := dir / s!"{cid}.msg"
  if (← f.pathExists) || (← (dir / "done" / s!"{cid}.msg").pathExists) then return false
  let tmp := dir / s!".{cid}.tmp"
  IO.FS.writeFile tmp text
  IO.FS.rename tmp f           -- appears whole or not at all
  return true

/-- The entries of a directory, by file name: `readDir` is the filesystem's order, never to be relied on (scripts/lint-determinism.sh). -/
def sortedEntries (dir : System.FilePath) : IO (Array IO.FS.DirEntry) := do
  pure ((← dir.readDir).qsort (·.fileName < ·.fileName))

/-- Take every pending item, oldest name first, moving each to `done/` so it is delivered once. -/
def drain (dir : System.FilePath) : IO (Array String) := do
  unless ← dir.pathExists do return #[]
  let entries := (← sortedEntries dir).filter fun e => e.fileName.endsWith ".msg" && !e.fileName.startsWith "."
  let mut out := #[]
  for e in entries do
    out := out.push (← IO.FS.readFile e.path)
    IO.FS.createDirAll (dir / "done")
    IO.FS.rename e.path (dir / "done" / e.fileName)
  pure out

/-- How many items were ever sent (pending or done): the next sequence number. -/
def count (dir : System.FilePath) : IO Nat := do
  let mut n := 0
  for d in [dir, dir / "done"] do
    if ← d.pathExists then
      for e in (← d.readDir) do
        if e.fileName.endsWith ".msg" then n := n + 1
  pure n

end Lung.Inbox
