import LungSpec
/-! # The inbox directory's names as the handler judged them before the spec did (`LungSpec.InboxFiles`)

The theorems say a hidden name is never an item and that the count is additive. They do not say the suffix, the prefix and the id are those of `Inbox` and `InboxPort.dirBackend` before. This suite writes the old
code out as it stood (`old*`: the oracle) and compares the spec over the names a directory holds. Test code: not part of what `lung-agent` executes. -/
namespace Lung.InboxFilesCheck
open LungSpec.InboxFiles

def oldIsItem (n : String) : Bool := n.endsWith ".msg" && !n.startsWith "."
def oldId (n : String) : String := (n.dropEnd 4).toString
def oldCount (names : List String) : Nat := names.foldl (fun c e => if e.endsWith ".msg" then c + 1 else c) 0

def names : List String :=
  ["a.msg", "b.msg", ".c.msg", ".c.tmp", "done", "x.txt", "msg", ".msg", "1-2.msg", "stop-123.msg", "a.msg.tmp", "a.MSG", "", "é.msg", "..msg", "dir.msg.d", ".hidden", "m.msg~"]

def selfTest : IO UInt32 := do
  let mut bad := 0
  let chk (what : String) (c : Bool) : IO Nat := do
    unless c do IO.eprintln s!"[inbox files check] FAILED: {what}"
    pure (if c then 0 else 1)
  for n in names do
    bad := bad + (← chk s!"isItem {repr n}" (isItem n == oldIsItem n))
    bad := bad + (← chk s!"itemId {repr n}" (itemId n == oldId n))
  bad := bad + (← chk "count" (count names == oldCount names && count [] == 0 && count (names ++ names) == 2 * oldCount names))
  for id in ["a", "1-2", "stop-1", "é", "x.y", ""] do
    bad := bad + (← chk s!"the file of {repr id}" (itemFile id == s!"{id}.msg" && itemId (itemFile id) == id && isMsg (itemFile id)))
    bad := bad + (← chk s!"the temporary file of {repr id} is never an item" (tmpFile id == s!".{id}.tmp" && !isItem (tmpFile id) && !isMsg (tmpFile id)))
  if bad == 0 then IO.println s!"inbox files check: the spec names items, ids and the count of {names.length} directory entries exactly as the handler did: ok"; return 0
  else return 1

end Lung.InboxFilesCheck
