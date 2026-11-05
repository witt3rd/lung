/-! # The inbox directory's file names: which are items, what an item is called and how many were ever sent, as functions (glue F2b)

A member's inbox is a directory of files named by correlation id (`ID.msg`), acknowledged items moved to `done/`, and a send is written under a hidden temporary name and renamed (`.ID.tmp` then `ID.msg`: it
appears whole or not at all). `Lung.Inbox.count` and `InboxPort.dirBackend` decided, in I/O code, which of the names in a directory are items (a `.msg` file that is not hidden), what id an item has and what
file an id is. Here each is a function. The handler lists a directory, reads and renames files and says what it is given.

* **An item is a `.msg` file that is not hidden** (`isItem_msg`, `isItem_hidden`): a hidden name is never an item, and the temporary file of a send in flight (`tmpFile`) is hidden (the check suite pins it), so a half-written message is never listed or taken.
* **How many were ever sent is how many `.msg` names the directory and `done/` hold** (`count_append`, `count_nil`, `count_cons`): pending and acknowledged items are each counted once, hidden ones included
  (they are the sequence number's, never a delivery's).

What is **not** proved: that the directory lists what is in it, that a rename is atomic (the filesystem's). `impl/Lung/InboxFilesCheck.lean` pins every function against the handler code it replaced. -/
namespace LungSpec.InboxFiles

/-- The file of an item, by its correlation id. -/
def itemFile (id : String) : String := s!"{id}.msg"

/-- The file a send is written to before it is renamed. -/
def tmpFile (id : String) : String := s!".{id}.tmp"

/-- Is a name in the inbox directory a message file (hidden or not)? -/
def isMsg (name : String) : Bool := name.endsWith ".msg"

/-- Is it a pending item: a message file that is not hidden. -/
def isItem (name : String) : Bool := name.endsWith ".msg" && !name.startsWith "."

/-- The id of an item file: its name without `.msg`. -/
def itemId (name : String) : String := (name.dropEnd 4).toString

/-- How many message files a listing holds. -/
def count (names : List String) : Nat := (names.filter isMsg).length

theorem isItem_msg (n : String) (h : isItem n = true) : isMsg n = true := by
  simp only [isItem, isMsg, Bool.and_eq_true] at *
  exact h.1

theorem isItem_hidden (n : String) (h : n.startsWith "." = true) : isItem n = false := by simp [isItem, h]

theorem count_nil : count [] = 0 := rfl

theorem count_cons (n : String) (ns : List String) : count (n :: ns) = count ns + if isMsg n then 1 else 0 := by
  unfold count
  by_cases h : isMsg n = true <;> simp [h]

theorem count_append (a b : List String) : count (a ++ b) = count a + count b := by
  simp [count, List.filter_append]

end LungSpec.InboxFiles
