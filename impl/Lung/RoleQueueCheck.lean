import LungSpec
/-! # A member's queue journal and the numbers a role reads, as `Roles.lean` decided them before the spec did (`LungSpec.RoleQueue`)

The theorems say only the queue's records are kept, a record is written redacted and a number is a decimal or nothing. They do not say the order and the redaction are those of `openQueue`,
`ofKind` and `crashAfter` as they stood. This suite writes the old code out (`old*`: the oracle) and compares the spec with it over journals of every shape. Test code: not part of what
`lung-agent` executes. -/
namespace Lung.RoleQueueCheck
open LungSpec LungSpec.RoleQueue

/-- `openQueue`'s record filter as it was. -/
def oldRecords (entries : Array Entry) : Array (String × String) :=
  entries.filterMap fun | .record k j => some (k, j) | _ => none

/-- What `openQueue`'s appender wrote as it was. -/
def oldAppend (kind j : String) : Entry := .record kind (LungSpec.Policy.redactText j)

/-- `ofKind` as it was. -/
def oldOfKind (all : Array (String × String)) (kind : String) : Array String := all.filterMap fun (k, j) => if k == kind then some j else none

/-- `crashAfter` as it was, over the variable's value. -/
def oldCrash (v : Option String) : Option Nat := v.bind String.toNat?

def sameEntry (a b : Entry) : Bool :=
  match a, b with
  | .record k j, .record k' j' => k == k' && j == j'
  | _, _ => false

def selfTest : IO UInt32 := do
  let mut bad := 0
  let mut n := 0
  let fail (s : String) : IO Unit := IO.eprintln s!"[role queue] {s}"
  let journals : List (Array Entry) :=
    [ #[], #[.record "task" "{\"id\":1}"], #[.header "h", .record "task" "a", .put 3 "x", .record "item" "b", .record "task" "c"],
      #[.put 1 "p", .header "meta"], #[.record "away" "on", .record "away" "off", .record "task" ""] ]
  for jn in journals do
    n := n + 1
    if records jn != oldRecords jn then fail s!"records over {jn.size} entries: differs"; bad := bad + 1
    for kind in ["task", "item", "away", "other", ""] do
      n := n + 1
      if ofKind (records jn) kind != oldOfKind (oldRecords jn) kind then fail s!"ofKind {kind}: differs"; bad := bad + 1
  for (k, j) in [("task", "plain"), ("item", "token sk-abcdefghijklmnopqrstuvwxyz0123456789 here"), ("away", ""), ("task", "ghp_abcdefghijklmnopqrstuvwxyz0123456789ABCD")] do
    n := n + 1
    if !sameEntry (recordEntry k j) (oldAppend k j) then fail s!"append {k}: differs"; bad := bad + 1
  for v in [none, some "", some "0", some "5", some "12x", some "-1", some " 3", some "99999999999999999999999"] do
    n := n + 1
    if parseNat v != oldCrash v then fail s!"crash {v}: differs"; bad := bad + 1
  if bad == 0 then IO.println s!"role queue: the records kept, a record's redaction and a number read match the code they replaced on {n} cases: ok"
  return if bad == 0 then 0 else 1

end Lung.RoleQueueCheck
