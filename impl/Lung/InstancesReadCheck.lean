import LeanJson.Compat
import LungSpec
/-! # Reading the instance index and answering `stop`, as `Instances.lean` decided it before the spec did (`LungSpec.InstancesRead`)

The theorems say only the index's files are read, an entry is what a file says, and a stop is a refusal or an inbox. They do not say the files chosen, their order and the words are those of
`entries` and `stop` as they stood. This suite writes the old choosing out (`old*`: the oracle, over the names and texts the reads returned) and compares the spec with it. Test code: not part
of what `lung-agent` executes. -/
namespace Lung.InstancesReadCheck
open LeanJson.Compat LungSpec.Instances LungSpec.InstancesRead

/-- `entries` as it was, over the (name, text) of every file listed: the index's files, parsed, the ones that say what an entry says. -/
def oldEntries (files : List (String × String)) : List Instance := Id.run do
  let mut out := []
  for (name, text) in files do
    if isIndexFile name then
      if let .ok j := Json.parse text then
        if let some i := Instance.ofJson j then out := out ++ [i]
  pure out

/-- `stop`'s answer as it was: the refusal's words or the inbox. -/
def oldStop (rows : List (Instance × Bool)) (id : String) : Except String String :=
  match stopVerdict rows id with
  | .refuse msg => .error msg
  | .send ib => .ok ib

def inst (id : String) (ib : String := "") : Instance := { id, role := "solo", journal := s!"/j/{id}", inbox := if ib.isEmpty then s!"/j/{id}.inbox" else ib, started := 7 }

def files : List (List (String × String)) :=
  let good (id : String) := (id ++ ".json", (inst id).toJson.compress)
  [ [], [good "a-1"], [good "a-1", good "b-2"], [good "b-2", good "a-1"],
    [("a-1.retired", ""), good "a-1", ("lock", "x"), ("a-1.json.bak", (inst "z").toJson.compress)],
    [("x.json", "not json"), good "a-1", ("y.json", "{}"), ("z.json", "[1,2]"), ("w.json", "{\"id\":\"w\"}")],
    [("x.json", ""), ("json", (inst "q").toJson.compress), (".json", (inst "dot").toJson.compress)],
    [good "a-1", good "a-1"] ]

def showE : Except String String → String
  | .ok s => "ok " ++ s
  | .error s => "error " ++ s

def sameI (a b : Instance) : Bool := a.id == b.id && a.role == b.role && a.journal == b.journal && a.inbox == b.inbox && a.started == b.started

def selfTest : IO UInt32 := do
  let mut bad := 0
  let mut n := 0
  let fail (s : String) : IO Unit := IO.eprintln s!"[instances read] {s}"
  for fs in files do
    n := n + 1
    let old := oldEntries fs
    let names := indexFiles (fs.map (·.1))
    -- the handler reads each file the spec names, by name, in the order named: here, the first file of that name
    let texts := names.map fun nm => ((fs.find? (·.1 == nm)).map (·.2)).getD ""
    let new := readEntries texts
    -- two files of one name are not a directory's: only compare the shape where names are distinct
    if (fs.map (·.1)).Nodup && !(old.length == new.length && (old.zip new).all fun (a, b) => sameI a b) then fail s!"entries over {fs.length} files: differs"; bad := bad + 1
  let rows : List (Instance × Bool) := [(inst "a", true), (inst "b", false), (inst "c" "/elsewhere/c.inbox", true)]
  for r in [[], rows, rows.reverse, [(inst "a", false)], [(inst "a", true), (inst "a", false)]] do for id in ["a", "b", "c", "nope", ""] do
    n := n + 1
    if showE (stopPlan r id) != showE (oldStop r id) then fail s!"stop {id}: differs"; bad := bad + 1
  if (match stopPlan rows "b" with | .error m => m != "b is not running" | .ok _ => true) || (match stopPlan rows "nope" with | .error m => m != "no instance nope" | .ok _ => true) then
    fail "a refusal's words changed"; bad := bad + 1
  if (stopPlan rows "c").toOption != some "/elsewhere/c.inbox" then fail "a stop goes to the instance's own inbox"; bad := bad + 1
  if bad == 0 then IO.println s!"instances read: the index's files, the entries they say and a stop's answer match the code they replaced on {n} cases: ok"
  return if bad == 0 then 0 else 1

end Lung.InstancesReadCheck
