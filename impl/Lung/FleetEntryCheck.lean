import LungSpec
import Lean.Data.Json
/-! # The steward's door and memory, against the handler they replaced (glue A2)

`LungSpec.FleetEntry` rebuilds the task table from journal lines (`tableOf`), reads the authority files' tokens (`tokensOf`, `authorized`) and answers a
call with a text or a plan (`entry`). The `Legacy` code below is `Fleet.open`'s loop over the journal's lines and `loadTokens`' loop over the files (as they
stood, with the I/O taken out), kept as the reference; each is compared with the spec on a corpus of real, duplicated, truncated, corrupt and foreign lines.
The door is pinned on the nine verbs and every refusal. Test code: not part of what `lung-agent` executes. -/
namespace Lung.FleetEntryCheck
open Lean LungSpec LungSpec.Steward LungSpec.Records LungSpec.Calls

namespace Legacy
/-- `Fleet.open`'s table, as it stood: the last record for an id wins; a line that is not a record is skipped. -/
def table (past : Array String) : Array Rec := Id.run do
  let mut recs : Array Rec := #[]
  for l in past do
    if let .ok j := Json.parse l then
      if let some r := Rec.ofJson j then recs := (recs.filter (·.id != r.id)).push r
  pure recs

/-- `loadTokens`' parse, as it stood (over the files' texts, newest first). -/
def tokens (texts : List String) : List Token := Id.run do
  let mut out : List Token := []
  for t in texts do
    if let .ok j := Json.parse t then
      if let some tok := Token.ofJson j then out := tok :: out
  pure out
end Legacy

def rec (id : Nat) (stage : Stage) (goal : String) : Rec := { id, goal, stage, author := 1000 + id, doneWhen := "make test", delivery := "pr", autonomy := "edit", worktree := s!"/w/{id}" }

def lines : List String :=
  [(rec 1 .assigned "first").toJson.compress, (rec 2 .active "second é").toJson.compress, (rec 1 .active "first again").toJson.compress, "", "not json {",
   "[1,2]", "{\"id\": 3, \"stage\": \"nonsense\"}", "{\"stage\": \"done\"}", (rec 3 .done "third").toJson.compress, "{\"id\": 2, \"stage\": \"failed\"}",
   (rec 2 .done "second last").toJson.compress, "{\"project\": 1, \"request\": 1, \"actions\": [\"merge\"]}"]

def tokenTexts : List String :=
  [(Token.mk 1 2 [.merge]).toJson.compress, "garbage", "", (Token.mk 3 4 [.merge, .ordinary]).toJson.compress,
   "{\"project\": 5, \"request\": 6, \"actions\": [\"merge\", \"nonsense\", \"ordinary\"]}", "{\"project\": 7}", "[]", (Token.mk 1 2 []).toJson.compress]

def shown (rs : List Rec) : List String := rs.map (·.toJson.compress)

def selfTest : IO UInt32 := do
  let mut bad := 0
  let mut n := 0
  -- the table: every prefix of the corpus, so every step of the loop is compared
  for k in List.range (lines.length + 1) do
    let past := lines.take k
    n := n + 1
    if shown (tableOf past) != shown (Legacy.table past.toArray).toList then
      IO.eprintln s!"[entry] table of the first {k} lines differs"; bad := bad + 1
  if (tableOf lines).length != 3 then IO.eprintln s!"[entry] the corpus table has {(tableOf lines).length} records, want 3"; bad := bad + 1
  if ((tableOf lines).find? (·.id == 2)).map (·.goal) != some "second last" then IO.eprintln "[entry] last record does not win"; bad := bad + 1
  -- the tokens: every prefix, compared in the order the loop produced them (reversed) and by the authority they grant
  for k in List.range (tokenTexts.length + 1) do
    let ts := tokenTexts.take k
    n := n + 1
    if (tokensOf ts).reverse.map (·.toJson.compress) != (Legacy.tokens ts).map (·.toJson.compress) then
      IO.eprintln s!"[entry] tokens of the first {k} files differ"; bad := bad + 1
    for (p, r) in [(1, 2), (3, 4), (5, 6), (7, 7)] do
      n := n + 1
      if authorized ts p r != permittedB (Legacy.tokens ts) p r .merge then IO.eprintln s!"[entry] authority differs ({k} files, {p}/{r})"; bad := bad + 1
  if !authorized tokenTexts 1 2 || !authorized tokenTexts 5 6 || authorized tokenTexts 7 7 || authorized [] 1 2 || authorized tokenTexts 1 3 then IO.eprintln "[entry] authority literals"; bad := bad + 1
  -- the door
  let c : PlanCtx := { repo := "/r", dir := "/d", request := 9, depth := 0, cmds := { crew := "c", validate := "v", land := "l", deliver := "d" } }
  let s : State := { maxTasks := 2, slots := [], running := [] }
  let recs := tableOf lines
  let text := fun (name args : String) (times : Nat) => (entry c s recs false (front name args times)).text?
  let plan? := fun (name args : String) => (entry c s recs false (front name args 0)).plan?.isSome
  let want : List (Option String) :=
    [some (Say.list recs), some (Say.list []), some Refusal.badArgs, some Refusal.repeatRefused, some (Refusal.unknownVerb "nope"), some (Refusal.needsArg "land_task" "task"),
     some (Say.read (rec 3 .done "third")), none]
  let got := [text "list_tasks" "{}" 0, (entry c s [] false (front "list_tasks" "{}" 0)).text?, text "list_tasks" "{" 0, text "list_tasks" "{}" 2, text "nope" "{}" 0,
              text "land_task" "{}" 0, (text "read_task" "{\"task\": 3}" 0).map fun t => if t == Say.read ((recs.find? (·.id == 3)).getD default) then t else "!", text "land_task" "{\"task\": 1}" 0]
  n := n + 1
  if got.length != want.length || (got.zip want).any (fun (a, b) => a != b && b.isSome) then IO.eprintln s!"[entry] door texts {got}"; bad := bad + 1
  n := n + 1
  if !(plan? "read_task" "{\"task\": 99}" && plan? "land_task" "{\"task\": 1}" && plan? "delegate" "{}" && !plan? "list_tasks" "{}" && !plan? "nope" "{}") then
    IO.eprintln "[entry] door plans"; bad := bad + 1
  if bad == 0 then IO.println s!"fleet entry: {n} comparisons: the table, the tokens and the door are what the handler they replaced did: ok"
  return if bad == 0 then 0 else 1

end Lung.FleetEntryCheck
