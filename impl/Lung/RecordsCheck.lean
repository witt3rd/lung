import LungSpec
/-! # The fleet's records, byte for byte (decision 0007: the codec moved into the spec)

`LungSpec.Records` decides how a task record, an ask record and an authority token are written and read back, and proves the round trips. It
does not prove that the bytes are the bytes the binary has always written (journals on disk, and the prompt cache, depend on them) or that a
legacy line reads as it always did. This suite pins both: every record below is encoded through the spec and compared with the string the
handler's own `toJson` produced before the move (generated from that code, not retyped), and every line a journal may hand a decoder (legacy
writers, drifted ones, other kinds of record) is decoded through the spec and re-encoded, compared with what the handler did before. The one
deliberate difference is the defect the move closes: a record whose `stage` names no stage read back as a task at `spawned`; it is refused now,
so those lines expect `none`. Test code: not part of what `lung-agent` executes. -/
namespace Lung.RecordsCheck
open Lean LungSpec LungSpec.Records

def wild : String := "q\"uote \\ back\nnew\ttab é ü 日本 \u0001 end"

def recs : List Rec := [
  { id := 1, goal := "g", doneWhen := "d", delivery := "branch", autonomy := "edit", stage := .spawned, author := 0 },
  { id := 2, goal := "g2", doneWhen := "d2", delivery := "pr", autonomy := "read_only", stage := .assigned, author := 5, worktree := "/w/2" },
  { id := 3, goal := wild, doneWhen := wild, delivery := "none", autonomy := "edit_and_commit", stage := .active, author := 7, worktree := "/w", crewDone := true, report := wild },
  { id := 4, goal := "g", doneWhen := "d", delivery := "branch", autonomy := "edit", stage := .held, author := 7, report := "r", verdict := "VERDICT: PASS" },
  { id := 5, goal := "g", doneWhen := "d", delivery := "branch", autonomy := "edit", stage := .stalled, author := 7, crewDone := true },
  { id := 6, goal := "g", doneWhen := "d", delivery := "pr", autonomy := "edit", stage := .done, author := 9, verdict := "VERDICT: PASS", pr := "https://github.com/x/y/pull/3" },
  { id := 7, goal := "g", doneWhen := "d", delivery := "branch", autonomy := "edit", stage := .failed, author := 9, verdict := "VERDICT: FAIL\nwhy" },
  { id := 8, goal := "", doneWhen := "", delivery := "", autonomy := "", stage := .retired, author := 9, pr := "p" },
  { id := 123456789012, goal := "g", doneWhen := "d", delivery := "", autonomy := "", stage := .done, author := 98765432101 },
  default ]

def items : List Item := [
  { issue := 1, title := "t", intent := "i", doneWhen := "d", stage := .spawned },
  { issue := 2, title := "t2", intent := "i2", doneWhen := "d2", stage := .assigned, steward := 4 },
  { issue := 3, title := wild, intent := wild, doneWhen := wild, stage := .active, steward := 4, report := wild, restarts := 2, ref := "agent/x" },
  { issue := 4, title := "t", intent := "i", doneWhen := "d", stage := .held, steward := 4, holdKey := 3, holdText := wild },
  { issue := 5, title := "t", intent := "i", doneWhen := "d", stage := .stalled, steward := 4, restarts := 1 },
  { issue := 6, title := "t", intent := "i", doneWhen := "d", stage := .done, steward := 4, verdict := "VERDICT: PASS", ref := "agent/x", pr := "https://github.com/x/y/pull/9" },
  { issue := 7, title := "t", intent := "i", doneWhen := "d", stage := .failed, steward := 4, verdict := "VERDICT: FAIL" },
  { issue := 8, title := "", intent := "", doneWhen := "", stage := .retired, steward := 4, holdKey := 2, pr := "p" },
  { issue := 99999999999, title := "t", intent := "i", doneWhen := "d", stage := .done, steward := 12345678901, holdKey := 77777777777 } ]

/-- Lines the journal may hand a decoder: legacy writers, drifted ones, and other kinds of record. -/
def recLines : List String := [
  "{\"id\":3,\"stage\":\"active\"}",
  "{\"id\":1,\"stage\":\"done\",\"goal\":5,\"crew_done\":\"yes\",\"author\":\"x\",\"extra\":[1,2],\"pr\":null}",
  "{\"id\":1.5,\"stage\":\"done\"}",
  "{\"id\":-2,\"stage\":\"done\"}",
  "{\"stage\":\"done\"}",
  "{\"id\":\"3\",\"stage\":\"done\"}",
  "{\"away\":true}",
  "[1,2]",
  "{\"id\":4,\"stage\":\"frozen\",\"goal\":\"g\"}",
  "{\"id\":4,\"stage\":\"Active\"}",
  "{\"id\":4,\"stage\":\"\"}",
  "{\"id\":4}",
  "{\"id\":4,\"stage\":7}" ]

def itemLines : List String := [
  "{\"issue\":3,\"stage\":\"held\"}",
  "{\"issue\":1,\"stage\":\"done\",\"title\":5,\"restarts\":\"x\",\"extra\":{},\"hold_key\":2}",
  "{\"title\":\"t\",\"stage\":\"done\"}",
  "{\"away\":true}",
  "{\"issue\":4,\"stage\":\"frozen\",\"title\":\"t\"}",
  "{\"issue\":4,\"title\":\"t\"}",
  "{\"issue\":4,\"stage\":null}" ]

def tokenFiles : List String := [
  "{\"project\":11,\"request\":12,\"actions\":[\"merge\"]}",
  "{\"project\":11,\"request\":12,\"actions\":[\"security\",\"merge\",\"discard\",\"irreversible\"]}",
  "{\"project\":0,\"request\":0,\"actions\":[]}",
  "{\"project\":1,\"request\":2,\"actions\":[\"merge\",\"bogus\",\"ordinary\",7,\"merge\"]}",
  "{\"project\":1,\"request\":2}",
  "{\"project\":1,\"request\":2,\"actions\":\"merge\"}",
  "{\"project\":1,\"actions\":[\"merge\"]}",
  "{\"request\":2,\"actions\":[\"merge\"]}",
  "{\"project\":\"1\",\"request\":2,\"actions\":[\"merge\"]}",
  "not json",
  "[]" ]

def actNames : List String := ["merge", "discard", "irreversible", "security", "ordinary", "", "Merge", "merge ", "bogus"]

def tokens : List Token := [⟨11, 12, [.merge]⟩, ⟨11, 12, [.securitySensitive, .merge, .discard, .irreversible]⟩, ⟨0, 0, []⟩, ⟨123456789012, 5, [.merge, .merge]⟩]

def recGolden : List String := [
  "{\"author\":0,\"autonomy\":\"edit\",\"crew_done\":false,\"delivery\":\"branch\",\"done_when\":\"d\",\"goal\":\"g\",\"id\":1,\"pr\":\"\",\"report\":\"\",\"stage\":\"spawned\",\"verdict\":\"\",\"worktree\":\"\"}",
  "{\"author\":5,\"autonomy\":\"read_only\",\"crew_done\":false,\"delivery\":\"pr\",\"done_when\":\"d2\",\"goal\":\"g2\",\"id\":2,\"pr\":\"\",\"report\":\"\",\"stage\":\"assigned\",\"verdict\":\"\",\"worktree\":\"/w/2\"}",
  "{\"author\":7,\"autonomy\":\"edit_and_commit\",\"crew_done\":true,\"delivery\":\"none\",\"done_when\":\"q\\\"uote \\\\ back\\nnew\\u0009tab é ü 日本 \\u0001 end\",\"goal\":\"q\\\"uote \\\\ back\\nnew\\u0009tab é ü 日本 \\u0001 end\",\"id\":3,\"pr\":\"\",\"report\":\"q\\\"uote \\\\ back\\nnew\\u0009tab é ü 日本 \\u0001 end\",\"stage\":\"active\",\"verdict\":\"\",\"worktree\":\"/w\"}",
  "{\"author\":7,\"autonomy\":\"edit\",\"crew_done\":false,\"delivery\":\"branch\",\"done_when\":\"d\",\"goal\":\"g\",\"id\":4,\"pr\":\"\",\"report\":\"r\",\"stage\":\"held\",\"verdict\":\"VERDICT: PASS\",\"worktree\":\"\"}",
  "{\"author\":7,\"autonomy\":\"edit\",\"crew_done\":true,\"delivery\":\"branch\",\"done_when\":\"d\",\"goal\":\"g\",\"id\":5,\"pr\":\"\",\"report\":\"\",\"stage\":\"stalled\",\"verdict\":\"\",\"worktree\":\"\"}",
  "{\"author\":9,\"autonomy\":\"edit\",\"crew_done\":false,\"delivery\":\"pr\",\"done_when\":\"d\",\"goal\":\"g\",\"id\":6,\"pr\":\"https://github.com/x/y/pull/3\",\"report\":\"\",\"stage\":\"done\",\"verdict\":\"VERDICT: PASS\",\"worktree\":\"\"}",
  "{\"author\":9,\"autonomy\":\"edit\",\"crew_done\":false,\"delivery\":\"branch\",\"done_when\":\"d\",\"goal\":\"g\",\"id\":7,\"pr\":\"\",\"report\":\"\",\"stage\":\"failed\",\"verdict\":\"VERDICT: FAIL\\nwhy\",\"worktree\":\"\"}",
  "{\"author\":9,\"autonomy\":\"\",\"crew_done\":false,\"delivery\":\"\",\"done_when\":\"\",\"goal\":\"\",\"id\":8,\"pr\":\"p\",\"report\":\"\",\"stage\":\"retired\",\"verdict\":\"\",\"worktree\":\"\"}",
  "{\"author\":98765432101,\"autonomy\":\"\",\"crew_done\":false,\"delivery\":\"\",\"done_when\":\"d\",\"goal\":\"g\",\"id\":123456789012,\"pr\":\"\",\"report\":\"\",\"stage\":\"done\",\"verdict\":\"\",\"worktree\":\"\"}",
  "{\"author\":0,\"autonomy\":\"\",\"crew_done\":false,\"delivery\":\"\",\"done_when\":\"\",\"goal\":\"\",\"id\":0,\"pr\":\"\",\"report\":\"\",\"stage\":\"spawned\",\"verdict\":\"\",\"worktree\":\"\"}"]

def itemGolden : List String := [
  "{\"done_when\":\"d\",\"hold_key\":0,\"hold_text\":\"\",\"intent\":\"i\",\"issue\":1,\"pr\":\"\",\"ref\":\"\",\"report\":\"\",\"restarts\":0,\"stage\":\"spawned\",\"steward\":0,\"title\":\"t\",\"verdict\":\"\"}",
  "{\"done_when\":\"d2\",\"hold_key\":0,\"hold_text\":\"\",\"intent\":\"i2\",\"issue\":2,\"pr\":\"\",\"ref\":\"\",\"report\":\"\",\"restarts\":0,\"stage\":\"assigned\",\"steward\":4,\"title\":\"t2\",\"verdict\":\"\"}",
  "{\"done_when\":\"q\\\"uote \\\\ back\\nnew\\u0009tab é ü 日本 \\u0001 end\",\"hold_key\":0,\"hold_text\":\"\",\"intent\":\"q\\\"uote \\\\ back\\nnew\\u0009tab é ü 日本 \\u0001 end\",\"issue\":3,\"pr\":\"\",\"ref\":\"agent/x\",\"report\":\"q\\\"uote \\\\ back\\nnew\\u0009tab é ü 日本 \\u0001 end\",\"restarts\":2,\"stage\":\"active\",\"steward\":4,\"title\":\"q\\\"uote \\\\ back\\nnew\\u0009tab é ü 日本 \\u0001 end\",\"verdict\":\"\"}",
  "{\"done_when\":\"d\",\"hold_key\":3,\"hold_text\":\"q\\\"uote \\\\ back\\nnew\\u0009tab é ü 日本 \\u0001 end\",\"intent\":\"i\",\"issue\":4,\"pr\":\"\",\"ref\":\"\",\"report\":\"\",\"restarts\":0,\"stage\":\"held\",\"steward\":4,\"title\":\"t\",\"verdict\":\"\"}",
  "{\"done_when\":\"d\",\"hold_key\":0,\"hold_text\":\"\",\"intent\":\"i\",\"issue\":5,\"pr\":\"\",\"ref\":\"\",\"report\":\"\",\"restarts\":1,\"stage\":\"stalled\",\"steward\":4,\"title\":\"t\",\"verdict\":\"\"}",
  "{\"done_when\":\"d\",\"hold_key\":0,\"hold_text\":\"\",\"intent\":\"i\",\"issue\":6,\"pr\":\"https://github.com/x/y/pull/9\",\"ref\":\"agent/x\",\"report\":\"\",\"restarts\":0,\"stage\":\"done\",\"steward\":4,\"title\":\"t\",\"verdict\":\"VERDICT: PASS\"}",
  "{\"done_when\":\"d\",\"hold_key\":0,\"hold_text\":\"\",\"intent\":\"i\",\"issue\":7,\"pr\":\"\",\"ref\":\"\",\"report\":\"\",\"restarts\":0,\"stage\":\"failed\",\"steward\":4,\"title\":\"t\",\"verdict\":\"VERDICT: FAIL\"}",
  "{\"done_when\":\"\",\"hold_key\":2,\"hold_text\":\"\",\"intent\":\"\",\"issue\":8,\"pr\":\"p\",\"ref\":\"\",\"report\":\"\",\"restarts\":0,\"stage\":\"retired\",\"steward\":4,\"title\":\"\",\"verdict\":\"\"}",
  "{\"done_when\":\"d\",\"hold_key\":77777777777,\"hold_text\":\"\",\"intent\":\"i\",\"issue\":99999999999,\"pr\":\"\",\"ref\":\"\",\"report\":\"\",\"restarts\":0,\"stage\":\"done\",\"steward\":12345678901,\"title\":\"t\",\"verdict\":\"\"}"]

def recLineGolden : List String := [
  "{\"author\":0,\"autonomy\":\"\",\"crew_done\":false,\"delivery\":\"\",\"done_when\":\"\",\"goal\":\"\",\"id\":3,\"pr\":\"\",\"report\":\"\",\"stage\":\"active\",\"verdict\":\"\",\"worktree\":\"\"}",
  "{\"author\":0,\"autonomy\":\"\",\"crew_done\":false,\"delivery\":\"\",\"done_when\":\"\",\"goal\":\"\",\"id\":1,\"pr\":\"\",\"report\":\"\",\"stage\":\"done\",\"verdict\":\"\",\"worktree\":\"\"}",
  "none",
  "none",
  "none",
  "none",
  "none",
  "none",
  "none",
  "none",
  "none",
  "none",
  "none"]

def itemLineGolden : List String := [
  "{\"done_when\":\"\",\"hold_key\":0,\"hold_text\":\"\",\"intent\":\"\",\"issue\":3,\"pr\":\"\",\"ref\":\"\",\"report\":\"\",\"restarts\":0,\"stage\":\"held\",\"steward\":0,\"title\":\"\",\"verdict\":\"\"}",
  "{\"done_when\":\"\",\"hold_key\":2,\"hold_text\":\"\",\"intent\":\"\",\"issue\":1,\"pr\":\"\",\"ref\":\"\",\"report\":\"\",\"restarts\":0,\"stage\":\"done\",\"steward\":0,\"title\":\"\",\"verdict\":\"\"}",
  "none",
  "none",
  "none",
  "none",
  "none"]

def tokenGolden : List String := [
  "11 12 [merge]",
  "11 12 [security, merge, discard, irreversible]",
  "0 0 []",
  "1 2 [merge, merge]",
  "1 2 []",
  "1 2 []",
  "none",
  "none",
  "none",
  "none",
  "none"]

def tokenWriteGolden : List String := [
  "{\"actions\":[\"merge\"],\"project\":11,\"request\":12}",
  "{\"actions\":[\"security\",\"merge\",\"discard\",\"irreversible\"],\"project\":11,\"request\":12}",
  "{\"actions\":[],\"project\":0,\"request\":0}",
  "{\"actions\":[\"merge\",\"merge\"],\"project\":123456789012,\"request\":5}"]

def actGolden : List String := [
  "merge",
  "discard",
  "irreversible",
  "security",
  "none",
  "none",
  "none",
  "none",
  "none"]


def tokSum (t : Option Token) : String := match t with
  | none => "none" | some t => s!"{t.project} {t.request} {t.actions.map Cli.actName}"

def decLine {α : Type} (dec : Json → Option α) (enc : α → String) (l : String) : String :=
  match Json.parse l with
  | .ok j => (match dec j with | some r => enc r | none => "none")
  | _ => "none"

/-- Compare a column of results with its golden column; say which row differs. -/
def column (what : String) (got want : List String) : IO Nat := do
  let mut bad := 0
  if got.length != want.length then IO.eprintln s!"[records] {what}: {got.length} rows, golden has {want.length}"; bad := bad + 1
  for (i, g, w) in (List.range got.length).zip (got.zip want) |>.map fun (i, (g, w)) => (i, g, w) do
    if g != w then IO.eprintln s!"[records] {what} #{i}: wanted {w}, got {g}"; bad := bad + 1
  return bad

def selfTest : IO UInt32 := do
  let mut bad := 0
  bad := bad + (← column "Rec.toJson" (recs.map (·.toJson.compress)) recGolden)
  bad := bad + (← column "Item.toJson" (items.map (·.toJson.compress)) itemGolden)
  bad := bad + (← column "Rec.ofJson" (recLines.map (decLine Rec.ofJson (·.toJson.compress))) recLineGolden)
  bad := bad + (← column "Item.ofJson" (itemLines.map (decLine Item.ofJson (·.toJson.compress))) itemLineGolden)
  bad := bad + (← column "Token.ofJson" (tokenFiles.map fun l => match Json.parse l with | .ok j => tokSum (Token.ofJson j) | _ => "none") tokenGolden)
  bad := bad + (← column "Token.toJson" (tokens.map (·.toJson.compress)) tokenWriteGolden)
  bad := bad + (← column "Cli.actOfName" (actNames.map fun n => match Cli.actOfName n with | some a => Cli.actName a | none => "none") actGolden)
  -- what is written reads back (the golden strings themselves, through the decoder), field for field
  for g in recGolden do
    if decLine Rec.ofJson (·.toJson.compress) g != g then IO.eprintln s!"[records] a written task does not read back: {g}"; bad := bad + 1
  for g in itemGolden do
    if decLine Item.ofJson (·.toJson.compress) g != g then IO.eprintln s!"[records] a written ask does not read back: {g}"; bad := bad + 1
  -- the tables cover the cases (a short table checks nothing): every stage in a record and in an ask, every act the principal can grant in a token
  for s in Stage.all do
    if !(recs.any (·.stage == s)) || !(items.any (·.stage == s)) then IO.eprintln "[records] a stage is missing from the cases"; bad := bad + 1
  for a in [Act.merge, .discard, .irreversible, .securitySensitive] do
    if !(tokens.any (·.actions.contains a)) then IO.eprintln "[records] an act is missing from the cases"; bad := bad + 1
  if bad == 0 then
    IO.println s!"records: {recs.length} tasks, {items.length} asks, {tokens.length} tokens written and {recLines.length + itemLines.length + tokenFiles.length} legacy lines read byte for byte as before (unknown stage: refused): ok"
  return if bad == 0 then 0 else 1

end Lung.RecordsCheck
