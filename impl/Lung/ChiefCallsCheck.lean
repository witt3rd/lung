import LungSpec
import Lung.Chief
/-! # The chief's verbs as the model calls them, byte for byte (decision 0007: the table and the parse moved into the spec)

`LungSpec.ChiefCalls` is the one table of the chief's verbs, and `LungSpec.CallGuard.guard` admits a call by it. The theorems there say the schema is the
parser and a verb about an ask is refused without one; they do not say the tool list the model reads is the list it has always read (the prompt cache,
decision 0002, depends on those bytes) or that the refusals are the ones it has always met. This suite pins both: the tool list the handler builds from the
table is compared with the string `Chief.tools` produced before the move (generated from that code, not retyped), and every call below is run through the real
JSON reading (`Chief.argView`) and the spec's `parse`, against what `Chief.call` did before. The one deliberate difference: a name that is no verb but ends like
one (`foo_ask`) was refused for lacking `issue`, and is refused as an unknown verb now. Test code: not part of what `lung-agent` executes. -/
namespace Lung.ChiefCallsCheck
open Lean LungSpec LungSpec.ChiefCalls LungSpec.CallGuard

/-- The tool list as `Chief.tools` built it before the table moved. -/
def toolsGolden : String := "[{\"function\":{\"description\":\"List the open asks in the ledger, and which are already in your record.\",\"name\":\"list_asks\",\"parameters\":{\"properties\":{},\"required\":[],\"type\":\"object\"}},\"type\":\"function\"},{\"function\":{\"description\":\"Copy an ask into your own record (the queue). Refused if the ask lacks an Intent or a Done when: never guessed.\",\"name\":\"take_ask\",\"parameters\":{\"properties\":{\"issue\":{\"description\":\"Ask number\",\"type\":\"string\"}},\"required\":[\"issue\"],\"type\":\"object\"}},\"type\":\"function\"},{\"function\":{\"description\":\"Hand a taken ask to a steward (a separate agent one level down). Its report arrives as a message.\",\"name\":\"start_steward\",\"parameters\":{\"properties\":{\"issue\":{\"description\":\"Ask number\",\"type\":\"string\"}},\"required\":[\"issue\"],\"type\":\"object\"}},\"type\":\"function\"},{\"function\":{\"description\":\"Have a validator, who is not the steward, judge whether the ask's Done when is met. Only its PASS lets you close the ask. If the work is delivered on a branch and not yet landed, pass that branch as `ref` (the steward's report names it, e.g. agent/1-t1): the validator then judges that ref, not main.\",\"name\":\"verify_ask\",\"parameters\":{\"properties\":{\"issue\":{\"description\":\"Ask number\",\"type\":\"string\"},\"pr\":{\"description\":\"The pull request URL delivering it, from the steward's report; the ask closes only once it is MERGED\",\"type\":\"string\"},\"ref\":{\"description\":\"The branch holding the delivered work, from the steward's report; omit once it has landed on main\",\"type\":\"string\"}},\"required\":[\"issue\"],\"type\":\"object\"}},\"type\":\"function\"},{\"function\":{\"description\":\"Send a running steward a message it will read at its next turn boundary (a durable inbox item, not an interruption).\",\"name\":\"steer_steward\",\"parameters\":{\"properties\":{\"issue\":{\"description\":\"Ask number\",\"type\":\"string\"},\"message\":{\"description\":\"What it should do or change\",\"type\":\"string\"}},\"required\":[\"issue\",\"message\"],\"type\":\"object\"}},\"type\":\"function\"},{\"function\":{\"description\":\"Hold an ask for a decision only the principal can make. State it so it stands alone: lead with the evidence, give options and a recommendation.\",\"name\":\"ask_principal\",\"parameters\":{\"properties\":{\"issue\":{\"description\":\"Ask number\",\"type\":\"string\"},\"options\":{\"description\":\"The options\",\"type\":\"string\"},\"question\":{\"description\":\"The decision needed\",\"type\":\"string\"},\"recommendation\":{\"description\":\"What you recommend\",\"type\":\"string\"}},\"required\":[\"issue\",\"question\"],\"type\":\"object\"}},\"type\":\"function\"},{\"function\":{\"description\":\"Close a verified ask and note it on the ledger. Refused unless a validator passed it.\",\"name\":\"close_ask\",\"parameters\":{\"properties\":{\"issue\":{\"description\":\"Ask number\",\"type\":\"string\"}},\"required\":[\"issue\"],\"type\":\"object\"}},\"type\":\"function\"},{\"function\":{\"description\":\"List everything in your record with its stage.\",\"name\":\"list_items\",\"parameters\":{\"properties\":{},\"required\":[],\"type\":\"object\"}},\"type\":\"function\"},{\"function\":{\"description\":\"Show one item: intent, done-when, verdict, the steward's report and any held decision.\",\"name\":\"read_item\",\"parameters\":{\"properties\":{\"issue\":{\"description\":\"Ask number\",\"type\":\"string\"}},\"required\":[\"issue\"],\"type\":\"object\"}},\"type\":\"function\"}]"

def describe : Call → String
  | .listAsks => "list_asks" | .listItems => "list_items"
  | .take n => s!"take {n}" | .startSteward n => s!"start {n}" | .close n => s!"close {n}" | .read n => s!"read {n}"
  | .verify n r p => s!"verify {n} ref={r} pr={p}" | .steer n m => s!"steer {n} msg={m}"
  | .askPrincipal n q o r => s!"ask {n} q={q} o={o} r={r}"

/-- (verb, arguments as written, times the same call was already made, what the chief does) -/
def cases : List (String × String × Nat × String) := [
  ("list_asks", "{}", 0, "list_asks"), ("list_asks", "{}", 1, "list_asks"),
  ("list_asks", "{}", 2, "[refused: that exact call already ran twice and nothing has changed; wait for a message from a member, or answer]"),
  ("list_items", "{}", 2, "[refused: that exact call already ran twice and nothing has changed; wait for a message from a member, or answer]"),
  ("list_items", "{}", 9, "[refused: that exact call already ran twice and nothing has changed; wait for a message from a member, or answer]"),
  ("list_items", "{}", 1, "list_items"),
  ("read_item", "{\"issue\":3}", 2, "[refused: that exact call already ran twice and nothing has changed; wait for a message from a member, or answer]"),
  ("read_item", "{}", 2, "[refused: that exact call already ran twice and nothing has changed; wait for a message from a member, or answer]"),
  ("read_item", "{}", 0, "[tool error: read_item needs `issue`]"),
  ("read_item", "{\"issue\":3}", 1, "read 3"),
  ("take_ask", "{\"issue\":7}", 0, "take 7"), ("take_ask", "{\"issue\":\"7\"}", 0, "take 7"), ("take_ask", "{\"issue\":\" 7 \"}", 0, "take 7"),
  ("take_ask", "{\"issue\":0}", 0, "take 0"), ("take_ask", "{\"issue\":123456789012}", 0, "take 123456789012"),
  ("take_ask", "{\"issue\":7}", 5, "take 7"),
  ("take_ask", "{\"issue\":7.5}", 0, "[tool error: take_ask needs `issue`]"), ("take_ask", "{\"issue\":-1}", 0, "[tool error: take_ask needs `issue`]"),
  ("take_ask", "{\"issue\":\"x\"}", 0, "[tool error: take_ask needs `issue`]"), ("take_ask", "{\"issue\":true}", 0, "[tool error: take_ask needs `issue`]"),
  ("take_ask", "{\"issue\":null}", 0, "[tool error: take_ask needs `issue`]"), ("take_ask", "{\"issue\":[7]}", 0, "[tool error: take_ask needs `issue`]"),
  ("take_ask", "{}", 0, "[tool error: take_ask needs `issue`]"), ("take_ask", "[]", 0, "[tool error: take_ask needs `issue`]"),
  ("take_ask", "5", 0, "[tool error: take_ask needs `issue`]"), ("take_ask", "{\"Issue\":7}", 0, "[tool error: take_ask needs `issue`]"),
  ("take_ask", "not json", 0, "[tool error: the arguments are not valid JSON]"), ("take_ask", "", 0, "[tool error: the arguments are not valid JSON]"),
  ("take_ask", "{\"issue\":7", 3, "[tool error: the arguments are not valid JSON]"),
  ("start_steward", "{\"issue\":2}", 0, "start 2"), ("start_steward", "{}", 0, "[tool error: start_steward needs `issue`]"),
  ("verify_ask", "{\"issue\":2}", 0, "verify 2 ref= pr="), ("verify_ask", "{\"issue\":2,\"ref\":\"agent/x\",\"pr\":\"https://h/p/1\"}", 0, "verify 2 ref=agent/x pr=https://h/p/1"),
  ("verify_ask", "{\"issue\":2,\"ref\":5,\"pr\":null}", 0, "verify 2 ref= pr="), ("verify_ask", "{}", 0, "[tool error: verify_ask needs `issue`]"),
  ("steer_steward", "{\"issue\":2,\"message\":\"go\"}", 0, "steer 2 msg=go"), ("steer_steward", "{\"issue\":2}", 0, "steer 2 msg="),
  ("steer_steward", "{\"message\":\"go\"}", 0, "[tool error: steer_steward needs `issue`]"),
  ("ask_principal", "{\"issue\":2,\"question\":\"q?\",\"options\":\"a or b\",\"recommendation\":\"a\"}", 0, "ask 2 q=q? o=a or b r=a"),
  ("ask_principal", "{\"issue\":2}", 0, "ask 2 q= o= r="), ("ask_principal", "{\"question\":\"q\"}", 0, "[tool error: ask_principal needs `issue`]"),
  ("close_ask", "{\"issue\":2}", 0, "close 2"), ("close_ask", "{}", 0, "[tool error: close_ask needs `issue`]"),
  ("frob", "{}", 0, "[tool error: unknown verb frob]"), ("frob", "{}", 9, "[tool error: unknown verb frob]"), ("", "{}", 0, "[tool error: unknown verb ]"),
  ("List_Asks", "{}", 0, "[tool error: unknown verb List_Asks]"), ("list_asks ", "{}", 0, "[tool error: unknown verb list_asks ]"),
  ("start_stewardx", "{}", 0, "[tool error: unknown verb start_stewardx]"),
  -- the one change: a name that is no verb but ends like one was refused for lacking `issue`; now it is an unknown verb
  ("foo_ask", "{}", 0, "[tool error: unknown verb foo_ask]"), ("foo_steward", "{}", 0, "[tool error: unknown verb foo_steward]")]

def run (name args : String) (times : Nat) : String :=
  match parse name ((Json.parse args).toOption.map fun j k => Lung.Chief.argView j k) times with
  | .error r => r.text
  | .ok c => describe c

def selfTest : IO UInt32 := do
  let mut bad := 0
  if (Lung.Chief.tools).compress != toolsGolden then IO.eprintln "[chief calls] the tool list the model reads changed"; bad := bad + 1
  for (v, a, t, want) in cases do
    let got := run v a t
    if got != want then IO.eprintln s!"[chief calls] {v} {a} (seen {t}): wanted {want}, got {got}"; bad := bad + 1
  -- the table drives both: every verb the model is shown is built by the parser, and every verb about an ask needs `issue`
  for v in table do
    let full := run v.name "{\"issue\":1}" 0
    if full.startsWith "[" then IO.eprintln s!"[chief calls] {v.name} is in the table and the parser refuses it: {full}"; bad := bad + 1
    if v.required.contains "issue" && run v.name "{}" 0 != s!"[tool error: {v.name} needs `issue`]" then
      IO.eprintln s!"[chief calls] {v.name} requires issue and does not refuse its absence"; bad := bad + 1
  -- the verb the machine gets
  let w (ask : Option (String × String)) (landed := false) : World := { ask, landed }
  let vs : List (String × Chief.Verb × Chief.Verb) := []
  let _ := vs
  let t1 := (Call.take 7).verb (w none)
  let t2 := (Call.take 7).verb (w (some ("", "d")))
  let t3 := (Call.take 7).verb (w (some ("i", "")))
  let t4 := (Call.take 7).verb (w (some ("i", "d")))
  let flat : Chief.Verb → String
    | .take n l i d => s!"take {n} {l} {i} {d}" | .startSteward n => s!"start {n}" | .steer n m => s!"steer {n} {m}" | .verify n => s!"verify {n}"
    | .askPrincipal n q => s!"ask {n} {q}" | .close n l => s!"close {n} {l}" | .list => "list" | .read n => s!"read {n}"
  let got := [t1, t2, t3, t4, (Call.steer 3 "").verb (w none), (Call.steer 3 "x").verb (w none), (Call.askPrincipal 3 "" "o" "r").verb (w none),
    (Call.askPrincipal 3 "q" "" "").verb (w none), (Call.close 3).verb (w none true), (Call.close 3).verb (w none false), (Call.startSteward 3).verb (w none),
    (Call.verify 3 "r" "p").verb (w none), Call.listAsks.verb (w none), Call.listItems.verb (w none), (Call.read 3).verb (w none)].map flat
  let want := ["take 7 false false false", "take 7 true false true", "take 7 true true false", "take 7 true true true", "steer 3 false", "steer 3 true", "ask 3 false",
    "ask 3 true", "close 3 true", "close 3 false", "start 3", "verify 3", "list", "list", "read 3"]
  if got != want then IO.eprintln s!"[chief calls] the verb the machine gets: {got}"; bad := bad + 1
  if bad == 0 then IO.println s!"chief calls: the tool list ({toolsGolden.length} bytes), {cases.length} guarded calls and the verbs they stand for are what they were: ok"
  return if bad == 0 then 0 else 1

end Lung.ChiefCallsCheck
