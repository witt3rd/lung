import LungSpec
import Lean.Data.Json
/-! # The chief's door, memory and principal's channel, against the handler code they replaced (glue B4)

`LungSpec.ChiefEntry` reads a call's arguments (`argOf`), says which call it is (`callOf`) and which reads it needs (`reads`), chooses the steward command
(`stewardCmdOf`), rebuilds the queue from the journal (`queueOf`), decides whether a note is written (`noteIf`) and what the principal's channel changes
(`resolutions`). The `Legacy` code below is `argView`, `stewardCmd`, `Chief.open`'s loop, `Chief.notify` and `Chief.resolutions` as they stood (with the world
taken out: the files are texts, the processes a list), kept as the reference; each is compared with the spec on a corpus of real, duplicated, truncated, corrupt
and foreign lines and states. `resolutions` is compared by what it leaves behind: the messages, the journal's records, the queue, the key counter, the
presence and the notes. Test code: not part of what `lung-agent` executes. -/
namespace Lung.ChiefEntryCheck
open Lean LungSpec LungSpec.Records LungSpec.ChiefEntry

namespace Legacy
/-- `argView`, as it stood. -/
def argView (j : Json) (k : String) : CallGuard.ArgVal :=
  match (j.getObjVal? k).toOption with
  | some (.num n) => .num n.toString
  | some (.str s) => .str s
  | some _ => .other
  | none => .missing

/-- `stewardCmd`, as it stood (over the environment's value and the running binary's path). -/
def stewardCmd (env : Option String) (self : String) : String :=
  match env with
  | some c => c
  | none => if self.endsWith " (deleted)" then "/proc/self/exe" else self

/-- `Chief.open`'s queue, as it stood. -/
def queue (past : Array String) : Array Item × Nat := Id.run do
  let mut items : Array Item := #[]
  let mut nextKey := 1
  for l in past do
    if let .ok j := Json.parse l then
      if let some i := Item.ofJson j then
        items := (items.filter (·.issue != i.issue)).push i
        nextKey := max nextKey (i.holdKey + 1)
  pure (items, nextKey)

/-- The chief's mutable part, as the handler held it. -/
structure World where
  items   : IO.Ref (Array Item)
  nextKey : IO.Ref Nat
  away    : IO.Ref Bool
  log     : IO.Ref (Array String)   -- what was written: records, presence, notes

def World.save (w : World) (i : Item) : IO Unit := do
  w.items.modify fun a => (a.filter (·.issue != i.issue)).push i
  w.log.modify (·.push s!"save {i.toJson.compress}")

def World.state (w : World) (maxItems : Nat) (running : List (Nat × String)) : IO Chief.State := do
  pure (Projection.chiefState maxItems (← w.nextKey.get) (← w.items.get).toList running)

def World.sync (w : World) (st : Chief.State) : IO Unit := do
  w.nextKey.modify (max · st.nextKey)
  for i in Projection.chiefSync (← w.items.get).toList st do w.save i

def World.notify (w : World) (n : Notice) (issue : Nat) (text : String) : IO Unit := do
  if surfaced (← w.away.get) n then w.log.modify (·.push s!"note {issue} {text}")

/-- `Chief.resolutions`, as it stood (`awayFile` and `answer` stand for the files' contents). -/
def resolutions (w : World) (maxItems : Nat) (running : List (Nat × String)) (awayFile : Option String) (answer : Nat → Option String) (dirExists : Bool) : IO (Array String) := do
  let mut msgs := #[]
  if let some txt := awayFile then
    if let some want := ChiefSettle.awayChange (← w.away.get) txt then
      w.away.set want
      w.log.modify (·.push s!"away {ChiefSettle.awayRecord want}")
      msgs := msgs.push (ChiefSettle.awayWording want)
  if !dirExists then return msgs
  for i in (← w.items.get) do
    if ChiefSettle.awaiting i.stage i.holdKey then
      if let some raw := answer i.issue then
        let a := raw.trimAscii.toString
        w.sync (Chief.resolve (← w.state maxItems running) i.issue)
        if let some i' := (← w.items.get).find? (·.issue == i.issue) then w.save { i' with holdText := "" }
        w.notify .progress i.issue (ChiefSettle.resolvedNote i.holdKey a)
        msgs := msgs.push (ChiefSettle.resolvedMessage i.holdKey i.issue a)
  pure msgs
end Legacy

/-- What the handler does with a plan of the principal's channel (`Chief.resolutions`, over the same world). -/
def perform (w : Legacy.World) (p : Resolutions) : IO (Array String) := do
  if let some (b, rec) := p.away then
    w.away.set b
    w.log.modify (·.push s!"away {rec}")
  for s in p.steps do
    w.sync s.state
    if let some i := s.save then w.save i
    w.notify s.note.1 s.note.2.1 s.note.2.2
  pure p.messages.toArray

def item (issue : Nat) (stage : Stage) (key : Nat) : Item :=
  { issue, title := s!"t{issue}", intent := "I", doneWhen := "D", stage, holdKey := key, holdText := if key == 0 then "" else s!"q{issue}", steward := issue * 10 + 1, report := "r" }

def lines : List String :=
  [(item 1 .active 0).toJson.compress, (item 2 .held 3).toJson.compress, (item 1 .done 2).toJson.compress, "", "not json {", "[1,2]",
   "{\"issue\": 3, \"stage\": \"nonsense\"}", "{\"stage\": \"done\"}", (item 3 .held 9).toJson.compress, (item 3 .active 0).toJson.compress,
   (item 2 .done 3).toJson.compress, "{\"issue\": 4, \"stage\": \"held\", \"hold_key\": 12}"]

/-- A call, in full, as text. -/
def tag : ChiefCalls.Call → String
  | .listAsks => "list_asks" | .listItems => "list_items" | .take n => s!"take {n}" | .startSteward n => s!"start {n}" | .verify n r p => s!"verify {n} {r} {p}"
  | .steer n m => s!"steer {n} {m}" | .askPrincipal n q o r => s!"ask {n} {q} {o} {r}" | .close n => s!"close {n}" | .read n => s!"read {n}"

def shown (is : List Item) : List String := is.map (·.toJson.compress)

def selfTest : IO UInt32 := do
  let mut bad := 0
  let mut n := 0
  -- argument shapes
  let objs : List Json := [Json.mkObj [("issue", Json.num 7), ("s", Json.str "x"), ("b", Json.bool true), ("a", Json.arr #[]), ("z", Json.null), ("f", Json.num { mantissa := 15, exponent := 1 })],
                           Json.null, Json.arr #[Json.num 1], Json.str "q", Json.mkObj []]
  for o in objs do
    for k in ["issue", "s", "b", "a", "z", "f", "absent"] do
      n := n + 1
      let a := Legacy.argView o k
      let b := argOf o k
      let same := match a, b with
        | .num x, .num y | .str x, .str y => x == y
        | .other, .other | .missing, .missing => true
        | _, _ => false
      if !same then IO.eprintln s!"[chief entry] argument {k} of {o.compress} differs"; bad := bad + 1
  -- the call: arguments that are not JSON have none; the rest is the guard's
  for (name, args, times) in [("take_ask", "{\"issue\": 3}", 0), ("take_ask", "{\"issue\": \"3\"}", 0), ("take_ask", "{", 0), ("take_ask", "", 0), ("list_asks", "{}", 2),
                              ("read_item", "{\"issue\": 1}", 3), ("nope", "{}", 0), ("close_ask", "{}", 0), ("steer_steward", "{\"issue\": 1, \"message\": \"go\"}", 0)] do
    n := n + 1
    let old := ChiefCalls.parse name ((Json.parse args).toOption.map fun j k => Legacy.argView j k) times
    let new := callOf name args times
    let same := match old, new with
      | .ok a, .ok b => tag a == tag b
      | .error a, .error b => a.text == b.text
      | _, _ => false
    if !same then IO.eprintln s!"[chief entry] call {name} {args} differs"; bad := bad + 1
  -- the reads: the ledger for take and list_asks, `gh` for close only
  for (name, args, asks, landed) in [("take_ask", "{\"issue\": 3}", true, false), ("list_asks", "{}", true, false), ("close_ask", "{\"issue\": 3}", false, true),
                                     ("list_items", "{}", false, false), ("read_item", "{\"issue\": 3}", false, false), ("start_steward", "{\"issue\": 3}", false, false),
                                     ("verify_ask", "{\"issue\": 3}", false, false), ("steer_steward", "{\"issue\": 3, \"message\": \"m\"}", false, false),
                                     ("ask_principal", "{\"issue\": 3, \"question\": \"q\"}", false, false)] do
    n := n + 1
    match callOf name args 0 with
    | .ok c => if (reads c).asks != asks || (reads c).landed != landed then IO.eprintln s!"[chief entry] reads of {name} differ"; bad := bad + 1
    | .error _ => IO.eprintln s!"[chief entry] {name} does not parse"; bad := bad + 1
  -- the ask a call is about
  let lines0 : List ChiefShow.AskLine := [{ issue := 3, title := "T3", intent := "I3", doneWhen := "D3" }, { issue := 4, title := "T4", intent := "", doneWhen := "D4" }]
  n := n + 1
  if askOf (some 4) lines0 != some ("T4", "", "D4") || askOf (some 5) lines0 != none || askOf none lines0 != none then IO.eprintln "[chief entry] the ask a call is about"; bad := bad + 1
  -- the steward command
  for (e, s) in [(some "/bin/x", "/opt/lung"), (some "/bin/x", "/opt/lung (deleted)"), (none, "/opt/lung"), (none, "/opt/lung (deleted)"), (none, "/opt/(deleted)x")] do
    n := n + 1
    if stewardCmdOf e s != Legacy.stewardCmd e s then IO.eprintln s!"[chief entry] steward command of {s} differs"; bad := bad + 1
  if stewardCmdOf none "/opt/lung (deleted)" != "/proc/self/exe" || stewardCmdOf none "/opt/lung" != "/opt/lung" then IO.eprintln "[chief entry] steward command literals"; bad := bad + 1
  -- the queue: every prefix of the corpus
  for k in List.range (lines.length + 1) do
    let past := lines.take k
    n := n + 1
    let (oi, ok) := Legacy.queue past.toArray
    let q := queueOf past
    if shown q.items != shown oi.toList || q.nextKey != ok then IO.eprintln s!"[chief entry] queue of the first {k} lines differs"; bad := bad + 1
  if (queueOf lines).nextKey != 13 || (queueOf lines).items.length != 4 then IO.eprintln s!"[chief entry] queue literals: {(queueOf lines).nextKey} {(queueOf lines).items.length}"; bad := bad + 1
  -- the note
  for away in [false, true] do
    for nt in [Notice.decision, .review, .failure, .credential, .progress, .info] do
      n := n + 1
      if noteIf away nt 3 "t" != (if surfaced away nt then some (3, "t") else none) then IO.eprintln "[chief entry] note differs"; bad := bad + 1
  -- the principal's channel: every presence, with and without files, over a queue with held, done, active and unanswered asks
  let its := [item 1 .held 3, item 2 .done 4, item 3 .active 0, item 4 .held 5, item 5 .held 6, item 6 .active 7, item 7 .done 0]
  let running := [(3, "steward")]
  let answers : List (Nat × String) := [(1, "  go with A\n"), (2, "ok"), (3, "x"), (5, ""), (6, "late"), (7, "z")]
  for awayNow in [false, true] do
    for awayFile in [none, some "on", some "off", some " on \n", some "garbage"] do
      for as in [[], answers, [(5, "only")], [(1, "a"), (2, "b")]] do
        for dirExists in [true, false] do
          n := n + 1
          let mk : IO Legacy.World := do
            pure { items := ← IO.mkRef its.toArray, nextKey := ← IO.mkRef 8, away := ← IO.mkRef awayNow, log := ← IO.mkRef #[] }
          let w1 ← mk
          let w2 ← mk
          let m1 ← Legacy.resolutions w1 5 running awayFile (fun i => as.lookup i) dirExists
          let p := resolutions 5 8 its running awayNow awayFile (if dirExists then (wanted its).filterMap fun (i, _) => (as.lookup i).map (i, ·) else [])
          let m2 ← perform w2 p
          let s1 := (← w1.items.get).toList
          let s2 := (← w2.items.get).toList
          if m1 != m2 || shown s1 != shown s2 || (← w1.nextKey.get) != (← w2.nextKey.get) || (← w1.away.get) != (← w2.away.get) || (← w1.log.get) != (← w2.log.get) then
            IO.eprintln s!"[chief entry] channel differs (away {awayNow}, file {awayFile}, answers {as.length}, dir {dirExists}): {m1} / {m2}; {(← w1.log.get)} / {(← w2.log.get)}"; bad := bad + 1
  -- the corpus is not vacuous: every answer of the full corpus that awaits is carried out, the others are not
  n := n + 1
  let full := resolutions 5 8 its running false none ((wanted its).filterMap fun (i, _) => (answers.lookup i).map (i, ·))
  if full.steps.length != 3 || (full.steps.map (·.message)).any (·.isEmpty) then IO.eprintln s!"[chief entry] the full corpus carries out {full.steps.length} resolutions, want 3"; bad := bad + 1
  if bad == 0 then IO.println s!"chief entry: {n} comparisons: the arguments, the reads, the command, the queue, the note and the principal's channel are what the handler they replaced did: ok"
  return if bad == 0 then 0 else 1

end Lung.ChiefEntryCheck
