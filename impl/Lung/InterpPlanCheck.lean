import LungSpec
import Lung.Limits
/-! # The interpreter's decisions, as the handlers made them before the spec decided (`LungSpec.InterpPlan`, `LungSpec.LogFile`)

The theorems say what is admitted is `intake`, a verdict is a pass iff it is `none`, a call is paired by its id, and so on. They do not say the words and the cases are
those of `Interp.poll`, `runGate`, `runCall` and `Jnl.fileLog` before. This suite writes the old code out as it stood (the oracle) and compares it with the spec's over
every case that matters: listings with repeats, recorded ids, stop ids and empty text; every verdict and every store answer; every outcome of a call; files with and
without a torn tail; headers that are and are not limits. Test code: not part of what `lung-agent` executes. -/
namespace Lung.InterpPlanCheck
open Lean LungSpec LungSpec.System LungSpec.InterpPlan

/-- An event as its JSON line (the machine's events have no `BEq`; the codec is injective: `sevent_roundtrip`). -/
def ev (e : SEvent) : String := (SEvent.toJson e).compress
def evs (l : List (SEvent × Option String)) : List (String × Option String) := l.map fun (e, s) => (ev e, s)

/-- `Interp.poll` as it was: acknowledge the recorded, `intake` over `pollItem`, find the text, note, log, and (when stored) the event. -/
def oldPoll (cap : Nat) (seen : List String) (items : List (String × String)) (store : Nat → Payload) : List String × List (SEvent × Option String) × List String := Id.run do
  let mut acks := []
  for it in items do
    if seen.contains it.1 then acks := acks ++ [it.1]
  let fresh := intake seen (items.map fun it => pollItem it.1)
  let mut out : List (SEvent × Option String) := []
  let mut k := 0
  for m in fresh do
    let some it := items.find? (·.1 == m.id) | continue
    let _text := itemNote m.kind it.2
    let _line := s!"[{itemLabel m.kind}] {it.1}: {it.2.take 100}"
    match store k with
    | .ref h n => out := out ++ [(inboxEvent cap m h n, some m.id)]
    | .failure _ => pure ()
    k := k + 1
  pure (acks, out, fresh.map (·.id) ++ seen)

def newPoll (cap : Nat) (seen : List String) (items : List (String × String)) (store : Nat → Payload) : List String × List (SEvent × Option String) × List String := Id.run do
  let mut out : List (SEvent × Option String) := []
  let mut k := 0
  for a in admits seen items do
    out := out ++ (pollEvent cap a (store k)).toList
    k := k + 1
  pure (ackIds seen (items.map (·.1)), out, seenAfter seen items)

/-- The old gate's event and line for a verdict and the store's answer. -/
def oldGate (v : Option String) (st : Payload) : String × SEvent :=
  match v with
  | none => ("[gate] passed", .gateDone true 0 0)
  | some msg => (s!"[gate] refused: {msg.take 100}", match st with | .ref h n => .gateDone false h n | .failure _ => .gateDone false 0 0)

def oldCall (c : ToolCall) (ran : Bool) (st : Payload) : SEvent :=
  match st with
  | .ref h n => .toolDone ⟨c.id, if ran then .ok n else .failed⟩ h n
  | .failure _ => .toolDone ⟨c.id, .failed⟩ 0 0

def oldLines (s : String) : List String := (s.splitOn "\n").dropLast
def oldCut (s : String) : Option Nat :=
  let tail := ((s.splitOn "\n").getLast?).getD ""
  if tail.utf8ByteSize > 0 then some (s.utf8ByteSize - tail.utf8ByteSize) else none
def oldCorrupt (s : String) (i : Nat) : String :=
  let ls := (s.splitOn "\n").toArray
  "\n".intercalate (ls.set! i (ls[i]! ++ "x")).toList

def selfTest : IO UInt32 := do
  let mut bad := 0
  let mut n := 0
  let fail (m : String) : IO Unit := IO.eprintln s!"[interp plan] {m}"
  -- the inbox: listings with repeats, recorded ids, stops, pumped messages, empty text; every store answer
  let listings : List (List (String × String)) :=
    [[], [("a", "x")], [("a", "x"), ("a", "y")], [("stop-1", "why"), ("a", "x")], [("pump-1-2", "from a member"), ("stop-9", ""), ("b", "é\n")],
     [("a", "1"), ("b", "2"), ("a", "3"), ("c", "4"), ("b", "5")], [("a", String.ofList (List.replicate 150 'z'))]]
  let seens : List (List String) := [[], ["a"], ["a", "b", "c"], ["stop-1"], ["zz"]]
  let stores : List (Nat → Payload) := [fun k => .ref (k + 1) 5, fun _ => .failure .oversized, fun k => if k % 2 == 0 then .ref k 3 else .failure .oversized]
  for cap in [0, 4, 100] do
    for seen in seens do
      for items in listings do
        for st in stores do
          n := n + 1
          if (let (a, o, s) := oldPoll cap seen items st; (a, evs o, s)) != (let (a, o, s) := newPoll cap seen items st; (a, evs o, s)) then fail s!"poll {repr seen} {repr items}"; bad := bad + 1
          -- the note and the log line, per admitted item
          let fresh := intake seen (items.map fun it => pollItem it.1)
          let notes := fresh.filterMap fun m => (items.find? (·.1 == m.id)).map fun it => (itemNote m.kind it.2, s!"[{itemLabel m.kind}] {it.1}: {it.2.take 100}")
          if notes != (admits seen items).map fun a => (a.note, a.log) then fail s!"poll words {repr seen} {repr items}"; bad := bad + 1
  -- the gate: every verdict and store answer
  for v in [none, some "no", some "", some (String.ofList (List.replicate 130 'q'))] do
    for st in [Payload.ref 3 9, .failure .oversized, .ref 0 0] do
      n := n + 1
      let p := gatePlan v
      if (let (l, e) := oldGate v st; (l, ev e)) != (p.say, ev (gateDone v (p.store.map fun _ => st))) then fail s!"gate {repr v}"; bad := bad + 1
  if (gatePlan (some "m")).store != some "m" || (gatePlan none).store != none then fail "gate stores"; bad := bad + 1
  if gateCommand "make test" != s!"sh({repr "make test"}, timeout=900)" then fail "gate command"; bad := bad + 1
  if noJail != (false, "[no jail to run the verify command in]") then fail "no jail"; bad := bad + 1
  for s in ["", " M a\n", "\n", "  \t\n", "?? x"] do
    if changedOf s != !(s.trimAscii.isEmpty) then fail s!"changed {repr s}"; bad := bad + 1
  if changedOf "" || changedOf " \n" || !changedOf " M a\n" then fail "changed values"; bad := bad + 1
  if replyText #["zero", "one"] (.ref 1 3) != "one" || replyText #["zero"] (.failure .quota) != "" then fail "reply text"; bad := bad + 1
  -- a call
  for c in [(⟨0, 1, 5⟩ : ToolCall), ⟨7, 3, 0⟩] do
    for ran in [false, true] do
      for st in [Payload.ref 4 6, .failure .oversized] do
        n := n + 1
        if ev (oldCall c ran st) != ev (callDone c ran st) then fail s!"call {c.id}"; bad := bad + 1
  if callLine "python" 3 42 != "[core] python call 3 -> 42 chars" then fail "call line"; bad := bad + 1
  if toolSlot 1 != 0 || toolSlot 4 != 3 then fail "tool slot"; bad := bad + 1
  -- the file: texts with and without a tail
  for s in ["", "a\n", "a\nb\n", "a\nb", "a\n\n", "\n", "{\"k\":1}\n{\"k\":\"ti", "é\nü", "é\nü\n"] do
    n := n + 1
    if LogFile.completeLines s != oldLines s then fail s!"lines {repr s}"; bad := bad + 1
    if LogFile.tornAt s != oldCut s then fail s!"cut {repr s}"; bad := bad + 1
    if LogFile.corrupt s 0 != oldCorrupt s 0 then fail s!"corrupt {repr s}"; bad := bad + 1
  if LogFile.tornAt "a\nb" != some 2 || LogFile.tornAt "a\nb\n" != none || LogFile.tornAt "" != none || LogFile.completeLines "a\nb" != ["a"] then fail "file values"; bad := bad + 1
  if LogFile.corrupt "l0\nl1\n" 1 != "l0\nl1x\n" then fail "corrupt value"; bad := bad + 1
  if LogFile.tearText != "{\"k\":\"ev\",\"e\":{\"k\":\"ti" then fail "tear text"; bad := bad + 1
  -- the header: limits, not JSON, JSON that is not limits
  let good := (Lung.Limits.toJson {}).compress
  let ofCompat := fun j => Lung.Limits.ofJson (LungSpec.JsonBridge.toLean j)
  for hj in [good, "not json", "{}", "[1]", ""] do
    n := n + 1
    let old := (Json.parse hj).toOption.bind Lung.Limits.ofJson
    let new := limitsOfHeader ofCompat hj
    if (old.map fun l => (Lung.Limits.toJson l).compress) != (new.map fun l => (Lung.Limits.toJson l).compress) then fail s!"header {repr hj}"; bad := bad + 1
  if (limitsOfHeader ofCompat good).isNone || (limitsOfHeader ofCompat "not json").isSome then fail "header values"; bad := bad + 1
  if bad == 0 then IO.println s!"interp plans (poll, gate, call, file, header): {n} cases, byte-identical to the old handlers"
  pure bad.toUInt32

end Lung.InterpPlanCheck
