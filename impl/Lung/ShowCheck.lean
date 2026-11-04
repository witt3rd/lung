import LungSpec
/-! # What the chief shows when asked to list or read, byte for byte (decision 0007: the listings moved into the spec)

`LungSpec.ChiefShow` decides what `list_asks`, `list_items` and `read_item` print; the theorems there say no ask or item is hidden or invented, an entry says
where its ask stands, a held item shows its key and a read shows everything the chief knows. They do not say the words are the words the model has always read
(decision 0002). This suite pins them: every string below was produced by the code of `Chief.call` before the move (copied expressions run by a script, not
retyped) over the same records, and is compared with the spec's. Test code: not part of what `lung-agent` executes. -/
namespace Lung.ShowCheck
open LungSpec LungSpec.Records LungSpec.ChiefShow

def wild : String := "q\"uote \\ back\n\ttab é 日本 end"
def long : String := String.ofList (List.replicate 75 'x') ++ "é日"

def mk (n : Nat) (st : Stage) (t : String) (k : Nat := 0) (ht : String := "") (rep : String := "") (v : String := "") : Item :=
  { issue := n, title := t, intent := "i" ++ toString n, doneWhen := "d" ++ toString n, stage := st, holdKey := k, holdText := ht, report := rep, verdict := v }

def items : List Item := [mk 1 .assigned "t1", mk 2 .active "t2" (rep := "r\nr2"), mk 3 .held "held one" 4 "Which?\n\nOptions: a", mk 4 .done long 2 "dec" "rep" "VERDICT: PASS",
  mk 5 .failed wild, mk 6 .retired "", mk 123456789012 .stalled "big"]

def asks : List AskLine := [⟨1, "ask1", "in1", "dw1"⟩, ⟨3, wild, wild, wild⟩, ⟨9, "new", "", ""⟩, ⟨123456789012, "big", "x", "y"⟩, ⟨6, "", "", ""⟩]

def readGolden : List String := [
  "#1 t1 (assigned)\nIntent: i1\nDone when: d1\nverdict: \nsteward report:\n",
  "#2 t2 (active)\nIntent: i2\nDone when: d2\nverdict: \nsteward report:\nr\nr2",
  "#3 held one (held)\nIntent: i3\nDone when: d3\nverdict: \nsteward report:\n\nheld decision (key 4):\nWhich?\n\nOptions: a",
  "#4 xxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxé日 (done)\nIntent: i4\nDone when: d4\nverdict: VERDICT: PASS\nsteward report:\nrep\nheld decision (key 2):\ndec",
  "#5 q\"uote \\ back\n\u0009tab é 日本 end (failed)\nIntent: i5\nDone when: d5\nverdict: \nsteward report:\n",
  "#6  (retired)\nIntent: i6\nDone when: d6\nverdict: \nsteward report:\n",
  "#123456789012 big (stalled)\nIntent: i123456789012\nDone when: d123456789012\nverdict: \nsteward report:\n"]

def selfTest : IO UInt32 := do
  let mut bad := 0
  let chk (what got want : String) (bad : Nat) : IO Nat := do
    if got != want then IO.eprintln s!"[show] {what}: wanted {want}, got {got}"; return bad + 1
    return bad
  bad ← chk "no asks" (listAsks [] items) "(the ledger has no open asks)" bad
  bad ← chk "asks" (listAsks asks items) "#1 [assigned] ask1\n   Intent: in1\n   Done when: dw1\n#3 [held] q\"uote \\ back\n\u0009tab é 日本 end\n   Intent: q\"uote \\ back\n\u0009tab é 日本 end\n   Done when: q\"uote \\ back\n\u0009tab é 日本 end\n#9 [not taken] new\n   Intent: \n   Done when: \n#123456789012 [stalled] big\n   Intent: x\n   Done when: y\n#6 [retired] \n   Intent: \n   Done when: " bad
  bad ← chk "an ask, no record" (listAsks [⟨9, "only new", "i", "d"⟩] []) "#9 [not taken] only new\n   Intent: i\n   Done when: d" bad
  bad ← chk "one ask" (listAsks [⟨1, "a", "b", "c"⟩] items) "#1 [assigned] a\n   Intent: b\n   Done when: c" bad
  bad ← chk "no items" (listItems []) "(the record is empty)" bad
  bad ← chk "items" (listItems items) "#1 assigned t1\n#2 active t2\n#3 held held one  (held: key 4)\n#4 done xxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxx\n#5 failed q\"uote \\ back\n\u0009tab é 日本 end\n#6 retired \n#123456789012 stalled big" bad
  bad ← chk "one held item" (listItems [mk 9 .held "only" 77]) "#9 held only  (held: key 77)" bad
  for (i, want) in items.zip readGolden do
    bad ← chk s!"read {i.issue}" (readItem i) want bad
  if bad == 0 then IO.println s!"show: {5 + 3 + items.length} listings and readings render byte for byte as before: ok"
  return if bad == 0 then 0 else 1

end Lung.ShowCheck
