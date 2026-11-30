import LeanJson.Compat
import Lung.Interp
import Lung.Instances
/-! # Rebuild and the inbox kind, pinned against the code they replaced (decision 0007: the deciding code moved into the spec)

`LungSpec.rebuild` decides what a journal holds and `LungSpec.pollItem`/`itemNote`/`itemLabel` what an inbox item asks and what the agent reads. The
theorems (`rebuild_of_write`, `stop_prefix_iff_cancel`, ...) say they agree with the writer. They do not say they behave as the handler code behaved before
the move, and a replay of an old journal must not change by accident. This suite keeps a verbatim copy of the old code (`old*` below: test code, not part of
what `lung-agent` executes) and compares it with the live `Lung.Interp.rebuild` over EVERY journal of up to four records drawn from every kind of record
(good and bad headers, stored texts in order, gapped and repeated, events with and without an inbox id, queue records), and the inbox rules over every id shape. -/
namespace Lung.RebuildCheck
open LungSpec LungSpec.System LeanJson.Compat

/-- The handler's `rebuild` as it was before the move, verbatim. -/
def oldRebuild (entries : Array Lung.Jnl.Entry) : Except String (Lung.Limits × Array String × List SEvent × List String) := do
  let some (.header hj) := entries.find? (fun | .header _ => true | _ => false) | throw "journal has no header record"
  let some lim := (Json.parse hj).toOption.bind Lung.Limits.ofJson | throw "journal header is not a limits record"
  let mut store : Array String := #[]
  let mut evs : Array SEvent := #[]
  let mut srcs : List String := []
  for en in entries do
    match en with
    | .put h t => if h != store.size then throw s!"journal: store record {h} out of order" else store := store.push t
    | .ev x src =>
      evs := evs.push x
      if let some i := src then srcs := i :: srcs
    | .header _ => pure ()
    | .record _ _ => pure ()
  pure (lim, store, evs.toList, srcs)

/-- The inbox decisions as `Interp.poll` and `Instances.stop` made them, verbatim. -/
def oldNote (k : ItemKind) (text : String) : String := if k == .stop then s!"[stop requested: {text}]" else s!"[steer from your parent: {text}]"
def oldLabel (k : ItemKind) : String := if k == .stop then "stop" else "steer"
def oldPumpId (n : Nat) (h : UInt64) : String := s!"pump-{n}-{h}"

def render : Except String (Lung.Limits × Array String × List SEvent × List String) → String
  | .error m => s!"error: {m}"
  | .ok (lim, store, evs, srcs) => s!"{lim.toJson.compress}|{store.toList}|{evs.map fun e => (LungSpec.SEvent.toJson e).compress}|{srcs}"

def alphabet : List Lung.Jnl.Entry :=
  let good : Lung.Limits := { window := 4096, budget := 77 }
  [ .header good.toJson.compress, .header "not json", .header "{\"window\": 1}", .put 0 "a", .put 1 "b", .put 2 "c\n\"q\"",
    .ev .cancel none, .ev (.tick 5) (some "inbox-1"), .ev (.deliver .owner ⟨1, .ref 0 3⟩) (some "stop-9"), .record "task" "{}" ]

def sequences : Nat → List (List Lung.Jnl.Entry)
  | 0 => [[]]
  | n + 1 => [] :: ((sequences n).flatMap fun s => alphabet.map (· :: s))

def selfTest : IO UInt32 := do
  let cases := (sequences 4).length
  let mut bad : Nat := 0
  let mut total : Nat := 0
  let mut okCases : Nat := 0
  for s in sequences 4 do
    total := total + 1
    let a := render (oldRebuild s.toArray)
    let b := render (Lung.Interp.rebuild s.toArray)
    if (a.startsWith "error").not then okCases := okCases + 1
    if a != b then
      bad := bad + 1
      if bad ≤ 3 then IO.eprintln s!"[rebuild check] DIFFERS on {s.length} records:\n  old: {a}\n  new: {b}"
  -- the gate must be able to fail: the enumeration holds both accepted and refused journals
  let degenerate := okCases == 0 || okCases == total || cases == 0
  if degenerate then IO.eprintln s!"[rebuild check] FAILED: the enumeration is degenerate ({okCases}/{total} accepted)"
  let ids := ["", "stop", "stop-", "stop-1", "stop-1700000000", "Stop-1", "xstop-1", " stop-1", "pump-5-12", "steer-1", "s", "inbox-1", "stop_1", "stop-é", "halt-3"]
  let texts := ["", "why", "line\nbreak \"q\" é"]
  let mut badInbox := 0
  for id in ids do
    -- a bare file is the commissioner's steer, whatever its name (the `stop-` prefix is gone), worded as before
    if (pollItem id).kind != .steer then badInbox := badInbox + 1; IO.eprintln s!"[rebuild check] a bare file {repr id} is not a steer"
    if (pollItem id).id != id || (pollItem id).sender != 1 || (pollItem id).channel != .owner then
      badInbox := badInbox + 1; IO.eprintln s!"[rebuild check] item differs for {repr id}"
    if (match inboxEvent 100 (pollItem id) 0 1 with | .cancel => true | _ => false) then badInbox := badInbox + 1; IO.eprintln s!"[rebuild check] a bare file {repr id} is a cancel"
    for t in texts do
      if itemNote .steer t != oldNote .steer t || itemNote .stop t != oldNote .stop t then badInbox := badInbox + 1; IO.eprintln s!"[rebuild check] note differs for {repr t}"
    if itemLabel .steer != oldLabel .steer || itemLabel .stop != oldLabel .stop then badInbox := badInbox + 1; IO.eprintln s!"[rebuild check] label differs"
  for n in [0, 1, 123456789012345678] do
    for h in [(0 : UInt64), 18446744073709551615, 42] do
      if pumpId n h != oldPumpId n h then badInbox := badInbox + 1; IO.eprintln s!"[rebuild check] pumpId differs for {n} {h}"
  let ok := bad == 0 && badInbox == 0 && !degenerate
  IO.eprintln s!"[rebuild check] {total} journals compared ({okCases} accepted), {ids.length} inbox ids: {if ok then "identical to the code they replaced" else "FAILED"}"
  return if ok then 0 else 1

end Lung.RebuildCheck
