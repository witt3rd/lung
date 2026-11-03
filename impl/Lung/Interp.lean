import Lung.Env
import Lung.ModelCall
/-! # The interpreter (decision 0007)

Run the proved machine and answer its actions. All ordering is `hostStep` (proved); this module performs the list in order: the verifier
and tool handlers' connections, the inbox poll, the loop, and the rebuild of a state from a journal. -/
open LungSpec LungSpec.System Lean

namespace Lung.Interp

/-- The verifier handler: ask the port whether this finish may stand; a refusal's feedback is stored for the agent to read. -/
def runGate (e : Env) (reply : Payload) : IO SEvent := do
  let some g := e.gate | return .gateDone true 0 0
  let st ← e.store.get
  let text := match reply with | .ref h _ => st[h]! | .failure _ => ""
  let strike (cmd : String) : IO (Bool × String) := do
    let some sb := e.sandbox | pure (false, "[no jail to run the verify command in]")
    let r ← sb.strike s!"sh({repr cmd}, timeout=900)"
    pure (r.ok, r.render)
  let changed : IO Bool := do
    let o ← IO.Process.output { cmd := "git", args := #["-C", g.workdir, "status", "--porcelain"] }
    pure (!o.stdout.trimAscii.isEmpty)
  match ← Lung.Verifier.check g text strike changed (excerpt e) with
  | none => IO.eprintln "[gate] passed"; pure (.gateDone true 0 0)
  | some msg =>
    IO.eprintln s!"[gate] refused: {msg.take 100}"
    match ← put e (← excerpt e msg) with
    | .ref h n => pure (.gateDone false h n)
    | .failure _ => pure (.gateDone false 0 0)

/-- One tool call, run by its port and answered with the (excerpted) result, paired by the machine's call id. -/
def runCall (e : Env) (c : ToolCall) : IO SEvent := do
  let call := (← e.calls.get)[c.id]!
  let port := e.tools[c.tool - 1]!
  let (ran, text) ← port.run call.args
  let msg ← excerpt e text
  IO.eprintln s!"[core] {port.name} call {c.id} -> {msg.length} chars"
  match ← put e (Lung.Native.encodeToolResult call.id msg) with
  | .ref h n => pure (.toolDone ⟨c.id, if ran then .ok n else .failed⟩ h n)
  | .failure _ => pure (.toolDone ⟨c.id, .failed⟩ 0 0)

/-- A batch. Python's guest is one process with shared variables, so this handler runs its calls one after another; a handler
for a parallel-safe tool would run them concurrently, and the machine accepts the answers in any order. -/
def runBatch (e : Env) (batch : List ToolCall) : IO (List SEvent) := do
  let mut out : List SEvent := []
  for c in batch do out := out ++ [← runCall e c]
  pure out

/-- The inbox, polled at every boundary: what `intake` (the proved decision) accepts becomes input events, before whatever is already
queued, so a steer is buffered ahead of the reply being applied. Items already recorded in the journal are only acknowledged. -/
def poll (e : Env) : IO (List (SEvent × Option String)) := do
  let some ib := e.inbox | return []
  -- messages from outside (members that finished) arrive in the inbox like any other: one door in
  for m in ← e.pump do
    let id := s!"pump-{← IO.monoNanosNow}-{hash m}"
    let _ ← ib.send id m
  let items ← ib.list
  let seen ← e.seen.get
  for it in items do
    if seen.contains it.id then ib.ack it.id        -- recorded before a crash took the acknowledgement
  -- an item whose id starts with `stop-` asks the agent to stop (the instance index's `stop` writes one); the machine takes it as a cancel
  let fresh := intake seen (items.toList.map fun it => ⟨it.id, 1, .owner, if it.id.startsWith "stop-" then .stop else .steer⟩)
  let mut out : List (SEvent × Option String) := []
  for m in fresh do
    let some it := items.find? (·.id == m.id) | continue
    let text ← excerpt e (if m.kind == .stop then s!"[stop requested: {it.text}]" else s!"[steer from your parent: {it.text}]")
    IO.eprintln s!"[{if m.kind == .stop then "stop" else "steer"}] {it.id}: {it.text.take 100}"
    match ← put e text with
    | .ref h n => out := out ++ [(inboxEvent e.lim.admitCap m h n, some m.id)]
    | .failure _ => pure ()
  e.seen.modify (fresh.map (·.id) ++ ·)
  pure out

/-- Run the host loop to quiescence. All ordering is `hostStep` (proved: the record comes first, the inbox item is acknowledged right
after it, a steer goes ahead of what is queued); this function performs the actions it returns, in order, and nothing else. -/
partial def drive (p : Profile) (e : Env) (h : Host) (report : IO.Ref (Option String)) : IO Turn := do
  -- an agent not yet commissioned has nothing to be steered about: its first event is the commission
  let fresh ← (if h.turn.agent.phase == .idle && !h.queue.isEmpty then pure [] else poll e)
  match hostStep p h fresh with
  | none => pure h.turn
  | some (h', acts) =>
    let mut produced : List (SEvent × Option String) := []
    for a in acts do
      match a with
      | .record ev src =>
        if let some j := e.journal then j.append (.ev ev src)
        let n ← e.persisted.modifyGet fun n => (n + 1, n + 1)
        if e.crashAfter == some n then
          IO.eprintln s!"[crash] simulated process death after recording event {n}, before its effects"
          IO.Process.exit 9
      | .ack id => if let some ib := e.inbox then ib.ack id
      | .callLlm req => produced := produced ++ (← callModel e req).map (·, none)
      | .runTools b => produced := produced ++ (← runBatch e b).map (·, none)
      | .gate reply => produced := produced ++ [(← runGate e reply, none)]
      | .report (.ref h0 _) =>
        let r ← report.get
        if r.isNone then report.set (some ((← e.store.get)[h0]!))
      | .report (.failure k) =>
        let r ← report.get
        if r.isNone then report.set (some s!"[failed: {repr k}]")
    drive p e (h'.enqueue produced) report

/-- The state a journal holds: its limits, the stored texts, and the machine replayed over the recorded events. -/
def rebuild (entries : Array Lung.Jnl.Entry) : Except String (Lung.Limits × Array String × List SEvent × List String) := do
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

end Lung.Interp
