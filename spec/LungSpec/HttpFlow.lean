module
public import LungSpec.HttpTransport
public import LeanSse.Stream
meta import LeanSse.Stream
namespace LungSpec.HttpFlow
open Std.Http Std.Http.Protocol.H1 LungSpec.HttpTransport
@[expose] public section

/-- Count only dispatched events, never HTTP framing or comment-only lines. -/
def observe (s : LeanSse.St) (bytes : ByteArray) : LeanSse.St × Bool := Id.run do
  let mut st := s
  let mut progress := false
  for b in bytes.data do
    let (next, event) := LeanSse.step st b
    st := next
    progress := progress || event.isSome
  return (st, progress)

#guard !(observe {} ": data: ping\r\n\r\n".toUTF8).2
#guard (observe (observe {} "da".toUTF8).1 "ta: hi\r\r".toUTF8).2

structure Flow where
  client : Client
  head : Option Response.Head := none
  body : ByteArray := .empty
  stream : Option LeanSse.St := none
  done : Bool := false

def isSse (h : Response.Head) : Bool :=
  match h.headers.get? (.ofString! "Content-Type") with
  | none => false
  | some v => (v.value.takeWhile (· != ';')).trimAscii.toString.toLower == "text/event-stream"

/-- Process a nonempty transport read or explicit EOF (empty input). The clock
    advances on headers, ordinary body bytes, or a dispatched event. -/
def advance (f : Flow) (bytes : ByteArray) : Option (Flow × Bool) := do
  if f.done then
    guard bytes.isEmpty
    return (f, false)
  let mut m := if bytes.isEmpty then f.client.noMoreInput else f.client.feed bytes
  let mut head := f.head
  let mut body := f.body
  let mut stream := f.stream
  let mut progress := stream.isNone && !bytes.isEmpty
  for _ in [:m.reader.input.array.size + 2] do
    let (next, out) := m.step
    guard (!next.failed)
    let mut closed := false
    for ev in out.events do
      match ev with
      | .endHeaders h =>
        head := some h
        stream := if isSse h then some {} else none
      | .closeBody => closed := true
      | .failed _ => return ← none
      | _ => pure ()
    if closed then
      guard next.reader.input.atEnd
      return (⟨next, head, body, stream, true⟩, progress)
    match pull next with
    | .error _ => return ← none
    | .ok (after, none) =>
      guard (!bytes.isEmpty)
      return (⟨after, head, body, stream, false⟩, progress)
    | .ok (after, some part) =>
      let data := part.chunk.data
      if let some st := stream then
        let (st', seen) := observe st data
        stream := some st'
        progress := progress || seen
      body := body ++ data
      if part.final then
        guard after.reader.input.atEnd
        return (⟨after, head, body, stream, true⟩, progress)
      m := after
  none

def finish (f : Flow) : Option (Response.Head × ByteArray) := do
  let (endState, _) ← advance f .empty
  guard endState.done
  return (← endState.head, endState.body)

theorem closed_no_progress (f : Flow) (h : f.done = true) : advance f .empty = some (f, false) := by
  simp [advance, h, guard, ByteArray.isEmpty]

end
end LungSpec.HttpFlow
