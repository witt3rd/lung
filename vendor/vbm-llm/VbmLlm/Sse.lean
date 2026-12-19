module
public import LeanSse.Stream

namespace VbmLlm
@[expose] public section

/-- Dispatched SSE event. Default type is `message`; the last nonempty ID persists until reset. -/
structure Event where
  type : String
  data : String
  id : Option String
  deriving DecidableEq, Repr

def eventText (bs : LeanSse.Bytes) : String := String.fromUTF8! ⟨bs.toArray⟩

/-- Feed valid UTF-8 through the family reader. Only dispatched events are visible;
    EOF does not synthesize a blank line. Provider sentinels belong to the fold. -/
def splitEvents (raw : String) : List Event := Id.run do
  let mut st : LeanSse.St := {}
  let mut events := []
  for b in raw.toUTF8.data do
    let (next, ev) := LeanSse.step st b
    st := next
    if let some e := ev then
      let id := if e.lastEventId.isEmpty then none else some (eventText e.lastEventId)
      events := { type := eventText e.type, data := eventText e.data, id } :: events
  return events.reverse

end
end VbmLlm
