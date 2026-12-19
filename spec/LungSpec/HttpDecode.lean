module
public import LungSpec.HttpEncode
meta import Std.Http.Protocol.H1
public import LungSpec.HttpTransport
namespace LungSpec.HttpDecode
open Std.Http Std.Http.Protocol.H1 LungSpec.HttpTransport
@[expose] public section

/-- Drain the already bounded response. Each non-final pull consumes wire bytes;
    the extra step admits an empty final chunk. No implicit success at EOF. -/
def drain (m : Client) (wire : ByteArray) : Option (Response.Head × ByteArray) := Id.run do
  let mut m := (m.feed wire).noMoreInput
  let mut head : Option Response.Head := none
  let mut body := ByteArray.empty
  for _ in [:wire.size + 1] do
    let (next, out) := m.step
    if next.failed then return none
    let mut closed := false
    for ev in out.events do
      match ev with
      | .endHeaders h => head := some h
      | .closeBody => closed := true
      | .failed _ => return none
      | _ => pure ()
    if closed then return if next.reader.input.atEnd then head.map (·, body) else none
    match pull next with
    | .ok (after, some part) =>
      body := body ++ part.chunk.data
      if part.final then return if after.reader.input.atEnd then head.map (·, body) else none
      m := after
    | _ => return none
  return none

/-- Preserve the existing provider error protocol and retry delay ceiling. -/
def result (h : Response.Head) (body : ByteArray) : Except String String :=
  let code := h.status.toCode.toNat
  if 200 ≤ code && code < 300 then
    match String.fromUTF8? body with
    | some s => .ok s
    | none => .error "lung:output:-1:invalid UTF-8 response"
  else
    let secs := (h.headers.getLast? (.ofString! "Retry-After")).bind (fun v => v.value.toNat?)
    let retry := (secs.map (fun n => toString (min n 120 * 1000))).getD "-1"
    let detail := (String.fromUTF8? (body.extract 0 200)).getD ""
    .error s!"lung:http{code}:{retry}:http status {code}: {detail}"

theorem success_requires_2xx (h : Response.Head) (b : ByteArray) (s : String)
    (ok : result h b = .ok s) : 200 ≤ h.status.toCode.toNat ∧ h.status.toCode.toNat < 300 := by
  unfold result at ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
  split at ok
  · assumption
  · contradiction

#guard (result {} ByteArray.empty).toOption == some ""

end
end LungSpec.HttpDecode
