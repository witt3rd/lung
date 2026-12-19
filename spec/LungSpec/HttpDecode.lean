module
public import LungSpec.HttpEncode
meta import Std.Http.Protocol.H1
public import LungSpec.HttpTransport
namespace LungSpec.HttpDecode
open Std.Http Std.Http.Protocol.H1 LungSpec.HttpTransport
@[expose] public section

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
