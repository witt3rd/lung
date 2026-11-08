import LungSpec
/-! # What the chief says when a verb worked, byte for byte (decision 0007: the ok wording moved into the spec)

`LungSpec.ChiefSay` decides the words of the six confirmations, the hold the principal reads, the steward's commission and the ledger's closing note; the
theorems there say a confirmation is a bracketed statement naming its ask, a hold names its key and carries the question verbatim, and "Next:" advice is legal.
They do not say the words are the words the model has always read (decision 0002: the prompt cache depends on them). This suite pins them: each string
below was produced by the code of `Chief.call` before the move (copied expressions run by a script, not retyped), and is compared with the spec's.
Test code: not part of what `lung-agent` executes. -/
namespace Lung.ChiefSayCheck
open LungSpec LungSpec.ChiefSay

def taken : List (Nat × String) := [
  (7, "[#7 taken into the record (assigned). Next: start_steward 7.]"),
  (0, "[#0 taken into the record (assigned). Next: start_steward 0.]"),
  (123456789012, "[#123456789012 taken into the record (assigned). Next: start_steward 123456789012.]")]
def started : List (Nat × Nat × String) := [
  (7, 71, "[steward #71 started for #7 (one level down). Its report arrives as a message.]"),
  (0, 1, "[steward #1 started for #0 (one level down). Its report arrives as a message.]"),
  (123456789012, 1234567890121, "[steward #1234567890121 started for #123456789012 (one level down). Its report arrives as a message.]")]
def steer : List (Nat × Bool × String) := [
  (7, true, "[steer queued for #7's steward; it reads it at its next turn boundary.]"),
  (7, false, "[steer queued for #7's steward (already queued); it reads it at its next turn boundary.]"),
  (12, true, "[steer queued for #12's steward; it reads it at its next turn boundary.]"),
  (12, false, "[steer queued for #12's steward (already queued); it reads it at its next turn boundary.]")]
def validating : List (Nat × String) := [
  (7, "[a validator, not the steward, is judging #7 against its Done when. Its verdict arrives as a message.]")]
def held : List (Nat × Nat × String) := [
  (7, 1, "[#7 is held for the principal (key 1). Only a resolution carrying key 1 closes it: they answer with `lung-agent resolve 1 \"...\"`.]"),
  (3, 12, "[#3 is held for the principal (key 12). Only a resolution carrying key 12 closes it: they answer with `lung-agent resolve 12 \"...\"`.]"),
  (123456789012, 99, "[#123456789012 is held for the principal (key 99). Only a resolution carrying key 99 closes it: they answer with `lung-agent resolve 99 \"...\"`.]")]
def closed : List (Nat × String) := [
  (7, "[#7 closed (verified by a validator, noted on the ledger).]"),
  (0, "[#0 closed (verified by a validator, noted on the ledger).]")]
def closedNotes : List (String × String) := [
  ("VERDICT: PASS", "done and verified: VERDICT: PASS"),
  ("", "done and verified: "),
  ("q\"uote \\ back\n\u0009tab é 日本 end", "done and verified: q\"uote \\ back\n\u0009tab é 日本 end")]
def holds : List (Nat × String × String × String × String × String) := [
  (7, "Which colour?", "red or blue", "blue", "", "Which colour?\n\nOptions: red or blue\n\nRecommendation: blue\n\nStays stopped until answered: #7."),
  (7, "q\"uote \\ back\n\u0009tab é 日本 end", "q\"uote \\ back\n\u0009tab é 日本 end", "q\"uote \\ back\n\u0009tab é 日本 end", "https://github.com/o/r/pull/9", "q\"uote \\ back\n\u0009tab é 日本 end\n\nOptions: q\"uote \\ back\n\u0009tab é 日本 end\n\nRecommendation: q\"uote \\ back\n\u0009tab é 日本 end\n\nStays stopped until answered: #7. Pull request: https://github.com/o/r/pull/9"),
  (0, "", "", "", "", "\n\nOptions: \n\nRecommendation: \n\nStays stopped until answered: #0."),
  (12, "Merge it?\n\nyes?", "a\nb", "a", "p", "Merge it?\n\nyes?\n\nOptions: a\nb\n\nRecommendation: a\n\nStays stopped until answered: #12. Pull request: p")]
def commissions : List (Nat × String × String × String × String) := [
  (7, "Add the thing", "Add the thing.", "the thing exists", "Work item #7: Add the thing\nIntent: Add the thing.\nDone when: the thing exists\nDelegate this to crew with the Done when above word for word (add no condition of your own: the validator judges exactly what you give it), have it validated, land it with land_task (the project's lander, to main: no pull request), and report the outcome."),
  (0, "", "", "", "Work item #0: \nIntent: \nDone when: \nDelegate this to crew with the Done when above word for word (add no condition of your own: the validator judges exactly what you give it), have it validated, land it with land_task (the project's lander, to main: no pull request), and report the outcome."),
  (12, "q\"uote \\ back\n\u0009tab é 日本 end", "q\"uote \\ back\n\u0009tab é 日本 end", "q\"uote \\ back\n\u0009tab é 日本 end", "Work item #12: q\"uote \\ back\n\u0009tab é 日本 end\nIntent: q\"uote \\ back\n\u0009tab é 日本 end\nDone when: q\"uote \\ back\n\u0009tab é 日本 end\nDelegate this to crew with the Done when above word for word (add no condition of your own: the validator judges exactly what you give it), have it validated, land it with land_task (the project's lander, to main: no pull request), and report the outcome.")]

def selfTest : IO UInt32 := do
  let mut bad := 0
  for (n, want) in taken do
    if sayOk true (.taken n) != want then IO.eprintln s!"[say] taken {n}: wanted {want}, got {sayOk true (.taken n)}"; bad := bad + 1
  for (n, sid, want) in started do
    if sayOk true (.started n sid) != want then IO.eprintln s!"[say] started {n}: wanted {want}, got {sayOk true (.started n sid)}"; bad := bad + 1
  for (n, fresh, want) in steer do
    if sayOk fresh (.steerQueued n) != want then IO.eprintln s!"[say] steer {n} {fresh}: wanted {want}"; bad := bad + 1
  for (n, want) in validating do
    if sayOk true (.validating n) != want then IO.eprintln s!"[say] validating {n}: wanted {want}"; bad := bad + 1
  for (n, k, want) in held do
    if sayOk true (.held n k) != want then IO.eprintln s!"[say] held {n} {k}: wanted {want}"; bad := bad + 1
  for (n, want) in closed do
    if sayOk true (.closed n) != want then IO.eprintln s!"[say] closed {n}: wanted {want}"; bad := bad + 1
  for (v, want) in closedNotes do
    if closedNote v != want then IO.eprintln s!"[say] closing note {v}"; bad := bad + 1
  for (n, q, o, r, pr, want) in holds do
    if holdText n q o r pr != want then IO.eprintln s!"[say] hold {n}: wanted {want}, got {holdText n q o r pr}"; bad := bad + 1
  for (n, t, i, d, want) in commissions do
    if commission n t i d != want then IO.eprintln s!"[say] commission {n}: wanted {want}"; bad := bad + 1
  -- a refusal, a listing and a reading are not confirmations: the generic error (the refusals are `Refusal.chiefWording`'s)
  for r in [Chief.Reply.refusedCap, .alreadyTaken 1, .refusedStage 1 .done, .listed, .shown 3, .needsQuestion] do
    if okWording true r != none || sayOk true r != "[tool error: unexpected reply]" then IO.eprintln "[say] a non-confirmation got a confirmation"; bad := bad + 1
  if bad == 0 then
    IO.println s!"chief-say: {taken.length + started.length + steer.length + validating.length + held.length + closed.length} confirmations, {holds.length} holds, {commissions.length} commissions and the closing note render byte for byte as before: ok"
  return if bad == 0 then 0 else 1

end Lung.ChiefSayCheck
