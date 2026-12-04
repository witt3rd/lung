import Lung.Store
import Lung.Native
/-! Suite of the reasoning log's handler (decision 0021), against REAL bytes: two answers captured from OpenRouter (deepseek/deepseek-v4.1-flash-1017, 2026-11-06,
`scripts/golden/openrouter-reasoning-*`), a real journal over a memory backend, real files in a scratch directory. No stand-in for our own code.

* the reasoning text is read from a plain answer and from a stream exactly as the provider sent it, and the reply the machine acts on is read from the same bytes as before (content, and the count of reasoning tokens);
* a body is written under its hash and read back as the text, a repeat is a no-op, a torn file is written again;
* a call's reasoning leaves the record (hash and sizes, no text) in the journal after the file, a count with no text is recorded as absent, a call with no reasoning writes nothing, a long text is kept whole;
* a secret in the reasoning (by shape, by the exact value the run was given) is in neither the file nor the journal. -/
open LungSpec

namespace Lung.ReasoningCheck

def selfTest : IO UInt32 := do
  let mut bad := 0
  let chk (what : String) (c : Bool) : IO Bool := do
    unless c do IO.eprintln s!"[reasoning check] FAILED: {what}"
    pure c
  let stream ← IO.FS.readFile "scripts/golden/openrouter-reasoning-stream.sse"
  let plain ← IO.FS.readFile "scripts/golden/openrouter-reasoning-plain.json"
  let said := "We need answer only number. 17*23=391."
  let ofS := (Lung.Native.decodeReply stream).toOption.bind (·.reasoning)
  let ofP := (Lung.Native.decodeReply plain).toOption.bind (·.reasoning)
  let mut ok := true
  ok := (← chk "a real stream: the pieces of delta.reasoning, in order" (ofS.map (·.startsWith "We need answer only number") == some true && (ofS.map (·.contains '*')) == some true)) && ok
  ok := (← chk "a real plain answer: message.reasoning" (ofP.map (·.startsWith "We need answer only number. 17*23=391.") == some true)) && ok
  ok := (← chk "the reply is read as before: text and the reasoning count" (
    (match Lung.Native.decodeReply stream with | .ok r => r.content == "391" && (r.usage.bind (·.reasoningTokens)) == some 19 | .error _ => false) &&
    (match Lung.Native.decodeReply plain with | .ok r => r.content == "391" && (r.usage.bind (·.reasoningTokens)) == some 17 | .error _ => false))) && ok
  ok := (← chk "an answer with no reasoning has none" (
    ((Lung.Native.decodeReply "{\"choices\":[{\"message\":{\"content\":\"x\"}}]}").toOption.bind (·.reasoning)).isNone &&
    ((Lung.Native.decodeReply "data: {\"choices\":[{\"delta\":{\"content\":\"a\"},\"finish_reason\":\"stop\"}]}\n\ndata: [DONE]\n\n").toOption.bind (·.reasoning)).isNone &&
    (match Lung.Native.decodeReply "{\"provider\":\"Novita\",\"choices\":[{\"message\":{\"content\":\"x\",\"reasoning_content\":\"r\"}}]}" with
      | .ok r => r.provider == some "Novita" && r.reasoning == some "r" | .error _ => false))) && ok
  -- a body on disk
  let dir : System.FilePath := s!"{(← IO.getEnv "TMPDIR").getD "/tmp"}/lung-reasoning-{← IO.monoNanosNow}"
  let body := "thinking about 17*23"
  let h := Lung.sha256Hex body
  Lung.Reasoning.writeBody dir h body
  ok := (← chk "a body is the file named by its hash" ((← IO.FS.readFile (dir / h)) == body ++ "\n")) && ok
  Lung.Reasoning.writeBody dir h body
  ok := (← chk "writing the same body again changes nothing" ((← IO.FS.readFile (dir / h)) == body ++ "\n")) && ok
  IO.FS.writeFile (dir / h) "thinki"
  Lung.Reasoning.writeBody dir h body
  ok := (← chk "a torn file is written again, whole" ((← IO.FS.readFile (dir / h)) == body ++ "\n")) && ok
  -- records, through a real journal
  let lines ← IO.mkRef ByteArray.empty
  let (j, _) ← Lung.Jnl.Journal.open (Lung.Jnl.memLog lines) (requireSig := false)
  let secretVal := "hunter2hunter2"
  let c : Lung.Reasoning.Cfg := { dir := dir / "run", vals := ReasoningText.secretValues [("DOPPLER_TOKEN", secretVal), ("HOME", "/home/someone")] }
  let key := "sk-abcdefghijklmnopqrstuvwxyz0123456789"
  Lung.Reasoning.record c j (some s!"{said} my key is {key} and {secretVal} ok") (some 17)
  Lung.Reasoning.record c j none (some 40)
  Lung.Reasoning.record c j none (some 0)
  Lung.Reasoning.record c j none none
  let recs := (← Lung.Jnl.memLines lines).filter (·.contains "reasoning")
  ok := (← chk "a call with reasoning writes one record, a count with no text one, and a call with none nothing" ((← Lung.Jnl.memLines lines).size == 2 && recs.size == 2)) && ok
  let files := ((← (dir / "run").readDir).map (·.fileName)).qsort (· < ·)
  ok := (← chk "one body file, named by the hash the record holds" (files.size == 1 && (files.any fun f => recs[0]!.contains f.toList[0]! && (recs[0]!.splitOn f).length > 1))) && ok
  let kept ← IO.FS.readFile (dir / "run" / (files.getD 0 ""))
  ok := (← chk "the file has the text and neither the key by shape nor the given value" (
    (kept.splitOn "17*23").length > 1 && (kept.splitOn "sk-abc").length == 1 && (kept.splitOn secretVal).length == 1 && (kept.splitOn "[REDACTED]").length == 3)) && ok
  ok := (← chk "the journal holds no text of the reasoning" (!(← Lung.Jnl.memLines lines).any (fun l => (l.splitOn "17*23").length > 1 || (l.splitOn secretVal).length > 1))) && ok
  ok := (← chk "the second record says the text is absent" ((recs[1]!.splitOn "absent").length > 1)) && ok
  -- the whole text, never cut
  let long := String.ofList (List.replicate 100000 'w')
  Lung.Reasoning.record c j (some long) (some 9)
  ok := (← chk "a long text is kept whole" ((← IO.FS.readFile (dir / "run" / Lung.sha256Hex long)) == long ++ "\n")) && ok
  ok := (← chk "the environment is readable" ((← Lung.Reasoning.environ).any (·.1 == "PATH"))) && ok
  try IO.FS.removeDirAll dir catch _ => pure ()
  if !ok then bad := 1
  if bad == 0 then IO.println "reasoning log: real OpenRouter answers read, bodies by hash (repeat, torn), records without text, redaction by shape and by value, no cut: ok"; return 0
  else return 1

end Lung.ReasoningCheck
