import LungSpec.Policy
import Lung.Jnl
import Lung.Llm
/-! # The store: every text out of line (decision 0002, 0007)

Handles into an append-only store; the one door in redacts credential-looking words (`LungSpec.Policy.redactText`, proved) and writes the
text to the journal first (write-ahead: the text is durable before anything refers to it); text bound for the context is excerpted
(head and tail kept, the whole saved where the agent can read it back) so admission never refuses it. `selfTest` is the suite. -/
open LungSpec

namespace Lung.Store

/-- Store a text: redacted, appended, recorded in the journal first. Returns its handle and estimated size. -/
def put (texts : IO.Ref (Array String)) (journal : Option Lung.Jnl.Journal) (s0 : String) : IO Payload := do
  let s := LungSpec.Policy.redactText s0
  let h ← texts.modifyGet fun a => (a.size, a.push s)
  if let some j := journal then j.append (.put h s)
  pure (.ref h (Lung.Llm.estimateTokens s))

/-- Text that goes into the context is never refused for being big: past `budget` bytes its head and tail are kept (cut by UTF-8 bytes, whole
characters only: `LungSpec.Policy.excerptCut`, proved) and the whole is written where the agent can read it back. -/
def excerpt (budget : Nat) (dir : System.FilePath) (n : Nat) (out : String) : IO String := do
  if out.utf8ByteSize ≤ budget then return out
  IO.FS.createDirAll dir
  let path := dir / s!"out-{n}.txt"
  IO.FS.writeFile path out
  let (h, m, t) := LungSpec.Policy.excerptCut budget out.toList
  pure (String.ofList h ++ s!"\n[... {m.length} characters omitted; the full text ({out.length} characters) is saved at {path}: read(path, offset=..) pages it ...]\n" ++ String.ofList t)

def selfTest : IO UInt32 := do
  let mut ok := true
  let chk (what : String) (c : Bool) : IO Bool := do
    unless c do IO.eprintln s!"[store conformance] FAILED: {what}"
    pure c
  let texts ← IO.mkRef #["sys"]
  let lines ← IO.mkRef (#[] : Array String)
  let raw : Lung.Jnl.LogBackend := { Lung.Jnl.memLog lines with }
  let (j, _) ← Lung.Jnl.Journal.open raw
  let p1 ← put texts (some j) "hello world"
  let p2 ← put texts (some j) "second"
  ok := (← chk "handles are consecutive from the end of the store" (match p1, p2 with | .ref 1 _, .ref 2 _ => true | _, _ => false)) && ok
  ok := (← chk "a stored text is readable by its handle" ((← texts.get)[1]? == some "hello world")) && ok
  let key := "sk-abcdefghijklmnopqrstuvwxyz0123456789"
  let _ ← put texts (some j) s!"my key is {key} ok"
  ok := (← chk "a credential-looking word never enters the store (redacted at the one door)" (!((← texts.get)[3]!.contains "sk-abc") && (← texts.get)[3]!.contains "[REDACTED]")) && ok
  ok := (← chk "every text is in the journal before anything can refer to it" ((← lines.get).size == 3)) && ok
  let big := String.ofList (List.replicate 5000 'x')
  let d : System.FilePath := s!"/tmp/lung-store-{← IO.monoNanosNow}"
  ok := (← chk "a text within the cap is returned whole" ((← excerpt 6000 d 0 big) == big)) && ok
  let ex ← excerpt 1000 d 7 big
  ok := (← chk "a longer text keeps its head and tail with a note saying how much was omitted" (ex.length < 1300 && ex.contains "characters omitted" && ex.contains "out-7.txt")) && ok
  ok := (← chk "the whole text is saved where the note says" ((← IO.FS.readFile (d / "out-7.txt")) == big)) && ok
  -- F6: a multi-byte text must fit the admission cap in the unit the handler sizes it in (UTF-8 bytes, `Llm.estimateTokens`)
  let window := 1000
  let euros := String.ofList (List.replicate 1000 '€')
  let mb ← excerpt (LungSpec.Policy.excerptBytesOf window) d 8 euros
  ok := (← chk s!"a multi-byte excerpt fits the admission cap ({Lung.Llm.estimateTokens mb} tokens > {LungSpec.Policy.admitCapOf window})" (Lung.Llm.estimateTokens mb ≤ LungSpec.Policy.admitCapOf window)) && ok
  -- every width (1 to 4 bytes) and an odd budget: whole characters only, kept bytes within the budget, the note fits, the whole is saved
  for (name, ch) in [("1-byte", 'x'), ("2-byte", 'é'), ("3-byte", '€'), ("4-byte", '😀')] do
    let txt := String.ofList (List.replicate 1000 ch)
    let ex ← excerpt 451 d 9 txt
    let (hd, tl) := ((ex.splitOn "\n[... ")[0]!, (ex.splitOn "]\n").getLast!)
    ok := (← chk s!"{name}: head and tail are whole characters within the budget" (hd.utf8ByteSize + tl.utf8ByteSize ≤ 451 && hd.toList.all (· == ch) && tl.toList.all (· == ch))) && ok
    ok := (← chk s!"{name}: the excerpt with its note fits the admission cap of a 1000-token window" (Lung.Llm.estimateTokens ex ≤ LungSpec.Policy.admitCapOf 1000)) && ok
    ok := (← chk s!"{name}: the whole text is saved" ((← IO.FS.readFile (d / "out-9.txt")) == txt)) && ok
  if ok then IO.println "store conformance: consecutive handles, redaction at the one door, write-ahead journal, excerpt with the whole text kept: ok"; return 0
  else return 1

end Lung.Store
