import LungSpec.Policy
import VbmContext.Excerpt
import Lung.Jnl
import Lung.Llm
import Lung.Durable
import LungSpec.ReasoningLog
/-! # The store: every text out of line (decision 0002, 0007)

Handles into an append-only store; the one door in redacts credential-looking words (`LungSpec.Policy.redactText`, proved) and writes the
text to the journal first (write-ahead: the text is durable before anything refers to it); text bound for the context is excerpted
(head and tail kept, the whole saved where the agent can read it back) so admission never refuses it. `selfTest` is the suite. -/
open LungSpec

namespace Lung.Store

/-- Store a text: redacted, appended, recorded in the journal first. Returns its handle and estimated size. -/
def put (texts : IO.Ref (Array String)) (journal : Option Lung.Jnl.Journal) (s0 : String) (mirror : Option System.FilePath := none) : IO Payload := do
  let s := LungSpec.Policy.redactText s0
  let h ← texts.modifyGet fun a => (a.size, a.push s)
  if let some j := journal then j.append (.put h s)
  -- the guest cannot see the journal (its /tmp is its own), so the text is also a file in its own state dir: `recall(h)` there reads it back
  if let some d := mirror then
    IO.FS.createDirAll d
    IO.FS.writeFile (d / toString h) s
  pure (.ref h (Lung.Llm.estimateTokens s))

/-- Text that goes into the context is never refused for being big: past `budget` bytes its head and tail are shown (`VbmContext.excerpt`, the pinned library's pure view: the whole text
within the budget, else head, a note naming the tool and the handle, tail) and the **whole text is stored in full** (`put`: redacted, write-ahead in the journal) under that handle, where the
agent reads it back with `recall`. Nothing is capped in what is stored. Only a cut text is stored twice (the whole, then the excerpt that is the block). `budget` is a number the caller passes
(`Limits.excerptBytes`, fixed config, never the model's window). -/
def excerpt (tool : String) (budget : Nat) (texts : IO.Ref (Array String)) (journal : Option Lung.Jnl.Journal) (out : String) (mirror : Option System.FilePath := none) : IO String := do
  if VbmContext.fits budget out then pure out
  else
    let whole ← put texts journal out mirror
    pure (VbmContext.excerpt tool budget whole.handle out)

def selfTest : IO UInt32 := do
  let mut ok := true
  let chk (what : String) (c : Bool) : IO Bool := do
    unless c do IO.eprintln s!"[store conformance] FAILED: {what}"
    pure c
  let texts ← IO.mkRef #["sys"]
  let lines ← IO.mkRef ByteArray.empty
  let raw : Lung.Jnl.LogBackend := { Lung.Jnl.memLog lines with }
  let (j, _) ← Lung.Jnl.Journal.open raw
  let p1 ← put texts (some j) "hello world"
  let p2 ← put texts (some j) "second"
  ok := (← chk "handles are consecutive from the end of the store" (match p1, p2 with | .ref 1 _, .ref 2 _ => true | _, _ => false)) && ok
  ok := (← chk "a stored text is readable by its handle" ((← texts.get)[1]? == some "hello world")) && ok
  let key := "sk-abcdefghijklmnopqrstuvwxyz0123456789"
  let _ ← put texts (some j) s!"my key is {key} ok"
  ok := (← chk "a credential-looking word never enters the store (redacted at the one door)" (!((← texts.get)[3]!.contains "sk-abc") && (← texts.get)[3]!.contains "[REDACTED]")) && ok
  ok := (← chk "every text is in the journal before anything can refer to it" ((← Lung.Jnl.memLines lines).size == 3)) && ok
  let big := String.ofList (List.replicate 5000 'x')
  let ex (tool : String) (budget : Nat) (t : String) : IO String := excerpt tool budget texts (some j) t
  let nBefore := (← texts.get).size
  let whole ← ex "python" 6000 big
  ok := (← chk "a text within the budget is returned whole and nothing is stored for it" (whole == big && (← texts.get).size == nBefore)) && ok
  let n0 := (← texts.get).size
  let cut ← ex "python" 1000 big
  ok := (← chk "a longer text keeps its head and tail with a note naming the tool, the omitted count and the handle" (cut.length < 1300 && cut.contains "characters of python output omitted" && cut.contains s!"handle {n0}")) && ok
  ok := (← chk "the whole text is stored in full under that handle (read it back with recall)" ((← texts.get)[n0]? == some big)) && ok
  -- F6: a multi-byte text must fit the admission cap in the unit the handler sizes it in (UTF-8 bytes, `Llm.estimateTokens`)
  let limit := 1000
  let euros := String.ofList (List.replicate 1000 '€')
  let mb ← ex "python" (LungSpec.Policy.excerptBytesOf LungSpec.Policy.excerptBytesDefault limit) euros
  ok := (← chk s!"a multi-byte excerpt fits the admission cap ({Lung.Llm.estimateTokens mb} tokens > {LungSpec.Policy.admitCapOf limit})" (Lung.Llm.estimateTokens mb ≤ LungSpec.Policy.admitCapOf limit)) && ok
  -- every width (1 to 4 bytes) and an odd budget: whole characters only, kept bytes within the budget, the note fits, the whole is stored
  for (name, ch) in [("1-byte", 'x'), ("2-byte", 'é'), ("3-byte", '€'), ("4-byte", '😀')] do
    let txt := String.ofList (List.replicate 1000 ch)
    let n := (← texts.get).size
    let e ← ex "python" 451 txt
    let (hd, tl) := ((e.splitOn "\n[... ")[0]!, (e.splitOn "]\n").getLast!)
    ok := (← chk s!"{name}: head and tail are whole characters within the budget" (hd.utf8ByteSize + tl.utf8ByteSize ≤ 451 && hd.toList.all (· == ch) && tl.toList.all (· == ch))) && ok
    ok := (← chk s!"{name}: the excerpt with its note fits the admission cap of a 1000-token limit" (Lung.Llm.estimateTokens e ≤ LungSpec.Policy.admitCapOf 1000)) && ok
    ok := (← chk s!"{name}: the whole text is stored" ((← texts.get)[n]? == some txt)) && ok
  -- the fixed budget: the default excerpt of a large output is the same for every window (it reads none)
  let huge := String.ofList (List.replicate 200000 'y')
  let h1 ← ex "sh" VbmContext.excerptBytes huge
  ok := (← chk "a 200 KB output shows at most the fixed excerpt budget plus its note (about 2,700 tokens), whatever the window" (h1.utf8ByteSize ≤ VbmContext.excerptBytes + LungSpec.Policy.noteBytes)) && ok
  if ok then IO.println "store conformance: consecutive handles, redaction at the one door, write-ahead journal, excerpt with the whole text stored: ok"; return 0
  else return 1

end Lung.Store

/-! ## The reasoning log's handler (decision 0021; lives in the store's module: it is one more text kept out of line): write the model's reasoning text beside the journal, then the record that names it

What is decided is `LungSpec.ReasoningText` and `LungSpec.ReasoningLog` (which text, redacted how, hashed, what the record says, what is written); this reads the environment's secrets,
writes the body durably (the substrate's `journalAppend`: one write, fsync) to `<journal>.reasoning/<sha256>` and appends the record. The text is no block, no event and no handle of the store: the model never reads it.
A reasoning log that cannot be written never fails the run: the failure is said on stderr and the call goes on. Suite: `Lung.ReasoningCheck`. -/

namespace Lung
open LungSpec

namespace Reasoning

/-- What a run needs to record: the directory and the secret values it was given. -/
structure Cfg where
  dir : System.FilePath
  vals : List String

/-- The log is on unless `LUNG_REASONING_LOG=0` (decision 0021). -/
def enabled : IO Bool := do pure ((← IO.getEnv "LUNG_REASONING_LOG") != some "0")

/-- This process's environment as name and value pairs (`/proc/self/environ`: Linux; unreadable is empty). -/
def environ : IO (List (String × String)) := do
  let raw ← try IO.FS.readBinFile "/proc/self/environ" catch _ => pure ByteArray.empty
  pure (ReasoningText.envPairs ((raw.toList.splitOn 0).filterMap fun b => String.fromUTF8? (ByteArray.mk b.toArray)))

/-- The record-keeping of a run with this journal and key: the secret values are the environment's by `ReasoningText.secretValues`, and the run's own key. -/
def start (jpath key : String) : IO Cfg := do
  let vals := ReasoningText.secretValues ((← environ) ++ [("KEY", key)])
  pure { dir := jpath ++ ".reasoning", vals }

/-- Write a body at `dir/<hash>` (the file is the body and a final newline; the hash is of the body). A file already holding it is left; one holding anything else (a torn write) is cut and written again. -/
def writeBody (dir : System.FilePath) (hash body : String) : IO Unit := do
  IO.FS.createDirAll dir
  let path := dir / hash
  let text := body ++ "\n"
  if ← path.pathExists then
    if (← IO.FS.readFile path) == text then return
    Lung.truncateDurable path.toString 0
  Lung.appendDurable path.toString text.toUTF8

/-- After a reply: plan (the spec decides what is written and what is said), write the file, then the record naming it. The record follows the file, so a record never names a text that is not there. -/
def record (c : Cfg) (j : Lung.Jnl.Journal) (text : Option String) (tokens : Option Nat) : IO Unit := do
  try
    let some p := ReasoningLog.plan Lung.sha256Hex c.vals text tokens | return
    if let some (h, body) := p.write then writeBody c.dir h body
    j.append p.record.toEntry
  catch e => IO.eprintln s!"[reasoning] not recorded: {e}"

end Reasoning

end Lung
