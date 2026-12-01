import Lung.Jnl
import LungSpec.System
/-! # Conformance suite for `Lung.Jnl` (`lung-check`)

Verifies the `LungSpec.System.LogPort` contract (append order, writer fencing, durability,
head binding, torn-tail recovery, tamper detection) against `memLog` and `fileLogFenced`,
and confirms broken backends (lossy, forgetful, unfenced) are rejected. -/
namespace Lung.JnlCheck
open Lung.Jnl LungSpec LungSpec.System VbmJournal

/-- What the suite needs to look at and to damage: the lines the storage holds, a torn tail, an altered line. -/
structure Hooks where
  lines   : IO Nat
  tear    : Option (IO Unit) := none                -- leave a partial line as a crash would
  corrupt : Option (Nat → IO Unit) := none          -- alter line i in place

def countLines (b : ByteArray) : Nat := b.foldl (fun n x => if x == 10 then n + 1 else n) 0

private def tearText : String := "{\"k\":\"ev\",\"e\":{\"k\":\"ti"

private def corruptLine (s : String) (i : Nat) : String :=
  let ls := (s.splitOn "\n").toArray
  "\n".intercalate (ls.set! i (ls[i]! ++ "x")).toList

def memHooks (store : IO.Ref ByteArray) : Hooks where
  lines := do pure (countLines (← store.get))
  corrupt := some fun i => do
    store.set (corruptLine (String.fromUTF8! (← store.get)) i).toUTF8

def fileHooks (path : String) : Hooks where
  lines := do
    if !(← System.FilePath.pathExists path) then return 0
    pure (countLines (← IO.FS.readBinFile path))
  tear := some do
    let h ← IO.FS.Handle.mk path .append
    h.putStr tearText; h.flush
  corrupt := some fun i => do
    IO.FS.writeFile path (corruptLine (← IO.FS.readFile path) i)

/-- `mk` opens a fresh, empty instance of a backend and returns a function that reopens the same storage. -/
def conformance (name : String) (mk : IO (LogBackend × IO LogBackend × Hooks)) (quiet : Bool := false) : IO Bool := do
  let (b, reopen, hk) ← mk
  let mut ok := true
  let check (what : String) (c : Bool) : IO Bool := do
    unless c || quiet do IO.eprintln s!"[journal conformance] {name}: FAILED: {what}"
    pure c
  ok := (← check "an empty log reads empty" ((← hk.lines) == 0)) && ok
  ok := (← check "the backend fences writers" b.fenced) && ok
  let (j, _) ← Journal.open b (requireSig := false)
  let evs : List SEvent := [.deliver .owner ⟨1, .ref 3 10⟩, .llmReply (.ref 4 5) 9 [⟨0, 1, 5⟩] false, .toolDone ⟨0, .ok 2⟩ 6 2, .gateDone false 8 3, .cancel]
  for e in evs do j.append (.ev e)
  j.append (.put 7 "text with \"quotes\" and a newline\n and unicode é")
  let h1 ← j.head
  ok := (← check "append: lines come back in order, none lost or added" ((← hk.lines) == evs.length + 1)) && ok
  -- one live writer: a second opener is refused while the first holds the journal, and admitted once it lets go
  let second ← (Journal.open (← reopen) (requireSig := false)).toBaseIO
  ok := (← check "a second live writer is refused" (match second with | .error _ => true | .ok _ => false)) && ok
  j.release
  -- durability: reopening the same storage yields the same records and the same head
  let (j2, es) ← Journal.open (← reopen) (requireSig := false)
  ok := (← check "durable: a reopened journal holds every acknowledged record" (es.size == evs.length + 1)) && ok
  ok := (← check "the head is a function of the log (reopen gives the same head)" ((← j2.head) == h1)) && ok
  ok := (← check "the codec round-trips the events" (es.toList.take evs.length |>.zip evs |>.all fun (a, e) => match a with | .ev x _ => (SEvent.toJson x).compress == (SEvent.toJson e).compress | _ => false)) && ok
  ok := (← check "the text record round-trips" (match es[evs.length]? with | some (.put 7 t) => t == "text with \"quotes\" and a newline\n and unicode é" | _ => false)) && ok
  -- the head binds the prefix: one more record changes it
  j2.append (.ev (.tick 1))
  ok := (← check "the head changes with every record" ((← j2.head) != h1)) && ok
  j2.release
  -- a torn tail is dropped, never half-read
  if let some tear := hk.tear then
    tear
    let (j3, es3) ← Journal.open (← reopen) (requireSig := false)
    j3.release
    ok := (← check "a torn tail is dropped, the acknowledged records survive" (es3.size == evs.length + 2)) && ok
  -- tampering fails closed
  if let some corrupt := hk.corrupt then
    corrupt 1
    let r ← (Journal.open (← reopen) (requireSig := false)).toBaseIO
    if let .ok (j4, _) := r then j4.release
    ok := (← check "an altered record breaks the chain (fails closed)" (match r with | .error _ => true | .ok _ => false)) && ok
  pure ok

def selfTest : IO UInt32 := do
  let mem ← conformance "memory" do
    let store ← IO.mkRef ByteArray.empty
    let held ← IO.mkRef false
    pure (memLog store (some held), pure (memLog store (some held)), memHooks store)
  let file ← conformance "file" do
    let p := s!"{(← IO.getEnv "TMPDIR").getD "/tmp"}/lung-conformance-{← IO.monoNanosNow}.journal"
    IO.FS.writeFile p ""
    let b ← fileLogFenced p
    pure (b, fileLogFenced p, fileHooks p)
  -- the suite can fail: a backend that silently loses the third record, one that forgets on reopen, and one that lets two writers in
  let lossy ← conformance "lossy" (quiet := true) do
    let store ← IO.mkRef ByteArray.empty
    let held ← IO.mkRef false
    let m := memLog store (some held)
    let b := { m with sh := { m.sh with write := fun bs => do
      if (← ExceptT.lift (countLines <$> store.get)) == 2 then pure () else m.sh.write bs } }
    pure (b, pure b, memHooks store)
  let nodur ← conformance "forgetful" (quiet := true) do
    let store ← IO.mkRef ByteArray.empty
    let fresh ← IO.mkRef ByteArray.empty
    let held ← IO.mkRef false
    pure (memLog store (some held), pure (memLog fresh (some held)), memHooks store)        -- a reopen that does not find what was acknowledged
  let unfenced ← conformance "unfenced" (quiet := true) do
    let store ← IO.mkRef ByteArray.empty
    pure (memLog store, pure (memLog store), memHooks store)
  if lossy || nodur || unfenced then IO.eprintln "journal conformance: the suite accepted a broken backend (it cannot fail)"; return 1
  if mem && file then IO.println "journal conformance: memory and file backends keep the LogPort contract (order, durability, one live writer, head binding, torn tail, tamper): ok"; return 0
  else return 1

end Lung.JnlCheck
