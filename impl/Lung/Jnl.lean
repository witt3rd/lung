import Lean.Data.Json
import LungSpec
import Lung.JournalIO
/-! # The journal as a port (decision 0007 section 11; the contract is `LungSpec.System.LogPort`)

Two layers, each replaceable:

* **`LogBackend`**, the raw log: append a line durably, read the complete lines in order, drop a partial tail left by a crash.
  Implementations here: a file (one `write` + `fsync` per line, the C substrate) and memory. A replicated log, SQLite or a
  ledger is another instance of the same structure.
* **`Journal`**, a decorator over any backend: it frames each record with a hash chain (so the head binds the whole prefix:
  `LogPort.head_binds`, the integrity claim) and verifies the chain on open, failing closed.

The records are the machine's input events (`SEvent`, written first, before the step's other effects) and the out-of-line
store's texts. `conformance` is the generic suite every backend must pass; `selfTest` runs it on every implementation. -/
open LungSpec LungSpec.System Lean

namespace Lung.Jnl

/-! ## Codec for the machine's events -/

def channels : List (String × Channel) := [("owner", .owner), ("peer", .peer), ("observer", .observer)]

def outcomeJson : ToolOutcome → Json
  | .ok n => Json.mkObj [("o", "ok"), ("n", n)]
  | .unknownTool => Json.mkObj [("o", "unknown")]
  | .badArgs => Json.mkObj [("o", "bad_args")]
  | .denied => Json.mkObj [("o", "denied")]
  | .failed => Json.mkObj [("o", "failed")]
  | .repeated => Json.mkObj [("o", "repeated")]

def outcomeOfJson (j : Json) : Except String ToolOutcome := do
  match (← (← j.getObjVal? "o").getStr?) with
  | "ok" => pure (.ok (← (← j.getObjVal? "n").getNat?))
  | "unknown" => pure .unknownTool
  | "bad_args" => pure .badArgs
  | "denied" => pure .denied
  | "failed" => pure .failed
  | "repeated" => pure .repeated
  | o => throw s!"unknown tool outcome {o}"

def SEvent.toJson : SEvent → Json
  | .deliver ch e => Json.mkObj [("k", "deliver"), ("ch", nameOf channels ch), ("s", e.sender), ("p", Payload.toJson e.payload)]
  | .llmReply t u cs tr => Json.mkObj [("k", "llm_reply"), ("t", Payload.toJson t), ("u", u), ("trunc", tr),
      ("calls", Json.arr (cs.toArray.map fun c => Json.mkObj [("id", c.id), ("tool", c.tool), ("args", c.args)]))]
  | .llmFailed f => Json.mkObj [("k", "llm_failed"), ("f", Completion.toJson (.failed f))]
  | .toolDone r h n => Json.mkObj [("k", "tool_done"), ("id", r.callId), ("r", outcomeJson r.outcome), ("h", h), ("sz", n)]
  | .memoryReply k p => Json.mkObj [("k", "memory_reply"), ("key", k), ("p", p)]
  | .tick now => Json.mkObj [("k", "tick"), ("now", now)]
  | .gateDone pass h n => Json.mkObj [("k", "gate_done"), ("pass", pass), ("h", h), ("sz", n)]
  | .cancel => Json.mkObj [("k", "cancel")]

def SEvent.ofJson (j : Json) : Except String SEvent := do
  let nat (k : String) : Except String Nat := do (← j.getObjVal? k).getNat?
  match (← (← j.getObjVal? "k").getStr?) with
  | "deliver" => pure (.deliver (← ofName "channel" channels (← (← j.getObjVal? "ch").getStr?)) ⟨← nat "s", ← Payload.ofJson (← j.getObjVal? "p")⟩)
  | "llm_reply" =>
    let cs ← (← (← j.getObjVal? "calls").getArr?).toList.mapM fun c => do
      pure (⟨← (← c.getObjVal? "id").getNat?, ← (← c.getObjVal? "tool").getNat?, ← (← c.getObjVal? "args").getNat?⟩ : ToolCall)
    pure (.llmReply (← Payload.ofJson (← j.getObjVal? "t")) (← nat "u") cs (← (← j.getObjVal? "trunc").getBool?))
  | "llm_failed" =>
    match (← Completion.ofJson (← j.getObjVal? "f")) with
    | .failed f => pure (.llmFailed f)
    | .reply .. => throw "llm_failed record holds a reply"
  | "tool_done" => pure (.toolDone ⟨← nat "id", ← outcomeOfJson (← j.getObjVal? "r")⟩ (← nat "h") (← nat "sz"))
  | "memory_reply" => pure (.memoryReply (← nat "key") (← nat "p"))
  | "tick" => pure (.tick (← nat "now"))
  | "gate_done" => pure (.gateDone (← (← j.getObjVal? "pass").getBool?) (← nat "h") (← nat "sz"))
  | "cancel" => pure .cancel
  | k => throw s!"unknown event kind {k}"

/-- A journal record: an input event, or a text of the out-of-line store. -/
inductive Entry where
  | ev (e : SEvent) (src : Option String := none)   -- `src`: the inbox item this event admits (recorded with it, atomically)
  | put (h : Nat) (text : String)
  | header (text : String)             -- the run's limits, written first (a replay needs the profile it ran under)
  | record (kind : String) (json : String)   -- a record of the agent's own queue (a task, an ask): the last one for an id wins on replay

def Entry.toJson : Entry → Json
  | .ev e src => Json.mkObj (([("k", Json.str "ev"), ("e", SEvent.toJson e)] : List (String × Json)) ++ (match src with | some i => [("src", Json.str i)] | none => []))
  | .put h t => Json.mkObj [("k", "put"), ("h", h), ("t", t)]
  | .header t => Json.mkObj [("k", "meta"), ("t", t)]
  | .record kind j => Json.mkObj [("k", "rec"), ("kind", kind), ("j", j)]

def Entry.ofJson (j : Json) : Except String Entry := do
  match (← (← j.getObjVal? "k").getStr?) with
  | "ev" => pure (.ev (← SEvent.ofJson (← j.getObjVal? "e")) ((j.getObjVal? "src").toOption.bind (·.getStr?.toOption)))
  | "put" => pure (.put (← (← j.getObjVal? "h").getNat?) (← (← j.getObjVal? "t").getStr?))
  | "meta" => pure (.header (← (← j.getObjVal? "t").getStr?))
  | "rec" => pure (.record (← (← j.getObjVal? "kind").getStr?) (← (← j.getObjVal? "j").getStr?))
  | k => throw s!"unknown journal record kind {k}"

/-! ## The raw log port -/

/-- The contract: `append` returns only when the line is durable; `lines` returns the complete lines in order; `repair` drops a
partial line left by a crash. The two `test…` hooks exist only for the conformance suite. -/
structure LogBackend where
  name   : String
  append : String → IO Unit
  lines  : IO (Array String)
  repair : IO Unit
  tear   : Option (IO Unit) := none                 -- test hook: leave a partial line as a crash would
  corrupt : Option (Nat → IO Unit) := none          -- test hook: alter line i in place
  fenced  : Bool := false                           -- a second live writer is refused (rung-fleet `a-queue-has-one-writer`)
  acquire : IO Unit := pure ()                      -- take the writer's place; throws if another live writer holds it
  release : IO Unit := pure ()
  reset   : IO Unit := pure ()                      -- start a new, empty log (after the writer's place is taken, never before)

/-- Memory: a reference to an array of lines. `reopen` shares the storage, as a restart of the process would find it. -/
def memLog (store : IO.Ref (Array String)) (held : Option (IO.Ref Bool) := none) : LogBackend where
  name := "memory"
  fenced := held.isSome
  acquire := match held with
    | some h => do if ← h.get then throw (IO.userError "journal: another live writer holds this journal") else h.set true
    | none => pure ()
  release := match held with | some h => h.set false | none => pure ()
  reset := store.set #[]
  append l := store.modify (·.push l)
  lines := store.get
  repair := pure ()
  corrupt := some fun i => store.modify fun a => a.set! i (a[i]! ++ "x")

/-- A file: one `write` and `fsync` per line (the C substrate's `journalAppend`); a final fragment without a newline is torn. -/
def fileLog (path : String) : LogBackend where
  name := "file"
  append l := Lung.journalAppend path (l ++ "\n")
  lines := do
    if !(← System.FilePath.pathExists path) then return #[]
    let s ← IO.FS.readFile path
    pure (s.splitOn "\n").dropLast.toArray
  repair := do
    if !(← System.FilePath.pathExists path) then return
    let s ← IO.FS.readFile path
    let tail := ((s.splitOn "\n").getLast?).getD ""
    if tail.utf8ByteSize > 0 then Lung.journalTruncate path (s.utf8ByteSize - tail.utf8ByteSize).toUInt64
  tear := some do
    let h ← IO.FS.Handle.mk path .append
    h.putStr "{\"k\":\"ev\",\"e\":{\"k\":\"ti"; h.flush
  corrupt := some fun i => do
    let s ← IO.FS.readFile path
    let ls := (s.splitOn "\n").toArray
    IO.FS.writeFile path ("\n".intercalate (ls.set! i (ls[i]! ++ "x")).toList)

/-- A file with a writer's lock: an exclusive `flock` on `<path>.lock`, held for as long as the journal is open (a dead process releases it), so
two live processes can never append to one journal and break its chain. -/
def fileLogFenced (path : String) : IO LogBackend := do
  let held ← IO.mkRef (none : Option IO.FS.Handle)
  pure { fileLog path with
    fenced := true
    acquire := do
      let h ← IO.FS.Handle.mk (path ++ ".lock") .write
      unless ← h.tryLock (exclusive := true) do
        throw (IO.userError s!"journal: another live process holds {path} (it is being written; recover only after it has stopped)")
      held.set (some h)
    release := do held.set none
    reset := do IO.FS.writeFile path "" }

/-- Is a writer alive on this journal? It is when its `flock` is held; a crashed or finished writer has let go (the OS releases it). Reads only. -/
def writerLive (path : String) : IO Bool := do
  unless ← System.FilePath.pathExists (path ++ ".lock") do return false
  let h ← IO.FS.Handle.mk (path ++ ".lock") .append
  if ← h.tryLock (exclusive := true) then
    h.unlock
    return false
  return true

/-! ## The chained journal: the head binds the prefix; opening verifies it -/

structure Journal where
  raw   : LogBackend
  chain : IO.Ref String
  count : IO.Ref Nat
  signPath : Option String := none     -- the journal's path when its head is signed after every append (the signer is another port: HMAC key, `Lung.Sign`)

private def dropChain (j : Json) : Json :=
  match j with
  | .obj kvs => Json.mkObj (kvs.toList.filter (fun kv => kv.1 != "c"))
  | other => other

def sealRecord (prev : String) (e : Entry) : String × String :=
  let body := e.toJson
  let c := Lung.sha256Hex (prev ++ "\n" ++ body.compress)
  ((body.setObjVal! "c" (Json.str c)).compress, c)

/-- Open a journal over a backend: drop a torn tail, verify the whole chain (fail closed), return what it holds. -/
def Journal.open (raw : LogBackend) (signPath : Option String := none) (writer : Bool := true) (fresh : Bool := false) :
    IO (Journal × Array Entry) := do
  if writer then raw.acquire     -- one live writer per journal
  if fresh then                  -- only after the place is ours: a refused second process must not touch the live journal
    raw.reset
    if let some sp := signPath then (IO.FS.removeFile (Lung.Sign.sigPath sp)).catchExceptions fun _ => pure ()
  raw.repair
  let mut chain := Lung.genesis
  let mut out : Array Entry := #[]
  let mut heads : Array String := #[]
  let mut i := 0
  for l in ← raw.lines do
    i := i + 1
    let j ← match Json.parse l with
      | .ok j => pure j
      | .error err => throw (IO.userError s!"journal: unparseable record {i} ({err})")
    let c ← match j.getObjVal? "c" >>= Json.getStr? with
      | .ok c => pure c
      | .error _ => throw (IO.userError s!"journal: record {i} has no chain hash")
    let body := dropChain j
    if Lung.sha256Hex (chain ++ "\n" ++ body.compress) != c then
      throw (IO.userError s!"journal: chain broken at record {i} (edited, reordered, or missing record)")
    match Entry.ofJson body with
    | .ok e => out := out.push e
    | .error err => throw (IO.userError s!"journal: bad record {i} ({err})")
    chain := c
    heads := heads.push c
  -- the signature must match the chain: a journal rewritten or cut back is refused (fails closed)
  if let some sp := signPath then
    match ← Lung.Sign.verify sp Lung.genesis heads with
    | .unsigned =>
      if (← IO.getEnv "LUNG_REQUIRE_SIG").isSome && out.size > 0 then throw (IO.userError "journal has no signature and LUNG_REQUIRE_SIG is set")
    | .signed at_ tail => IO.eprintln s!"[journal] signature ok (signed at record {at_}{if tail > 0 then s!", {tail} unsigned record(s) follow" else ""})"
  pure ({ raw, chain := ← IO.mkRef chain, count := ← IO.mkRef out.size, signPath }, out)

/-- Append a record durably and advance the head. Returns when the backend has acknowledged. -/
def Journal.append (j : Journal) (e : Entry) : IO Unit := do
  let (line, c) := sealRecord (← j.chain.get) e
  j.raw.append line
  j.chain.set c
  j.count.modify (· + 1)
  if let some sp := j.signPath then Lung.Sign.sign sp (← j.count.get) c      -- the head is signed after every append

def Journal.head (j : Journal) : IO String := j.chain.get

/-- Give up the writer's place (a process that ends does it by dying). -/
def Journal.release (j : Journal) : IO Unit := j.raw.release

/-! ## The conformance suite: what every backend must pass -/

/-- `mk` opens a fresh, empty instance of a backend and returns a function that reopens the same storage. -/
def conformance (name : String) (mk : IO (LogBackend × IO LogBackend)) (quiet : Bool := false) : IO Bool := do
  let (b, reopen) ← mk
  let mut ok := true
  let check (what : String) (c : Bool) : IO Bool := do
    unless c || quiet do IO.eprintln s!"[journal conformance] {name}: FAILED: {what}"
    pure c
  ok := (← check "an empty log reads empty" ((← b.lines).size == 0)) && ok
  ok := (← check "the backend fences writers" b.fenced) && ok
  let (j, _) ← Journal.open b
  let evs : List SEvent := [.deliver .owner ⟨1, .ref 3 10⟩, .llmReply (.ref 4 5) 9 [⟨0, 1, 5⟩] false, .toolDone ⟨0, .ok 2⟩ 6 2, .gateDone false 8 3, .cancel]
  for e in evs do j.append (.ev e)
  j.append (.put 7 "text with \"quotes\" and a newline\n and unicode é")
  let h1 ← j.head
  ok := (← check "append: lines come back in order, none lost or added" ((← b.lines).size == evs.length + 1)) && ok
  -- one live writer: a second opener is refused while the first holds the journal, and admitted once it lets go
  let second ← (Journal.open (← reopen)).toBaseIO
  ok := (← check "a second live writer is refused" (match second with | .error _ => true | .ok _ => false)) && ok
  j.release
  -- durability: reopening the same storage yields the same records and the same head
  let (j2, es) ← Journal.open (← reopen)
  ok := (← check "durable: a reopened journal holds every acknowledged record" (es.size == evs.length + 1)) && ok
  ok := (← check "the head is a function of the log (reopen gives the same head)" ((← j2.head) == h1)) && ok
  ok := (← check "the codec round-trips the events" (es.toList.take evs.length |>.zip evs |>.all fun (a, e) => match a with | .ev x _ => (SEvent.toJson x).compress == (SEvent.toJson e).compress | _ => false)) && ok
  ok := (← check "the text record round-trips" (match es[evs.length]? with | some (.put 7 t) => t == "text with \"quotes\" and a newline\n and unicode é" | _ => false)) && ok
  -- the head binds the prefix: one more record changes it
  j2.append (.ev (.tick 1))
  ok := (← check "the head changes with every record" ((← j2.head) != h1)) && ok
  j2.release
  -- a torn tail is dropped, never half-read
  if let some tear := b.tear then
    tear
    let (j3, es3) ← Journal.open (← reopen)
    j3.release
    ok := (← check "a torn tail is dropped, the acknowledged records survive" (es3.size == evs.length + 2)) && ok
  -- tampering fails closed
  if let some corrupt := b.corrupt then
    corrupt 1
    let r ← (Journal.open (← reopen)).toBaseIO
    if let .ok (j4, _) := r then j4.release
    ok := (← check "an altered record breaks the chain (fails closed)" (match r with | .error _ => true | .ok _ => false)) && ok
  pure ok

def selfTest : IO UInt32 := do
  let mem ← conformance "memory" do
    let store ← IO.mkRef #[]
    let held ← IO.mkRef false
    pure (memLog store (some held), pure (memLog store (some held)))
  let file ← conformance "file" do
    let p := s!"/tmp/lung-conformance-{← IO.monoNanosNow}.journal"
    IO.FS.writeFile p ""
    let b ← fileLogFenced p
    pure (b, fileLogFenced p)
  -- the suite can fail: a backend that silently loses the third record, one that forgets on reopen, and one that lets two writers in
  let lossy ← conformance "lossy" (quiet := true) do
    let store ← IO.mkRef #[]
    let held ← IO.mkRef false
    let b := { memLog store (some held) with append := fun l => store.modify fun a => if a.size == 2 then a else a.push l }
    pure (b, pure b)
  let nodur ← conformance "forgetful" (quiet := true) do
    let store ← IO.mkRef #[]
    let fresh ← IO.mkRef #[]
    let held ← IO.mkRef false
    pure (memLog store (some held), pure (memLog fresh (some held)))        -- a reopen that does not find what was acknowledged
  let unfenced ← conformance "unfenced" (quiet := true) do
    let store ← IO.mkRef #[]
    pure (memLog store, pure (memLog store))
  if lossy || nodur || unfenced then IO.eprintln "journal conformance: the suite accepted a broken backend (it cannot fail)"; return 1
  if mem && file then IO.println "journal conformance: memory and file backends keep the LogPort contract (order, durability, one live writer, head binding, torn tail, tamper): ok"; return 0
  else return 1

end Lung.Jnl
