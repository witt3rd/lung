import Lung.Runtime
import Lung.Durable
import Lung.Sign
import Lean.Data.Json
/-! On-disk journal: one JSON object per line (JSONL), write-ahead. Entries are runtime actions
(`LungSpec.Action`) and `put` records for the out-of-line content store. Parsing is untrusted
input (trust-boundary.md); a bad line aborts recovery rather than guessing. -/
open LungSpec Lean

namespace Lung

def failureKinds : List (String × FailureKind) :=
  [("content_policy", .contentPolicy), ("refusal", .refusal), ("auth", .auth),
   ("forbidden", .forbidden), ("overflow", .overflow), ("quota", .quota), ("config", .config),
   ("provider", .provider), ("doom_loop", .doomLoop), ("interrupted", .interrupted),
   ("budget_exhausted", .budgetExhausted), ("oversized", .oversized), ("not_accepting", .notAccepting)]

def providerClasses : List (String × ProviderClass) :=
  [("rate_limit", .rateLimit), ("overloaded", .overloaded), ("transport", .transport),
   ("timeout", .timeout), ("auth", .auth), ("quota", .quota), ("config", .config),
   ("refused", .refused), ("overflow", .overflow), ("invalid", .invalid), ("output", .output),
   ("interrupted", .interrupted)]

def nameOf {α : Type} [DecidableEq α] (tbl : List (String × α)) (x : α) : String :=
  (tbl.find? (·.2 == x)).map (·.1) |>.getD "?"

def ofName {α : Type} (what : String) (tbl : List (String × α)) (n : String) : Except String α :=
  match tbl.find? (·.1 == n) with
  | some (_, v) => pure v
  | none => throw s!"unknown {what} {n}"

def Payload.toJson : Payload → Json
  | .ref h sz => Json.mkObj [("ref", h), ("size", sz)]
  | .failure k => Json.mkObj [("failure", nameOf failureKinds k)]

def Payload.ofJson (j : Json) : Except String Payload :=
  match j.getObjVal? "ref" with
  | .ok h => do pure (.ref (← h.getNat?) (← (← j.getObjVal? "size").getNat?))
  | .error _ => do
    pure (.failure (← ofName "failure kind" failureKinds (← (← j.getObjVal? "failure").getStr?)))

def Completion.toJson : Completion → Json
  | .reply p u => Json.mkObj [("reply", Payload.toJson p), ("usage", u)]
  | .failed f =>
    Json.mkObj [("failed", Json.mkObj [("cls", nameOf providerClasses f.cls),
      ("retry_after_ms", match f.retryAfterMs with | some n => Json.num n | none => Json.null)])]

def Completion.ofJson (j : Json) : Except String Completion :=
  match j.getObjVal? "reply" with
  | .ok p => do
    pure (.reply (← Payload.ofJson p) (← (← j.getObjVal? "usage").getNat?))
  | .error _ => do
    let f ← j.getObjVal? "failed"
    let cls ← ofName "provider class" providerClasses (← (← f.getObjVal? "cls").getStr?)
    let ra ← match (← f.getObjVal? "retry_after_ms") with
      | .null => pure none
      | n => some <$> n.getNat?
    pure (.failed ⟨cls, ra⟩)

def Action.toJson : Action → Json
  | .run a => Json.mkObj [("k", "run"), ("a", a)]
  | .complete a r => Json.mkObj [("k", "complete"), ("a", a), ("r", Completion.toJson r)]
  | .inject a e =>
    Json.mkObj [("k", "inject"), ("a", a), ("s", e.sender), ("p", Payload.toJson e.payload)]
  | .cancel a => Json.mkObj [("k", "cancel"), ("a", a)]

/-- A journal line: an action, or a content-store record. -/
inductive Entry where
  | act (x : Action)
  | put (h : Nat) (text : String)
  | restart (a : Nat)          -- the supervisor replaced a failed child (`Agent.restart`)

def Entry.toJson : Entry → Json
  | .act x => Action.toJson x
  | .put h t => Json.mkObj [("k", "put"), ("h", h), ("t", t)]
  | .restart a => Json.mkObj [("k", "restart"), ("a", a)]

def Entry.ofJson (j : Json) : Except String Entry := do
  match (← (← j.getObjVal? "k").getStr?) with
  | "run" => pure (.act (.run (← (← j.getObjVal? "a").getNat?)))
  | "complete" =>
    let a ← (← j.getObjVal? "a").getNat?
    pure (.act (.complete a (← Completion.ofJson (← j.getObjVal? "r"))))
  | "inject" =>
    let a ← (← j.getObjVal? "a").getNat?
    let s ← (← j.getObjVal? "s").getNat?
    pure (.act (.inject a ⟨s, ← Payload.ofJson (← j.getObjVal? "p")⟩))
  | "cancel" => pure (.act (.cancel (← (← j.getObjVal? "a").getNat?)))
  | "put" => pure (.put (← (← j.getObjVal? "h").getNat?) (← (← j.getObjVal? "t").getStr?))
  | "restart" => pure (.restart (← (← j.getObjVal? "a").getNat?))
  | k => throw s!"unknown journal entry kind {k}"

/-! ### Durable, tamper-evident framing

Each record is one line: the entry's JSON plus a field `c`, the **chain hash**
`c_i = sha256(c_{i-1} ++ "\n" ++ body_i)` where `body_i` is the entry's compact JSON without `c`
and `c_0 = sha256("lung-journal-v1")`. Appends are one `write` + `fsync`. A reader verifies the whole
chain: an edited, deleted, reordered or inserted record breaks it (fail closed). A final fragment
without a newline is a **torn tail** (a crash mid-write) and is dropped. -/

def genesis : String := sha256Hex "lung-journal-v1"

private def dropChain (j : Json) : Json :=
  match j with
  | .obj kvs => Json.mkObj (kvs.toList.filter (fun kv => kv.1 != "c"))
  | other => other

/-- The line for an entry after chain hash `prev`, and the new chain hash. -/
def sealLine (prev : String) (e : Entry) : String × String :=
  let body := e.toJson
  let c := sha256Hex (prev ++ "\n" ++ body.compress)
  ((body.setObjVal! "c" (Json.str c)).compress ++ "\n", c)

/-- Append one entry durably and advance the chain. -/
def appendEntry (path : String) (chain : IO.Ref String) (count : IO.Ref Nat) (e : Entry) : IO Unit := do
  let (line, c) := sealLine (← chain.get) e
  journalAppend path line
  chain.set c
  count.modify (· + 1)
  Lung.Sign.sign path (← count.get) c        -- the chain head is signed after every append

/-- What a journal file holds after verification. -/
structure Loaded where
  entries   : Array Entry
  chain     : String   -- chain hash after the last good record
  goodBytes : Nat      -- bytes of verified records
  tornBytes : Nat      -- bytes of a dropped torn tail
  heads     : Array String := #[]   -- chain hash after each record (heads[i] after record i+1), for the signature check

def loadJournal (path : String) : IO Loaded := do
  let s ← IO.FS.readFile path
  let pieces := s.splitOn "\n"
  let tail := pieces.getLast?.getD ""
  let complete := pieces.dropLast
  let mut out := #[]
  let mut chain := genesis
  let mut good := 0
  let mut i := 0
  let mut heads : Array String := #[]
  for l in complete do
    i := i + 1
    if l.trimAscii.isEmpty then throw (IO.userError s!"journal: empty record at line {i}")
    let j ← match Json.parse l with
      | .ok j => pure j
      | .error err => throw (IO.userError s!"journal: unparseable record at line {i} ({err})")
    let c ← match j.getObjVal? "c" >>= Json.getStr? with
      | .ok c => pure c
      | .error _ => throw (IO.userError s!"journal: record {i} has no chain hash")
    let body := dropChain j
    if sha256Hex (chain ++ "\n" ++ body.compress) != c then
      throw (IO.userError s!"journal: chain broken at record {i} (edited, reordered, or missing record)")
    match Entry.ofJson body with
    | .ok e => out := out.push e
    | .error err => throw (IO.userError s!"journal: bad record {i} ({err})")
    chain := c
    heads := heads.push c
    good := good + l.utf8ByteSize + 1
  return { entries := out, chain, goodBytes := good, tornBytes := tail.utf8ByteSize, heads }

end Lung
