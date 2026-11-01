import Lung.Runtime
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

/-- A journal line: an action, or a content-store record. -/
inductive Entry where
  | act (x : Action)
  | put (h : Nat) (text : String)

def Entry.toJson : Entry → Json
  | .act x => Action.toJson x
  | .put h t => Json.mkObj [("k", "put"), ("h", h), ("t", t)]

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
  | "put" => pure (.put (← (← j.getObjVal? "h").getNat?) (← (← j.getObjVal? "t").getStr?))
  | k => throw s!"unknown journal entry kind {k}"

def readJournal (path : String) : IO (Array Entry) := do
  let s ← IO.FS.readFile path
  let mut out := #[]
  for l in s.splitOn "\n" do
    if l.trimAscii.isEmpty then continue
    match Json.parse l >>= Entry.ofJson with
    | .ok e => out := out.push e
    | .error err => throw (IO.userError s!"journal: bad line ({err}): {l.take 80}")
  return out

end Lung
