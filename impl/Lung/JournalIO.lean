import Lung.Runtime
import Lean.Data.Json
/-! On-disk journal: one JSON object per line (JSONL), write-ahead. Entries are runtime actions
(`LungSpec.Action`) and `put` records for the out-of-line content store. Parsing is untrusted
input (trust-boundary.md); a bad line aborts recovery rather than guessing. -/
open LungSpec Lean

namespace Lung

def Payload.toJson : Payload → Json
  | .ref h => Json.mkObj [("ref", h)]
  | .status .failed => Json.mkObj [("status", "failed")]
  | .status .exhausted => Json.mkObj [("status", "exhausted")]

def Payload.ofJson (j : Json) : Except String Payload :=
  match j.getObjVal? "ref" with
  | .ok h => do pure (.ref (← h.getNat?))
  | .error _ => do
    match (← (← j.getObjVal? "status").getStr?) with
    | "failed" => pure (.status .failed)
    | "exhausted" => pure (.status .exhausted)
    | s => throw s!"unknown status {s}"

def Action.toJson : Action → Json
  | .run a => Json.mkObj [("k", "run"), ("a", a)]
  | .complete a r =>
    Json.mkObj [("k", "complete"), ("a", a),
      ("r", match r with | some p => Payload.toJson p | none => Json.null)]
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
    let rj ← j.getObjVal? "r"
    let r ← match rj with
      | .null => pure none
      | _ => some <$> Payload.ofJson rj
    pure (.act (.complete a r))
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
