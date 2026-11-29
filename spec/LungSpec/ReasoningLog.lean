import Lean.Data.Json
import LungSpec.JsonBridge
import LungSpec.Codec
import LungSpec.CallNumbers
import LungSpec.ReasoningText
/-! # The reasoning log: the record of one call's reasoning text and what is written for it (part 2 of 3; part 1 is `LungSpec.ReasoningText`, part 3 `LungSpec.ReasoningTier`)

Decision: `docs/decisions/0021-reasoning-log.md`. The count of reasoning tokens is not here: it is `LungSpec.CallNumbers.Call.reasoning`, the field of the call's `usage` record.

The reasoning TEXT is kept out of the chain, in a file named by its own hash beside the journal (`<journal>.reasoning/<sha256>`, written, then the record that names it): the **record** (`Rec`, journal
kind `reasoning`, one per call that had any reasoning) keeps the hash and the size, never the text, so the text can leave the host without touching the chain, and the chain still verifies. The model never
reads it: it is no block of the context, no event, no handle in the store, so the next request is byte for byte what it would be without the log (the handler suite checks it against a real run).

* **What a record says** (`Rec`): `stored` (the hash of the text and its bytes), or `absent` (the provider counted reasoning tokens and returned no text: a count is all there is, and it says so).
* **What is written** (`plan`): the whole text, cleaned (`ReasoningText.clean`: shape and exact secret values) and never cut, under its hash; the record's hash is the hash of exactly those bytes and a file name
  (`plan_stored`), a call with no reasoning at all writes nothing (`plan_none`), and **a count with no text is recorded as absent, not as an empty text** (`plan_not_returned`).
* **How long it lives** is `LungSpec.ReasoningTier`.

What is **not** proved: that the hash function is SHA-256 (the substrate's, a boundary), that the file written is the text (the handler), that the archive host keeps the bytes. -/
open Lean
open LungSpec.LeanRecords (jstr jnat jnat_of)

namespace LungSpec.ReasoningLog

/-- The record of one call's reasoning text. -/
inductive Rec where
  | stored (hash : String) (bytes : Nat)
  | absent
  deriving DecidableEq

def kind : String := "reasoning"

def Rec.toJson : Rec → Json
  | .stored h b => Json.mkObj [("s", "stored"), ("h", Json.str h), ("n", (b : Json))]
  | .absent => Json.mkObj [("s", "absent")]

def Rec.ofJson (j : Json) : Option Rec :=
  match LeanRecords.jstr j "s" with
  | "stored" => some (.stored (LeanRecords.jstr j "h") (LeanRecords.jnat j "n"))
  | "absent" => some .absent
  | _ => none

theorem jstr_of {j : Json} {k : String} {s : String} (h : j.getObjVal? k = .ok (Json.str s)) : LeanRecords.jstr j k = s :=
  LeanRecords.jstr_of h

theorem rec_roundtrip (r : Rec) : Rec.ofJson r.toJson = some r := by
  cases r with
  | stored h b =>
    have g : ∀ {k : String} {v : Json}, (k, v) ∈ [("s", Json.str "stored"), ("h", Json.str h), ("n", (b : Json))] →
        (Rec.toJson (.stored h b)).getObjVal? k = .ok v := fun hm => LeanRecords.mkObj_get _ ["s", "h", "n"] rfl (by decide) hm
    have e0 : (Rec.toJson (.stored h b)).getObjVal? "s" = .ok (Json.str "stored") := g (by simp)
    have e1 : (Rec.toJson (.stored h b)).getObjVal? "h" = .ok (Json.str h) := g (by simp)
    have e2 : (Rec.toJson (.stored h b)).getObjVal? "n" = .ok (b : Json) := g (by simp)
    simp [Rec.ofJson, jstr_of e0, jstr_of e1, LeanRecords.jnat_of e2]
  | absent =>
    have g : ∀ {k : String} {v : Json}, (k, v) ∈ [("s", Json.str "absent")] →
        (Rec.toJson .absent).getObjVal? k = .ok v := fun hm => LeanRecords.mkObj_get _ ["s"] rfl (by decide) hm
    have e0 : (Rec.toJson .absent).getObjVal? "s" = .ok (Json.str "absent") := g (by simp)
    simp [Rec.ofJson, jstr_of e0]

/-- The journal entry: the agent's own record, invisible to queue readers and to `rebuild`. -/
def Rec.toEntry (r : Rec) : Entry := .record kind r.toJson.compress

/-- A journal entry as a reasoning record; any other, or a body that does not read, is none. -/
def Rec.ofEntry : Entry → Option Rec
  | .record k j => if k == kind then (Json.parse j).toOption.bind Rec.ofJson else none
  | _ => none

theorem ofEntry_toEntry (r : Rec) (hp : Json.parse r.toJson.compress = .ok r.toJson) : Rec.ofEntry r.toEntry = some r := by
  simp [Rec.toEntry, Rec.ofEntry, hp, rec_roundtrip, Except.toOption, Option.bind]

/-- **It is not a number of the call**: the per-call numbers' reader (`CallNumbers.Rec.ofEntry`) takes no notice of it, so the totals and the table are what they were. -/
theorem not_a_number (j : String) : LungSpec.CallNumbers.Rec.ofEntry (.record kind j) = none :=
  LungSpec.CallNumbers.ofEntry_other kind j (by decide) (by decide)

/-! ## What is written for a call -/

/-- What the handler is told: the file to write, `(hash, text)` for `<journal>.reasoning/<hash>` (when there is one), and the record that names it. -/
structure Plan where
  record : Rec
  write : Option (String × String)

/-- A file name the hash function gave is a name: 64 lower-case hex digits (nothing that can climb out of the directory). -/
def validHash (h : String) : Bool := h.length == 64 && h.all fun c => c.isDigit || ('a' ≤ c && c ≤ 'f')

/-- The plan for one call: its reasoning text (`ReasoningText.ofAnswer`), the tokens the provider counted, the secret values the run was given and the hash function.
A hash that is not a file name plans nothing (the handler is never asked to write a path the hash chose). -/
def plan (hash : String → String) (vals : List String) (text : Option String) (tokens : Option Nat) : Option Plan :=
  match text with
  | some t =>
    let c := ReasoningText.clean vals t
    if validHash (hash c) then some ⟨.stored (hash c) c.utf8ByteSize, some (hash c, c)⟩ else none
  | none => if 0 < tokens.getD 0 then some ⟨.absent, none⟩ else none

theorem plan_none (hash : String → String) (vals : List String) (tokens : Option Nat) (h : tokens.getD 0 = 0) :
    plan hash vals none tokens = none := by
  simp [plan, h]

/-- **A count with no text is recorded as that**, never as an empty text. -/
theorem plan_not_returned (hash : String → String) (vals : List String) (tokens : Option Nat) (h : 0 < tokens.getD 0) :
    plan hash vals none tokens = some ⟨.absent, none⟩ := by
  simp [plan, h]

/-- **The whole cleaned text is written, under the hash of exactly that text, the record names that file, and the name is a file name.** -/
theorem plan_stored (hash : String → String) (vals : List String) (t : String) (p : Plan) (tokens : Option Nat)
    (hp : plan hash vals (some t) tokens = some p) :
    p.write = some (hash (ReasoningText.clean vals t), ReasoningText.clean vals t) ∧ validHash (hash (ReasoningText.clean vals t)) = true ∧
      p.record = .stored (hash (ReasoningText.clean vals t)) (ReasoningText.clean vals t).utf8ByteSize := by
  unfold plan at hp
  simp only at hp
  split at hp
  · rename_i hv
    simp at hp; subst hp; exact ⟨rfl, hv, rfl⟩
  · simp at hp

end LungSpec.ReasoningLog
