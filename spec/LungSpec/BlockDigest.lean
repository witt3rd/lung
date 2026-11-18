import Lean.Data.Json
/-! # BlockDigest: the pool's blocks, reported by the harness itself

On 2026-11-17 seventeen of 53 pool outcomes in a day were `blocked`, most of them good changes refused for reasons they did not cause, and nobody saw them unless a person read the outcomes. `lung-queue blocks CURSORFILE` (`impl/Lung/PoolQueue.lean`, a boundary that moves bytes) prints what this module decides: the outcomes the queue holds, read as typed rows; which are new since the last look (a cursor, the largest message id seen); which of those are blocked; the text; and the exit code.

Code decides on typed data only. A row's `outcome` is the word the worker's typed outcome record carries (`landed`, `blocked`, ...): it is compared whole, never searched. The `what` text is carried into the report verbatim and never read. There is no word list and no threshold.

A line that does not decode (not JSON, or no `msg_id`, `id` or `body.outcome`, or a field of the wrong type) is SKIPPED and COUNTED (`Digest.skipped`), never guessed at. A field that is absent from `body` or `null` there (`kind`, `what`, `rounds`, `calls`, `spentPico`; a landed row has no `what`; the pool's own end report carries `null` numbers because the worker reported none) reads as the empty text or zero, so such a block is listed and never hidden; a field that is present with the wrong type is an undecodable line.

The cursor: a missing cursor file means "from now" (`startCursor`): the cursor starts at the largest message id present and nothing is reported, so a first run is quiet. A cursor file that is not a number is refused, not guessed at.

Theorems:
* `digest_blocked_sound`, `digest_blocked_complete`: a listed row is a blocked row beyond the cursor, and every decodable blocked row beyond the cursor is listed.
* `digest_cursor_monotone`, `digest_cursor_stable`: the new cursor is never below the old, and digesting the same lines again from the new cursor lists nothing: the same block is never reported twice.
* `digest_counts`: landed, other, blocked and skipped add up to exactly the lines that are beyond the cursor or undecodable.
* `render_header`, `render_lines`: the text is the header and one line per blocked row.
* `exitCode_quiet`, `exitCode_blocked`: no blocked row exits 0, some exits 10.
* `startCursor_missing_quiet`, `startCursor_some`, `witness_cursorOf`: a first run, with no cursor file, lists nothing; a cursor file is the number it holds (white space around it is ignored) or refused.
* `natOf_null`, `natOf_absent`, `natOf_wrong_type`, `witness_null_numbers`, `witness_null_numbers_listed`: a `null` number reads as zero as an absent one does; a number of the wrong type is still no reading; a blocked row whose numbers are all `null` decodes and is listed, and a row with a number of the wrong type is skipped and counted.
Each has a witness over small concrete rows (`witness_*`). -/
namespace LungSpec
namespace BlockDigest
open Lean

/-- One finished item of the pool, as `lung-queue outcomes` prints it. -/
structure Row where
  msgId : Nat
  id : String
  host : String
  outcome : String
  kind : String
  what : String
  rounds : Nat
  calls : Nat
  spentPico : Nat
  deriving Repr, DecidableEq

/-- A text field of an object: absent or null is the empty text, a string is itself, anything else is not a reading. -/
def textOf (j : Json) (k : String) : Option String :=
  match j.getObjVal? k with
  | .error _ => some ""
  | .ok .null => some ""
  | .ok (.str s) => some s
  | .ok _ => none

/-- A whole-number field of an object: absent or null (a number the worker did not report, which `PoolEvent.event` writes as `null`) is zero, a natural number is itself, anything else is not a reading. -/
def natOf (j : Json) (k : String) : Option Nat :=
  match j.getObjVal? k with
  | .error _ => some 0
  | .ok .null => some 0
  | .ok v => v.getNat?.toOption

/-- A line read as a row, or nothing. `msg_id`, `id`, and `body.outcome` must be there. -/
def decodeRow (j : Json) : Option Row := do
  let m ← (j.getObjVal? "msg_id").toOption >>= (·.getNat?.toOption)
  let i ← (j.getObjVal? "id").toOption >>= fun v => match v with | .str s => some s | _ => none
  let h ← textOf j "host"
  let b ← (j.getObjVal? "body").toOption
  let o ← (b.getObjVal? "outcome").toOption >>= fun v => match v with | .str s => some s | _ => none
  let kd ← textOf b "kind"
  let w ← textOf b "what"
  let r ← natOf b "rounds"
  let c ← natOf b "calls"
  let s ← natOf b "spentPico"
  pure ⟨m, i, h, o, kd, w, r, c, s⟩

/-- A line of the queue's answer as JSON; a line that is not JSON is `null`, which decodes to no row (so it is skipped and counted). -/
def ofLine (s : String) : Json := (Json.parse s).toOption.getD .null

theorem ofLine_of_error (s e : String) (h : Json.parse s = .error e) : ofLine s = .null := by
  simp [ofLine, h, Except.toOption]

theorem decodeRow_null : decodeRow .null = none := by
  rfl

/-- What one look at the queue found. -/
structure Digest where
  /-- The new blocked rows, in message-id order. -/
  blocked : List Row
  landed : Nat
  other : Nat
  skipped : Nat
  cursor : Nat
  deriving Repr, DecidableEq

def isBlocked (r : Row) : Bool := r.outcome == "blocked"
def isLanded (r : Row) : Bool := r.outcome == "landed"
def isOther (r : Row) : Bool := !(r.outcome == "blocked") && !(r.outcome == "landed")

/-- Insert a row before the first row with a larger id (structural, so the witnesses reduce). -/
def insertRow (r : Row) : List Row → List Row
  | [] => [r]
  | x :: xs => if r.msgId ≤ x.msgId then r :: x :: xs else x :: insertRow r xs

/-- Rows in message-id order (insertion sort). -/
def sortRows : List Row → List Row
  | [] => []
  | r :: rs => insertRow r (sortRows rs)

theorem mem_insertRow (r x : Row) (l : List Row) : x ∈ insertRow r l ↔ x = r ∨ x ∈ l := by
  induction l with
  | nil => simp [insertRow]
  | cons y ys ih =>
    unfold insertRow
    split
    · simp
    · simp [ih, or_left_comm]

theorem mem_sortRows (x : Row) (l : List Row) : x ∈ sortRows l ↔ x ∈ l := by
  induction l with
  | nil => simp [sortRows]
  | cons y ys ih => simp [sortRows, mem_insertRow, ih]

theorem length_insertRow (r : Row) (l : List Row) : (insertRow r l).length = l.length + 1 := by
  induction l with
  | nil => simp [insertRow]
  | cons y ys ih => unfold insertRow; split <;> simp [ih]

theorem length_sortRows (l : List Row) : (sortRows l).length = l.length := by
  induction l with
  | nil => simp [sortRows]
  | cons y ys ih => simp [sortRows, length_insertRow, ih]

/-- The rows the lines decode to, and how many lines do not. -/
def decoded (lines : List Json) : List Row := lines.filterMap decodeRow

/-- The largest message id among rows, from a start. -/
def maxId (start : Nat) (rows : List Row) : Nat := rows.foldl (fun m r => max m r.msgId) start

/-- The digest of the queue's lines since a cursor. -/
def digest (cursor : Nat) (lines : List Json) : Digest :=
  let rows := decoded lines
  let fresh := rows.filter fun r => decide (cursor < r.msgId)
  { blocked := sortRows (fresh.filter isBlocked)
    landed := (fresh.filter isLanded).length
    other := (fresh.filter isOther).length
    skipped := lines.length - rows.length
    cursor := maxId cursor rows }

/-! ## The digest is sound, complete, monotone and stable -/

theorem digest_blocked_sound (cursor : Nat) (lines : List Json) (r : Row) (h : r ∈ (digest cursor lines).blocked) :
    r.outcome = "blocked" ∧ cursor < r.msgId := by
  simp only [digest, mem_sortRows, List.mem_filter, decoded, decide_eq_true_eq, isBlocked, beq_iff_eq] at h
  exact ⟨h.2, h.1.2⟩

theorem digest_blocked_complete (cursor : Nat) (lines : List Json) (j : Json) (r : Row) (hj : j ∈ lines) (hr : decodeRow j = some r)
    (ho : r.outcome = "blocked") (hc : cursor < r.msgId) : r ∈ (digest cursor lines).blocked := by
  simp only [digest, mem_sortRows, List.mem_filter, decoded, decide_eq_true_eq, isBlocked, beq_iff_eq, List.mem_filterMap]
  exact ⟨⟨⟨j, hj, hr⟩, hc⟩, ho⟩

private theorem maxId_ge_start (rows : List Row) : ∀ s, s ≤ maxId s rows := by
  induction rows with
  | nil => intro s; simp [maxId]
  | cons r rest ih =>
    intro s
    have := ih (max s r.msgId)
    simp only [maxId, List.foldl_cons] at this ⊢
    omega

private theorem maxId_ge_mem (rows : List Row) : ∀ s r, r ∈ rows → r.msgId ≤ maxId s rows := by
  induction rows with
  | nil => intro s r h; cases h
  | cons x rest ih =>
    intro s r h
    simp only [maxId, List.foldl_cons]
    cases List.mem_cons.mp h with
    | inl e =>
      subst e
      have := maxId_ge_start rest (max s r.msgId)
      simp only [maxId] at this
      omega
    | inr m => exact ih (max s x.msgId) r m

theorem digest_cursor_monotone (cursor : Nat) (lines : List Json) : cursor ≤ (digest cursor lines).cursor := by
  simp only [digest]
  exact maxId_ge_start _ _

/-- Looking again from the new cursor lists nothing: the same block is never reported twice. -/
theorem digest_cursor_stable (cursor : Nat) (lines : List Json) :
    (digest (digest cursor lines).cursor lines).blocked = [] := by
  have key : ∀ r ∈ (digest (digest cursor lines).cursor lines).blocked, False := by
    intro r h
    have h1 := digest_blocked_sound _ _ r h
    have h2 := h1.2
    simp only [digest] at h2
    simp only [digest, decoded, mem_sortRows, List.mem_filter, List.mem_filterMap] at h
    obtain ⟨⟨⟨j, _, hj⟩, _⟩, _⟩ := h
    have := maxId_ge_mem (decoded lines) cursor r (List.mem_filterMap.mpr ⟨j, ‹_›, hj⟩)
    omega
  cases hb : (digest (digest cursor lines).cursor lines).blocked with
  | nil => rfl
  | cons x xs => exact (key x (by rw [hb]; simp)).elim

private theorem three_way (rows : List Row) :
    (rows.filter isBlocked).length + (rows.filter isLanded).length + (rows.filter isOther).length = rows.length := by
  induction rows with
  | nil => simp
  | cons r rest ih =>
    by_cases hb : r.outcome = "blocked"
    · have e1 : isBlocked r = true := by simp [isBlocked, hb]
      have e2 : isLanded r = false := by simp [isLanded, hb]
      have e3 : isOther r = false := by simp [isOther, hb]
      simp only [List.filter_cons, e1, e2, e3, ite_true, Bool.false_eq_true, ite_false, List.length_cons]
      omega
    · by_cases hl : r.outcome = "landed"
      · have e1 : isBlocked r = false := by simp [isBlocked, hb]
        have e2 : isLanded r = true := by simp [isLanded, hl]
        have e3 : isOther r = false := by simp [isOther, hl]
        simp only [List.filter_cons, e1, e2, e3, ite_true, Bool.false_eq_true, ite_false, List.length_cons]
        omega
      · have e1 : isBlocked r = false := by simp [isBlocked, hb]
        have e2 : isLanded r = false := by simp [isLanded, hl]
        have e3 : isOther r = true := by simp [isOther, hb, hl]
        simp only [List.filter_cons, e1, e2, e3, ite_true, Bool.false_eq_true, ite_false, List.length_cons]
        omega

/-- The number of lines that are beyond the cursor (decoded, with a larger id) or do not decode. -/
def beyond (cursor : Nat) (lines : List Json) : Nat :=
  (lines.filter fun j => match decodeRow j with | none => true | some r => decide (cursor < r.msgId)).length

private theorem beyond_eq (cursor : Nat) (lines : List Json) :
    beyond cursor lines = (lines.length - (decoded lines).length) + ((decoded lines).filter fun r => decide (cursor < r.msgId)).length := by
  unfold beyond decoded
  induction lines with
  | nil => simp
  | cons j rest ih =>
    have hle : (rest.filterMap decodeRow).length ≤ rest.length := List.length_filterMap_le _ _
    cases hd : decodeRow j with
    | none => simp [hd] at ih ⊢; omega
    | some r =>
      by_cases hc : cursor < r.msgId
      · simp [hd, hc] at ih ⊢; omega
      · simp [hd, hc] at ih ⊢; omega

/-- Every line beyond the cursor, or undecodable, is exactly one of: a blocked row, a landed row, another outcome, a skipped line. -/
theorem digest_counts (cursor : Nat) (lines : List Json) :
    (digest cursor lines).landed + (digest cursor lines).other + (digest cursor lines).blocked.length + (digest cursor lines).skipped = beyond cursor lines := by
  rw [beyond_eq]
  have h3 := three_way ((decoded lines).filter fun r => decide (cursor < r.msgId))
  simp only [digest, length_sortRows]
  omega

/-! ## The text and the exit code -/

/-- Dollars with two decimals from picodollars (10^12 to the dollar), rounded to the cent (half up). -/
def dollars (pico : Nat) : String :=
  let cents := (pico + 5 * 10 ^ 9) / 10 ^ 10
  let c := cents % 100
  s!"{cents / 100}.{if c < 10 then "0" else ""}{c}"

def header (d : Digest) : String := s!"lung pool: {d.blocked.length} blocked, {d.landed} landed since the last look"

def blockLine (r : Row) : String :=
  s!"{r.id} on {r.host}: {r.kind} after {r.rounds} rounds, {r.calls} calls, ${dollars r.spentPico}: {r.what}"

def renderLines (d : Digest) : List String := header d :: d.blocked.map blockLine

/-- The report: the header, then one line per blocked row, `what` verbatim. -/
def render (d : Digest) : String := String.intercalate "\n" (renderLines d)

theorem render_header (d : Digest) : (renderLines d).head? = some (header d) := rfl
theorem render_lines (d : Digest) : (renderLines d).tail = d.blocked.map blockLine := rfl

/-- 10 when something is blocked, else 0. -/
def exitCode (d : Digest) : Nat := if d.blocked.isEmpty then 0 else 10

theorem exitCode_quiet (d : Digest) (h : d.blocked = []) : exitCode d = 0 := by
  simp [exitCode, h]

theorem exitCode_blocked (d : Digest) (h : d.blocked ≠ []) : exitCode d = 10 := by
  simp only [exitCode]
  cases hb : d.blocked with
  | nil => exact (h hb).elim
  | cons x xs => rfl

/-! ## The cursor file -/

/-- The cursor a file holds: the digits, however much white space (an editor's newline) surrounds them. Anything else is refused. -/
def cursorOf (s : String) : Option Nat :=
  let cs := (((s.toList.dropWhile Char.isWhitespace).reverse.dropWhile Char.isWhitespace).reverse)
  match cs with
  | [] => none
  | _ => cs.foldlM (fun n c => if c.isDigit then some (n * 10 + (c.toNat - 48)) else none) 0

/-- Where a look starts: a missing cursor file is "from now" (the largest id present, so nothing is reported); a file holds a number, with or without white space around it (the verb writes it with no newline, an editor adds one), or it is refused. -/
def startCursor (file : Option String) (lines : List Json) : Option Nat :=
  match file with
  | none => some (digest 0 lines).cursor
  | some s => cursorOf s

/-- A first run, with no cursor file, reports nothing: never a flood. -/
theorem startCursor_missing_quiet (lines : List Json) (n : Nat) (h : startCursor none lines = some n) : (digest n lines).blocked = [] := by
  simp only [startCursor, Option.some.injEq] at h
  subst h
  exact digest_cursor_stable 0 lines

/-- A cursor file is read as the number it holds, or refused. -/
theorem startCursor_some (s : String) (lines : List Json) : startCursor (some s) lines = cursorOf s := rfl

/-- A trailing newline or space does not matter: the digits are read. -/
theorem witness_cursorOf : cursorOf "7" = some 7 ∧ cursorOf "7\n" = some 7 ∧ cursorOf " 12 \n" = some 12 ∧ cursorOf "x" = none ∧ cursorOf "" = none := by decide +kernel

/-! ## Witnesses: small concrete rows -/

def rowJson (m : Nat) (id outcome : String) : Json :=
  Json.mkObj [("msg_id", toJson m), ("id", toJson id), ("gen", toJson 1), ("host", toJson "x"),
    ("body", Json.mkObj [("outcome", toJson outcome), ("kind", toJson "gate"), ("what", toJson "tier1 refused"), ("rounds", toJson 3), ("calls", toJson 40), ("spentPico", toJson 1234000000000)])]

def sample : List Json := [rowJson 5 "a" "landed", rowJson 6 "b" "blocked", Json.null, rowJson 7 "c" "failed", rowJson 8 "d" "blocked"]

/-- A blocked row as the pool's own end report writes it: the three numbers are `null`. -/
def rowNullJson (m : Nat) (id outcome : String) : Json :=
  Json.mkObj [("msg_id", toJson m), ("id", toJson id), ("gen", toJson 1), ("host", toJson "x"),
    ("body", Json.mkObj [("outcome", toJson outcome), ("kind", toJson "timeout"), ("what", toJson "slow item"), ("rounds", Json.null), ("calls", Json.null), ("spentPico", Json.null)])]

/-- A row whose `calls` is text: not a reading, so skipped and counted. -/
def rowBadJson (m : Nat) (id : String) : Json :=
  Json.mkObj [("msg_id", toJson m), ("id", toJson id), ("host", toJson "x"),
    ("body", Json.mkObj [("outcome", toJson "blocked"), ("calls", toJson "many")])]

theorem natOf_null (j : Json) (k : String) (h : j.getObjVal? k = .ok .null) : natOf j k = some 0 := by
  simp [natOf, h]

theorem natOf_absent (j : Json) (k : String) (e : String) (h : j.getObjVal? k = .error e) : natOf j k = some 0 := by
  simp [natOf, h]

theorem natOf_wrong_type (j : Json) (k s : String) (h : j.getObjVal? k = .ok (.str s)) : natOf j k = none := by
  simp only [natOf, h]; rfl

/-- The study's witness (N1): a blocked row whose numbers are `null` decodes, with zeros. -/
theorem witness_null_numbers : decodeRow (rowNullJson 9 "n" "blocked") = some ⟨9, "n", "x", "blocked", "timeout", "slow item", 0, 0, 0⟩ := by decide +kernel

/-- It is listed, not hidden; the row with a text number is skipped and counted, and the block beside it is still listed. -/
theorem witness_null_numbers_listed :
    ((digest 0 [rowNullJson 9 "n" "blocked", rowBadJson 10 "z"]).blocked.map (·.id)) = ["n"] ∧
    (digest 0 [rowNullJson 9 "n" "blocked", rowBadJson 10 "z"]).skipped = 1 := by decide +kernel

theorem witness_decode : decodeRow (rowJson 6 "b" "blocked") = some ⟨6, "b", "x", "blocked", "gate", "tier1 refused", 3, 40, 1234000000000⟩ := by decide +kernel
theorem witness_skipped : decodeRow Json.null = none := decodeRow_null

/-- Sound and complete, concretely: from cursor 5 the blocked rows are b and d. -/
theorem witness_blocked : ((digest 5 sample).blocked.map (·.id)) = ["b", "d"] := by decide +kernel

/-- The counts, concretely: from 0, one landed, one other, two blocked, one skipped line. -/
theorem witness_counts : (digest 0 sample).landed = 1 ∧ (digest 0 sample).other = 1 ∧ (digest 0 sample).blocked.length = 2 ∧ (digest 0 sample).skipped = 1 ∧ beyond 0 sample = 5 := by decide +kernel

theorem witness_cursor : (digest 5 sample).cursor = 8 ∧ (digest 9 sample).cursor = 9 := by decide +kernel
theorem witness_stable : (digest (digest 5 sample).cursor sample).blocked = [] := by decide +kernel
theorem witness_quiet : exitCode (digest 8 sample) = 0 ∧ exitCode (digest 5 sample) = 10 := by decide +kernel
theorem witness_start : startCursor none sample = some 8 ∧ startCursor (some "6\n") sample = some 6 := by
  decide +kernel
theorem witness_render : render (digest 6 sample) = "lung pool: 1 blocked, 0 landed since the last look\nd on x: gate after 3 rounds, 40 calls, $1.23: tier1 refused" := by decide +kernel
theorem witness_dollars : dollars 0 = "0.00" ∧ dollars 1234000000000 = "1.23" ∧ dollars 1005000000000 = "1.01" := by decide +kernel

end BlockDigest
end LungSpec
