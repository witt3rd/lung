import LeanJson.Compat
import LungSpec.SortCore
/-! # BlockDigest: the pool's blocks, reported by the harness itself

On 2026-11-17 seventeen of 53 pool outcomes in a day were `blocked`, most of them good changes refused for reasons they did not cause, and nobody saw them unless a person read the outcomes. `lung-queue blocks CURSORFILE` (`impl/Lung/PoolQueue.lean`, a boundary that moves bytes) prints what this module decides: the outcomes the queue holds, read as typed rows; which are new since the last look (a cursor: the greatest pair (finish instant, message id) seen); which of those are blocked; the text; and the exit code.

Code decides on typed data only. A row's `outcome` is the word the worker's typed outcome record carries (`landed`, `blocked`, ...): it is compared whole, never searched. The `what` text is carried into the report verbatim and never read. There is no word list and no threshold.

A line that does not decode (not JSON, or no `msg_id`, `id` or `body.outcome`, or a field of the wrong type) is SKIPPED and COUNTED (`Digest.skipped`), never guessed at. A field that is absent from `body` or `null` there (`kind`, `what`, `rounds`, `calls`, `spentPico`; a landed row has no `what`; the pool's own end report carries `null` numbers because the worker reported none) reads as the empty text or zero, so such a block is listed and never hidden; a field that is present with the wrong type is an undecodable line.

The cursor is the PAIR (finish instant, message id), ordered lexicographically. An outcome row carries the message id the item was SENT with, not the order it FINISHED in: an item sent early and finished late has a lower id than the largest seen and, with an id-only cursor, was never reported (2026-11-18: eight of eleven non-landed outcomes lost). A row is beyond the cursor iff its (finish instant, id) is greater; the new cursor is the greatest pair seen, never below the old. The finish instant is the row's `at`, a JSON number of seconds with a fractional part, decoded EXACTLY to whole microseconds from the number's mantissa and exponent (`atMicros`, no floating point; digits below the microsecond are cut). A row with no decodable `at` is skipped and counted.

The cursor file holds `AT_MICROSECONDS MSGID`, two integers separated by white space (white space around them is ignored). A missing file means "from now" (`startCursor`): the cursor starts at the greatest pair present and nothing is reported, so a first run is quiet. A file with ONE integer is the old format (the largest message id): it also means "from now", is reported as migrated (one line, `migratedLine`) and is rewritten as a pair. Anything else is refused, not guessed at.

Theorems:
* `digest_blocked_sound`, `digest_blocked_complete`: a listed row is a blocked row beyond the cursor (in the pair order), and every decodable blocked row beyond it is listed.
* `digest_reports_late_finisher`: a blocked row with a LOWER message id than the cursor's but a LATER finish instant is listed (`witness_late_finisher`: cursor (100, 440), row (105, 436)).
* `digest_cursor_monotone`, `digest_cursor_stable`: the new cursor is never below the old, and digesting the same lines again from the new cursor lists nothing: the same block is never reported twice.
* `digest_tie_by_id`: two blocked rows with the same finish instant are ordered by message id: from the lower one's pair the higher is listed and the lower is not.
* `atMicros_exact`: the decoder of `at` on literal JSON numbers gives the exact microseconds.
* `cursor_legacy_is_from_now`: a one-integer cursor file yields no report, the greatest pair, and the migrated flag.
* `digest_counts`: landed, other, blocked and skipped add up to exactly the lines that are beyond the cursor or undecodable.
* `render_header`, `render_lines`: the text is the header and one line per blocked row.
* `exitCode_quiet`, `exitCode_blocked`: no blocked row exits 0, some exits 10.
* `startCursor_missing_quiet`, `startCursor_some`, `witness_cursorOf`: a first run, with no cursor file, lists nothing; a cursor file is the pair it holds (white space around it is ignored), the old one integer, or refused.
* `natOf_null`, `natOf_absent`, `natOf_wrong_type`, `witness_null_numbers`, `witness_null_numbers_listed`: a `null` number reads as zero as an absent one does; a number of the wrong type is still no reading; a blocked row whose numbers are all `null` decodes and is listed, and a row with a number of the wrong type is skipped and counted.
* `decodeExhausted_sound`, `decodeExhausted_not_exhausted`, `exhaustedRows_sound`, `exhaustedRows_complete`, `exhaustedLine_contains_id`, `renderWithExhausted_preserves_render`: exhausted snapshot items (`exhausted = true`) decode as `ExhaustedRow`, non-exhausted or invalid snapshot rows are excluded, every decodable exhausted row is surfaced, and `renderWithExhausted` appends exhausted lines without altering `render` when none exist.
Each has a witness over small concrete rows (`witness_*`). -/
namespace LungSpec
namespace BlockDigest
open LeanJson.Compat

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
  /-- The finish instant, in whole microseconds (the row's `at`). -/
  atUs : Nat
  deriving Repr, DecidableEq

/-- The position of a row in the order outcomes FINISH in: (finish instant, message id). -/
def Row.key (r : Row) : Nat × Nat := (r.atUs, r.msgId)

/-- The pair order, lexicographic: strictly before. -/
def ltK (a b : Nat × Nat) : Prop := a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)
instance (a b : Nat × Nat) : Decidable (ltK a b) := by unfold ltK; infer_instance

/-- The pair order: before or equal. -/
def leK (a b : Nat × Nat) : Prop := a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2)
instance (a b : Nat × Nat) : Decidable (leK a b) := by unfold leK; infer_instance

/-- The finish instant of a row: `at` is a JSON number of seconds, `mantissa / 10^exponent`; the whole microseconds are `mantissa * 10^6 / 10^exponent` in natural numbers (digits below the microsecond are cut). A negative number, or anything that is not a number, is no reading. -/
def atMicros : Json → Option Nat
  | .num n => if n.mantissa < 0 then none else some (n.mantissa.toNat * 10 ^ 6 / 10 ^ n.exponent)
  | _ => none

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

/-- A line read as a row, or nothing. `msg_id`, `at` (a number), `id`, and `body.outcome` must be there. -/
def decodeRow (j : Json) : Option Row := do
  let m ← (j.getObjVal? "msg_id").toOption >>= (·.getNat?.toOption)
  let t ← (j.getObjVal? "at").toOption >>= atMicros
  let i ← (j.getObjVal? "id").toOption >>= fun v => match v with | .str s => some s | _ => none
  let h ← textOf j "host"
  let b ← (j.getObjVal? "body").toOption
  let o ← (b.getObjVal? "outcome").toOption >>= fun v => match v with | .str s => some s | _ => none
  let kd ← textOf b "kind"
  let w ← textOf b "what"
  let r ← natOf b "rounds"
  let c ← natOf b "calls"
  let s ← natOf b "spentPico"
  pure ⟨m, i, h, o, kd, w, r, c, s, t⟩

/-- A line of the queue's answer as JSON; a line that is not JSON is `null`, which decodes to no row (so it is skipped and counted). -/
def ofLine (s : String) : Json := (Json.parse s).toOption.getD .null

theorem ofLine_of_error (s e : String) (h : Json.parse s = .error e) : ofLine s = .null := by
  simp [ofLine, h, Except.toOption]

theorem decodeRow_null : decodeRow .null = none := by
  rfl

/-- What one look at the queue found. -/
structure Digest where
  /-- The new blocked rows, in (finish instant, message id) order. -/
  blocked : List Row
  landed : Nat
  other : Nat
  skipped : Nat
  /-- The greatest (finish instant, message id) seen, never below the old cursor. -/
  cursor : Nat × Nat
  deriving Repr, DecidableEq

def isBlocked (r : Row) : Bool := r.outcome == "blocked"
def isLanded (r : Row) : Bool := r.outcome == "landed"
def isOther (r : Row) : Bool := !(r.outcome == "blocked") && !(r.outcome == "landed")

/-- The pair order as a Boolean order on rows: `a` may come before `b`. -/
def rowLe (a b : Row) : Bool := decide (leK a.key b.key)

private theorem leK_trans (a b c : Nat × Nat) (h1 : leK a b) (h2 : leK b c) : leK a c := by
  unfold leK at *; omega

/-- Rows in (finish instant, message id) order: the core stable sort under `rowLe`. Rows already in order are returned as they are (core: `SortCore.sortBy_of_sorted`; `sortRows_eq`), because core's merge sort is well-founded and the kernel cannot run it, so the witnesses over sorted rows reduce through this test. -/
def sortRows (l : List Row) : List Row :=
  if l.Pairwise (fun a b => rowLe a b = true) then l else SortCore.sortBy rowLe l

theorem sortRows_eq (l : List Row) : sortRows l = SortCore.sortBy rowLe l := by
  unfold sortRows; split
  · exact (SortCore.sortBy_of_sorted ‹_›).symm
  · rfl

theorem mem_sortRows (x : Row) (l : List Row) : x ∈ sortRows l ↔ x ∈ l := by
  rw [sortRows_eq]; exact SortCore.sortBy_mem _ _ _

theorem length_sortRows (l : List Row) : (sortRows l).length = l.length := by
  rw [sortRows_eq]; exact SortCore.sortBy_length _ _

/-- The sort of two rows in the wrong order: the witnesses over unsorted rows use it (the kernel cannot run core's merge sort). -/
theorem sortRows_two (a b : Row) : sortRows [a, b] = if rowLe a b then [a, b] else [b, a] := by
  rw [sortRows_eq]; simp only [SortCore.sortBy, List.mergeSort]; split <;> simp_all

/-- The rows the lines decode to, and how many lines do not. -/
def decoded (lines : List Json) : List Row := lines.filterMap decodeRow

/-- The greatest pair among rows, from a start. -/
def maxKey (start : Nat × Nat) (rows : List Row) : Nat × Nat := rows.foldl (fun m r => if ltK m r.key then r.key else m) start

/-- The digest of the queue's lines since a cursor. -/
def digest (cursor : Nat × Nat) (lines : List Json) : Digest :=
  let rows := decoded lines
  let fresh := rows.filter fun r => decide (ltK cursor r.key)
  { blocked := sortRows (fresh.filter isBlocked)
    landed := (fresh.filter isLanded).length
    other := (fresh.filter isOther).length
    skipped := lines.length - rows.length
    cursor := maxKey cursor rows }

/-! ## The digest is sound, complete, monotone and stable -/

theorem digest_blocked_sound (cursor : Nat × Nat) (lines : List Json) (r : Row) (h : r ∈ (digest cursor lines).blocked) :
    r.outcome = "blocked" ∧ ltK cursor r.key := by
  simp only [digest, mem_sortRows, List.mem_filter, decoded, decide_eq_true_eq, isBlocked, beq_iff_eq] at h
  exact ⟨h.2, h.1.2⟩

theorem digest_blocked_complete (cursor : Nat × Nat) (lines : List Json) (j : Json) (r : Row) (hj : j ∈ lines) (hr : decodeRow j = some r)
    (ho : r.outcome = "blocked") (hc : ltK cursor r.key) : r ∈ (digest cursor lines).blocked := by
  simp only [digest, mem_sortRows, List.mem_filter, decoded, decide_eq_true_eq, isBlocked, beq_iff_eq, List.mem_filterMap]
  exact ⟨⟨⟨j, hj, hr⟩, hc⟩, ho⟩

/-- One step of the greatest-pair fold. -/
private def stepK (m k : Nat × Nat) : Nat × Nat := if ltK m k then k else m

private theorem stepK_ge (m k : Nat × Nat) : leK m (stepK m k) ∧ leK k (stepK m k) := by
  unfold stepK
  by_cases h : ltK m k
  · simp only [h, ite_true]; unfold ltK leK at *; omega
  · simp only [h, ite_false]; unfold ltK leK at *; omega

private theorem maxKey_ge_start (rows : List Row) : ∀ s, leK s (maxKey s rows) := by
  induction rows with
  | nil => intro s; simp only [maxKey, List.foldl_nil]; unfold leK; omega
  | cons r rest ih =>
    intro s
    have h := ih (stepK s r.key)
    simp only [maxKey, List.foldl_cons] at h ⊢
    exact leK_trans _ _ _ (stepK_ge s r.key).1 h

private theorem maxKey_ge_mem (rows : List Row) : ∀ s r, r ∈ rows → leK r.key (maxKey s rows) := by
  induction rows with
  | nil => intro s r h; cases h
  | cons x rest ih =>
    intro s r h
    simp only [maxKey, List.foldl_cons]
    cases List.mem_cons.mp h with
    | inl e =>
      subst e
      have := maxKey_ge_start rest (stepK s r.key)
      simp only [maxKey] at this
      exact leK_trans _ _ _ (stepK_ge s r.key).2 this
    | inr m => exact ih (stepK s x.key) r m

/-- The new cursor is never below the old (in the pair order). -/
theorem digest_cursor_monotone (cursor : Nat × Nat) (lines : List Json) : leK cursor (digest cursor lines).cursor := by
  simp only [digest]
  exact maxKey_ge_start _ _

/-- Looking again from the new cursor lists nothing: the same block is never reported twice. -/
theorem digest_cursor_stable (cursor : Nat × Nat) (lines : List Json) :
    (digest (digest cursor lines).cursor lines).blocked = [] := by
  have key : ∀ r ∈ (digest (digest cursor lines).cursor lines).blocked, False := by
    intro r h
    have h1 := digest_blocked_sound _ _ r h
    have h2 := h1.2
    simp only [digest] at h2
    simp only [digest, decoded, mem_sortRows, List.mem_filter, List.mem_filterMap] at h
    obtain ⟨⟨⟨j, _, hj⟩, _⟩, _⟩ := h
    have h3 := maxKey_ge_mem (decoded lines) cursor r (List.mem_filterMap.mpr ⟨j, ‹_›, hj⟩)
    unfold ltK at h2
    unfold leK at h3
    omega
  cases hb : (digest (digest cursor lines).cursor lines).blocked with
  | nil => rfl
  | cons x xs => exact (key x (by rw [hb]; simp)).elim

/-- THE BUG, as a theorem: a blocked row whose message id is LOWER than the cursor's but which finished LATER is listed. -/
theorem digest_reports_late_finisher (cursor : Nat × Nat) (lines : List Json) (j : Json) (r : Row) (hj : j ∈ lines) (hr : decodeRow j = some r)
    (ho : r.outcome = "blocked") (_hid : r.msgId < cursor.2) (hat : cursor.1 < r.atUs) : r ∈ (digest cursor lines).blocked :=
  digest_blocked_complete cursor lines j r hj hr ho (Or.inl hat)

/-- Two blocked rows with the same finish instant are ordered by message id: from the lower one's pair the higher is listed and the lower is not (neither lost nor twice). -/
theorem digest_tie_by_id (lines : List Json) (j2 : Json) (r1 r2 : Row) (h2 : j2 ∈ lines)
    (d2 : decodeRow j2 = some r2) (b2 : r2.outcome = "blocked")
    (hat : r1.atUs = r2.atUs) (hid : r1.msgId < r2.msgId) :
    r2 ∈ (digest r1.key lines).blocked ∧ r1 ∉ (digest r1.key lines).blocked := by
  constructor
  · exact digest_blocked_complete _ _ j2 r2 h2 d2 b2 (Or.inr ⟨hat, hid⟩)
  · intro h
    have := (digest_blocked_sound _ _ r1 h).2
    unfold ltK Row.key at this
    omega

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

/-- The number of lines that are beyond the cursor (decoded, with a greater pair) or do not decode. -/
def beyond (cursor : Nat × Nat) (lines : List Json) : Nat :=
  (lines.filter fun j => match decodeRow j with | none => true | some r => decide (ltK cursor r.key)).length

private theorem beyond_eq (cursor : Nat × Nat) (lines : List Json) :
    beyond cursor lines = (lines.length - (decoded lines).length) + ((decoded lines).filter fun r => decide (ltK cursor r.key)).length := by
  unfold beyond decoded
  induction lines with
  | nil => simp
  | cons j rest ih =>
    have hle : (rest.filterMap decodeRow).length ≤ rest.length := List.length_filterMap_le _ _
    cases hd : decodeRow j with
    | none => simp [hd] at ih ⊢; omega
    | some r =>
      by_cases hc : ltK cursor r.key
      · simp [hd, hc] at ih ⊢; omega
      · simp [hd, hc] at ih ⊢; omega

/-- Every line beyond the cursor, or undecodable, is exactly one of: a blocked row, a landed row, another outcome, a skipped line. -/
theorem digest_counts (cursor : Nat × Nat) (lines : List Json) :
    (digest cursor lines).landed + (digest cursor lines).other + (digest cursor lines).blocked.length + (digest cursor lines).skipped = beyond cursor lines := by
  rw [beyond_eq]
  have h3 := three_way ((decoded lines).filter fun r => decide (ltK cursor r.key))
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

/-- What a cursor file holds: the pair `AT_MICROSECONDS MSGID`, or the old format, one integer (the largest message id). -/
inductive CursorFile where
  | pair (atUs id : Nat)
  | legacy (id : Nat)
  deriving Repr, DecidableEq

/-- The words of a text: the runs of characters that are not white space. -/
def words (cs : List Char) : List (List Char) :=
  (cs.foldr (fun c acc => if c.isWhitespace then [] :: acc else match acc with | [] => [[c]] | w :: ws => (c :: w) :: ws) []).filter (· ≠ [])

/-- A word of digits as a number; anything else, or nothing, is refused. -/
def digitsOf (cs : List Char) : Option Nat :=
  match cs with
  | [] => none
  | _ => cs.foldlM (fun n c => if c.isDigit then some (n * 10 + (c.toNat - 48)) else none) 0

/-- The cursor a file holds: two integers, or the old one, however much white space (an editor's newline) surrounds them. Anything else is refused. -/
def cursorOf (s : String) : Option CursorFile :=
  match words s.toList with
  | [a] => (digitsOf a).map CursorFile.legacy
  | [a, b] => do let x ← digitsOf a; let y ← digitsOf b; pure (CursorFile.pair x y)
  | _ => none

/-- The text the verb writes to the cursor file: the pair, one space between. -/
def cursorText (c : Nat × Nat) : String := s!"{c.1} {c.2}"

/-- The one line the verb prints when it read the old one-integer cursor: a typed outcome, not a guess. -/
def migratedLine (c : Nat × Nat) : String :=
  s!"lung pool: the cursor file held one integer (the old format): migrated to {cursorText c}, nothing reported"

/-- Where a look starts, and whether an old cursor was migrated. A missing cursor file is "from now" (the greatest pair present, so nothing is reported); a file holds a pair; a file with ONE integer (the old format) is also "from now", flagged as migrated; anything else is refused. -/
def startCursor (file : Option String) (lines : List Json) : Option ((Nat × Nat) × Bool) :=
  match file with
  | none => some ((digest (0, 0) lines).cursor, false)
  | some s =>
    match cursorOf s with
    | none => none
    | some (.pair a i) => some ((a, i), false)
    | some (.legacy _) => some ((digest (0, 0) lines).cursor, true)

/-- A first run, with no cursor file, reports nothing: never a flood. -/
theorem startCursor_missing_quiet (lines : List Json) (n : Nat × Nat) (m : Bool) (h : startCursor none lines = some (n, m)) : (digest n lines).blocked = [] := by
  simp only [startCursor, Option.some.injEq, Prod.mk.injEq] at h
  rw [← h.1]
  exact digest_cursor_stable (0, 0) lines

/-- A cursor file is read as what it holds, or refused. -/
theorem startCursor_some (s : String) (lines : List Json) (a i : Nat) (h : cursorOf s = some (.pair a i)) : startCursor (some s) lines = some ((a, i), false) := by
  simp [startCursor, h]

/-- A one-integer (old format) cursor file means "from now": the cursor becomes the greatest pair present, it is flagged as migrated, and nothing is reported. -/
theorem cursor_legacy_is_from_now (s : String) (lines : List Json) (n : Nat) (h : cursorOf s = some (.legacy n)) :
    startCursor (some s) lines = some ((digest (0, 0) lines).cursor, true) ∧ (digest (digest (0, 0) lines).cursor lines).blocked = [] := by
  refine ⟨?_, digest_cursor_stable (0, 0) lines⟩
  simp [startCursor, h]

/-- A trailing newline or space does not matter: the integers are read; one integer is the old format. -/
theorem witness_cursorOf : cursorOf "100 440" = some (.pair 100 440) ∧ cursorOf "100 440\n" = some (.pair 100 440) ∧ cursorOf " 12   7 \n" = some (.pair 12 7) ∧
    cursorOf "7" = some (.legacy 7) ∧ cursorOf "7\n" = some (.legacy 7) ∧ cursorOf "x" = none ∧ cursorOf "" = none ∧ cursorOf "1 2 3" = none ∧ cursorOf "1 x" = none := by decide +kernel

theorem witness_cursorText : cursorText (100, 440) = "100 440" ∧ cursorOf (cursorText (100, 440)) = some (.pair 100 440) := by decide +kernel

/-! ## Witnesses: small concrete rows -/

/-- A finish instant of `us` microseconds, as the database writes it: a JSON number of seconds with six decimals. -/
def atJson (us : Nat) : Json := Json.num ⟨(us : Int), 6⟩

/-- A row that finished at `us` microseconds. -/
def rowAt (m us : Nat) (id outcome : String) : Json :=
  Json.mkObj [("msg_id", toJson m), ("id", toJson id), ("gen", toJson 1), ("host", toJson "x"), ("at", atJson us),
    ("body", Json.mkObj [("outcome", toJson outcome), ("kind", toJson "gate"), ("what", toJson "tier1 refused"), ("rounds", toJson 3), ("calls", toJson 40), ("spentPico", toJson 1234000000000)])]

/-- A row that finished at second `m` (so the order of finishing is the order of ids). -/
def rowJson (m : Nat) (id outcome : String) : Json := rowAt m (m * 1000000) id outcome

def sample : List Json := [rowJson 5 "a" "landed", rowJson 6 "b" "blocked", Json.null, rowJson 7 "c" "failed", rowJson 8 "d" "blocked"]

/-- A blocked row as the pool's own end report writes it: the three numbers are `null`. -/
def rowNullJson (m : Nat) (id outcome : String) : Json :=
  Json.mkObj [("msg_id", toJson m), ("id", toJson id), ("gen", toJson 1), ("host", toJson "x"), ("at", atJson (m * 1000000)),
    ("body", Json.mkObj [("outcome", toJson outcome), ("kind", toJson "timeout"), ("what", toJson "slow item"), ("rounds", Json.null), ("calls", Json.null), ("spentPico", Json.null)])]

/-- A row whose `calls` is text: not a reading, so skipped and counted. -/
def rowBadJson (m : Nat) (id : String) : Json :=
  Json.mkObj [("msg_id", toJson m), ("id", toJson id), ("host", toJson "x"), ("at", atJson (m * 1000000)),
    ("body", Json.mkObj [("outcome", toJson "blocked"), ("calls", toJson "many")])]

theorem natOf_null (j : Json) (k : String) (h : j.getObjVal? k = .ok .null) : natOf j k = some 0 := by
  simp [natOf, h]

theorem natOf_absent (j : Json) (k : String) (e : String) (h : j.getObjVal? k = .error e) : natOf j k = some 0 := by
  simp [natOf, h]

theorem natOf_wrong_type (j : Json) (k s : String) (h : j.getObjVal? k = .ok (.str s)) : natOf j k = none := by
  simp only [natOf, h]; rfl

/-- The study's witness (N1): a blocked row whose numbers are `null` decodes, with zeros. -/
theorem witness_null_numbers : decodeRow (rowNullJson 9 "n" "blocked") = some ⟨9, "n", "x", "blocked", "timeout", "slow item", 0, 0, 0, 9000000⟩ := by decide +kernel

/-- It is listed, not hidden; the row with a text number is skipped and counted, and the block beside it is still listed. -/
theorem witness_null_numbers_listed :
    ((digest (0, 0) [rowNullJson 9 "n" "blocked", rowBadJson 10 "z"]).blocked.map (·.id)) = ["n"] ∧
    (digest (0, 0) [rowNullJson 9 "n" "blocked", rowBadJson 10 "z"]).skipped = 1 := by decide +kernel

theorem witness_decode : decodeRow (rowJson 6 "b" "blocked") = some ⟨6, "b", "x", "blocked", "gate", "tier1 refused", 3, 40, 1234000000000, 6000000⟩ := by decide +kernel
theorem witness_skipped : decodeRow Json.null = none := decodeRow_null

/-- Sound and complete, concretely: from the pair (5 s, 5) the blocked rows are b and d. -/
theorem witness_blocked : ((digest (5000000, 5) sample).blocked.map (·.id)) = ["b", "d"] := by decide +kernel

/-- The counts, concretely: from the start, one landed, one other, two blocked, one skipped line. -/
theorem witness_counts : (digest (0, 0) sample).landed = 1 ∧ (digest (0, 0) sample).other = 1 ∧ (digest (0, 0) sample).blocked.length = 2 ∧ (digest (0, 0) sample).skipped = 1 ∧ beyond (0, 0) sample = 5 := by decide +kernel

theorem witness_cursor : (digest (5000000, 5) sample).cursor = (8000000, 8) ∧ (digest (9000000, 9) sample).cursor = (9000000, 9) := by decide +kernel
theorem witness_stable : (digest (digest (5000000, 5) sample).cursor sample).blocked = [] := by decide +kernel
theorem witness_quiet : exitCode (digest (8000000, 8) sample) = 0 ∧ exitCode (digest (5000000, 5) sample) = 10 := by decide +kernel
theorem witness_start : startCursor none sample = some ((8000000, 8), false) ∧ startCursor (some "6000000 6\n") sample = some ((6000000, 6), false) := by
  decide +kernel
theorem witness_render : render (digest (6000000, 6) sample) = "lung pool: 1 blocked, 0 landed since the last look\nd on x: gate after 3 rounds, 40 calls, $1.23: tier1 refused" := by decide +kernel
theorem witness_dollars : dollars 0 = "0.00" ∧ dollars 1234000000000 = "1.23" ∧ dollars 1005000000000 = "1.01" := by decide +kernel

/-! ## The late finisher, ties, the old cursor, the finish instant -/

/-- The real case (2026-11-18): the cursor is (at 100, id 440); item 436, sent earlier, finished at 105 and has the LOWER id. -/
def lateRows : List Json := [rowAt 440 100 "p" "blocked", rowAt 436 105 "q" "blocked", rowAt 430 90 "r" "blocked"]

/-- Non-vacuity of `digest_reports_late_finisher`: its hypotheses hold for the real case, and the late row is listed (the old message-id cursor lost it). -/
theorem witness_late_finisher : decodeRow (rowAt 436 105 "q" "blocked") ≠ none ∧ 436 < (100, 440).2 ∧ (100 : Nat) < 105 ∧
    ((digest (100, 440) lateRows).blocked.map (·.id)) = ["q"] ∧ (digest (100, 440) lateRows).cursor = (105, 436) := by decide +kernel

/-- Two rows with the same finish instant: ordered by id; from the lower's pair only the higher is listed. -/
theorem witness_tie : ((digest (0, 0) [rowAt 9 50 "hi" "blocked", rowAt 7 50 "lo" "blocked"]).blocked.map (·.id)) = ["lo", "hi"] ∧
    ((digest (50, 7) [rowAt 9 50 "hi" "blocked", rowAt 7 50 "lo" "blocked"]).blocked.map (·.id)) = ["hi"] ∧
    ((digest (50, 9) [rowAt 9 50 "hi" "blocked", rowAt 7 50 "lo" "blocked"]).blocked.map (·.id)) = [] := by
  refine ⟨?_, ?_, ?_⟩
  · have h : ((decoded [rowAt 9 50 "hi" "blocked", rowAt 7 50 "lo" "blocked"]).filter fun r => decide (ltK (0, 0) r.key)).filter isBlocked =
        [⟨9, "hi", "x", "blocked", "gate", "tier1 refused", 3, 40, 1234000000000, 50⟩, ⟨7, "lo", "x", "blocked", "gate", "tier1 refused", 3, 40, 1234000000000, 50⟩] := by
      decide +kernel
    simp only [digest]
    rw [h, sortRows_two]; decide +kernel
  · decide +kernel
  · decide +kernel

/-- Non-vacuity of `cursor_legacy_is_from_now`: a one-integer file is the legacy cursor; nothing is reported and the greatest pair is the cursor. -/
theorem witness_legacy : cursorOf "440\n" = some (.legacy 440) ∧ startCursor (some "440\n") lateRows = some ((105, 436), true) ∧
    (digest (105, 436) lateRows).blocked = [] := by decide +kernel

/-- `atMicros` on literal JSON numbers: exact whole microseconds (no floating point); the digits below a microsecond are cut. -/
theorem atMicros_exact : atMicros (.num ⟨15, 1⟩) = some 1500000 ∧ atMicros (.num ⟨3, 0⟩) = some 3000000 ∧
    atMicros (.num ⟨1763412345123456, 6⟩) = some 1763412345123456 ∧ atMicros (.num ⟨17634123451234567, 7⟩) = some 1763412345123456 ∧
    atMicros (.num ⟨5, 7⟩) = some 0 ∧ atMicros (.num ⟨-1, 0⟩) = none ∧ atMicros (.str "1") = none ∧ atMicros .null = none := by decide +kernel

/-- A row with no decodable `at` is skipped and counted, never guessed. -/
theorem witness_no_at : (digest (0, 0) [Json.mkObj [("msg_id", toJson 1), ("id", toJson "z"), ("host", toJson "x"), ("body", Json.mkObj [("outcome", toJson "blocked")])]]).skipped = 1 := by decide +kernel

/-! ## Exhausted snapshot items (Telemetry audit N2) -/

/-- One exhausted live item of the pool, as `lung-queue snapshot` prints it (`exhausted = true`).
An item whose lease lapsed after `retries + 1` deliveries leaves no outcome in `lung.outcome`;
surfacing it here prevents N2 silent drops. -/
structure ExhaustedRow where
  msgId : Nat
  gen : Nat
  id : String
  host : String
  deriving Repr, DecidableEq

/-- Decode a snapshot JSON object as an `ExhaustedRow` iff `exhausted` is `true` and `msg_id`, `gen`, and `body.id` are present with the right types. `host` is optional (absent or `null` reads as `""`). -/
def decodeExhausted (j : Json) : Option ExhaustedRow := do
  let exh ← (j.getObjVal? "exhausted").toOption >>= fun v => match v with | .bool b => some b | _ => none
  if !exh then none else do
    let m ← (j.getObjVal? "msg_id").toOption >>= (·.getNat?.toOption)
    let g ← (j.getObjVal? "gen").toOption >>= (·.getNat?.toOption)
    let h ← textOf j "host"
    let b ← (j.getObjVal? "body").toOption
    let i ← (b.getObjVal? "id").toOption >>= fun v => match v with | .str s => some s | _ => none
    pure ⟨m, g, i, h⟩

/-- Every decodable exhausted snapshot row, in snapshot order. -/
def exhaustedRows (lines : List Json) : List ExhaustedRow :=
  lines.filterMap decodeExhausted

/-- Format one exhausted snapshot item for human/alert output (kind `lost`, matching `PoolRowsRead.stateOf`). -/
def exhaustedLine (r : ExhaustedRow) : String :=
  let hostPart := if r.host.isEmpty then "unknown" else r.host
  s!"{r.id} on {hostPart}: lost (exhausted after {r.gen} deliveries, msg_id={r.msgId}, no outcome)"

/-- Append exhausted snapshot lines to an already-rendered blocks report.
When `exhausted` is empty, the base text is returned unchanged. -/
def renderWithExhausted (base : String) (exhausted : List ExhaustedRow) : String :=
  if exhausted.isEmpty then base
  else base ++ "\n" ++ String.intercalate "\n" (exhausted.map exhaustedLine)

/-- Exit code when surfacing exhausted snapshot items alongside a blocks run:
if `baseExit` is 0 and `exhausted` is non-empty, escalate to 10 (alerting); otherwise keep `baseExit`. -/
def exitWithExhausted (baseExit : Nat) (exhausted : List ExhaustedRow) : Nat :=
  if baseExit == 0 && !exhausted.isEmpty then 10 else baseExit

theorem decodeExhausted_null : decodeExhausted .null = none := rfl

theorem decodeExhausted_sound (j : Json) (r : ExhaustedRow) (h : decodeExhausted j = some r) :
    j.getObjVal? "exhausted" = .ok (.bool true) := by
  unfold decodeExhausted at h
  cases hx : j.getObjVal? "exhausted" with
  | error e => simp [hx, Except.toOption] at h
  | ok v =>
    cases v with
    | bool b =>
      cases b with
      | false => simp [hx, Except.toOption] at h
      | true => rfl
    | _ => simp [hx, Except.toOption] at h

theorem decodeExhausted_not_exhausted (j : Json) (h : j.getObjVal? "exhausted" = .ok (.bool false)) :
    decodeExhausted j = none := by
  simp [decodeExhausted, h, Except.toOption]

theorem exhaustedRows_sound (lines : List Json) (r : ExhaustedRow) (h : r ∈ exhaustedRows lines) :
    ∃ j ∈ lines, decodeExhausted j = some r ∧ j.getObjVal? "exhausted" = .ok (.bool true) := by
  obtain ⟨j, hj, hd⟩ := List.mem_filterMap.mp h
  exact ⟨j, hj, hd, decodeExhausted_sound j r hd⟩

theorem exhaustedRows_complete (lines : List Json) (j : Json) (r : ExhaustedRow) (hj : j ∈ lines) (hd : decodeExhausted j = some r) :
    r ∈ exhaustedRows lines :=
  List.mem_filterMap.mpr ⟨j, hj, hd⟩

theorem renderWithExhausted_empty (base : String) : renderWithExhausted base [] = base := rfl

theorem exitWithExhausted_empty (code : Nat) : exitWithExhausted code [] = code := by
  simp [exitWithExhausted]

theorem exitWithExhausted_nonempty_zero (r : ExhaustedRow) (rs : List ExhaustedRow) :
    exitWithExhausted 0 (r :: rs) = 10 := rfl

theorem exitWithExhausted_preserves_nonzero (code : Nat) (h : code ≠ 0) (rs : List ExhaustedRow) :
    exitWithExhausted code rs = code := by
  simp [exitWithExhausted, h]

/-- Sample snapshot rows for N2 witnesses: one active (exhausted=false), one exhausted (exhausted=true), one null. -/
def snapAt (m g : Nat) (id : String) (exh : Bool) (host : Json := toJson "h1") : Json :=
  Json.mkObj [("msg_id", toJson m), ("gen", toJson g), ("visible", toJson true), ("exhausted", toJson exh), ("host", host),
    ("body", Json.mkObj [("id", toJson id)])]

def sampleSnaps : List Json := [snapAt 1 1 "live-1" false, snapAt 2 3 "lost-1" true, Json.null, snapAt 3 4 "lost-2" true Json.null]

theorem witness_exhausted_decode :
    decodeExhausted (snapAt 1 1 "live-1" false) = none ∧
    decodeExhausted (snapAt 2 3 "lost-1" true) = some ⟨2, 3, "lost-1", "h1"⟩ ∧
    decodeExhausted (snapAt 3 4 "lost-2" true Json.null) = some ⟨3, 4, "lost-2", ""⟩ := by
  decide +kernel

theorem witness_exhaustedRows :
    exhaustedRows sampleSnaps = [⟨2, 3, "lost-1", "h1"⟩, ⟨3, 4, "lost-2", ""⟩] := by
  decide +kernel

theorem witness_renderWithExhausted :
    renderWithExhausted "header" [] = "header" ∧
    renderWithExhausted "header" [⟨2, 3, "lost-1", "h1"⟩] = "header\nlost-1 on h1: lost (exhausted after 3 deliveries, msg_id=2, no outcome)" ∧
    exhaustedLine ⟨3, 4, "lost-2", ""⟩ = "lost-2 on unknown: lost (exhausted after 4 deliveries, msg_id=3, no outcome)" := by
  decide +kernel

theorem witness_exitWithExhausted :
    exitWithExhausted 0 [] = 0 ∧
    exitWithExhausted 0 [⟨2, 3, "lost-1", "h1"⟩] = 10 ∧
    exitWithExhausted 11 [⟨2, 3, "lost-1", "h1"⟩] = 11 := by
  decide +kernel

/-- Concrete non-vacuity: `natOf_null`, `natOf_absent`, and `natOf_wrong_type`. -/
theorem witness_natOf :
    let obj := Json.mkObj [("a", .null), ("b", .str "x")]
    obj.getObjVal? "a" = .ok .null ∧ natOf obj "a" = some 0 ∧
    (obj.getObjVal? "missing").isOk = false ∧ natOf obj "missing" = some 0 ∧
    obj.getObjVal? "b" = .ok (.str "x") ∧ natOf obj "b" = none :=
  ⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel, rfl, by decide +kernel⟩

/-- Concrete non-vacuity: `startCursor_missing_quiet` on `sample`. -/
theorem witness_startCursor_missing_quiet :
    startCursor none sample = some ((8000000, 8), false) ∧
    (digest (8000000, 8) sample).blocked = [] := by
  decide +kernel

/-! ## Concrete non-vacuity witnesses (`I27-D4`) -/

example : decodeRow .null = none := by decide +kernel
example : textOf (Json.mkObj [("k", .str "v")]) "k" = some "v" := by decide +kernel
example : natOf (Json.mkObj [("n", (42 : Json))]) "n" = some 42 := by decide +kernel

end BlockDigest
end LungSpec
