import LeanJson.Compat
import LungSpec.Codec
import VbmJournal
/-! # What lung decides around the journal library's driver (journal migration, slice 3)

The journal's protocol is `vbm-journal`'s (`VbmJournal.driveSigned`: take over, recover, append, sign; proved equal to its model, `impl_step_eq`). What stays lung's is small, and it
is here as functions so that `Lung.Jnl` only performs it: a record of lung's as the library's entry and back, the number of the first record that is not lung's, what the live writer's
state says, what an append has achieved, and what the signature's verdict means to the callers.

* **A record is its compact JSON** (`bodyEntry`): the library keeps a host record as the bytes it is given (`Entry.body`), and refuses one that holds a newline or begins with the key
  `vbm` (`bodyEntry` is `none` then; a record of lung's is neither).
* **What a verified journal holds** (`decodeFrom`): every entry of the library's read is a host record that decodes as lung's `Entry`, or the read is refused naming the record
  (`decodeFrom_length`: one entry per record, nothing dropped or added; `decodeFrom_nil`, `decodeFrom_error`).
* **The live writer** (`readyOf`): the head and the count of a writer that is ready; any other state is a writer that is not live (it never opened, or an effect failed and the library
  made it idle: `readyOf_ready`, `readyOf_idle`).
* **An append is done only if the library says so** (`appended`): no error from the driver and the writer ready with one more record. An error is the driver's words
  (`appended_error`); a driver that returned without error but left the writer not ready, or not one record further, is refused (`appended_ok`, `appended_stuck`), so a refused or stale
  event can never look like a record made durable.
* **The signature's verdict** (`verdictView`): unsigned, or the index it was signed at and the records after it (`CliPlan.verifySay`'s argument).

Not proved here: that Lean's `Json.parse` reads what `Json.compress` wrote (the toolchain's), that the library's driver does what its model says (the library's theorems and its tests), and
that the driver is the one called (`Lung.Jnl` over the table of real shims; `Lung.Jnl.conformance` and the differential on recorded journals). -/
open LeanJson.Compat VbmJournal

namespace LungSpec.JournalDrive

/-- A record of lung's as the library's entry: its compact JSON, kept as given. -/
def bodyEntry (e : LungSpec.Entry) : Option VbmJournal.Entry :=
  match jDecB e.toJson.compress.toUTF8 with
  | some x@(.body _) => some x
  | _ => none

/-- A body as lung's record. -/
def entryOfBytes (b : ByteArray) : Except String LungSpec.Entry :=
  match String.fromUTF8? b with
  | none => .error "not UTF-8"
  | some s => match Json.parse s with
    | .error err => .error err
    | .ok j => LungSpec.Entry.ofJson j

/-- The records of a verified journal, from record number `i`: each is a host record that decodes, or the read is refused naming the first that does not. -/
def decodeFrom (i : Nat) : List VbmJournal.Entry → Except String (List LungSpec.Entry)
  | [] => .ok []
  | .body b :: rest =>
    match entryOfBytes b.bytes with
    | .ok e => (decodeFrom (i + 1) rest).map (e :: ·)
    | .error err => .error s!"journal: bad record {i} ({err})"
  | _ :: _ => .error s!"journal: bad record {i} (not a lung record)"

theorem decodeFrom_nil (i : Nat) : decodeFrom i [] = .ok [] := rfl

theorem decodeFrom_error (i : Nat) (e : VbmJournal.Entry) (rest : List VbmJournal.Entry) (h : ∀ b, e ≠ .body b) :
    ∃ m, decodeFrom i (e :: rest) = .error m := by
  cases e with
  | body b => exact absurd rfl (h b)
  | note n => exact ⟨_, rfl⟩
  | call n => exact ⟨_, rfl⟩
  | done n b => exact ⟨_, rfl⟩

/-- **One record for each entry**: nothing is dropped, repaired or added. -/
theorem decodeFrom_length : ∀ (es : List VbmJournal.Entry) (i : Nat) (l : List LungSpec.Entry), decodeFrom i es = .ok l → l.length = es.length := by
  intro es
  induction es with
  | nil => intro i l h; simp [decodeFrom_nil] at h; subst h; rfl
  | cons e es ih =>
    intro i l h
    cases e with
    | body b =>
      simp only [decodeFrom] at h
      cases hb : entryOfBytes b.bytes with
      | error err => simp [hb] at h
      | ok x =>
        simp only [hb] at h
        cases hr : decodeFrom (i + 1) es with
        | error err => simp [hr, Except.map] at h
        | ok l' =>
          simp only [hr, Except.map, Except.ok.injEq] at h
          subst h
          simp [ih _ _ hr]
    | note n => simp [decodeFrom] at h
    | call n => simp [decodeFrom] at h
    | done n b => simp [decodeFrom] at h

/-- The head and the count of a writer that is ready. -/
def readyOf : St → Option (Digest × Nat)
  | ⟨_, .ready h c⟩ => some (h, c)
  | _ => none

theorem readyOf_ready (g : Nat) (h : Digest) (c : Nat) : readyOf ⟨g, .ready h c⟩ = some (h, c) := rfl

theorem readyOf_idle (g : Nat) : readyOf ⟨g, .idle⟩ = none := rfl

/-- **What an append has achieved**, from the count before it, the writer's state after and the driver's error: done only with no error and one more record. -/
def appended (c : Nat) (st' : St) (err : Option String) : Except String Unit :=
  match err with
  | some m => .error m
  | none => if (readyOf st').map (·.2) == some (c + 1) then .ok () else .error "journal: the record was not appended"

theorem appended_error (c : Nat) (st' : St) (m : String) : appended c st' (some m) = .error m := rfl

theorem appended_ok (c : Nat) (st' : St) (h : appended c st' none = .ok ()) : (readyOf st').map (·.2) = some (c + 1) := by
  unfold appended at h
  by_cases hc : ((readyOf st').map (·.2) == some (c + 1)) = true
  · exact beq_iff_eq.mp hc
  · simp [hc] at h

theorem appended_stuck (c : Nat) (st' : St) (h : (readyOf st').map (·.2) ≠ some (c + 1)) : appended c st' none = .error "journal: the record was not appended" := by
  simp [appended, h]

/-- The signature's verdict as the index it was signed at and the records after it; none: unsigned. -/
def verdictView : VbmJournal.Verdict → Option (Nat × Nat)
  | .unsigned => none
  | .signed i t => some (i, t)

theorem verdictView_signed (i t : Nat) : verdictView (.signed i t) = some (i, t) := rfl

theorem verdictView_unsigned : verdictView .unsigned = none := rfl

end LungSpec.JournalDrive
