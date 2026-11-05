import LungSpec.Codec
import LungSpec.Policy
/-! # A member's queue journal, and the numbers a role reads, as functions (glue F1c: what stayed of `Lung.Roles`'s deciding code)

A chief and a steward keep their queue (tasks, asks, the away state) as records in a signed journal. `Roles.openQueue` matched each entry to keep the records and re-wrote each record it
appended through the redaction; `crashAfter` read a number out of the environment. Here they are functions: the handler opens the journal and hands what it returned to `records`, hands
each record to `recordEntry` to append, and the number to `parseNat`.

* **Only the queue's records are kept, in order, none changed** (`records_nil`, `records_record`, `records_ev`, `records_put`, `records_header`): an event, a stored text and the header are not records.
* **A record is written redacted** (`recordEntry_kind`, `recordEntry_redacted`): the kind as given, the body through the one redaction the machine has (`Policy.redactText`).
* **A record of a kind is found by that kind** (`ofKind_mem`): the bodies of the records of one kind, in order.
* **A number is a decimal or nothing** (`parseNat_none`, `parseNat_some`): unset and not a decimal read the same.

What is **not** proved: that the handler appends what `recordEntry` makes and keeps what `records` keeps. `impl/Lung/RoleQueueCheck.lean` pins them against the code `Roles.lean` held. -/
namespace LungSpec.RoleQueue
open LungSpec

/-- The records of a journal's entries, as (kind, body), in order. -/
def records (entries : Array Entry) : Array (String × String) :=
  entries.filterMap fun | .record k j => some (k, j) | _ => none

/-- The entry a queue record is appended as: its kind, its body redacted. -/
def recordEntry (kind body : String) : Entry := .record kind (Policy.redactText body)

/-- The bodies of the records of one kind, in order. -/
def ofKind (all : Array (String × String)) (kind : String) : Array String :=
  all.filterMap fun (k, j) => if k == kind then some j else none

/-- A natural from the environment: unset, or not a decimal, is none. -/
def parseNat (v : Option String) : Option Nat := v.bind String.toNat?

theorem parseNat_none : parseNat none = none := rfl

theorem parseNat_some (s : String) : parseNat (some s) = s.toNat? := rfl

theorem records_nil : records #[] = #[] := rfl

theorem records_record (k j : String) : records #[.record k j] = #[(k, j)] := by simp [records]

theorem records_ev (e : System.SEvent) (src : Option String) : records #[.ev e src] = #[] := by simp [records]

theorem records_put (h : Nat) (t : String) : records #[.put h t] = #[] := by simp [records]

theorem records_header (t : String) : records #[.header t] = #[] := by simp [records]

theorem recordEntry_kind (kind body : String) : ∃ b, recordEntry kind body = .record kind b := ⟨_, rfl⟩

theorem recordEntry_redacted (kind body : String) : recordEntry kind body = .record kind (Policy.redactText body) := rfl

theorem ofKind_mem (all : Array (String × String)) (kind j : String) : j ∈ ofKind all kind ↔ (kind, j) ∈ all := by
  simp only [ofKind, Array.mem_filterMap]
  constructor
  · rintro ⟨⟨k, b⟩, hm, h⟩
    by_cases hk : (k == kind) = true
    · simp [hk] at h; subst h
      have : k = kind := by simpa using hk
      subst this; exact hm
    · simp [hk] at h
  · intro h
    exact ⟨(kind, j), h, by simp⟩

end LungSpec.RoleQueue
