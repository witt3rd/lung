import LungSpec.JournalOpen
/-! # LungSpec.JnlRead: what the journal's handler decides, as pure functions (decision 0043, refactor of `Lung.Jnl`)

`Lung.Jnl.Journal.open` read a `LungSpec.JournalOpen.Start` record and branched on its fields, and the module composed the writer's lock path, read an environment variable's presence as the
"a signature is required" flag, and held the words of three refusals. Here each is a total function of typed data; `Lung.Jnl` only performs the effects.

* **The opening plan** (`openPlan`): `JournalOpen.start` as a plain triple (take the writer's place, start a new log, remove the old signature file), so the handler branches on three booleans it was handed, never on a spec record.
* **The writer's lock** (`lockPath`): the file `flock` is taken on, beside the journal.
* **The signature requirement** (`requireSig`): `LUNG_REQUIRE_SIG` set (to anything) means a signature is demanded.
* **The words of the refusals** (`heldMsg`, `memHeldMsg`, `notLiveMsg`, `newlineMsg`).

Proved, each beside a non-vacuity witness: `openPlan_acquire`, `openPlan_reset`, `openPlan_dropSig` (the signature file goes only with a new log over a signed journal), `openPlan_dropSig_reset`, `lockPath_ne`
(the lock is never the journal itself), `lockPath_injective`, `requireSig_some`, `requireSig_none`.

Not proved: that the handler performs the plan as written, and the OS's `flock`; `Lung.JournalOpenCheck` and the conformance suite (`Lung.Jnl.selfTest`) run the real journal. -/
namespace LungSpec.JnlRead

/-! ## The opening plan -/

/-- `JournalOpen.start` as a triple: (acquire the writer's place, reset the log, drop the signature file). -/
def openPlan (writer fresh signed : Bool) : Bool × Bool × Bool :=
  let s := JournalOpen.start writer fresh signed
  (s.acquire, s.reset, s.dropSig)

theorem openPlan_acquire (w f s : Bool) : (openPlan w f s).1 = w := rfl

theorem openPlan_reset (w f s : Bool) : (openPlan w f s).2.1 = f := rfl

/-- The old signature goes only with a new log over a signed journal. -/
theorem openPlan_dropSig (w f s : Bool) : (openPlan w f s).2.2 = true ↔ f = true ∧ s = true := by
  simp [openPlan, JournalOpen.start]

theorem openPlan_dropSig_reset (w f s : Bool) (h : (openPlan w f s).2.2 = true) : (openPlan w f s).2.1 = true := by
  have := (openPlan_dropSig w f s).1 h
  simpa [openPlan, JournalOpen.start] using this.1

example : openPlan true true true = (true, true, true) := rfl
example : openPlan false false true = (false, false, false) := rfl
example : openPlan true false false = (true, false, false) := rfl
example : (openPlan true true true).2.2 = true := rfl

/-! ## The writer's lock -/

/-- The file the writer's `flock` is taken on. -/
def lockPath (journal : String) : String := journal ++ ".lock"

/-- The lock is never the journal itself. -/
theorem lockPath_ne (p : String) : lockPath p ≠ p := by
  intro h
  have := congrArg String.length h
  simp [lockPath, String.length_append] at this

theorem lockPath_injective (p q : String) (h : lockPath p = lockPath q) : p = q := by
  simpa [lockPath] using h

example : lockPath "/j/run.journal" = "/j/run.journal.lock" := rfl

/-! ## The signature requirement -/

/-- `LUNG_REQUIRE_SIG` is set (to anything, even empty): a signature is demanded. -/
def requireSig (v : Option String) : Bool := v.isSome

theorem requireSig_some (s : String) : requireSig (some s) = true := rfl

theorem requireSig_none : requireSig none = false := rfl

example : requireSig (some "") = true := rfl

/-! ## The words of the refusals -/

/-- Another live process holds the journal's lock. -/
def heldMsg (path : String) : String :=
  s!"journal: another live process holds {path} (it is being written; recover only after it has stopped)"

/-- A memory journal's writer place is taken. -/
def memHeldMsg : String := "journal: another live writer holds this journal"

/-- The writer is not live. -/
def notLiveMsg : String :=
  "journal: the writer is not live (an earlier write failed, or this journal was opened to read)"

/-- A record's body holds a newline. -/
def newlineMsg : String := "journal: a record's body holds a newline"

example : heldMsg "/j" = "journal: another live process holds /j (it is being written; recover only after it has stopped)" := rfl

end LungSpec.JnlRead
