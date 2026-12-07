import VbmWork
import LungSpec.CallNumbers
import LungSpec.CallTotals
import LungSpec.JournalOpen
import LungSpec.Outcome
import LungSpec.SessionRound
/-! # What the harness does with a finished run, decided from its typed end alone (the orchestrator's agent port)

A run ends with a typed outcome in its journal, or with none (a wall kill, a crash, a route that never answered). The harness commits the change of a done-type end and of nothing else
(`scripts/task`'s rule, now a function), reports every other end as it stands, and reports a missing end as a typed `blocked noFinish`: it never reads the run's words to decide. A commit that fails
is a typed `blocked runFailed` and reports no commit. Whether a done end with nothing to commit is a failure is the orchestrator's (it closes `noProgress`), not decided here.

Decision: `docs/decisions/0040-the-orchestrator-specification.md`. -/
namespace LungSpec.AgentEnd
open VbmWork

/-- What the harness does next. -/
inductive Plan where
  /-- A done-type end: commit the change, then report the outcome with the commit. -/
  | commit (o : Outcome)
  /-- Any other end: report it as it stands, with no commit. -/
  | report (o : Outcome)
  deriving DecidableEq, Repr

/-- The end of a run that left none: typed, with the agent's exit code carried as a number for a person. -/
def noEnd (exit : Nat) : Outcome :=
  .blocked .noFinish ("the run ended with no typed outcome (the agent exited " ++ toString exit ++ ")") []

/-- The tags whose change is committed. -/
def commits : Tag → Bool
  | .done | .doneWithAssumptions => true
  | .blocked | .needsClarification => false

/-- **The plan for a finished run**, from the journal's typed end (none: it left no end) and the agent's exit code. -/
def planOf (exit : Nat) : Option Outcome → Plan
  | some o => if commits o.tag then .commit o else .report o
  | none => .report (noEnd exit)

/-- **What is reported after a commit was tried**: the outcome with the commit when it succeeded (`none`: nothing was changed, the orchestrator decides what that means); a typed `blocked runFailed`
and no commit when git failed. -/
def afterCommit (o : Outcome) : Except String (Option String) → Outcome × Option String
  | .ok c => (o, c)
  | .error e => (.blocked .runFailed ("the change could not be committed: " ++ e) [], none)

/-- **A commit is only ever made for a done-type end.** -/
theorem planOf_commit_done (exit : Nat) (e : Option Outcome) (o : Outcome) (h : planOf exit e = .commit o) :
    o.tag = .done ∨ o.tag = .doneWithAssumptions := by
  unfold planOf at h
  cases e with
  | none => simp at h
  | some x =>
    simp only at h
    split at h
    · rename_i hc
      have : x = o := by injection h
      subst this
      cases ht : x.tag <;> simp_all [commits]
    · simp at h

/-- A run that left no end is reported blocked `noFinish`, never committed. -/
theorem planOf_none (exit : Nat) : planOf exit none = .report (noEnd exit) := rfl

/-- A blocked or needs-clarification end is reported as it is. -/
theorem planOf_blocked (exit : Nat) (k : Kind) (r : String) (cs : List Citation) :
    planOf exit (some (.blocked k r cs)) = .report (.blocked k r cs) := rfl

/-- A done end is committed. -/
theorem planOf_done (exit : Nat) (cs : List Citation) : planOf exit (some (.done cs)) = .commit (.done cs) := rfl

/-- **The end a run leaves none of is well formed** (it says why). -/
theorem noEnd_ok (exit : Nat) : (noEnd exit).ok = true := by
  have h1 : 0 < ("the run ended with no typed outcome (the agent exited ").length := by decide
  have h2 : 0 < ("the run ended with no typed outcome (the agent exited " ++ toString exit ++ ")").length := by
    rw [String.length_append, String.length_append]; omega
  unfold noEnd Outcome.ok
  simp only [fullOk, citationsOk, List.all_nil, Bool.and_eq_true, decide_eq_true_eq]
  simpa using h2

/-- A successful commit reports the outcome as it was, with the commit or none. -/
theorem afterCommit_ok (o : Outcome) (c : Option String) : afterCommit o (.ok c) = (o, c) := rfl

/-- **A commit that failed reports no commit, and a blocked `runFailed`.** -/
theorem afterCommit_error (o : Outcome) (e : String) :
    (afterCommit o (.error e)).2 = none ∧ (∃ r, (afterCommit o (.error e)).1 = .blocked .runFailed r []) :=
  ⟨rfl, _, rfl⟩

/-- Non-vacuity: a done end is committed, a blocked one is not, a missing one is `noFinish`. -/
example : planOf 0 (some (.done [])) = .commit (.done []) ∧ planOf 0 (some (.blocked .budget "spent" [])) = .report (.blocked .budget "spent" []) ∧
    planOf 137 none = .report (noEnd 137) := ⟨rfl, rfl, rfl⟩

/-! ## Reading a run's end from its journal entries -/

/-- What a run's journal says about its end: the typed outcome (`none`: the journal holds no end that reads — a run still going, or one killed before it
recorded its end, a defined state and not a guess), what it spent in picodollars, and whether that is all of it (else a lower bound). -/
structure End where
  outcome : Option Outcome
  spent : Nat
  spentKnown : Bool
  deriving Repr, DecidableEq

/-- **Select a run's outcome from its journal entries.** A run end (`Outcome.outcomeOf`) is final whether or not rounds are one session (nothing follows
it): the agent writes one itself when its money stops it (`blocked(unpriced)`, `blocked(fuse)`), and ignoring it would turn a typed stop into `noFinish`.
Under the session switch (`round = true`), the last round end (`SessionRound.roundOutcomeOf`) answers when the run has not ended; without the switch,
round ends are ignored. -/
def selectOutcome (round : Bool) (es : List LungSpec.Entry) : Option Outcome :=
  if round then (LungSpec.Outcome.outcomeOf es <|> LungSpec.SessionRound.roundOutcomeOf es)
  else LungSpec.Outcome.outcomeOf es

/-- **Read a run's end (`End`) from its journal entries.** Combines `selectOutcome` with the picodollar spend and exactness from `CallNumbers.spentOf`. -/
def endOf (round : Bool) (es : List LungSpec.Entry) : End :=
  let (spent, spentKnown) := LungSpec.CallNumbers.spentOf (LungSpec.CallNumbers.recsOf es)
  { outcome := selectOutcome round es, spent, spentKnown }

/-- Without the session switch, `selectOutcome` reads only the run's own end (round ends are ignored). -/
theorem selectOutcome_false (es : List LungSpec.Entry) :
    selectOutcome false es = LungSpec.Outcome.outcomeOf es := rfl

/-- **A run end is final in both modes**: when the journal holds a run end, `selectOutcome` returns it regardless of `round`. -/
theorem selectOutcome_runEnd (round : Bool) (es : List LungSpec.Entry) (o : Outcome)
    (h : LungSpec.Outcome.outcomeOf es = some o) : selectOutcome round es = some o := by
  cases round <;> simp [selectOutcome, h]

/-- Under the session switch with no run end, `selectOutcome` returns the last round end. -/
theorem selectOutcome_true_none (es : List LungSpec.Entry)
    (h : LungSpec.Outcome.outcomeOf es = none) :
    selectOutcome true es = LungSpec.SessionRound.roundOutcomeOf es := by
  simp [selectOutcome, h]

/-- An empty journal has no outcome in either mode. -/
theorem selectOutcome_nil (round : Bool) : selectOutcome round [] = none := by
  cases round <;> rfl

/-- An empty journal has no outcome, zero spend, and a known total. -/
theorem endOf_nil (round : Bool) :
    endOf round [] = { outcome := none, spent := 0, spentKnown := true } := by
  cases round <;> rfl

/-- `endOf`'s outcome is `selectOutcome`. -/
theorem endOf_outcome (round : Bool) (es : List LungSpec.Entry) :
    (endOf round es).outcome = selectOutcome round es := rfl

/-- `endOf`'s spend and exactness are `CallNumbers.spentOf (CallNumbers.recsOf es)`. -/
theorem endOf_spent (round : Bool) (es : List LungSpec.Entry) :
    ((endOf round es).spent, (endOf round es).spentKnown) =
      LungSpec.CallNumbers.spentOf (LungSpec.CallNumbers.recsOf es) := rfl

/-- Non-vacuity: `selectOutcome_runEnd` and `selectOutcome_true_none` hypotheses can hold (under `Session.endReads`, as in `SessionRound`). -/
example (hp : LungSpec.Session.endReads (.done [])) :
    LungSpec.Outcome.outcomeOf [LungSpec.Outcome.record (.done [])] = some (.done []) ∧
    selectOutcome true [LungSpec.Outcome.record (.done [])] = some (.done []) := by
  have h : LungSpec.Outcome.outcomeOf [LungSpec.Outcome.record (.done [])] = some (.done []) :=
    LungSpec.Outcome.outcomeOf_record (.done []) rfl hp []
  exact ⟨h, selectOutcome_runEnd true _ _ h⟩

example (hp : LungSpec.Session.endReads (.done [])) :
    LungSpec.Outcome.outcomeOf [LungSpec.Session.roundRecord (.done [])] = none ∧
    selectOutcome true [LungSpec.Session.roundRecord (.done [])] = some (.done []) := by
  have h1 : LungSpec.Outcome.outcomeOf [LungSpec.Session.roundRecord (.done [])] = none := rfl
  have h2 : LungSpec.SessionRound.roundOutcomeOf [LungSpec.Session.roundRecord (.done [])] = some (.done []) :=
    LungSpec.SessionRound.plain_roundOutcome hp rfl
  exact ⟨h1, by rw [selectOutcome_true_none _ h1, h2]⟩

/-- **Read a run's end (`End`) through an effectful journal-open port.** Opens the journal at `journal` with optional `keyHome` and maps its entries
through `endOf round`. -/
def readEndM {m : Type → Type} [Monad m] {J : Type}
    (openJournal : String → Option String → m (J × Array LungSpec.Entry))
    (journal : String) (round : Bool) (keyHome : Option String := none) : m End := do
  let (_, entries) ← openJournal journal keyHome
  pure (endOf round entries.toList)

/-- `readEndM` maps the journal's entries through `endOf round` without inspecting the handle. -/
theorem readEndM_eq {m : Type → Type} [Monad m] [LawfulMonad m] {J : Type}
    (openJournal : String → Option String → m (J × Array LungSpec.Entry))
    (journal : String) (round : Bool) (keyHome : Option String) :
    readEndM openJournal journal round keyHome =
      (fun r => endOf round r.2.toList) <$> openJournal journal keyHome := by
  simp [readEndM]

/-- Reading a constant entry list returns `endOf round entries`. -/
theorem readEndM_const {m : Type → Type} [Monad m] [LawfulMonad m] {J : Type}
    (h : J) (entries : List LungSpec.Entry) (journal : String) (round : Bool) (keyHome : Option String) :
    readEndM (m := m) (fun _ _ => pure (h, entries.toArray)) journal round keyHome =
      pure (endOf round entries) := by
  simp [readEndM]

/-- Reading an empty journal returns no outcome, zero spend, and a known total. -/
theorem readEndM_const_nil {m : Type → Type} [Monad m] [LawfulMonad m] {J : Type}
    (h : J) (journal : String) (round : Bool) (keyHome : Option String) :
    readEndM (m := m) (fun _ _ => pure (h, #[])) journal round keyHome =
      pure { outcome := none, spent := 0, spentKnown := true } := by
  simp [readEndM, endOf_nil]

/-- **A run end is final through `readEndM`**: when the opened journal holds a run end, `readEndM` returns it regardless of `round`. -/
theorem readEndM_const_runEnd {m : Type → Type} [Monad m] [LawfulMonad m] {J : Type}
    (h : J) (entries : List LungSpec.Entry) (o : Outcome)
    (ho : LungSpec.Outcome.outcomeOf entries = some o)
    (journal : String) (round : Bool) (keyHome : Option String) :
    (fun e => e.outcome) <$> readEndM (m := m) (fun _ _ => pure (h, entries.toArray)) journal round keyHome =
      pure (some o) := by
  simp [readEndM, endOf_outcome, selectOutcome_runEnd round entries o ho]

/-- Under the session switch with no run end, `readEndM` returns the last round end. -/
theorem readEndM_const_true_none {m : Type → Type} [Monad m] [LawfulMonad m] {J : Type}
    (h : J) (entries : List LungSpec.Entry)
    (ho : LungSpec.Outcome.outcomeOf entries = none)
    (journal : String) (keyHome : Option String) :
    (fun e => e.outcome) <$> readEndM (m := m) (fun _ _ => pure (h, entries.toArray)) journal true keyHome =
      pure (LungSpec.SessionRound.roundOutcomeOf entries) := by
  simp [readEndM, endOf_outcome, selectOutcome_true_none entries ho]

/-- Non-vacuity: `readEndM` on an empty journal returns `none`, `0`, `true` in `Id`. -/
example :
    readEndM (m := Id) (fun _ _ => pure ((), #[])) "j" false none =
      { outcome := none, spent := 0, spentKnown := true } := rfl

/-- Non-vacuity: `readEndM_const_runEnd` and `readEndM_const_true_none` hypotheses can hold in `Id`. -/
example (hp : LungSpec.Session.endReads (.done [])) :
    (readEndM (m := Id) (fun _ _ => pure ((), #[LungSpec.Outcome.record (.done [])])) "j" true none).outcome = some (.done []) ∧
    (readEndM (m := Id) (fun _ _ => pure ((), #[LungSpec.Session.roundRecord (.done [])])) "j" true none).outcome = some (.done []) := by
  have h1 : LungSpec.Outcome.outcomeOf [LungSpec.Outcome.record (.done [])] = some (.done []) :=
    LungSpec.Outcome.outcomeOf_record (.done []) rfl hp []
  have h2 : LungSpec.Outcome.outcomeOf [LungSpec.Session.roundRecord (.done [])] = none := rfl
  have h3 : LungSpec.SessionRound.roundOutcomeOf [LungSpec.Session.roundRecord (.done [])] = some (.done []) :=
    LungSpec.SessionRound.plain_roundOutcome hp rfl
  have ha := readEndM_const_runEnd (m := Id) () [LungSpec.Outcome.record (.done [])] (.done []) h1 "j" true none
  have hb := readEndM_const_true_none (m := Id) () [LungSpec.Session.roundRecord (.done [])] h2 "j" none
  change (fun e => e.outcome) <$> readEndM (m := Id) (fun _ _ => pure ((), #[LungSpec.Outcome.record (.done [])])) "j" true none = pure (some (.done [])) ∧
         (fun e => e.outcome) <$> readEndM (m := Id) (fun _ _ => pure ((), #[LungSpec.Session.roundRecord (.done [])])) "j" true none = pure (some (.done []))
  exact ⟨ha, by rw [hb, h3]⟩

/-- **Open a journal read-only in `IO`** using `LungSpec.SignRead` key lookup (`ioKeyFor`, `ioLoadKey`),
`VbmJournal.Shims.real`, and an unfenced `ioFileLog` at `journal` (never locking or writing a live run's journal). -/
def ioOpenReadOnly (journal : String) (keyHome : Option String := none) :
    IO (LungSpec.JournalOpen.Journal IO (ExceptT String IO) (IO.Ref VbmJournal.St) × Array LungSpec.Entry) :=
  LungSpec.JournalOpen.ioJournalOpen
    LungSpec.SignRead.ioKeyFor
    LungSpec.SignRead.ioLoadKey
    VbmJournal.Shims.real
    (LungSpec.JournalOpen.ioFileLog
      LungSpec.SignRead.ioKeyFor
      LungSpec.SignRead.ioLoadKey
      VbmJournal.Shims.real
      journal)
    (some journal) (writer := false) (keyHome := keyHome)

/-- **Read a run's end from its journal in `IO`.** `round` chooses which end the harness asks for: `true` the run's end if present else
the LAST round end of a session, `false` the run's end only (round ends are ignored). The journal is opened read-only via `ioOpenReadOnly`,
so a live run's journal is never locked or written. -/
def ioReadEnd (journal : String) (round : Bool) (keyHome : Option String := none) : IO End :=
  readEndM (fun j kh => ioOpenReadOnly j kh) journal round keyHome

/-- `ioOpenReadOnly` opens the unfenced file log read-only via `JournalOpen.ioJournalOpen` and `SignRead`. -/
theorem ioOpenReadOnly_eq (journal : String) (keyHome : Option String) :
    ioOpenReadOnly journal keyHome =
      LungSpec.JournalOpen.ioJournalOpen
        LungSpec.SignRead.ioKeyFor
        LungSpec.SignRead.ioLoadKey
        VbmJournal.Shims.real
        (LungSpec.JournalOpen.ioFileLog
          LungSpec.SignRead.ioKeyFor
          LungSpec.SignRead.ioLoadKey
          VbmJournal.Shims.real
          journal)
        (some journal) (writer := false) (keyHome := keyHome) := rfl

/-- `ioReadEnd` delegates directly to `readEndM` with `ioOpenReadOnly`. -/
theorem ioReadEnd_eq (journal : String) (round : Bool) (keyHome : Option String) :
    ioReadEnd journal round keyHome = readEndM (fun j kh => ioOpenReadOnly j kh) journal round keyHome := rfl

/-- `ioReadEnd` binds `ioOpenReadOnly` and returns `endOf round` over the journal's entries without inspecting the handle. -/
theorem ioReadEnd_bind (journal : String) (round : Bool) (keyHome : Option String) :
    ioReadEnd journal round keyHome =
      (do let (_, entries) ← ioOpenReadOnly journal keyHome; pure (endOf round entries.toList)) := rfl

/-- Non-vacuity: `ioOpenReadOnly_eq`, `ioReadEnd_eq`, and `ioReadEnd_bind` hold for concrete arguments. -/
example :
    ioOpenReadOnly "j" none =
      LungSpec.JournalOpen.ioJournalOpen
        LungSpec.SignRead.ioKeyFor
        LungSpec.SignRead.ioLoadKey
        VbmJournal.Shims.real
        (LungSpec.JournalOpen.ioFileLog
          LungSpec.SignRead.ioKeyFor
          LungSpec.SignRead.ioLoadKey
          VbmJournal.Shims.real
          "j")
        (some "j") (writer := false) (keyHome := none) ∧
    ioReadEnd "j" false none = readEndM (fun j kh => ioOpenReadOnly j kh) "j" false none ∧
    ioReadEnd "j" true (some "/h") =
      (do let (_, entries) ← ioOpenReadOnly "j" (some "/h"); pure (endOf true entries.toList)) :=
  ⟨ioOpenReadOnly_eq "j" none, ioReadEnd_eq "j" false none, ioReadEnd_bind "j" true (some "/h")⟩

end LungSpec.AgentEnd
