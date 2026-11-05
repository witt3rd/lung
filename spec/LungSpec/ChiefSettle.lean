import LungSpec.Chief
import LungSpec.Refusal
import LungSpec.Away
import LungSpec.Reading
/-! # What the chief tells itself when a member finishes, and when the principal answers (decision 0007: the settle wording leaves the handler)

`Chief.settle` and `Chief.resolutions` (`impl/Lung/Chief.lean`) read what a finished steward or validator printed, decided what it meant
(died without a report? reported? passed?), chose the event for the spec (`Chief.memberDone`), chose which note goes to the ledger and wrote
the message the model reads next. That was about 3,700 expression nodes of trusted, unproved text and choice. It is here, pure and total.
The handler now reads the world (the exit code, the two outputs, the verdict line `Members.verdict` finds, the record) and performs what
`settle` returns: write the log file, `sync` the state, save the report or verdict, write the note, hand the message to the model.

What is proved:

* **The event is the reading** (`settle_state_steward`, `settle_state_validator`, `died_iff`): the state after a finished member is
  `Chief.memberDone` of the event the output means. A steward died exactly when it exited non-zero with nothing to report; a validator
  event carries exactly the verdict the reader found, so only a PASS line can mark an ask done (through `Chief.memberDone_done`).
* **A message is a statement that names its ask** (`settle_bracketed`, `settle_names_issue`): bracketed `[...]`, the way the model tells a
  tool's words from content, and carrying the ask number (also for a member the record has no item for, and for a member that failed to run).
* **A hint is a verb the machine will accept** (`restart_hint_legal`, `restart_hint_complete`): a message that tells the model to
  `start_steward N` says so only when `Chief.verb` would start that steward in the state the settle leaves (this is `Chief.restart_guard`
  turned from a bound on the verb into a bound on the advice). **This changes bytes where the old text was wrong**: a steward already
  restarted twice (or an ask no longer active) was still told "Start it again with start_steward N", and the model met the refusal;
  now it is told to ask the principal. Every other settle message is byte for byte what it was (`impl/Lung/ChiefSettleCheck.lean`).
* **Resolutions** (`awaiting`, `awayChange_iff`): only a held or done ask with a key looks for the principal's answer; a change of the
  principal's presence is recorded exactly when the channel says something different from what the chief believes.

What is **not** proved: that the member's output means what the reader says (the verdict line is `Members.verdict`, handler text-scanning
until its own slice); that the wording is adequate. The golden test pins every string. -/
namespace LungSpec.ChiefSettle
open LungSpec
open LungSpec.Refusal (Seg render bracket)

/-- The kind of member a process of the chief's is (`"steward"` is a steward, anything else is a validator). -/
def memberOfKind (k : String) : Chief.Member := if k == "steward" then .steward else .validator

/-- Could `start_steward n` start a steward from this state? (what the model may be told to do) -/
def restartLegal (st : Chief.State) (n : Nat) : Bool :=
  match (Chief.verb st (.startSteward n)).reply with
  | .started _ _ => true
  | _ => false

/-- What the handler read of a finished member: who it was and what it printed. How the output reads is `LungSpec.Reading.readChief`. -/
structure Finished where
  issue : Nat
  kind  : Chief.Member
  rc    : UInt32
  out   : String
  err   : String

def Finished.reading (f : Finished) : Reading.ChiefReading := Reading.readChief f.issue (f.kind == .steward) f.rc f.out

/-- Did the reading say the steward died without a report? -/
def diedOf : Chief.MemberEv → Bool
  | .stewardDone _ d => d
  | .validatorDone _ _ => false

/-- Did the reading say the validator passed? -/
def passOf : Chief.MemberEv → Bool
  | .validatorDone _ p => p
  | .stewardDone _ _ => false

/-- What the handler performs. -/
structure Settled where
  state        : Chief.State
  report       : Option String := none           -- the steward's report to keep on the item
  verdict      : Option String := none           -- the validator's verdict to keep on the item
  note         : Option (Notice × String) := none -- a note for the ledger, filtered by the principal's presence
  offersRestart : Bool := false                  -- the message tells the model to `start_steward`
  message      : String

def noItem (n : Nat) : List Seg := [.lit "#", .num n, .lit ": a member finished, but the chief has no such item"]

def failedToRun (n : Nat) (kind e : String) : String :=
  render (bracket [.lit "#", .num n, .lit ": the ", .lit kind, .lit " process failed to run: ", .lit e])

def restartHint (n : Nat) : List Seg := [.lit " Start it again with start_steward ", .num n, .lit ", or ask_principal."]
def noRestartHint : List Seg := [.lit " It cannot be started again from here: ask_principal."]

def stewardDiedBody (f : Finished) (restarts : Nat) (hint : Bool) : List Seg :=
  [.lit "the steward for #", .num f.issue, .lit " DIED (exit ", .num f.rc.toNat, .lit ") without a report: ", .lit (Reading.lastLines f.err 3),
   .lit ". Restarts used: ", .num restarts, .lit " of 2."] ++ (if hint then restartHint f.issue else noRestartHint)

/-- A steward whose whole report is `[failed: off]`: the owner's off switch refused its next call (`LungSpec.Off`); it is a limit, never restarted. -/
def offStop (rep : String) : Bool := rep.startsWith "[failed: LungSpec.FailureKind.off]"

/-- A steward whose whole report is a failed quota or auth (`HostDrive.reportText`): a limit stopped it (this machine's call breaker, a provider's quota, a key refused),
and a fresh steward meets the same limit at once (2026-11-04, chef: #89 burned its two restarts on a breaker refusal). The report is kept; the chief is told not to restart it. -/
def limitStop (rep : String) : Bool :=
  rep.startsWith "[failed: LungSpec.FailureKind.quota]" || rep.startsWith "[failed: LungSpec.FailureKind.auth]" || offStop rep

def stewardLimitBody (f : Finished) (rep : String) : List Seg :=
  if offStop rep then
    [.lit "the steward for #", .num f.issue, .lit " STOPPED at the off switch: ", .lit rep, .lit ". The owner set it (LUNG_QUEUE=off or queue.off): do not start_steward; ask_principal."]
  else
    [.lit "the steward for #", .num f.issue, .lit " STOPPED at a limit: ", .lit rep, .lit ". A restart meets the same limit (a quota is the provider's, or this machine's call breaker, LUNG_CALLS_PER_HOUR; an auth failure needs a new key): do not start_steward; ask_principal."]

def stewardReportBody (f : Finished) (rep : String) : List Seg :=
  [.lit "steward for #", .num f.issue, .lit " finished (exit ", .num f.rc.toNat, .lit "). Its report:\n", .lit rep, .lit "\nNext: verify_ask ", .num f.issue,
   .lit ", or ask_principal if a decision is needed."]

def validatorPassBody (n : Nat) : List Seg :=
  [.lit "#", .num n, .lit ": a validator (#", .num (Chief.validatorOf n), .lit ", not the steward) PASSED it. Next: close_ask ", .num n, .lit "."]

def validatorFailBody (n : Nat) (said : String) (hint : Bool) : List Seg :=
  [.lit "#", .num n, .lit ": the validator did NOT pass it: ", .lit said, .lit "."] ++
    (if hint then [.lit " Send it back (start_steward again with what is missing) or ask_principal."] else [.lit " It cannot be started again from here: ask_principal."])

/-- A steward finished. It died if it exited non-zero and printed nothing to report. -/
def stewardSettle (st : Chief.State) (f : Finished) (it : Chief.Item) : Settled :=
  let rd := f.reading
  let st' := Chief.memberDone st rd.ev
  if diedOf rd.ev then
    let hint := restartLegal st' f.issue
    { state := st', offersRestart := hint,
      note := some (.failure, s!"steward died (exit {f.rc}) without a report: {Reading.lastLines f.err 3}"),
      message := render (bracket (stewardDiedBody f it.restarts hint)) }
  else if limitStop rd.report then
    { state := st', report := some rd.report,
      note := some (.failure, s!"steward stopped at a limit, not restarted: {rd.report}"),
      message := render (bracket (stewardLimitBody f rd.report)) }
  else
    { state := st', report := some rd.report,
      note := some (.progress, s!"steward finished (exit {f.rc}). Report:\n{rd.report}"),
      message := render (bracket (stewardReportBody f rd.report)) }

/-- A validator finished: only a PASS line is a pass; a FAIL or no verdict line leaves the ask where it was. -/
def validatorSettle (st : Chief.State) (f : Finished) : Settled :=
  let rd := f.reading
  let st' := Chief.memberDone st rd.ev
  if passOf rd.ev then
    { state := st', verdict := some rd.line, message := render (bracket (validatorPassBody f.issue)) }
  else
    let hint := restartLegal st' f.issue
    { state := st', verdict := some rd.said, offersRestart := hint, message := render (bracket (validatorFailBody f.issue rd.said hint)) }

/-- **A finished member**: what the chief records, notes and says. -/
def settle (st : Chief.State) (f : Finished) : Settled :=
  match st.find f.issue with
  | none => { state := st, message := render (bracket (noItem f.issue)) }
  | some it => match f.kind with
    | .steward => stewardSettle st f it
    | .validator => validatorSettle st f

/-! ### What is proved of a settle -/

theorem memberOfKind_steward : memberOfKind "steward" = .steward := rfl

theorem memberOfKind_other (k : String) (h : (k == "steward") = false) : memberOfKind k = .validator := by simp [memberOfKind, h]

/-- A steward's finish is read by `stewardSettle`, a validator's by `validatorSettle`: the two are the whole decision. -/
theorem settle_dispatch (st : Chief.State) (f : Finished) (it : Chief.Item) (hf : st.find f.issue = some it) :
    settle st f = (match f.kind with | .steward => stewardSettle st f it | .validator => validatorSettle st f) := by
  simp [settle, hf]

/-- A steward died exactly when it exited non-zero with nothing to report (the reading is `Reading.readChief`; `Reading.steward_died_iff`). -/
theorem died_iff (f : Finished) (hk : f.kind = .steward) :
    diedOf f.reading.ev = true ↔ f.rc ≠ 0 ∧ Reading.lastLines f.out 12 = "" := by
  simp [Finished.reading, hk, Reading.readChief, diedOf, String.isEmpty_iff, Chief.Member.beq, BEq.beq]

theorem passOf_validatorDone (n : Nat) (p : Bool) : passOf (.validatorDone n p) = p := rfl

/-- A steward's event is its death or its report, as the output says. -/
theorem settle_state_steward (st : Chief.State) (f : Finished) (it : Chief.Item) (hf : st.find f.issue = some it) (hk : f.kind = .steward) :
    (settle st f).state = Chief.memberDone st (Reading.readChief f.issue true f.rc f.out).ev := by
  have h : f.reading = Reading.readChief f.issue true f.rc f.out := by simp [Finished.reading, hk, BEq.beq, Chief.Member.beq]
  simp only [settle, hf, hk, stewardSettle, h]
  split <;> (try split) <;> rfl

/-- A validator's event carries exactly the verdict the reader found. -/
theorem settle_state_validator (st : Chief.State) (f : Finished) (it : Chief.Item) (hf : st.find f.issue = some it) (hk : f.kind = .validator) :
    (settle st f).state = Chief.memberDone st (Reading.readChief f.issue false f.rc f.out).ev := by
  have h : f.reading = Reading.readChief f.issue false f.rc f.out := by simp [Finished.reading, hk, BEq.beq, Chief.Member.beq]
  simp only [settle, hf, hk, validatorSettle, h]
  split <;> rfl

/-- A member of an ask the record does not hold changes nothing. -/
theorem settle_no_item (st : Chief.State) (f : Finished) (h : st.find f.issue = none) : (settle st f).state = st := by
  simp [settle, h]

/-- A steward that died keeps no report. -/
theorem settle_died_no_report (st : Chief.State) (f : Finished) (it : Chief.Item) (hf : st.find f.issue = some it) (hk : f.kind = .steward)
    (hd : diedOf f.reading.ev = true) : (settle st f).report = none := by
  simp only [settle, hf, hk, stewardSettle, hd, ite_true]

/-- A steward that did not die hands its report on, whatever it is. -/
theorem settle_reported (st : Chief.State) (f : Finished) (it : Chief.Item) (hf : st.find f.issue = some it) (hk : f.kind = .steward)
    (hd : diedOf f.reading.ev = false) : (settle st f).report = some f.reading.report := by
  simp only [settle, hf, hk, stewardSettle, hd]
  by_cases hl : limitStop f.reading.report = true <;> simp [hl]

/-- The body of a message the model reads, for every case of a settle. -/
def settleBody (st : Chief.State) (f : Finished) : List Seg :=
  match st.find f.issue with
  | none => noItem f.issue
  | some it =>
    let rd := f.reading
    let hint := restartLegal (Chief.memberDone st rd.ev) f.issue
    match f.kind with
    | .steward => if diedOf rd.ev then stewardDiedBody f it.restarts hint else if limitStop rd.report then stewardLimitBody f rd.report else stewardReportBody f rd.report
    | .validator => if passOf rd.ev then validatorPassBody f.issue else validatorFailBody f.issue rd.said hint

theorem settle_message (st : Chief.State) (f : Finished) : (settle st f).message = render (bracket (settleBody st f)) := by
  simp only [settle, settleBody]
  cases hf : st.find f.issue with
  | none => rfl
  | some it =>
    cases hk : f.kind with
    | steward =>
      simp only [stewardSettle, Chief.memberDone]
      split <;> (try split) <;> simp_all
    | validator =>
      simp only [validatorSettle]
      split <;> simp_all [Chief.memberDone]

/-- **Always a statement**: the model can tell it from content. -/
theorem settle_bracketed (st : Chief.State) (f : Finished) : ∃ body : String, (settle st f).message = "[" ++ body ++ "]" :=
  ⟨render (settleBody st f), by rw [settle_message]; exact Refusal.render_bracket _⟩

/-- **It names its ask.** -/
theorem settle_names_issue (st : Chief.State) (f : Finished) :
    ∃ a b : String, (settle st f).message = a ++ toString f.issue ++ b := by
  rw [settle_message]
  have h : Seg.num f.issue ∈ bracket (settleBody st f) := by
    apply Refusal.bracket_mem
    unfold settleBody
    cases hf : st.find f.issue with
    | none => simp [noItem]
    | some it =>
      cases hk : f.kind with
      | steward =>
        simp only []
        split <;> (try split) <;> first | simp [stewardDiedBody, stewardReportBody] | (simp only [stewardLimitBody]; split <;> simp)
      | validator =>
        simp only []
        split <;> simp [validatorPassBody, validatorFailBody]
  obtain ⟨a, b, e⟩ := Refusal.render_mentions h
  exact ⟨a, b, by simpa [Seg.text, Refusal.Seg.text] using e⟩

/-- A member that failed to run is named too. -/
theorem failedToRun_bracketed (n : Nat) (kind e : String) : ∃ body : String, failedToRun n kind e = "[" ++ body ++ "]" :=
  ⟨_, Refusal.render_bracket _⟩

/-! ### The advice is legal -/

/-- **The restart advice is a verb the machine accepts.** A settle that tells the model to start the steward again says so only when
`start_steward` would be accepted in the state it leaves. -/
theorem restart_hint_legal (st : Chief.State) (f : Finished) (h : (settle st f).offersRestart = true) :
    restartLegal (settle st f).state f.issue = true := by
  simp only [settle] at h ⊢
  cases hf : st.find f.issue with
  | none => simp [hf] at h
  | some it =>
    cases hk : f.kind with
    | steward =>
      simp only [hf, hk, stewardSettle] at h ⊢
      split at h <;> (try split at h) <;> simp_all
    | validator =>
      simp only [hf, hk, validatorSettle] at h ⊢
      split at h <;> simp_all

/-- …and it is given whenever the rule allows it: an active ask whose steward has been started fewer than twice and is not running. -/
theorem restart_hint_complete (st : Chief.State) (f : Finished) (it : Chief.Item) (hf : st.find f.issue = some it) (hk : f.kind = .steward)
    (hd : diedOf f.reading.ev = true) (ha : it.task.stage = .active) (hr : it.restarts < 2) :
    (settle st f).offersRestart = true := by
  have hev : f.reading.ev = .stewardDone f.issue true := by
    have h : f.reading = Reading.readChief f.issue true f.rc f.out := by simp [Finished.reading, hk, BEq.beq, Chief.Member.beq]
    rw [h] at hd ⊢
    simp_all [Reading.readChief, diedOf]
  have hlegal : restartLegal (Chief.memberDone st f.reading.ev) f.issue = true := by
    rw [hev]
    have hrun : ((st.finish f.issue .steward).running.any (· == (f.issue, Chief.Member.steward))) = false := by
      simp [Chief.State.finish, keepIf_eq, List.any_eq_false]
    have hfind : (st.finish f.issue .steward).find f.issue = some it := hf
    simp only [restartLegal, Chief.memberDone, ite_true, Chief.verb, hfind, hrun]
    have hr' : ¬ 2 ≤ it.restarts := by omega
    simp [ha, hr']
  simp only [settle, hf, hk, stewardSettle, hd, ite_true]
  exact hlegal

/-! ## The principal's channel: presence and resolutions -/

/-- What the principal's `away.txt` says: away exactly when it reads `on` (any other content, or none, is present). -/
def awayWant (txt : String) : Bool := txt.trimAscii.toString == "on"

/-- The change of the principal's presence to record: none when the channel says what the chief already believes. -/
def awayChange (cur : Bool) (txt : String) : Option Bool := if awayWant txt != cur then some (awayWant txt) else none

/-- The word recorded in the queue journal. -/
def awayRecord (b : Bool) : String := if b then "on" else "off"

/-- What the chief is told when the principal's presence changed. -/
def awayWording (b : Bool) : String :=
  render (bracket [.lit (if b then "the principal is now away: tell them only what needs them (a decision, work ready for review, a failure, a missing credential); progress is kept in the record, not pushed"
                         else "the principal is back: report what happened while they were away")])

/-- **A change is recorded exactly when the channel disagrees with the chief**, and then it records what the channel says. -/
theorem awayChange_iff (cur : Bool) (txt : String) (b : Bool) : awayChange cur txt = some b ↔ b = awayWant txt ∧ awayWant txt ≠ cur := by
  unfold awayChange
  cases hw : awayWant txt <;> cases cur <;> cases b <;> simp

theorem awayChange_none (cur : Bool) (txt : String) : awayChange cur txt = none ↔ awayWant txt = cur := by
  unfold awayChange
  cases hw : awayWant txt <;> cases cur <;> simp


/-- The two words recorded differ, so the record tells the two presences apart. -/
theorem awayRecord_ne : awayRecord true ≠ awayRecord false := by decide

/-- Both things the chief is told about the principal's presence are bracketed statements. -/
theorem awayWording_bracketed (b : Bool) : ∃ body : String, awayWording b = "[" ++ body ++ "]" :=
  ⟨_, Refusal.render_bracket _⟩

/-- The file the principal's answer to a held decision is written to (`lung-agent resolve KEY "answer"`). -/
def resolutionFile (key : Nat) : String := s!"{key}.txt"

theorem resolutionFile_eq (key : Nat) : resolutionFile key = toString key ++ ".txt" := rfl

/-- Does this item wait for the principal's answer? Only a held or done ask that carries a decision key. -/
def awaiting (st : Stage) (key : Nat) : Bool := key != 0 && (st == .done || st == .held)

theorem awaiting_iff (st : Stage) (key : Nat) : awaiting st key = true ↔ key ≠ 0 ∧ (st = .done ∨ st = .held) := by
  unfold awaiting
  simp

def resolvedBody (key issue : Nat) (answer : String) : List Seg :=
  [.lit "decision ", .num key, .lit " for #", .num issue, .lit " was resolved by the principal: ", .lit answer]

/-- What the chief is told when the answer for a held decision arrived. -/
def resolvedMessage (key issue : Nat) (answer : String) : String := render (bracket (resolvedBody key issue answer))

/-- The note for the ledger. -/
def resolvedNote (key : Nat) (answer : String) : String := s!"decision {key} resolved by the principal: {answer}"

/-- The ledger note carries the decision's number and the principal's answer. -/
theorem resolvedNote_names (key : Nat) (answer : String) :
    resolvedNote key answer = "decision " ++ toString key ++ " resolved by the principal: " ++ answer := rfl

/-- **A resolution names the decision and the ask it closes**, and is a bracketed statement. -/
theorem resolvedMessage_names (key issue : Nat) (answer : String) :
    (∃ body, resolvedMessage key issue answer = "[" ++ body ++ "]") ∧
    (∃ a b : String, resolvedMessage key issue answer = a ++ toString key ++ b) ∧
    (∃ a b : String, resolvedMessage key issue answer = a ++ toString issue ++ b) := by
  refine ⟨⟨_, Refusal.render_bracket _⟩, ?_, ?_⟩
  · have h : Seg.num key ∈ bracket (resolvedBody key issue answer) := Refusal.bracket_mem (by simp [resolvedBody])
    obtain ⟨a, b, e⟩ := Refusal.render_mentions h
    exact ⟨a, b, by simpa [resolvedMessage, Refusal.Seg.text] using e⟩
  · have h : Seg.num issue ∈ bracket (resolvedBody key issue answer) := Refusal.bracket_mem (by simp [resolvedBody])
    obtain ⟨a, b, e⟩ := Refusal.render_mentions h
    exact ⟨a, b, by simpa [resolvedMessage, Refusal.Seg.text] using e⟩

end LungSpec.ChiefSettle
