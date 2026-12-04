import LeanJson.Compat
import VbmOrchestrator
import LungSpec.Actor
import LungSpec.Judge
import LungSpec.JudgeRun
import LungSpec.JudgeWire
import LungSpec.OrchJudge
import LungSpec.JudgeSteps
import LungSpec.Agent
/-! # CallProgress: a provider that has gone quiet is a PROGRESS DECISION, not a timer

**The measured cause (2026-11-22).** A run made 58 successful model calls and then a call of about 200,000 tokens got no first byte within a FIXED deadline, twice, and the run ended `blocked(providerStall)`: 26 minutes of good work
thrown away. A model that THINKS before it speaks is silent while it is making progress; a number cannot tell that from a dead connection, and every such number bites later.

**The design (the owner's rule).** While a call is outstanding the harness holds TYPED OBSERVATIONS (`Obs`: data, never prose) and the HISTORY of the latencies this run observed (`Sample`: data, never a constant). When, by a cadence computed from
that history alone (`moment`), the call has been outstanding longer than the slowest similar call so far, the JUDGE is asked one typed question (`wire`: is this call still making progress?), and a truth table (`table`) turns the answer into the
decision: `progressing` waits, `stuck` resumes, and `unavailable` (a judge that did not answer, or an answer in the band between the thresholds) WAITS: an unreachable judge is not evidence of a dead provider. The opposite fail-closed direction of
the orchestrator's `progress` question, on purpose: there a dead end costs money, here a wrong `stuck` throws away a call the provider is still working on.

* **The observation** (`Obs`): seconds since the request left (ms), bytes received so far, whether the connection is established, the provider's own status if it gave one, the request's size and its kind. A field the binding cannot observe is `none`,
  never a guess (`optNat_none`).
* **The cadence** (`moment`): the moment (ms since the request left) at which the judge is asked for the `asked`-th time. It is `(slowest similar latency + 1) * 2 ^ asked`: derived from the history only, strictly increasing in `asked`
  (`moment_lt`), never earlier for a longer history (`moment_mono_history`), and `none` when no similar call has been observed (`moment_empty`: wait for the first answer). The `+ 1` is the unit that keeps the first moment after the slowest call
  rather than at it (`moment_pos`); it is not a duration, it is not a number of seconds.
* **The truth table** (`table`, `choose`): `resume` only from a confidently LOW answer (`choose_resume`), `wait` for everything else (`choose_failed`, `choose_nil`, `choose_band`, `table_unavailable`). It reads `Judge`'s own thresholds: this module adds none.
* **The resume** (`Session`, `resume`, `move`): the SAME request is sent again on the SAME session. The journal and the spend are carried and never touched (`resume_journal`, `resume_spent`), the consecutive-stuck count is data (`resume_stuck`) and goes
  back to zero at the first answer that is not `stuck` (`next_not_stuck`).
* **A transient transport or empty-output failure is an observation, not a verdict** (`Event.failed`, `isTransient`, `transport_never_closes`, `output_never_closes`, `transport_resumes_preserves`, `output_resumes_preserves`, `spend_accumulates_across_resumes`, `non_transient_closes`): `transport` (a reset, a failed TLS read, a closed socket) and `output` (an HTTP 200 with an empty or unreadable reply) RESUME the same session (same request, journal kept, spend accumulated); consecutive failures are data (`Session.transportFailures`), never a cap, and the judge may be asked whether progress is possible when they persist (failing toward waiting). Non-transient kinds (`auth`, `quota`, `invalid`, `refused`, `overflow`, `config`, `interrupted`, `off`) still close as before.
* **No silence ends a run** (`move_stop_iff`, `judged_never_ends`, `silence_never_ends`): the only moves that end a run are the two runaway ceilings that already exist, the money fuse and the wall budget. A judged moment is `waitMore` or `resend`, whatever
  it was told.
* **The record** (`Record`, `Record.toJson`, `recordOf`): ONE typed line per judged moment, with the observation, the answer, the probability and the decision, so the judge's quality can be measured against what happened next
  (`record_action`, `record_obs`).
* **The switch** (`enabledOf`, `bound`): behind `LUNG_CALL_PROGRESS=1` (a host profile's `agent_env`), OFF by default; off, the call's deadline is what it always was (`bound_off`); on, the substrate is handed its own largest word, which no run reaches
  (`bound_on`): the fixed first-byte deadline is not consulted.

Pure: no I/O, no clock, no float, no word list. Not proved, said: that the judge's answer is right (the record exists to measure it), and that the substrate's counters (`bytes`, `connected`, `status`) are filled where it can observe them. -/
namespace LungSpec
namespace CallProgress
open LeanJson.Compat VbmOrchestrator

/-! ## The observations -/

/-- **The kind of a request**: an ordinary turn, or the closing one (the final answer, a compaction or a handoff). Similar calls are of one kind. -/
inductive Kind where
  | turn
  | closing
  deriving DecidableEq, Repr

/-- The kind's word in the state and the record. -/
def Kind.name : Kind → String
  | .turn => "turn" | .closing => "closing"

/-- **One observed latency**: how long a call of `kind` took from the request leaving to its answer, in milliseconds. -/
structure Sample where
  kind : Kind
  ms : Nat
  deriving DecidableEq, Repr

/-- **What is known of an outstanding call**: ms since the request left; bytes received so far; whether the connection is established; the provider's own status if it gave one (`none` for each the binding cannot observe: never a guess); the request's size in bytes; its kind. -/
structure Obs where
  sinceSendMs : Nat
  bytes : Option Nat := none
  connected : Option Bool := none
  status : Option Nat := none
  reqBytes : Nat
  kind : Kind
  deriving DecidableEq, Repr

/-! ## The cadence: derived from the history only -/

/-- The latencies of the calls like this one: the history's samples of the same kind. -/
def similar (k : Kind) (h : List Sample) : List Nat := (h.filter fun s => s.kind == k).map (·.ms)

/-- The slowest of a list of latencies (the empty list reads 0; callers ask only of a non-empty one). -/
def slowestOf (xs : List Nat) : Nat := xs.foldr max 0

/-- **The moment to ask the judge, the `asked`-th time** (ms since the request left): `(slowest similar latency + 1) * 2 ^ asked`; `none` when no similar call was ever observed (wait for the first answer). A function of the history and the count alone. -/
def moment (h : List Sample) (k : Kind) (asked : Nat) : Option Nat :=
  match similar k h with
  | [] => none
  | xs => some ((slowestOf xs + 1) * 2 ^ asked)

/-- **Whether the judge is to be asked now**: a moment exists and the call has been outstanding for at least that long. -/
def due (h : List Sample) (k : Kind) (asked since : Nat) : Bool :=
  match moment h k asked with
  | none => false
  | some m => decide (m ≤ since)

/-- **An empty history waits**: with no similar call observed there is no moment, and the judge is never asked. -/
theorem moment_empty (h : List Sample) (k : Kind) (a : Nat) (he : similar k h = []) : moment h k a = none := by
  simp [moment, he]

/-- **No moment, never due**: with no similar call observed the call is simply waited for. -/
theorem due_empty (h : List Sample) (k : Kind) (a s : Nat) (he : similar k h = []) : due h k a s = false := by
  simp [due, moment_empty h k a he]

/-- **The moment is the slowest similar call so far, plus the unit, times a power of two.** -/
theorem moment_eq (h : List Sample) (k : Kind) (a : Nat) (x : Nat) (xs : List Nat) (hs : similar k h = x :: xs) :
    moment h k a = some ((slowestOf (x :: xs) + 1) * 2 ^ a) := by
  simp [moment, hs]

/-- **A moment is after the slowest similar call**: positive, and at least one more than it (the first moment is past the slowest latency, never at it). -/
theorem moment_pos (h : List Sample) (k : Kind) (a m : Nat) (hm : moment h k a = some m) : 0 < m := by
  unfold moment at hm
  split at hm
  · simp at hm
  · injection hm with hm
    subst hm
    exact Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (by decide))

/-- **The cadence grows**: each later moment is strictly later than the one before (the growing multiples). -/
theorem moment_lt (h : List Sample) (k : Kind) {a b m n : Nat} (hab : a < b)
    (hm : moment h k a = some m) (hn : moment h k b = some n) : m < n := by
  unfold moment at hm hn
  cases hxs : similar k h with
  | nil => simp [hxs] at hm
  | cons x xs =>
    simp only [hxs, Option.some.injEq] at hm hn
    subst hm hn
    exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right (by decide) hab) (Nat.succ_pos _)

/-- A member is no more than the slowest. -/
theorem le_slowestOf {x : Nat} {ys : List Nat} (hx : x ∈ ys) : x ≤ slowestOf ys := by
  induction ys with
  | nil => simp at hx
  | cons y ys ih =>
    simp only [slowestOf, List.foldr_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih hx) (Nat.le_max_right _ _)

/-- A list whose members are all in another is no slower. -/
theorem slowestOf_mono {xs ys : List Nat} (h : ∀ x ∈ xs, x ∈ ys) : slowestOf xs ≤ slowestOf ys := by
  induction xs with
  | nil => simp [slowestOf]
  | cons x xs ih =>
    simp only [slowestOf, List.foldr_cons]
    exact Nat.max_le.mpr ⟨le_slowestOf (h x (List.mem_cons_self ..)), ih fun y hy => h y (List.mem_cons_of_mem _ hy)⟩

/-- **A longer history is never earlier**: when every sample of one history is in another, the moment of the second is not before the moment of the first (a slow call observed later only delays the question). -/
theorem moment_mono_history {h h' : List Sample} (hs : ∀ s ∈ h, s ∈ h') (k : Kind) (a : Nat) {m m' : Nat}
    (hm : moment h k a = some m) (hm' : moment h' k a = some m') : m ≤ m' := by
  have hsub : ∀ x ∈ similar k h, x ∈ similar k h' := by
    intro x hx
    simp only [similar, List.mem_map, List.mem_filter] at hx ⊢
    obtain ⟨s, ⟨hsm, hk⟩, rfl⟩ := hx
    exact ⟨s, ⟨hs s hsm, hk⟩, rfl⟩
  have key : slowestOf (similar k h) ≤ slowestOf (similar k h') := slowestOf_mono hsub
  unfold moment at hm hm'
  split at hm
  · simp at hm
  · split at hm'
    · simp at hm'
    · simp only [Option.some.injEq] at hm hm'
      subst hm hm'
      exact Nat.mul_le_mul_right _ (Nat.succ_le_succ key)

/-- Non-vacuity: the slowest similar call was 45 s, a closing one 90 s; the first moment is just past 45 s, the next at twice that, and the other kind's history is its own. -/
example : moment [⟨.turn, 16000⟩, ⟨.turn, 45000⟩, ⟨.closing, 90000⟩] .turn 0 = some 45001 := by decide
example : moment [⟨.turn, 16000⟩, ⟨.turn, 45000⟩, ⟨.closing, 90000⟩] .turn 1 = some 90002 := by decide
example : moment [⟨.turn, 16000⟩, ⟨.turn, 45000⟩, ⟨.closing, 90000⟩] .closing 0 = some 90001 := by decide
example : moment [⟨.turn, 16000⟩] .closing 0 = none := by decide
example : due [⟨.turn, 45000⟩] .turn 0 45000 = false ∧ due [⟨.turn, 45000⟩] .turn 0 45001 = true := by decide
example : moment [⟨.turn, 45000⟩] .turn 0 = some 45001 ∧ moment [⟨.turn, 45000⟩, ⟨.turn, 60000⟩] .turn 0 = some 60001 :=
  ⟨by decide, by decide⟩

/-! ## The question, and the truth table -/

/-- The question's key in the answers. -/
def key : String := "call_progress"

/-- **The question as the wire carries it**: one yes/no question about the outstanding call, with a criterion for each answer. Pure data: the wording is the model's to read, no code reads it. -/
def wire : JudgeWire.Question :=
  .noul "Given the observations of this outstanding model call (how long since the request left, the bytes received so far, whether the connection is established, the provider's status if any, the request's size and kind) and the latencies of the similar calls this run has seen, is the call still making progress?"
    "The call is making progress: it is no slower than the similar calls were once its size is allowed for, or the provider is still working on it (reasoning is billed and silent), or bytes are still arriving."
    "The call is not making progress: the connection is gone or not established, or nothing has arrived for far longer than any similar call took, and the provider has said nothing."

/-- The one question's set, as the wire carries it. -/
def questions : List (String × JudgeWire.Question) := [(key, wire)]

/-- A natural or an absence, as the state carries it. -/
def optNat (o : Option Nat) : Json := match o with | some n => (n : Json) | none => Json.null

/-- **The state the question is asked about**: the observation and the similar latencies, all typed data. -/
def stateOf (o : Obs) (h : List Sample) : Json :=
  Json.mkObj [("since_send_ms", (o.sinceSendMs : Json)), ("bytes_received", optNat o.bytes),
    ("connected", match o.connected with | some b => Json.bool b | none => Json.null), ("status", optNat o.status),
    ("request_bytes", (o.reqBytes : Json)), ("kind", Json.str o.kind.name),
    ("similar_latencies_ms", Json.arr ((similar o.kind h).map (fun n : Nat => (n : Json))).toArray)]

/-- **What the binding cannot observe is `null`, never a guess.** -/
theorem optNat_none : optNat none = Json.null := rfl

/-- A reading is the number itself. -/
theorem optNat_some (n : Nat) : optNat (some n) = (n : Json) := rfl

/-- The decision. -/
inductive Action where
  | wait
  | resume
  deriving DecidableEq, Repr

/-- **THE TRUTH TABLE**: `progressing` waits, `stuck` resumes, `unavailable` WAITS (an unreachable judge is not evidence of a dead provider). -/
def table : JudgeAnswer → Action
  | .progressing => .wait
  | .stuck => .resume
  | .unavailable => .wait

/-- **An unreachable or unsure judge waits.** -/
theorem table_unavailable : table .unavailable = .wait := rfl

/-- **`resume` only from `stuck`.** -/
theorem table_resume_iff (a : JudgeAnswer) : table a = .resume ↔ a = .stuck := by
  cases a <;> simp [table]

/-- **The judge's answer**: `Judge`'s own table (`OrchJudge.row`) at the question's judgment; a failed call is `unavailable`. -/
def answerOf (t : Judge.Thresholds) (js : List (String × Judge.Judgment)) : JudgeAnswer :=
  Judge.decide1 t JudgeAnswer.unavailable OrchJudge.row (OrchJudge.judgmentOf js key)

/-- **The decision**: the table at the answer. -/
def choose (t : Judge.Thresholds) (js : List (String × Judge.Judgment)) : Action := table (answerOf t js)

/-- **FAIL TOWARD WAITING: a failed judgment waits.** -/
theorem choose_failed (t : Judge.Thresholds) (js : List (String × Judge.Judgment)) (h : OrchJudge.judgmentOf js key = .failed) :
    choose t js = .wait := by
  simp [choose, answerOf, h, Judge.decide1, table]

/-- **FAIL TOWARD WAITING: no judgment at all waits.** -/
theorem choose_nil (t : Judge.Thresholds) : choose t [] = .wait :=
  choose_failed t [] (by simp [OrchJudge.judgmentOf])

/-- **An answer in the band between the thresholds waits.** -/
theorem choose_band (t : Judge.Thresholds) (js : List (String × Judge.Judgment)) {p : Nat}
    (h : OrchJudge.judgmentOf js key = .answer p) (hb : t.tri p = .unsettled) : choose t js = .wait := by
  simp [choose, answerOf, h, Judge.decide1, hb, OrchJudge.row, table]

/-- **A confident high answer waits.** -/
theorem choose_high (t : Judge.Thresholds) (js : List (String × Judge.Judgment)) {p : Nat}
    (h : OrchJudge.judgmentOf js key = .answer p) (hb : t.tri p = .yes) : choose t js = .wait := by
  simp [choose, answerOf, h, Judge.decide1, hb, OrchJudge.row, table]

/-- **`resume` only from a confidently LOW answer.** -/
theorem choose_resume (t : Judge.Thresholds) (js : List (String × Judge.Judgment)) (h : choose t js = .resume) :
    ∃ p, OrchJudge.judgmentOf js key = .answer p ∧ t.tri p = .no := by
  unfold choose answerOf at h
  cases hj : OrchJudge.judgmentOf js key with
  | failed => simp [hj, Judge.decide1, table] at h
  | answer p =>
    refine ⟨p, rfl, ?_⟩
    cases hb : t.tri p <;> simp [hj, Judge.decide1, hb, OrchJudge.row, table] at h ⊢

/-- Non-vacuity: the table can resume (a confident low answer, 5 per cent) and can wait (a high one, 90 per cent; no answer). -/
example : choose Judge.Thresholds.default [(key, .answer 50)] = .resume := by decide +kernel
example : choose Judge.Thresholds.default [(key, .answer 900)] = .wait := by decide +kernel
example : choose Judge.Thresholds.default [(key, .answer 500)] = .wait := by decide +kernel
example : choose Judge.Thresholds.default [(key, .failed)] = .wait := by decide +kernel

/-! ## The resume, and the only ways a run ends -/

/-- **The session a call belongs to**: the run's journal, the request prefix, the accumulated spend, the consecutive `stuck` verdicts, and the consecutive transient transport failures (data, never a cap). -/
structure Session where
  journal : String
  reqPrefix : String := ""
  spentPico : Nat
  stuck : Nat
  transportFailures : Nat := 0
  deriving DecidableEq, Repr

/-- **The resume transition**: the same journal, the same request prefix, the spend as it was, one more consecutive stuck verdict. -/
def resume (s : Session) : Session := { s with stuck := s.stuck + 1 }

/-- **The transient-failure resume transition**: the same journal, the same request prefix, the spend as it was, one more consecutive transport failure. -/
def resumeTransport (s : Session) : Session := { s with transportFailures := s.transportFailures + 1 }

/-- **Spend accumulates across resumes**: answering or resuming adds the call's spend without resetting the journal or the prefix. -/
def addSpend (s : Session) (pico : Nat) : Session := { s with spentPico := s.spentPico + pico }

theorem resume_journal (s : Session) : (resume s).journal = s.journal := rfl
theorem resume_spent (s : Session) : (resume s).spentPico = s.spentPico := rfl
theorem resume_stuck (s : Session) : (resume s).stuck = s.stuck + 1 := rfl
theorem resumeTransport_journal (s : Session) : (resumeTransport s).journal = s.journal := rfl
theorem resumeTransport_reqPrefix (s : Session) : (resumeTransport s).reqPrefix = s.reqPrefix := rfl
theorem resumeTransport_spent (s : Session) : (resumeTransport s).spentPico = s.spentPico := rfl
theorem resumeTransport_count (s : Session) : (resumeTransport s).transportFailures = s.transportFailures + 1 := rfl

/-- **Whether a provider failure is transient under CallProgress**: a `transport` failure (a reset, a failed TLS read, a closed socket) or an `output` failure (e.g. an HTTP 200 with an empty reply) is an observation to resume on, not a verdict that ends the run; non-transient kinds (`auth`, `quota`, `invalid`, `refused`, `overflow`, `config`, `interrupted`, `off`, etc.) still close as before. -/
def isTransient : ProviderClass → Bool
  | .transport | .output => true
  | _ => false

/-- What happens at a moment of a watched call. -/
inductive Event where
  /-- The judge was asked and answered. -/
  | judged (a : JudgeAnswer)
  /-- The call failed with a classified provider failure. -/
  | failed (cls : ProviderClass)
  /-- The call was answered. -/
  | replied
  /-- The run's money fuse blew (it already exists: a dollar ceiling). -/
  | fuse
  /-- The item's wall budget ran out (it already exists). -/
  | wall
  deriving DecidableEq, Repr

/-- The ceilings or non-transient failures that end a run: the fuse and the wall budget exist for money or machine; a non-transient provider failure closes as before. -/
inductive Cause where
  | fuse
  | wall
  | failure (cls : ProviderClass)
  deriving DecidableEq, Repr

/-- What the watch does next: keep waiting for the same call, finish (the call was answered), send the SAME request again on the SAME session, or end the run. -/
inductive Move where
  | waitMore
  | answered
  | resend (s : Session)
  | stop (c : Cause)
  deriving DecidableEq, Repr

/-- **The watch's move**: a judged moment is the table's decision; a transient `transport` failure resumes the same session; a non-transient failure closes; an answer ends the watch; a ceiling ends the run. -/
def move (s : Session) : Event → Move
  | .judged a => match table a with
    | .wait => .waitMore
    | .resume => .resend (resume s)
  | .failed cls => if isTransient cls then .resend (resumeTransport s) else .stop (.failure cls)
  | .replied => .answered
  | .fuse => .stop .fuse
  | .wall => .stop .wall

/-- **The session after an event**: a `stuck` verdict or transient failure counts; anything else breaks the run of them. -/
def next (s : Session) : Event → Session
  | .judged .stuck => resume s
  | .failed cls => if isTransient cls then resumeTransport s else { s with stuck := 0, transportFailures := 0 }
  | _ => { s with stuck := 0, transportFailures := 0 }

/-- **Only a ceiling or a non-transient failure ends a run**: the move is `stop` for the fuse, the wall budget, or a non-transient failure, and never for a judged moment or a `transport` failure. -/
theorem move_stop_iff (s : Session) (e : Event) (c : Cause) :
    move s e = .stop c ↔ (e = .fuse ∧ c = .fuse) ∨ (e = .wall ∧ c = .wall) ∨ (∃ cls, e = .failed cls ∧ isTransient cls = false ∧ c = .failure cls) := by
  cases e with
  | judged a => cases a <;> simp [move, table]
  | failed cls => cases cls <;> simp [move, isTransient] <;> exact eq_comm
  | replied => simp [move]
  | fuse => cases c <;> simp [move]
  | wall => cases c <;> simp [move]

/-- **A transient transport failure does not close the task while the ceilings allow.** -/
theorem transport_never_closes (s : Session) (c : Cause) : move s (.failed .transport) ≠ .stop c := by
  simp [move, isTransient]

/-- **A transient output failure (such as an empty reply) does not close the task while the ceilings allow.** -/
theorem output_never_closes (s : Session) (c : Cause) : move s (.failed .output) ≠ .stop c := by
  simp [move, isTransient]

/-- **A transient transport failure resumes the same session, preserving the journal, request prefix, and spend.** -/
theorem transport_resumes_preserves (s : Session) :
    move s (.failed .transport) = .resend (resumeTransport s) ∧
      (resumeTransport s).journal = s.journal ∧
      (resumeTransport s).reqPrefix = s.reqPrefix ∧
      (resumeTransport s).spentPico = s.spentPico := by
  simp [move, isTransient, resumeTransport]

/-- **A transient output failure (such as an empty reply) resumes the same session, preserving the journal, request prefix, and spend.** -/
theorem output_resumes_preserves (s : Session) :
    move s (.failed .output) = .resend (resumeTransport s) ∧
      (resumeTransport s).journal = s.journal ∧
      (resumeTransport s).reqPrefix = s.reqPrefix ∧
      (resumeTransport s).spentPico = s.spentPico := by
  simp [move, isTransient, resumeTransport]

/-- **Spend accumulates across resumes**: resuming on a transport failure and adding spend preserves the journal and prefix and accumulates `spentPico`. -/
theorem spend_accumulates_across_resumes (s : Session) (pico : Nat) :
    let s1 := resumeTransport s
    let s2 := addSpend s1 pico
    s2.journal = s.journal ∧ s2.reqPrefix = s.reqPrefix ∧ s2.spentPico = s.spentPico + pico := by
  simp [resumeTransport, addSpend]

/-- **A non-transient failure kind (`auth`, `quota`, `invalid`, `refused`, `overflow`, `config`, `interrupted`, `off`) still closes as before.** -/
theorem non_transient_closes (s : Session) (cls : ProviderClass) (h : isTransient cls = false) :
    move s (.failed cls) = .stop (.failure cls) := by
  simp [move, h]

/-- **A judged moment never ends a run**: whatever the judge said, the watch waits or resends. -/
theorem judged_never_ends (s : Session) (a : JudgeAnswer) (c : Cause) : move s (.judged a) ≠ .stop c := by
  cases a <;> simp [move, table]

/-- **No path ends a run for silence alone**: any sequence of judged moments, whatever it said and however long, moves to `waitMore` or `resend` at every step. -/
theorem silence_never_ends (s : Session) (as : List JudgeAnswer) :
    ∀ a ∈ as, move s (.judged a) = .waitMore ∨ ∃ s', move s (.judged a) = .resend s' := by
  intro a _
  cases a <;> simp [move, table]

/-- **A resend is the resume of the session**, and only a `stuck` answer sends one for a judged event. -/
theorem move_resend_iff (s s' : Session) (a : JudgeAnswer) : move s (.judged a) = .resend s' ↔ a = .stuck ∧ s' = resume s := by
  cases a <;> simp [move, table, eq_comm]

/-- **An unreachable judge waits.** -/
theorem move_unavailable (s : Session) : move s (.judged .unavailable) = .waitMore := rfl

/-- **The stuck count is of CONSECUTIVE verdicts**: an answer that is not `stuck` starts it again. -/
theorem next_not_stuck (s : Session) (a : JudgeAnswer) (h : a ≠ .stuck) : (next s (.judged a)).stuck = 0 := by
  cases a <;> simp_all [next]

/-- A reply starts both consecutive counts again. -/
theorem next_replied (s : Session) : (next s .replied).stuck = 0 ∧ (next s .replied).transportFailures = 0 := ⟨rfl, rfl⟩

/-- **The session is never changed but in its counts**: the journal, request prefix, and spend of every `next` are the session's. -/
theorem next_journal (s : Session) (e : Event) :
    (next s e).journal = s.journal ∧ (next s e).reqPrefix = s.reqPrefix ∧ (next s e).spentPico = s.spentPico := by
  cases e with
  | judged a => cases a <;> simp [next, resume]
  | failed cls => cases cls <;> simp [next, isTransient, resumeTransport]
  | _ => simp [next]

/-- **Typed record for a transient-failure resume**, naming the failure kind and consecutive count. -/
def transportRecord (cls : ProviderClass) (s : Session) : Json :=
  Json.mkObj [("call_progress", Json.mkObj
    [("event", Json.str "transport_resume"),
     ("failure_kind", Json.str (reprStr cls)),
     ("consecutive_transport_failures", (s.transportFailures : Json)),
     ("action", Json.str "resume")])]

/-- Non-vacuity witnesses: transport and output (empty reply) resume while preserving journal/prefix/spend; spend accumulates across resumes; auth/quota close; stuck verdicts resend; fuse stops. -/
example : move ⟨"j", "pfx", 7, 0, 0⟩ (.failed .transport) = .resend ⟨"j", "pfx", 7, 0, 1⟩ := by decide
example : move ⟨"j", "pfx", 7, 0, 0⟩ (.failed .output) = .resend ⟨"j", "pfx", 7, 0, 1⟩ := by decide
example : (addSpend (resumeTransport ⟨"j", "pfx", 7, 0, 0⟩) 5).spentPico = 12 := by decide
example : move ⟨"j", "pfx", 7, 0, 0⟩ (.failed .auth) = .stop (.failure .auth) := by decide
example : move ⟨"j", "pfx", 7, 0, 0⟩ (.failed .quota) = .stop (.failure .quota) := by decide
example : move ⟨"j", "pfx", 7, 0, 0⟩ (.judged .stuck) = .resend ⟨"j", "pfx", 7, 1, 0⟩ := by decide
example : move ⟨"j", "pfx", 7, 1, 0⟩ (.judged .stuck) = .resend ⟨"j", "pfx", 7, 2, 0⟩ := by decide
example : move ⟨"j", "pfx", 7, 1, 0⟩ (.judged .progressing) = .waitMore ∧ (next ⟨"j", "pfx", 7, 1, 0⟩ (.judged .progressing)).stuck = 0 := by decide
example : move ⟨"j", "pfx", 7, 2, 0⟩ .fuse = .stop .fuse := rfl

/-! ## The record: one line per judged moment -/

/-- The word of an answer. -/
def answerName : JudgeAnswer → String
  | .progressing => "progressing" | .stuck => "stuck" | .unavailable => "unavailable"

/-- The word of a decision. -/
def Action.name : Action → String
  | .wait => "wait" | .resume => "resume"

/-- **One judged moment**: the observation, how many times the judge had been asked of this call, its answer and probability, the decision, and the consecutive-stuck count after it. -/
structure Record where
  obs : Obs
  asked : Nat
  answer : JudgeAnswer
  probability : Option Nat
  action : Action
  stuck : Nat
  deriving DecidableEq, Repr

/-- **The record of a moment**, from what the moment had: the observation, the count, the judgments read and the session. -/
def recordOf (t : Judge.Thresholds) (o : Obs) (asked : Nat) (js : List (String × Judge.Judgment)) (s : Session) : Record :=
  { obs := o, asked
    answer := answerOf t js
    probability := match OrchJudge.judgmentOf js key with | .answer p => some p | .failed => none
    action := choose t js
    stuck := (next s (.judged (answerOf t js))).stuck }

/-- **The record's decision is the table's.** -/
theorem record_action (t : Judge.Thresholds) (o : Obs) (asked : Nat) (js : List (String × Judge.Judgment)) (s : Session) :
    (recordOf t o asked js s).action = table (recordOf t o asked js s).answer := rfl

/-- **The record carries the observation unchanged.** -/
theorem record_obs (t : Judge.Thresholds) (o : Obs) (asked : Nat) (js : List (String × Judge.Judgment)) (s : Session) :
    (recordOf t o asked js s).obs = o := rfl

/-- **A failed judgment leaves no probability**: the record never invents one. -/
theorem record_failed (t : Judge.Thresholds) (o : Obs) (asked : Nat) (js : List (String × Judge.Judgment)) (s : Session)
    (h : OrchJudge.judgmentOf js key = .failed) : (recordOf t o asked js s).probability = none := by
  simp [recordOf, h]

/-- **The line**: `{"call_progress": {...}}`, one object, typed members only. -/
def Record.toJson (r : Record) : Json :=
  Json.mkObj [("call_progress", Json.mkObj
    [("since_send_ms", (r.obs.sinceSendMs : Json)), ("bytes_received", optNat r.obs.bytes),
     ("connected", match r.obs.connected with | some b => Json.bool b | none => Json.null), ("status", optNat r.obs.status),
     ("request_bytes", (r.obs.reqBytes : Json)), ("kind", Json.str r.obs.kind.name), ("asked", (r.asked : Json)),
     ("answer", Json.str (answerName r.answer)), ("probability", optNat r.probability),
     ("action", Json.str r.action.name), ("consecutive_stuck", (r.stuck : Json))])]

/-! ## The switch -/

/-- **The switch**: `LUNG_CALL_PROGRESS=1` (a host profile's `agent_env`). Absent, or any other value, is OFF. -/
def enabledOf (v : Option String) : Bool := if v = some "1" then true else false

theorem enabledOf_none : enabledOf none = false := rfl
example : enabledOf (some "1") = true ∧ enabledOf (some "0") = false := by decide

/-- **The deadline handed to the substrate**: off, the call's own (today's, byte for byte); on, the substrate's largest word (`JudgeRun.maxDeadlineMs`, about 49 days: no run reaches it), so the fixed first-byte deadline is not consulted. -/
def bound (on : Bool) (supplied : UInt32) : UInt32 := if on then JudgeRun.maxDeadlineMs.toUInt32 else supplied

/-- **OFF is today's deadline.** -/
theorem bound_off (supplied : UInt32) : bound false supplied = supplied := rfl

/-- **ON ignores the fixed deadline**: whatever it was, the substrate gets its own largest word. -/
theorem bound_on (supplied : UInt32) : bound true supplied = JudgeRun.maxDeadlineMs.toUInt32 := rfl

/-- Non-vacuity: the two can differ (a 90 s deadline is not the largest word). -/
example : bound true 90000 ≠ bound false 90000 := by decide +kernel

/-! ## Handler-boundary decisions (all pure, total, proved) -/

/-- **Initial session** for a watched model call. -/
def Session.initial : Session := ⟨"", "", 0, 0, 0⟩

/-- **Build an observation** from the elapsed time, request size, and kind (unobservable substrate fields stay `none`). -/
def obsOf (sinceSendMs reqBytes : Nat) (kind : Kind) : Obs :=
  { sinceSendMs, reqBytes, kind }

/-- **Build a live observation** from `HttpProgress` readings (`bytes`, `connected`, `status`), without guessing any field that was not observed.
    `sinceSendMs` is the elapsed ms since the request left, while `bytes`, `connected`, and `status` carry the live substrate counters directly. -/
def obsOfLive (sinceSendMs : Nat) (bytes : Nat) (connected : Bool) (status : Option Nat)
    (reqBytes : Nat) (kind : Kind) : Obs :=
  { sinceSendMs, bytes := some bytes, connected := some connected, status, reqBytes, kind }

/-- **Build an observation with optional live substrate counters**: passes through `bytes`, `connected`, and `status` as `Option`s (`none` stays `null` in JSON, never guessed). -/
def obsOfSnapshot (sinceSendMs : Nat) (bytes : Option Nat) (connected : Option Bool) (status : Option Nat)
    (reqBytes : Nat) (kind : Kind) : Obs :=
  { sinceSendMs, bytes, connected, status, reqBytes, kind }

theorem obsOfLive_eq_obsOfSnapshot (sinceSendMs bytes : Nat) (connected : Bool) (status : Option Nat)
    (reqBytes : Nat) (kind : Kind) :
    obsOfLive sinceSendMs bytes connected status reqBytes kind =
      obsOfSnapshot sinceSendMs (some bytes) (some connected) status reqBytes kind := rfl

theorem obsOf_eq_obsOfSnapshot (sinceSendMs reqBytes : Nat) (kind : Kind) :
    obsOf sinceSendMs reqBytes kind = obsOfSnapshot sinceSendMs none none none reqBytes kind := rfl

theorem obsOfLive_sinceSendMs (sinceSendMs bytes : Nat) (connected : Bool) (status : Option Nat)
    (reqBytes : Nat) (kind : Kind) :
    (obsOfLive sinceSendMs bytes connected status reqBytes kind).sinceSendMs = sinceSendMs := rfl

theorem obsOfLive_bytes (sinceSendMs bytes : Nat) (connected : Bool) (status : Option Nat)
    (reqBytes : Nat) (kind : Kind) :
    (obsOfLive sinceSendMs bytes connected status reqBytes kind).bytes = some bytes := rfl

theorem obsOfLive_connected (sinceSendMs bytes : Nat) (connected : Bool) (status : Option Nat)
    (reqBytes : Nat) (kind : Kind) :
    (obsOfLive sinceSendMs bytes connected status reqBytes kind).connected = some connected := rfl

theorem obsOfLive_status (sinceSendMs bytes : Nat) (connected : Bool) (status : Option Nat)
    (reqBytes : Nat) (kind : Kind) :
    (obsOfLive sinceSendMs bytes connected status reqBytes kind).status = status := rfl



/-- **Record a completed latency sample** at the end of the history. -/
def appendSample (h : List Sample) (k : Kind) (ms : Nat) : List Sample :=
  h ++ [⟨k, ms⟩]

/-- Every previously observed sample stays in the extended history (for `moment_mono_history`). -/
theorem appendSample_subset (h : List Sample) (k : Kind) (ms : Nat) :
    ∀ s ∈ h, s ∈ appendSample h k ms := by
  intro s hs
  exact List.mem_append_left [⟨k, ms⟩] hs

/-- **What `watch` does at a step**: `none` when no similar call was observed yet (wait for the task); `some (some dt)` to sleep `dt` ms until the moment; `some none` when the moment is due (ask the judge). -/
def dueWait (h : List Sample) (k : Kind) (asked since : Nat) : Option (Option Nat) :=
  match moment h k asked with
  | none => none
  | some m => if since < m then some (m - since) else some none

/-- **No similar call observed yet: wait for the task.** -/
theorem dueWait_empty (h : List Sample) (k : Kind) (a s : Nat) (he : similar k h = []) :
    dueWait h k a s = none := by
  simp [dueWait, moment_empty h k a he]

/-- **Every wait duration returned by `dueWait` is strictly positive.** -/
theorem dueWait_wait_pos (h : List Sample) (k : Kind) (a s dt : Nat)
    (hw : dueWait h k a s = some (some dt)) : 0 < dt := by
  unfold dueWait at hw
  cases hm : moment h k a with
  | none => simp [hm] at hw
  | some m =>
    simp only [hm] at hw
    split at hw
    · simp only [Option.some.injEq] at hw
      subst hw
      exact Nat.sub_pos_of_lt ‹s < m›
    · simp at hw

/-- **`dueWait` returns `some none` iff `due` is true.** -/
theorem dueWait_due_iff (h : List Sample) (k : Kind) (a s : Nat) :
    dueWait h k a s = some none ↔ due h k a s = true := by
  unfold dueWait due
  cases hm : moment h k a with
  | none => simp
  | some m =>
    simp only
    split
    · rename_i hlt
      simp [Nat.not_le.mpr hlt]
    · rename_i hnlt
      simp [Nat.le_of_not_lt hnlt]

/-- **Whether a move resends the request** (abandons the current attempt and starts a fresh one on the returned session). -/
def isResend : Move → Bool
  | .resend _ => true
  | _ => false

theorem isResend_true_iff (m : Move) : isResend m = true ↔ ∃ s, m = .resend s := by
  cases m <;> simp [isResend]

theorem isResend_judged_iff (s : Session) (a : JudgeAnswer) :
    isResend (move s (.judged a)) = true ↔ a = .stuck := by
  cases a <;> simp [isResend, move, table]

/-- **What a watched call does on a classified provider failure**: if `move` resumes (`isTransient f.cls`), returns `some (sess', record, delayMs)` with the updated session, the typed audit record, and the retry backoff in ms; otherwise `none` (the failure closes as before). -/
def onFailure (sess : Session) (f : ProviderFailure) : Option (Session × Json × Nat) :=
  match move sess (.failed f.cls) with
  | .resend sess' => some (sess', transportRecord f.cls sess', retryDelay (sess'.transportFailures - 1) f)
  | _ => none

/-- **A transient failure resumes the session with its audit record and retry backoff.** -/
theorem onFailure_transient (sess : Session) (f : ProviderFailure) (h : isTransient f.cls = true) :
    onFailure sess f = some (resumeTransport sess, transportRecord f.cls (resumeTransport sess), retryDelay sess.transportFailures f) := by
  simp [onFailure, move, h, resumeTransport]

/-- **A non-transient failure returns `none` (never resumes).** -/
theorem onFailure_non_transient (sess : Session) (f : ProviderFailure) (h : isTransient f.cls = false) :
    onFailure sess f = none := by
  simp [onFailure, move, h]

/-- **Every retry delay from `onFailure` is bounded by `retryDelay`'s 120 s ceiling.** -/
theorem onFailure_delay_le (sess : Session) (f : ProviderFailure) (s' : Session) (rec : Json) (ms : Nat)
    (h : onFailure sess f = some (s', rec, ms)) : ms ≤ 120000 := by
  unfold onFailure at h
  cases hm : move sess (.failed f.cls) with
  | resend s'' =>
    simp only [hm, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨_, _, rfl⟩
    exact retryDelay_le _ f
  | waitMore => simp [hm] at h
  | answered => simp [hm] at h
  | stop _ => simp [hm] at h

/-- **What a watched call does on a reply-decode error**: `"empty reply"` is a transient `.output` failure and resumes the session with backoff; any other decode error fails (`none`). -/
def onDecodeError (sess : Session) (err : String) : Option (Session × Json × Nat) :=
  if err == "empty reply" then onFailure sess ⟨.output, none⟩
  else none

/-- **An `"empty reply"` decode error resumes as a transient `.output` failure.** -/
theorem onDecodeError_empty (sess : Session) :
    onDecodeError sess "empty reply" =
      some (resumeTransport sess, transportRecord .output (resumeTransport sess), retryDelay sess.transportFailures ⟨.output, none⟩) := by
  simp [onDecodeError, onFailure_transient sess ⟨.output, none⟩ (by decide)]

/-- **Any other decode error is not retried.** -/
theorem onDecodeError_other (sess : Session) (err : String) (h : err ≠ "empty reply") :
    onDecodeError sess err = none := by
  simp [onDecodeError, h]

/-- **How `chatReplyW` dispatches**: when `LUNG_CALL_PROGRESS=1`, `Except.ok Session.initial` (watched); otherwise `Except.error (bound false supplied)` (legacy deadline). -/
def dispatch (v : Option String) (supplied : UInt32) : Except UInt32 Session :=
  if enabledOf v then .ok Session.initial
  else .error (bound false supplied)

theorem dispatch_on (supplied : UInt32) : dispatch (some "1") supplied = .ok Session.initial := rfl

theorem dispatch_off (v : Option String) (supplied : UInt32) (h : v ≠ some "1") :
    dispatch v supplied = .error (bound false supplied) := by
  simp [dispatch, enabledOf, h]

/-- Non-vacuity witnesses for handler-boundary decisions. -/
example : dueWait [⟨.turn, 45000⟩] .turn 0 10000 = some (some 35001) := by decide
example : dueWait [⟨.turn, 45000⟩] .turn 0 45001 = some none := by decide
example : isResend (move Session.initial (.judged .stuck)) = true ∧ isResend (move Session.initial (.judged .progressing)) = false := by decide
example : (onFailure Session.initial ⟨.transport, none⟩).isSome = true ∧ onFailure Session.initial ⟨.auth, none⟩ = none := by decide
example : (onDecodeError Session.initial "empty reply").isSome = true ∧ onDecodeError Session.initial "bad json" = none := by decide
example : dispatch (some "1") 90000 = .ok Session.initial ∧ dispatch none 90000 = .error 90000 := ⟨rfl, rfl⟩


/-! ## Typed transport/connection failures and `OnlyConnectionFailuresEnd` (slice 4 C1) -/

/-- **Typed observation predicates** over `Obs`: whether bytes have arrived, whether the socket is
established or explicitly disconnected, and whether the provider has reported an HTTP status.
Unobservable fields (`none`) never guess `true`. -/
def Obs.hasBytes (o : Obs) : Bool :=
  match o.bytes with
  | some n => 0 < n
  | none => false

def Obs.isConnected (o : Obs) : Bool :=
  o.connected == some true

def Obs.isDisconnected (o : Obs) : Bool :=
  o.connected == some false

def Obs.hasStatus (o : Obs) : Bool :=
  o.status.isSome

theorem Obs.hasBytes_none (since reqBytes : Nat) (k : Kind) :
    (obsOf since reqBytes k).hasBytes = false := rfl

theorem Obs.isConnected_none (since reqBytes : Nat) (k : Kind) :
    (obsOf since reqBytes k).isConnected = false := rfl

theorem Obs.isDisconnected_none (since reqBytes : Nat) (k : Kind) :
    (obsOf since reqBytes k).isDisconnected = false := rfl

theorem Obs.hasStatus_none (since reqBytes : Nat) (k : Kind) :
    (obsOf since reqBytes k).hasStatus = false := rfl

theorem obsOfLive_hasBytes_iff (sinceSendMs bytes : Nat) (connected : Bool) (status : Option Nat)
    (reqBytes : Nat) (kind : Kind) :
    (obsOfLive sinceSendMs bytes connected status reqBytes kind).hasBytes = true ↔ 0 < bytes := by
  simp [obsOfLive, Obs.hasBytes]

theorem obsOfLive_isConnected_iff (sinceSendMs bytes : Nat) (connected : Bool) (status : Option Nat)
    (reqBytes : Nat) (kind : Kind) :
    (obsOfLive sinceSendMs bytes connected status reqBytes kind).isConnected = true ↔ connected = true := by
  simp [obsOfLive, Obs.isConnected]

theorem obsOfLive_isDisconnected_iff (sinceSendMs bytes : Nat) (connected : Bool) (status : Option Nat)
    (reqBytes : Nat) (kind : Kind) :
    (obsOfLive sinceSendMs bytes connected status reqBytes kind).isDisconnected = true ↔ connected = false := by
  simp [obsOfLive, Obs.isDisconnected]

theorem obsOfLive_hasStatus_iff (sinceSendMs bytes : Nat) (connected : Bool) (status : Option Nat)
    (reqBytes : Nat) (kind : Kind) :
    (obsOfLive sinceSendMs bytes connected status reqBytes kind).hasStatus = true ↔ status.isSome = true := by
  simp [obsOfLive, Obs.hasStatus]

/-- **Typed transport/connection failure** at the socket/TLS boundary.
    `reset` (TCP reset), `refused` (connection refused), and `closedSocket` (socket closed before
    a complete reply) are terminal connection failures; `tlsRead` (transient TLS read failure) and
    `emptyReply` (HTTP 200 with an empty or unreadable reply) are transient observations that resume
    the same session. -/
inductive ConnFailure where
  | reset
  | refused
  | closedSocket
  | tlsRead
  | emptyReply
  deriving DecidableEq, Repr

/-- Whether a typed connection failure terminates the call (`reset`, `refused`, `closedSocket`)
    rather than resuming the session (`tlsRead`, `emptyReply`). -/
def ConnFailure.isTerminal : ConnFailure → Bool
  | .reset | .refused | .closedSocket => true
  | .tlsRead | .emptyReply => false

/-- **Events on a watched connection**: a judge verdict (`judged`), a typed transport/connection
    failure (`connFailed`), a fixed silence deadline (`silenceTimeout`, which only fires when
    `LUNG_CALL_PROGRESS` is off), a reply (`replied`), or the two runaway ceilings (`fuse`, `wall`). -/
inductive ConnEvent where
  | judged (a : JudgeAnswer)
  | connFailed (cf : ConnFailure)
  | silenceTimeout
  | replied
  | fuse
  | wall
  deriving DecidableEq, Repr

/-- **Terminal causes on a watched connection**: the two runaway ceilings (`fuse`, `wall`), a
    terminal typed connection failure (`conn`), or (only when `LUNG_CALL_PROGRESS` is off) a
    fixed silence timeout (`silenceTimeout`). -/
inductive ConnCause where
  | fuse
  | wall
  | conn (cf : ConnFailure)
  | silenceTimeout
  deriving DecidableEq, Repr

/-- **Moves on a watched connection**. -/
inductive ConnMove where
  | waitMore
  | answered
  | resend (s : Session)
  | stop (c : ConnCause)
  deriving DecidableEq, Repr

/-- **The connection watch's move**, parameterised by whether `LUNG_CALL_PROGRESS` is enabled (`on`):
    - when `on = true`, `silenceTimeout` waits (`waitMore`: no fixed silence deadline ends a call);
    - `judged` consults `table` (`waitMore` or `resend (resume s)`, never `stop`);
    - `connFailed cf` stops iff `cf.isTerminal` (`reset`, `refused`, `closedSocket`), and otherwise
      resumes the same session (`resend (resumeTransport s)`);
    - `replied` finishes (`answered`);
    - `fuse` and `wall` stop with their respective runaway ceilings. -/
def connMove (on : Bool) (s : Session) : ConnEvent → ConnMove
  | .judged a => match table a with
    | .wait => .waitMore
    | .resume => .resend (resume s)
  | .connFailed cf => if cf.isTerminal then .stop (.conn cf) else .resend (resumeTransport s)
  | .silenceTimeout => if on then .waitMore else .stop .silenceTimeout
  | .replied => .answered
  | .fuse => .stop .fuse
  | .wall => .stop .wall

/-- **`OnlyConnectionFailuresEnd`**: when `LUNG_CALL_PROGRESS=1` (`enabledOf v = true`), a
    silence timeout never ends the call and a judge verdict never ends the call; the ONLY ways
    `connMove` stops are the two existing runaway ceilings (`fuse`, `wall`) or one of the three
    terminal connection failures (`reset`, `refused`, `closedSocket`). -/
theorem OnlyConnectionFailuresEnd (v : Option String) (hon : enabledOf v = true)
    (s : Session) (e : ConnEvent) (c : ConnCause)
    (h : connMove (enabledOf v) s e = .stop c) :
    (e = .fuse ∧ c = .fuse) ∨
    (e = .wall ∧ c = .wall) ∨
    (∃ cf : ConnFailure, e = .connFailed cf ∧ c = .conn cf ∧
      (cf = .reset ∨ cf = .refused ∨ cf = .closedSocket)) := by
  cases e with
  | judged a => cases a <;> simp [connMove, table] at h
  | connFailed cf =>
    cases cf <;> simp [connMove, ConnFailure.isTerminal] at h
    · subst h; exact Or.inr (Or.inr ⟨.reset, rfl, rfl, Or.inl rfl⟩)
    · subst h; exact Or.inr (Or.inr ⟨.refused, rfl, rfl, Or.inr (Or.inl rfl)⟩)
    · subst h; exact Or.inr (Or.inr ⟨.closedSocket, rfl, rfl, Or.inr (Or.inr rfl)⟩)
  | silenceTimeout => simp [connMove, hon] at h
  | replied => simp [connMove] at h
  | fuse => simp [connMove] at h; subst h; exact Or.inl ⟨rfl, rfl⟩
  | wall => simp [connMove] at h; subst h; exact Or.inr (Or.inl ⟨rfl, rfl⟩)

/-- **A typed connection failure stops iff it is `reset`, `refused`, or `closedSocket`.** -/
theorem connFailed_stop_iff (on : Bool) (s : Session) (cf : ConnFailure) (c : ConnCause) :
    connMove on s (.connFailed cf) = .stop c ↔
      c = .conn cf ∧ (cf = .reset ∨ cf = .refused ∨ cf = .closedSocket) := by
  cases cf <;> simp [connMove, ConnFailure.isTerminal, eq_comm]

/-- **When `LUNG_CALL_PROGRESS=1`, a fixed silence timeout never ends the call.** -/
theorem silenceTimeout_never_ends_when_on (v : Option String) (hon : enabledOf v = true)
    (s : Session) (c : ConnCause) :
    connMove (enabledOf v) s .silenceTimeout ≠ .stop c := by
  simp [connMove, hon]

/-- **Non-terminal connection failures (`tlsRead`, `emptyReply`) resume the same session.** -/
theorem nonTerminal_connFailure_resumes (on : Bool) (s : Session) (cf : ConnFailure)
    (h : cf.isTerminal = false) :
    connMove on s (.connFailed cf) = .resend (resumeTransport s) := by
  simp [connMove, h]

/-- Non-vacuity witnesses for `OnlyConnectionFailuresEnd`, `connFailed_stop_iff`,
    `silenceTimeout_never_ends_when_on`, `nonTerminal_connFailure_resumes`, and `Obs` predicates. -/
example : enabledOf (some "1") = true := rfl
example : connMove (enabledOf (some "1")) Session.initial (.connFailed .reset) = .stop (.conn .reset) := by decide
example : connMove (enabledOf (some "1")) Session.initial (.connFailed .refused) = .stop (.conn .refused) := by decide
example : connMove (enabledOf (some "1")) Session.initial (.connFailed .closedSocket) = .stop (.conn .closedSocket) := by decide
example : connMove (enabledOf (some "1")) Session.initial (.connFailed .tlsRead) = .resend (resumeTransport Session.initial) := by decide
example : connMove (enabledOf (some "1")) Session.initial (.connFailed .emptyReply) = .resend (resumeTransport Session.initial) := by decide
example : connMove (enabledOf (some "1")) Session.initial .silenceTimeout = .waitMore := by decide
example : connMove (enabledOf none) Session.initial .silenceTimeout = .stop .silenceTimeout := by decide
example : connMove (enabledOf (some "1")) Session.initial (.judged .stuck) = .resend (resume Session.initial) := by decide
example : connMove (enabledOf (some "1")) Session.initial (.judged .unavailable) = .waitMore := by decide
example : connMove (enabledOf (some "1")) Session.initial .fuse = .stop .fuse := by decide
example : connMove (enabledOf (some "1")) Session.initial .wall = .stop .wall := by decide
example :
    let o : Obs := { sinceSendMs := 5000, bytes := some 128, connected := some true, status := some 200, reqBytes := 4096, kind := .turn }
    o.hasBytes = true ∧ o.isConnected = true ∧ o.isDisconnected = false ∧ o.hasStatus = true := by decide
example :
    let o : Obs := { sinceSendMs := 5000, bytes := none, connected := some false, status := none, reqBytes := 4096, kind := .turn }
    o.hasBytes = false ∧ o.isConnected = false ∧ o.isDisconnected = true ∧ o.hasStatus = false := by decide
example :
    let o := obsOfLive 5000 128 true (some 200) 4096 .turn
    o.hasBytes = true ∧ o.isConnected = true ∧ o.isDisconnected = false ∧ o.hasStatus = true := by decide
example :
    (stateOf (obsOfLive 5000 128 true (some 200) 4096 .turn) [⟨.turn, 1000⟩]).getObjVal? "bytes_received" = .ok (128 : Json) := rfl
example :
    (stateOf (obsOfLive 5000 128 true (some 200) 4096 .turn) [⟨.turn, 1000⟩]).getObjVal? "connected" = .ok (Json.bool true) := rfl
example :
    (stateOf (obsOfLive 5000 128 true (some 200) 4096 .turn) [⟨.turn, 1000⟩]).getObjVal? "status" = .ok (200 : Json) := rfl
example :
    let o := obsOfLive 5000 0 false none 4096 .turn
    o.hasBytes = false ∧ o.isConnected = false ∧ o.isDisconnected = true ∧ o.hasStatus = false := by decide
example :
    (stateOf (obsOfLive 5000 0 false none 4096 .turn) [⟨.turn, 1000⟩]).getObjVal? "status" = .ok Json.null := rfl

end CallProgress
end LungSpec
