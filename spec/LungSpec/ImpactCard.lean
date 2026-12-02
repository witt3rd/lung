import LeanJson.Compat
import LungSpec.ImpactClasses
import LungSpec.ImpactFloors
import LungSpec.ImpactKey
import LungSpec.JsonRead
/-! # LungSpec.ImpactCard: 7-part DecisionCard, non-approval-by-silence, rubber-stamp exclusion, and card-budget batching (I-09, **unwired**)

Unwired spec module (branch by abstraction, decision 0081): imported by nothing in `impl/` and
does not import `VbmCard.*` until `vbm-card` is born in `witt3rd/vbm` and pinned in `.land/pins.lock`.

Implements §1.1 (3), §2.3 (6), §3.1 (`VbmCard.{Types, Lifecycle, Budget}`) of
`docs/studies/impact/libraries.md` and §2–3 of `docs/studies/impact/learning.md`:
1. **7-part `DecisionCard` & total validator (`mkCard?`)**: requires all seven parts
   (`question`, `whyYours`, `worstConsequence`, `options` with exactly one `recommended` +
   a `smallest` + a `declineAndPark` option, `silenceRule`, `controls`, `evidence`).
   Missing any part or violating option invariants fails closed to `none`.
2. **Non-approval-by-silence (`SilenceDefault`)**: closed 2-variant enum (`wait | declineAndPark`);
   silence never resolves to `accept` (`silence_never_accept`).
3. **4-stage lifecycle (`Stage`), append-only `supersedes`, reversal, and rubber-stamp exclusion**:
   - `Stage`: `proposed | authorized | executed | verified`.
   - `appendAnswer`: append-only answer log preserving prior answers (`supersedes_preserves_prior`).
   - `reverseDecision`: `authorized` cancels; `executed`/`verified` with `undoable`/`costly` enqueues
     verified way back; `unrecoverable` records non-reversibility without promising undo
     (`unrecoverable_stop_no_undo_promise`).
   - `countsAsFrontierEvidence`: excludes `rubberStamped = true` (`rubber_stamped_excluded_from_frontier`)
     and `responderKind = .delegate` (`delegate_excluded_from_frontier`).
4. **Card-budget batching (`applyCardBudget`)**: floored cards always remain surfaced
   (`floored_never_batched_out`), and overflow non-floored cards are batched for human review,
   never auto-approved (`overflow_never_auto_approves`).

All definitions are pure, total, and free of I/O, clocks, floats, and vendor/host literals.
incubating: candidate vbm-card (generic `DecisionCard`, `Stage`, `SilenceDefault`, lifecycle,
and `CardBudget`; lung `ImpactKey` and `ReversibilityBand` bindings stay in `LungSpec`).

## What is proved (each conditional theorem has a non-vacuity `example` beside it)
- `SilenceDefault.ofName_toName`, `SilenceDefault.mem_all`: closed 2-variant codec roundtrip.
- `silence_never_accept`: `SilenceDefault.toAction` is never `.accept`.
- `mkCard_total_valid`: `mkCard?` returns `some card` only when `card.Valid` holds (all 7 parts
  non-empty / well-formed, exactly one recommended option, at least one smallest and decline option).
- `rubber_stamped_excluded_from_frontier`: `rubberStamped = true` never counts as frontier evidence.
- `delegate_excluded_from_frontier`: `responderKind = .delegate` never counts as frontier evidence.
- `supersedes_preserves_prior`: `appendAnswer` preserves every prior `CardAnswer` in the log.
- `unrecoverable_stop_no_undo_promise`: `reverseDecision` on an `unrecoverable` executed/verified
  action returns `.recordedUnrecoverable`, never `.enqueueWayBack`.
- `floored_never_batched_out`: every `floored = true` card remains in `surfaced`, never `batched`.
- `overflow_never_auto_approves`: every queued card stays in `surfaced` or `batched`, never `.agent`.
-/

namespace LungSpec.ImpactCard

open LeanJson.Compat
open LungSpec.ImpactClasses
open LungSpec.ImpactFloors
open LungSpec.ImpactKey

/-- Closed 2-variant silence default (`docs/studies/impact/learning.md` §2.1, `0014_impact_tables.json`).
Silence can only `wait` or `declineAndPark`; `accept` is unrepresentable. -/
inductive SilenceDefault where
  | wait
  | declineAndPark
  deriving DecidableEq, Repr

namespace SilenceDefault

def all : List SilenceDefault := [.wait, .declineAndPark]

theorem mem_all (s : SilenceDefault) : s ∈ all := by
  cases s <;> simp [all]

def toName : SilenceDefault → String
  | .wait           => "wait"
  | .declineAndPark => "decline_and_park"

def ofName? : String → Option SilenceDefault
  | "wait"             => some .wait
  | "decline_and_park" => some .declineAndPark
  | _                  => none

theorem ofName_toName (s : SilenceDefault) : ofName? s.toName = some s := by
  cases s <;> rfl

def toJson (s : SilenceDefault) : Json :=
  Json.str s.toName

def fromJson? (j : Json) : Except String SilenceDefault := do
  let s ← j.getStr?
  match ofName? s with
  | some v => pure v
  | none   => throw s!"unknown silence_default: {s}"

end SilenceDefault

/-- Possible outcomes of a timeout / silence rule. -/
inductive SilenceOutcome where
  | wait
  | declineAndPark
  | accept
  deriving DecidableEq, Repr

def SilenceDefault.toOutcome : SilenceDefault → SilenceOutcome
  | .wait           => .wait
  | .declineAndPark => .declineAndPark

/-- Four-stage card lifecycle (`0014_impact_tables.json`, `learning.md` §2.1). -/
inductive Stage where
  | proposed
  | authorized
  | executed
  | verified
  deriving DecidableEq, Repr

namespace Stage

def toName : Stage → String
  | .proposed   => "proposed"
  | .authorized => "authorized"
  | .executed   => "executed"
  | .verified   => "verified"

def ofName? : String → Option Stage
  | "proposed"   => some .proposed
  | "authorized" => some .authorized
  | "executed"   => some .executed
  | "verified"   => some .verified
  | _            => none

theorem ofName_toName (s : Stage) : ofName? s.toName = some s := by
  cases s <;> rfl

end Stage

/-- Plain-language reason code shown on the card (`learning.md` §2.1).
Never exposes a raw numeric risk rank to the card writer. -/
inductive CardReason where
  | floorProtectedPath
  | floorCredential
  | floorUnrecoverable
  | floorOutsideProject
  | floorCap
  | floorRuleMeaning
  | floorCommitment
  | unassessed
  | atOrAboveCut
  deriving DecidableEq, Repr

/-- Typed option presented on a `DecisionCard` (part 4). -/
structure CardOption where
  optionId      : String
  label         : String
  costSummary   : String
  reversibility : ReversibilityBand
  isRecommended : Bool := false
  isSmallest    : Bool := false
  isDecline     : Bool := false
  deriving DecidableEq, Repr

def CardOption.Valid (o : CardOption) : Bool :=
  isNonEmpty o.optionId && isNonEmpty o.label && isNonEmpty o.costSummary

/-- Controls available on the card (part 6). Line actions are hidden on floored cards. -/
structure CardControls where
  allowAcceptAsProposed : Bool := true
  allowChooseOther      : Bool := true
  allowSayNo            : Bool := true
  allowLineActions      : Bool := false
  deriving DecidableEq, Repr

/-- Part 5: silence rule + owner-configured reminder schedule. -/
structure SilenceRule where
  silenceDefault   : SilenceDefault
  reminderSchedule : String
  deriving DecidableEq, Repr

/-- All 7 required parts of a `DecisionCard` (`learning.md` §2.1). -/
structure DecisionCard where
  decisionId       : String
  stage            : Stage
  question         : String            -- Part 1: one-sentence question
  whyYours         : CardReason        -- Part 2: exact rule that fired
  whyYoursText     : String            -- Part 2: plain-words explanation
  worstConsequence : String            -- Part 3: worst consequence in plain words
  options          : List CardOption   -- Part 4: recommended + smallest + decline
  silenceRule      : SilenceRule       -- Part 5: silence default (never accept) + reminder
  controls         : CardControls      -- Part 6: decision + optional line controls
  evidence         : List String       -- Part 7: linked evidence ids
  deriving DecidableEq, Repr

/-- Total validity predicate enforcing all 7 parts and option invariants. -/
def DecisionCard.Valid (c : DecisionCard) : Bool :=
  isNonEmpty c.decisionId &&
  isNonEmpty c.question &&
  isNonEmpty c.whyYoursText &&
  isNonEmpty c.worstConsequence &&
  isNonEmpty c.silenceRule.reminderSchedule &&
  !c.evidence.isEmpty &&
  c.evidence.all isNonEmpty &&
  c.options.all CardOption.Valid &&
  (c.options.countP (·.isRecommended) == 1) &&
  c.options.any (·.isSmallest) &&
  c.options.any (·.isDecline)

/-- Total smart constructor for `DecisionCard`: returns `none` if any of the 7 parts
is missing/blank or if option invariants (1 recommended, ≥1 smallest, ≥1 decline) fail. -/
def mkCard?
    (decisionId : String)
    (stage : Stage)
    (question : String)
    (whyYours : CardReason)
    (whyYoursText : String)
    (worstConsequence : String)
    (options : List CardOption)
    (silenceRule : SilenceRule)
    (controls : CardControls)
    (evidence : List String) : Option DecisionCard :=
  let card : DecisionCard :=
    { decisionId, stage, question, whyYours, whyYoursText, worstConsequence
    , options, silenceRule, controls, evidence }
  if card.Valid then some card else none

/-- Who answered a `DecisionCard` (`0014_impact_tables.json`). -/
inductive ResponderKind where
  | human
  | delegate
  deriving DecidableEq, Repr

/-- Typed choice on an `impact_answer`. -/
inductive AnswerChoice where
  | acceptAsProposed
  | chooseOption (optionId : String)
  | decline
  deriving DecidableEq, Repr

/-- Append-only answer record (`impact_answer`, `learning.md` §2.3 & §3). -/
structure CardAnswer where
  answerId           : String
  decisionId         : String
  responderId        : String
  responderKind      : ResponderKind
  accountableHuman   : String
  choice             : AnswerChoice
  note               : String := ""
  supersedesAnswerId : Option String := none
  rubberStamped      : Bool := false
  deriving DecidableEq, Repr

/-- Whether an answer is eligible to count as frontier evidence (`clean(cut)`).
Requires an accountable human (`responderKind = .human`), not flagged `rubberStamped`,
and `acceptAsProposed`. -/
def countsAsFrontierEvidence (ans : CardAnswer) : Bool :=
  ans.responderKind == .human && !ans.rubberStamped &&
  match ans.choice with
  | .acceptAsProposed => true
  | _ => false

/-- Append-only answer log update: new answers never overwrite or delete prior answers. -/
def appendAnswer (log : List CardAnswer) (ans : CardAnswer) : List CardAnswer :=
  log ++ [ans]

/-- Outcome of reversing/stopping a decision at a given `Stage` (`learning.md` §2.3). -/
inductive ReversalOutcome where
  | cancelled
  | enqueueWayBack
  | recordedUnrecoverable
  deriving DecidableEq, Repr

/-- Stage-aware reversal: `proposed`/`authorized` cancels execution; `executed`/`verified`
enqueues the verified way back when `undoable` or `costly`, and records non-reversibility
(never promising undo) when `unrecoverable`. -/
def reverseDecision (stage : Stage) (rev : ReversibilityBand) : ReversalOutcome :=
  match stage with
  | .proposed | .authorized => .cancelled
  | .executed | .verified =>
      match rev with
      | .undoable | .costly => .enqueueWayBack
      | .unrecoverable => .recordedUnrecoverable

/-- Queued card entry for per-human card budget and batching (`learning.md` §2.2). -/
structure QueuedCard where
  key          : ImpactKey
  floored      : Bool
  criticalPath : Bool
  card         : DecisionCard
  deriving DecidableEq, Repr

/-- Result of applying a human's `cardBudget`: `surfaced` cards are shown individually,
`batched` cards are grouped into a digest/queue view. Overflow is never auto-approved. -/
structure BudgetResult where
  surfaced : List QueuedCard
  batched  : List QueuedCard
  deriving DecidableEq, Repr

/-- Disposition of any card after card-budgeting: always human-gated, never `.agent`. -/
inductive BudgetDisposition where
  | surfacedHumanWait
  | batchedHumanWait
  deriving DecidableEq, Repr

/-- Partition `queue` into `surfaced` and `batched` under `cardBudget`:
all `floored` cards stay surfaced; remaining budget slots go to non-floored cards;
excess non-floored cards move to `batched` (never dropped or auto-approved). -/
def applyCardBudget (cardBudget : Nat) (queue : List QueuedCard) : BudgetResult :=
  let flooredCards := queue.filter (·.floored)
  let normalCards := queue.filter (!·.floored)
  let remaining := cardBudget - flooredCards.length
  let surfacedNormal := normalCards.take remaining
  let batchedNormal := normalCards.drop remaining
  { surfaced := flooredCards ++ surfacedNormal
  , batched := batchedNormal }

/-! ## Theorems -/

/-- **Non-approval by silence**: `SilenceDefault` can never evaluate to `.accept`. -/
theorem silence_never_accept (s : SilenceDefault) : s.toOutcome ≠ .accept := by
  cases s <;> decide

/-- **Total 7-part validator**: `mkCard?` returns `some card` iff `card.Valid = true`. -/
theorem mkCard_total_valid
    (decisionId : String) (stage : Stage) (question : String)
    (whyYours : CardReason) (whyYoursText : String) (worstConsequence : String)
    (options : List CardOption) (silenceRule : SilenceRule)
    (controls : CardControls) (evidence : List String) (card : DecisionCard)
    (h : mkCard? decisionId stage question whyYours whyYoursText worstConsequence
           options silenceRule controls evidence = some card) :
    card.Valid = true := by
  dsimp only [mkCard?] at h
  split at h
  · rename_i hv
    injection h with hc
    subst hc
    exact hv
  · cases h

/-- **Rubber-stamp exclusion**: a `rubberStamped` answer never counts as frontier evidence. -/
theorem rubber_stamped_excluded_from_frontier (ans : CardAnswer)
    (h : ans.rubberStamped = true) :
    countsAsFrontierEvidence ans = false := by
  simp [countsAsFrontierEvidence, h]

/-- **Delegate exclusion**: a `delegate` answer never counts as frontier evidence. -/
theorem delegate_excluded_from_frontier (ans : CardAnswer)
    (h : ans.responderKind = .delegate) :
    countsAsFrontierEvidence ans = false := by
  simp [countsAsFrontierEvidence, h]

/-- **Append-only superseding**: `appendAnswer` preserves every prior answer in the log. -/
theorem supersedes_preserves_prior (log : List CardAnswer) (ans a : CardAnswer)
    (h : a ∈ log) :
    a ∈ appendAnswer log ans := by
  simp [appendAnswer, h]

/-- **No undo promise on unrecoverable stop**: reversing an `executed` or `verified`
`unrecoverable` action yields `.recordedUnrecoverable`, never `.enqueueWayBack`. -/
theorem unrecoverable_stop_no_undo_promise (stage : Stage)
    (hstage : stage = .executed ∨ stage = .verified) :
    reverseDecision stage .unrecoverable = .recordedUnrecoverable := by
  rcases hstage with rfl | rfl <;> rfl

/-- **Floored cards never batched out**: every `floored = true` card in `queue`
remains in `(applyCardBudget cardBudget queue).surfaced` and is never in `batched`. -/
theorem floored_never_batched_out (cardBudget : Nat) (queue : List QueuedCard)
    (q : QueuedCard) (hq : q ∈ queue) (hfl : q.floored = true) :
    q ∈ (applyCardBudget cardBudget queue).surfaced ∧
    q ∉ (applyCardBudget cardBudget queue).batched := by
  have hmemSurf : q ∈ queue.filter (·.floored) := by
    simp [List.mem_filter, hq, hfl]
  have hnotNormal : q ∉ queue.filter (!·.floored) := by
    simp [List.mem_filter, hfl]
  constructor
  · simp [applyCardBudget, hmemSurf]
  · intro hbat
    simp only [applyCardBudget] at hbat
    exact hnotNormal (List.mem_of_mem_drop hbat)

/-- **Overflow never auto-approves**: every card in `queue` is preserved in either
`surfaced` or `batched` (never dropped or routed to `.agent`). -/
theorem overflow_never_auto_approves (cardBudget : Nat) (queue : List QueuedCard)
    (q : QueuedCard) (hq : q ∈ queue) :
    q ∈ (applyCardBudget cardBudget queue).surfaced ∨
    q ∈ (applyCardBudget cardBudget queue).batched := by
  by_cases hfl : q.floored = true
  · exact Or.inl (floored_never_batched_out cardBudget queue q hq hfl).1
  · have hflf : q.floored = false := by
      cases hb : q.floored <;> simp_all
    have hnorm : q ∈ queue.filter (!·.floored) := by
      simp [List.mem_filter, hq, hflf]
    have hsplit : q ∈ (queue.filter (!·.floored)).take (cardBudget - (queue.filter (·.floored)).length) ∨
        q ∈ (queue.filter (!·.floored)).drop (cardBudget - (queue.filter (·.floored)).length) := by
      have hcat := List.take_append_drop (cardBudget - (queue.filter (·.floored)).length) (queue.filter (!·.floored))
      rw [← hcat] at hnorm
      exact List.mem_append.1 hnorm
    rcases hsplit with ht | hd
    · exact Or.inl (by simp [applyCardBudget, ht])
    · exact Or.inr (by simp [applyCardBudget, hd])

/-! ## Non-vacuity witnesses -/

private def sampleOptions : List CardOption :=
  [ { optionId := "opt-1", label := "Land narrow patch", costSummary := "$0.02",
      reversibility := .undoable, isRecommended := true, isSmallest := true }
  , { optionId := "opt-decline", label := "Decline and park", costSummary := "$0.00",
      reversibility := .undoable, isDecline := true } ]

/-- Witness for `mkCard_total_valid`: a complete 7-part card constructs cleanly,
while a card missing `worstConsequence` or missing a `decline` option fails closed to `none`. -/
example :
    (mkCard? "dec-1" .proposed "Land patch?" .atOrAboveCut
      "This is serious, and your line for code.land is medium."
      "Remote, marginal, undoable via git revert, $0.02."
      sampleOptions
      { silenceDefault := .wait, reminderSchedule := "owner-cadence" }
      { allowLineActions := true }
      ["ev-diff-1"]).isSome = true ∧
    (mkCard? "dec-1" .proposed "Land patch?" .atOrAboveCut
      "This is serious." "" sampleOptions
      { silenceDefault := .wait, reminderSchedule := "owner-cadence" }
      {} ["ev-diff-1"]) = none ∧
    (mkCard? "dec-1" .proposed "Land patch?" .atOrAboveCut
      "This is serious." "Undoable."
      [{ optionId := "opt-1", label := "Land", costSummary := "$0.02",
         reversibility := .undoable, isRecommended := true, isSmallest := true }]
      { silenceDefault := .wait, reminderSchedule := "owner-cadence" }
      {} ["ev-diff-1"]) = none := by
  decide

/-- Witness for `rubber_stamped_excluded_from_frontier`, `delegate_excluded_from_frontier`,
and `supersedes_preserves_prior`. -/
example :
    let aHuman : CardAnswer :=
      { answerId := "ans-1", decisionId := "dec-1", responderId := "alice",
        responderKind := .human, accountableHuman := "alice", choice := .acceptAsProposed,
        rubberStamped := false }
    let aStamped : CardAnswer := { aHuman with answerId := "ans-2", rubberStamped := true }
    let aDelegate : CardAnswer := { aHuman with answerId := "ans-3", responderKind := .delegate }
    countsAsFrontierEvidence aHuman = true ∧
    countsAsFrontierEvidence aStamped = false ∧
    countsAsFrontierEvidence aDelegate = false ∧
    aHuman ∈ appendAnswer [aHuman] aStamped := by
  decide

/-- Witness for `unrecoverable_stop_no_undo_promise` across `authorized`, `executed` (`undoable`),
and `executed` (`unrecoverable`). -/
example :
    reverseDecision .authorized .unrecoverable = .cancelled ∧
    reverseDecision .executed .undoable = .enqueueWayBack ∧
    reverseDecision .executed .unrecoverable = .recordedUnrecoverable := by
  decide

/-- Witness for `floored_never_batched_out` and `overflow_never_auto_approves`:
with `cardBudget = 1`, a floored card stays `surfaced` even when behind normal cards,
and excess normal cards move to `batched`. -/
example :
    let k : ImpactKey :=
      { accountableHuman := "alice", project := "proj-a", actionClass := .codeLand, profileLevel := .worker }
    let card :=
      { decisionId := "dec-1", stage := .proposed, question := "Q?", whyYours := .floorCap,
        whyYoursText := "Cap.", worstConsequence := "Over cap.", options := sampleOptions,
        silenceRule := { silenceDefault := .wait, reminderSchedule := "owner-cadence" },
        controls := {}, evidence := ["ev-1"] }
    let qNorm1 : QueuedCard := { key := k, floored := false, criticalPath := false, card := card }
    let qNorm2 : QueuedCard := { key := k, floored := false, criticalPath := false, card := { card with decisionId := "dec-2" } }
    let qFloor : QueuedCard := { key := k, floored := true, criticalPath := true, card := { card with decisionId := "dec-floor" } }
    let res := applyCardBudget 1 [qNorm1, qNorm2, qFloor]
    qFloor ∈ res.surfaced ∧
    qFloor ∉ res.batched ∧
    res.surfaced.length = 1 ∧
    res.batched.length = 2 := by
  decide

/-- All `SilenceDefault` variants roundtrip through `toName`/`ofName?` and never equal `.accept`. -/
example :
    SilenceDefault.all.all (fun s => SilenceDefault.ofName? s.toName == some s && s.toOutcome != .accept) = true := by
  decide

end LungSpec.ImpactCard
