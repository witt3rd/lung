import LungSpec.BlockDigest
import LungSpec.RunFailedCause
import LungSpec.CauseChange
import LeanJson.Compat
/-! # Requeue: an infrastructure block is resubmitted once, every other block is left for a person

Of 53 pool outcomes in a day, 17 were blocked, and some were infrastructure rather than the change: `runFailed` (the workspace did not build, or the lander was held) and `noAccess` (a provider refused for a reason fixed on our side). Those are worth ONE automatic resubmission; a block that needs judgment needs a person, and the person must be told. `lung-queue blocks CURSORFILE --requeue` (`impl/Lung/PoolQueue.lean`, a boundary that moves bytes) performs what this module decides.

Code decides on TYPED data only. The row's `kind` is the typed outcome kind a worker's outcome record carries (vbm-work); it is compared whole against the operator's list of kinds, and the `what` words are never read. The id format `-retry` is one WE define (`retryId`), so recognising it is not guessing. (The first form was `~retry`, and `~` is forbidden in a git reference name: the worker's branch is `agent/<id>`, so every retry ended `worktreeFailed`. `isRetry` still recognises the old spelling, so a retry already queued under it is never resubmitted either.) The kinds are DATA (`--retry-kinds`; the default is `defaultRetryKinds`), nothing here names a host, a project, a person or a chat service.

A resubmission is the original body sent again under `retryId id` (the same priority, files and class), and stamped with `retryOf` = the original id (`RunFailedCause.stampRetry`: the typed link from a retry to the item it resubmits, so a count of `runFailed` rows can tell one work from its retry; the worker records it in its cause). A retry that blocks again is never resubmitted: that is the one bound (`plan_never_twice`), the number `docs/limits.md` names.

The text and the exit code: each blocked line of a requeueing run says `resubmitted as NEWID` or `needs a person: WHY`; the exit code is 10 exactly when SOME new block is left for a person (a digest in which every block was resubmitted exits 0 and still prints). Without `--requeue` the text and exit code are `BlockDigest`'s own, unchanged. The alert (`--alert CMD`, an operator's command) runs when the exit code would be 10, and the cursor moves only after it succeeded (`settle`).

Theorems:
* `retryId_isRetry`, `isRetry_legacy`: the id a resubmission is sent under (`-retry`) is recognised as a retry, and so is the old `~retry` spelling.
* `retry_not_retried_either_form`: an item whose id ends in either spelling is never resubmitted (its plan is `leave alreadyRetried`).
* `retryId_valid_ref`: `retryId id` is a valid git reference component (`validRef`, over the characters) whenever `id` is.
* `plan_resubmit_sound`, `plan_never_twice`, `plan_leaves_other_kinds`, `plan_complete`: a resubmit implies a retryable kind, a first-time id and a readable body, under `retryId id`; a retry is never resubmitted; any other kind is left for a person; a retryable, first-time row with its body is resubmitted.
* `length_planAllBy`: one plan per blocked row, whatever bodies were read.
* `kindsOf_none`, `kindsOf_some`: `--retry-kinds` overrides `defaultRetryKinds`, and only it does.
* `renderR_off`, `exitR_off`: without `--requeue` the report is exactly `BlockDigest`'s.
* `exitPlanned_ten_iff`, `exitPlanned_resubmitted`: exit 10 exactly when some block is left for a person; all resubmitted exits 0.
* `sends_sound`: every send is a retryable kind's first-time item, under `retryId` of its id.
* `readBody_null`: no answer (an empty or undecodable one reads as `null`) is no body (the plan is then `noBody`).
* `alertDue_iff`, `settle_failed`, `settle_cursor_iff`: the alert runs only when the exit would be 10; a failed alert exits 11 and leaves the cursor, anything else keeps the exit and advances it.
Each has a witness over small concrete rows (`witness_*`). -/
namespace LungSpec
namespace Requeue
open LeanJson.Compat BlockDigest

/-- The outcome kinds that are the infrastructure's, not the change's: the default of the operator's `--retry-kinds`. -/
def defaultRetryKinds : List String := ["runFailed", "noAccess"]

/-- The suffix of a resubmitted item's id: a format this system defines. -/
def retrySuffix : String := "-retry"

/-- The first suffix, `~`, which git forbids in a reference name: retries queued under it are still retries. -/
def legacySuffix : String := "~retry"

def retryId (id : String) : String := id ++ retrySuffix

/-- The id is one this system gave a resubmission, under either spelling. -/
def isRetry (id : String) : Bool := retrySuffix.toList.isSuffixOf id.toList || legacySuffix.toList.isSuffixOf id.toList

theorem retryId_isRetry (id : String) : isRetry (retryId id) = true := by
  simp [isRetry, retryId, retrySuffix, List.isSuffixOf]

/-- The old `~retry` form is recognised too: a retry queued before the change is not resubmitted again. -/
theorem isRetry_legacy (id : String) : isRetry (id ++ legacySuffix) = true := by
  simp [isRetry, legacySuffix, List.isSuffixOf]

/-! ## A valid git reference component

The worker's branch is `agent/<id>`, so the id is a component of a reference name. `validRef` checks the rules of `git check-ref-format` that bear on one component, as a predicate over its characters: no space, `~`, `^`, `:`, `?`, `*`, `[`, `\` and no control character (below 32, or 127); no `..` and no `@{` anywhere; no leading or trailing `.` or `/`; not ending in `.lock`. -/

def badRefChar (c : Char) : Bool :=
  c == ' ' || c == '~' || c == '^' || c == ':' || c == '?' || c == '*' || c == '[' || c == '\\' || decide (c.toNat < 32) || c.toNat == 127

/-- No two adjacent characters spell `..` or `@{`. -/
def noBadPair : List Char → Bool
  | a :: b :: r => !(a == '.' && b == '.') && !(a == '@' && b == '{') && noBadPair (b :: r)
  | _ => true

def validRef (l : List Char) : Bool :=
  l.all (fun c => !badRefChar c) && noBadPair l
  && (match l with | '.' :: _ => false | '/' :: _ => false | _ => true)
  && (match l.reverse with | '.' :: _ => false | '/' :: _ => false | 'k' :: 'c' :: 'o' :: 'l' :: '.' :: _ => false | _ => true)

theorem noBadPair_append (l : List Char) (h : noBadPair l = true) : noBadPair (l ++ "-retry".toList) = true := by
  induction l with
  | nil => decide +kernel
  | cons a t ih =>
    cases t with
    | nil => simp [noBadPair]
    | cons b r =>
      simp only [noBadPair, Bool.and_eq_true] at h
      have := ih h.2
      simp only [List.cons_append, noBadPair, Bool.and_eq_true] at this ⊢
      exact ⟨h.1, this⟩

theorem validRef_append (l : List Char) (h : validRef l = true) : validRef (l ++ "-retry".toList) = true := by
  have hp := noBadPair_append l (by simp only [validRef, Bool.and_eq_true] at h; exact h.1.1.2)
  simp only [validRef, Bool.and_eq_true] at h ⊢
  obtain ⟨⟨⟨ha, _⟩, hs⟩, _⟩ := h
  refine ⟨⟨⟨?_, hp⟩, ?_⟩, ?_⟩
  · simp only [List.all_append, Bool.and_eq_true]
    exact ⟨ha, by decide +kernel⟩
  · cases l with
    | nil => decide +kernel
    | cons a t =>
      by_cases h1 : a = '.'
      · subst h1; simp at hs
      · by_cases h2 : a = '/'
        · subst h2; simp at hs
        · simp [h1, h2]
  · simp

/-- `retryId id` is a valid reference component whenever `id` is (the suffix adds only `-retry`: none of the forbidden characters, no pair, no new end or start). -/
theorem retryId_valid_ref (id : String) (h : validRef id.toList = true) : validRef (retryId id).toList = true := by
  simpa [retryId, retrySuffix] using validRef_append id.toList h

/-- Why a block is left for a person. -/
inductive Why where
  | notRetryKind
  | alreadyRetried
  | noBody
  deriving Repr, DecidableEq

inductive Plan where
  | resubmit (newId : String)
  | leave (w : Why)
  deriving Repr, DecidableEq

/-- What to do with one blocked row: resubmit iff its kind is one of the operator's, its id is not already a retry, and the original body could be read. -/
def plan (kinds : List String) (r : Row) (haveBody : Bool) : Plan :=
  if r.kind ∈ kinds then
    if isRetry r.id then .leave .alreadyRetried
    else if haveBody then .resubmit (retryId r.id)
    else .leave .noBody
  else .leave .notRetryKind

theorem plan_resubmit_sound (kinds : List String) (r : Row) (hb : Bool) (n : String) (h : plan kinds r hb = .resubmit n) :
    r.kind ∈ kinds ∧ isRetry r.id = false ∧ hb = true ∧ n = retryId r.id := by
  unfold plan at h
  split at h
  · rename_i hk
    split at h
    · cases h
    · rename_i hr
      split at h
      · rename_i hh
        cases h
        exact ⟨hk, by simpa using hr, hh, rfl⟩
      · cases h
  · cases h

/-- A retry is never resubmitted: an item is resubmitted at most once. -/
theorem plan_never_twice (kinds : List String) (r : Row) (hb : Bool) (hr : isRetry r.id = true) (n : String) :
    plan kinds r hb ≠ .resubmit n := by
  intro h
  have := (plan_resubmit_sound kinds r hb n h).2.1
  simp_all

/-- The id a resubmission carries is never resubmitted again. -/
theorem plan_retryId_never (kinds : List String) (r : Row) (hb : Bool) (i : String) (hid : r.id = retryId i) (n : String) :
    plan kinds r hb ≠ .resubmit n :=
  plan_never_twice kinds r hb (by rw [hid]; exact retryId_isRetry i) n

/-- Neither spelling is ever resubmitted: a retryable item whose id ends `-retry` or `~retry` is left, whatever its body. -/
theorem retry_not_retried_either_form (kinds : List String) (r : Row) (hb : Bool) (i : String) (hk : r.kind ∈ kinds)
    (hid : r.id = i ++ retrySuffix ∨ r.id = i ++ legacySuffix) : plan kinds r hb = .leave .alreadyRetried := by
  have : isRetry r.id = true := by
    rcases hid with h | h
    · rw [h]; exact retryId_isRetry i
    · rw [h]; exact isRetry_legacy i
  simp [plan, hk, this]

/-- Every other kind (checksFailed, noProgress, fuse, timeout, ...) is left for a person. -/
theorem plan_leaves_other_kinds (kinds : List String) (r : Row) (hb : Bool) (h : r.kind ∉ kinds) :
    plan kinds r hb = .leave .notRetryKind := by
  simp [plan, h]

/-- A retryable, first-time row with its body is resubmitted under `retryId`. -/
theorem plan_complete (kinds : List String) (r : Row) (hk : r.kind ∈ kinds) (hr : isRetry r.id = false) :
    plan kinds r true = .resubmit (retryId r.id) := by
  simp [plan, hk, hr]

/-- One plan per blocked row, from a planner `f` (the spec's `plan kinds` for the verb; a test may hand another to see the suite fail) and the original bodies read (`none`: not read). -/
def planAllBy (f : Row → Bool → Plan) : List Row → List (Option String) → List Plan
  | [], _ => []
  | r :: rs, bs => f r (bs.headD none).isSome :: planAllBy f rs bs.tail

def planAll (kinds : List String) : List Row → List (Option String) → List Plan := planAllBy (plan kinds)

theorem length_planAllBy (f : Row → Bool → Plan) (rows : List Row) (bodies : List (Option String)) : (planAllBy f rows bodies).length = rows.length := by
  induction rows generalizing bodies with
  | nil => simp [planAllBy]
  | cons r rs ih => simp [planAllBy, ih]

/-! ## The text and the exit code -/

def Why.text : Why → String
  | .notRetryKind => "not an infrastructure block"
  | .alreadyRetried => "already resubmitted once"
  | .noBody => "the original body could not be read"

def Plan.note : Plan → String
  | .resubmit n => s!"resubmitted as {n}"
  | .leave w => s!"needs a person: {w.text}"

def Plan.isLeave : Plan → Bool
  | .resubmit _ => false
  | .leave _ => true

def plannedLine (r : Row) (p : Plan) : String := blockLine r ++ " => " ++ p.note

def renderLinesPlanned (d : Digest) (ps : List Plan) : List String := header d :: (d.blocked.zip ps).map fun rp => plannedLine rp.1 rp.2

/-- The report of a requeueing run: the header, then each blocked line with what became of it. -/
def renderPlanned (d : Digest) (ps : List Plan) : String := String.intercalate "\n" (renderLinesPlanned d ps)

/-- 10 when some block is left for a person, else 0. -/
def exitPlanned (ps : List Plan) : Nat := if ps.any Plan.isLeave then 10 else 0

/-- The report: without `--requeue` it is the digest's own text. -/
def renderR (requeue : Bool) (d : Digest) (ps : List Plan) : String := if requeue then renderPlanned d ps else render d

def exitR (requeue : Bool) (d : Digest) (ps : List Plan) : Nat := if requeue then exitPlanned ps else exitCode d

theorem renderR_off (d : Digest) (ps : List Plan) : renderR false d ps = render d := rfl
theorem exitR_off (d : Digest) (ps : List Plan) : exitR false d ps = exitCode d := rfl

theorem exitPlanned_ten_iff (ps : List Plan) : exitPlanned ps = 10 ↔ ∃ p ∈ ps, p.isLeave = true := by
  unfold exitPlanned
  by_cases h : ps.any Plan.isLeave = true
  · simp only [h, ite_true, true_iff]
    simpa [List.any_eq_true] using h
  · simp only [h]
    simp only [Bool.not_eq_true] at h
    constructor
    · intro e; cases e
    · intro ⟨p, hp, hl⟩
      have : ps.any Plan.isLeave = true := List.any_eq_true.mpr ⟨p, hp, hl⟩
      simp_all

theorem exitPlanned_resubmitted (ps : List Plan) (h : ∀ p ∈ ps, p.isLeave = false) : exitPlanned ps = 0 := by
  unfold exitPlanned
  have : ps.any Plan.isLeave = false := by
    cases hh : ps.any Plan.isLeave
    · rfl
    · obtain ⟨p, hp, hl⟩ := List.any_eq_true.mp hh
      have := h p hp
      simp_all
  simp [this]

/-- The original body of a finished item, as the store answers it (`ofLine` of the answer, so an empty or undecodable answer is `null`): an object, kept as its compact text; anything else is not a body. -/
def readBody (j : Json) : Option String :=
  match j with
  | .obj _ => some j.compress
  | _ => none

theorem readBody_null : readBody .null = none := rfl

/-- What a run sends: for each blocked row whose plan is a resubmit, the new id and the original body, sent again unchanged. A row beyond the list of bodies has none. -/
def sendsBy (f : Row → Bool → Plan) : List Row → List (Option String) → List (String × String)
  | [], _ => []
  | r :: rs, hs =>
    match f r (hs.headD none).isSome, hs.headD none with
    | .resubmit n, some b => (n, RunFailedCause.stampRetry r.id b) :: sendsBy f rs hs.tail
    | _, _ => sendsBy f rs hs.tail

def sends (kinds : List String) : List Row → List (Option String) → List (String × String) := sendsBy (plan kinds)

/-- The retry kinds of a run: the operator's, else the default. -/
def kindsOf (supplied : Option (List String)) : List String := supplied.getD defaultRetryKinds

theorem kindsOf_none : kindsOf none = defaultRetryKinds := rfl
theorem kindsOf_some (ks : List String) : kindsOf (some ks) = ks := rfl

/-- Every send is a retryable kind's first-time item, under `retryId` of its id. -/
theorem sends_sound (kinds : List String) (rows : List Row) (bodies : List (Option String)) (n b : String) (h : (n, b) ∈ sends kinds rows bodies) :
    ∃ r ∈ rows, r.kind ∈ kinds ∧ n = retryId r.id ∧ isRetry r.id = false := by
  induction rows generalizing bodies with
  | nil => simp [sends, sendsBy] at h
  | cons x rs ih =>
    unfold sends sendsBy at h
    cases hp : plan kinds x (bodies.headD none).isSome with
    | leave w =>
      rw [hp] at h
      obtain ⟨r, hr, e⟩ := ih _ h
      exact ⟨r, List.mem_cons_of_mem _ hr, e⟩
    | resubmit m =>
      rw [hp] at h
      have hs := plan_resubmit_sound kinds x _ m hp
      cases hb : bodies.headD none with
      | none => rw [hb] at h; obtain ⟨r, hr, e⟩ := ih _ h; exact ⟨r, List.mem_cons_of_mem _ hr, e⟩
      | some c =>
        rw [hb] at h
        simp only [] at h
        rcases List.mem_cons.mp h with e | e
        · have e1 := (Prod.mk.injEq _ _ _ _).mp e
          exact ⟨x, List.mem_cons_self .., hs.1, by rw [e1.1, hs.2.2.2], hs.2.1⟩
        · obtain ⟨r, hr, e⟩ := ih _ e
          exact ⟨r, List.mem_cons_of_mem _ hr, e⟩

/-! ## The alert and the cursor -/

/-- The alert runs when there is one and the exit code would be 10. -/
def alertDue (hasAlert : Bool) (exit : Nat) : Bool := hasAlert && exit == 10

theorem alertDue_iff (hasAlert : Bool) (exit : Nat) : alertDue hasAlert exit = true ↔ hasAlert = true ∧ exit = 10 := by
  simp [alertDue]

/-- The final exit code and whether the cursor advances, from the digest's exit code and the alert's result (`none`: it did not run; `some ok`: it ran and succeeded or failed). A failed alert exits 11 and leaves the cursor, so the next look reports the same blocks again. -/
def settle (exit : Nat) (alert : Option Bool) : Nat × Bool :=
  match alert with
  | some false => (11, false)
  | _ => (exit, true)

theorem settle_failed (exit : Nat) : settle exit (some false) = (11, false) := rfl

theorem settle_cursor_iff (exit : Nat) (a : Option Bool) : (settle exit a).2 = true ↔ a ≠ some false := by
  cases a with
  | none => simp [settle]
  | some b => cases b <;> simp [settle]

theorem settle_keeps_exit (exit : Nat) (a : Option Bool) (h : a ≠ some false) : (settle exit a).1 = exit := by
  cases a with
  | none => rfl
  | some b => cases b <;> simp_all [settle]

/-! ## Witnesses -/

def row (m : Nat) (id kind : String) : Row := ⟨m, id, "x", "blocked", kind, "w", 1, 2, 3, m⟩

theorem witness_retryId : retryId "a" = "a-retry" ∧ isRetry "a-retry" = true ∧ isRetry "a~retry" = true ∧ isRetry "a" = false := by decide +kernel

/-- The old spelling stays a retry, and neither is resubmitted (the hypotheses of the two theorems can hold). -/
theorem witness_legacy : isRetry ("a" ++ legacySuffix) = true ∧ plan defaultRetryKinds (row 1 "a~retry" "runFailed") true = .leave .alreadyRetried := by decide +kernel
theorem witness_either_form : plan defaultRetryKinds (row 1 "a-retry" "noAccess") true = .leave .alreadyRetried ∧ "noAccess" ∈ defaultRetryKinds ∧ (row 1 "a-retry" "noAccess").id = "a" ++ retrySuffix := by decide +kernel
theorem witness_valid_ref : validRef "agent-1".toList = true ∧ validRef (retryId "agent-1").toList = true ∧ validRef (retryId "").toList = true := by decide +kernel
/-- And the predicate rejects what git rejects. -/
theorem witness_invalid_ref : validRef "a~retry".toList = false ∧ validRef "a b".toList = false ∧ validRef "a..b".toList = false ∧ validRef "a@{b".toList = false ∧ validRef ".a".toList = false ∧ validRef "a/".toList = false ∧ validRef "a.lock".toList = false ∧ validRef "a:b".toList = false := by decide +kernel

/-- Sound, concretely: a runFailed first-time row with its body is resubmitted under `a-retry`. -/
theorem witness_resubmit : plan defaultRetryKinds (row 1 "a" "runFailed") true = .resubmit "a-retry" := by decide +kernel
theorem witness_sound : ∃ n, plan defaultRetryKinds (row 1 "a" "noAccess") true = .resubmit n ∧ n = retryId "a" := ⟨_, by decide +kernel, rfl⟩
theorem witness_never_twice : plan defaultRetryKinds (row 1 "a-retry" "runFailed") true = .leave .alreadyRetried := by decide +kernel
theorem witness_never_twice_hyp : isRetry (row 1 "a-retry" "runFailed").id = true := by decide +kernel
theorem witness_other : plan defaultRetryKinds (row 1 "a" "checksFailed") true = .leave .notRetryKind ∧ plan defaultRetryKinds (row 1 "a" "fuse") true = .leave .notRetryKind ∧ ("checksFailed" ∉ defaultRetryKinds) := by decide +kernel
theorem witness_complete_hyp : "runFailed" ∈ defaultRetryKinds ∧ isRetry (row 1 "a" "runFailed").id = false := by decide +kernel
theorem witness_nobody : plan defaultRetryKinds (row 1 "a" "runFailed") false = .leave .noBody := by decide +kernel
theorem witness_planAll : planAll defaultRetryKinds [row 1 "a" "runFailed", row 2 "b" "checksFailed", row 3 "c-retry" "runFailed", row 4 "d" "noAccess"] [some "{}", some "{}", some "{}"]
    = [.resubmit "a-retry", .leave .notRetryKind, .leave .alreadyRetried, .leave .noBody] := by decide +kernel

def sampleDigest (rows : List Row) : Digest := ⟨rows, 0, 0, 0, (0, 0)⟩

theorem witness_exit : exitPlanned [.resubmit "a-retry"] = 0 ∧ exitPlanned [.resubmit "a-retry", .leave .noBody] = 10 ∧ exitPlanned [] = 0 := by decide +kernel

theorem witness_render : renderPlanned (sampleDigest [row 1 "a" "runFailed", row 2 "b" "checksFailed"]) [.resubmit "a-retry", .leave .notRetryKind]
    = "lung pool: 2 blocked, 0 landed since the last look\na on x: runFailed after 1 rounds, 2 calls, $0.00: w => resubmitted as a-retry\nb on x: checksFailed after 1 rounds, 2 calls, $0.00: w => needs a person: not an infrastructure block" := by decide +kernel

theorem witness_sends : (sends defaultRetryKinds [row 1 "a" "runFailed", row 2 "b" "checksFailed", row 3 "c" "noAccess", row 4 "d" "runFailed"] [some "{\"p\":1}", some "{}", none, some "{\"q\":2}"]).map Prod.fst = ["a-retry", "d-retry"] := by decide +kernel

theorem witness_kinds : kindsOf none = ["runFailed", "noAccess"] ∧ kindsOf (some ["fuse"]) = ["fuse"] := by decide +kernel

theorem witness_alert : alertDue true 10 = true ∧ alertDue true 0 = false ∧ alertDue false 10 = false := by decide +kernel
theorem witness_settle : settle 10 none = (10, true) ∧ settle 10 (some true) = (10, true) ∧ settle 10 (some false) = (11, false) := by decide +kernel

theorem witness_readBody : (readBody (Json.mkObj [("p", toJson 1)])).isSome = true ∧ readBody .null = none ∧ readBody (toJson 1) = none := by decide +kernel

/-! ## Cause-change-aware planning (K17) -/

/-- What to do with one blocked row when a typed `CauseChange.Obs` history is available:
a retryable row whose body was read is resubmitted on first sight (`none`) or when
`CauseChange.causeChanged prev curr` holds, even if `isRetry r.id` is true.
Unchanged cause leaves the row (`alreadyRetried`) just like `plan_never_twice`. -/
def planWithCause (kinds : List String) (r : Row) (hb : Bool) (prev : Option CauseChange.Obs) (curr : CauseChange.Obs) : Plan :=
  if r.kind ∈ kinds then
    match CauseChange.requeueDecision prev curr with
    | .resubmit => if hb then .resubmit (retryId r.id) else .leave .noBody
    | .leaveUnchanged => .leave .alreadyRetried
  else .leave .notRetryKind

/-- **Cause-changed retry admission**: a retryable row with its body is resubmitted under `retryId r.id`
whenever `causeChanged p curr = true`, even if `r.id` is already a retry. -/
theorem planWithCause_changed_resubmits (kinds : List String) (r : Row) (p curr : CauseChange.Obs)
    (hk : r.kind ∈ kinds) (hc : CauseChange.causeChanged p curr = true) :
    planWithCause kinds r true (some p) curr = .resubmit (retryId r.id) := by
  simp [planWithCause, hk, CauseChange.requeue_changed_resubmits hc]

/-- **Unchanged cause preserves `plan_never_twice`**: when `causeChanged p curr = false`,
`planWithCause` leaves the row as `alreadyRetried` and never resubmits. -/
theorem planWithCause_unchanged_never_twice (kinds : List String) (r : Row) (hb : Bool) (p curr : CauseChange.Obs)
    (hk : r.kind ∈ kinds) (hc : CauseChange.causeChanged p curr = false) :
    planWithCause kinds r hb (some p) curr = .leave .alreadyRetried := by
  simp [planWithCause, hk, CauseChange.requeue_unchanged_leaves hc]

/-- A retryable row with no prior observation (`none`) and a body is always resubmitted. -/
theorem planWithCause_first_resubmits (kinds : List String) (r : Row) (curr : CauseChange.Obs)
    (hk : r.kind ∈ kinds) :
    planWithCause kinds r true none curr = .resubmit (retryId r.id) := by
  simp [planWithCause, hk, CauseChange.requeue_first_resubmits]

/-- Non-retryable kinds are still left for a person regardless of `CauseChange`. -/
theorem planWithCause_other_kinds (kinds : List String) (r : Row) (hb : Bool) (prev : Option CauseChange.Obs) (curr : CauseChange.Obs)
    (hk : r.kind ∉ kinds) :
    planWithCause kinds r hb prev curr = .leave .notRetryKind := by
  simp [planWithCause, hk]

/-- Non-vacuity witnesses for `planWithCause`: a retry item (`a-retry`) is resubmitted when `mainSha`
changed (`obsA` -> `obsB`), and left as `alreadyRetried` when unchanged (`obsA` -> `obsA`) or unobserved (`obsA` -> `obsUnobs`). -/
theorem witness_planWithCause :
    planWithCause defaultRetryKinds (row 1 "a-retry" "runFailed") true (some CauseChange.obsA) CauseChange.obsB = .resubmit "a-retry-retry" ∧
    planWithCause defaultRetryKinds (row 1 "a-retry" "runFailed") true (some CauseChange.obsA) CauseChange.obsA = .leave .alreadyRetried ∧
    planWithCause defaultRetryKinds (row 1 "a-retry" "runFailed") true (some CauseChange.obsA) CauseChange.obsUnobs = .leave .alreadyRetried ∧
    planWithCause defaultRetryKinds (row 1 "a" "runFailed") true none CauseChange.obsA = .resubmit "a-retry" := by
  decide +kernel

/-! ## Additional Non-Vacuity Witnesses -/

/-- Non-vacuity witness for `noBadPair_append` and `validRef_append`: `"agent-1"` satisfies both `noBadPair` and `validRef`, and appending `"-retry"` preserves both. -/
example :
    noBadPair "agent-1".toList = true ∧
    noBadPair ("agent-1".toList ++ "-retry".toList) = true ∧
    validRef "agent-1".toList = true ∧
    validRef ("agent-1".toList ++ "-retry".toList) = true := by
  decide +kernel

/-- Non-vacuity witness for `plan_retryId_never`: a row whose `id = retryId "a"` is never resubmitted. -/
example :
    (row 1 "a-retry" "runFailed").id = retryId "a" ∧
    plan defaultRetryKinds (row 1 "a-retry" "runFailed") true = .leave .alreadyRetried := by
  decide +kernel

/-- Non-vacuity witness for `exitPlanned_resubmitted`: when all plans have `isLeave = false`, `exitPlanned` returns `0`. -/
example :
    (∀ p ∈ ([.resubmit "a-retry", .resubmit "b-retry"] : List Plan), p.isLeave = false) ∧
    exitPlanned [.resubmit "a-retry", .resubmit "b-retry"] = 0 := by
  decide +kernel

/-- Non-vacuity witness for `settle_keeps_exit`: when `alert ≠ some false`, `settle` preserves the exit code. -/
example :
    (some true : Option Bool) ≠ some false ∧
    (settle 10 (some true)).1 = 10 ∧
    (none : Option Bool) ≠ some false ∧
    (settle 10 none).1 = 10 := by
  decide +kernel

/-- Non-vacuity witness for `planWithCause_other_kinds`: a non-retryable kind (`"checksFailed" ∉ defaultRetryKinds`) is left as `notRetryKind` even when `CauseChange` changed. -/
example :
    (row 1 "a" "checksFailed").kind ∉ defaultRetryKinds ∧
    planWithCause defaultRetryKinds (row 1 "a" "checksFailed") true (some CauseChange.obsA) CauseChange.obsB = .leave .notRetryKind := by
  decide +kernel

end Requeue
end LungSpec
