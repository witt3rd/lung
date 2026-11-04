/-! # The lander's decision logic (agentic-delta-proofs section 8: the verified lander and control plane)

`scripts/land` is the single writer to `main`. What it DECIDES is here, pure and total: `step : State → Event → State × Action`. What it DOES
(git, gh, flock) stays in the script. PROVED: the logic below, for every state and every event. TRUSTED: that the script performs the action
the spec returns and reports the event that happened (the boundary is thin on purpose; `Lung.LanderCheck` replays the script's decision log,
`land.decisions.jsonl` in the git common dir, one JSON line per decision), through this `step` in `lung-check`, so a log the spec would not produce fails Tier 1).

* A submission names its base, its head, the hash of its diff and may carry a certificate (base, diff, suite status, affected set).
* The delta evaluator is two paths. EMPTY delta: a valid certificate over the CURRENT main (same base, same diff, suite passed): fast-forward at once, no CI.
  Otherwise the delta is checked (in lung: Tier 1 on the rebase of the submission onto main) and only a green verdict lands.
* One writer: `holder` is `Option`. A grant needs no holder; a holder is never replaced, only released.
* Freeze-on-red: a red verdict on main freezes it; while frozen only the declared fix submission may land; the freeze ends only by a revert or a fix landing.
* A main that moves under the holder (a revert, another writer: `observe`) revokes the holder: its certificate or check was about the old main.
* `fix landed` is `landed` of a holder whose submission is declared `fix`. Not modelled: what a fix IS (a declaration, made by the caller).

Theorems: `never_two_writers`, `never_land_onto_red`, `landed_has_certificate`, `red_exits_only_by_revert_or_fix`,
`delta_empty_fast_forward_sound`; non-vacuity: the `witness_*` theorems reach each class of state by a concrete trace. -/
namespace LungSpec.Lander

abbrev Sha := String

structure Certificate where
  base : Sha
  diff : String
  pass : Bool
  affected : List String
  deriving DecidableEq

structure Submission where
  id : String
  base : Sha
  head : Sha
  diff : String
  cert : Option Certificate
  fix : Bool
  deriving DecidableEq

/-- A certificate is valid over `main` when it was made on that very main, for this very diff, and its suite passed. -/
def certValid (s : Submission) (main : Sha) : Bool :=
  match s.cert with
  | some c => c.base == main && c.diff == s.diff && c.pass
  | none => false

inductive How | cert | delta
  deriving DecidableEq

/-- The holder of the lock; `landing` is set once a `land` has been ordered, with the evidence it was ordered on. -/
structure Held where
  sub : Submission
  landing : Option How
  deriving DecidableEq

structure Landed where
  sub : Submission
  onto : Sha
  how : How
  deriving DecidableEq

structure State where
  main : Sha
  frozen : Bool
  holder : Option Held
  passed : List (String × Sha)   -- delta checks that passed: (submission, the main they were run on)
  log : List Landed
  deriving DecidableEq

def init (m : Sha) : State := ⟨m, false, none, [], []⟩

inductive Event
  | submit (s : Submission)
  | tier1 (id : String) (pass : Bool)   -- the delta check's verdict
  | mainCI (pass : Bool)                -- Tier 2 on main: red (false) / green
  | landed (sha : Sha)                  -- the merge happened: main is now `sha`
  | revertDone (sha : Sha)              -- the revert landed: main is now `sha`
  | observe (sha : Sha)                 -- fetched: main is `sha` (the watchdog, or another writer, moved it)
  | abort                               -- a boundary failure (push, merge, rebase): drop the lock

inductive Reason | busy | frozen | tier1Failed | unexpected
  deriving DecidableEq

inductive Action
  | acquire (s : Submission)   -- lock granted: run the delta check
  | land (s : Submission)      -- land it now (a refused merge is an `abort`)
  | refuse (r : Reason)        -- the submission stops (its lock, if any, is dropped)
  | freeze                     -- stop landing
  | revert                     -- the freeze did not heal: order the revert
  | release                    -- lock released
  | noop
  deriving DecidableEq

/-- Main moved: the holder's evidence was about the old main. -/
def moved (s : State) (sha : Sha) : State := { s with main := sha, holder := none }

def step (s : State) : Event → State × Action
  | .submit sub =>
    match s.holder with
    | some _ => (s, .refuse .busy)
    | none =>
      if s.frozen && !sub.fix then (s, .refuse .frozen)
      else if certValid sub s.main then ({ s with holder := some ⟨sub, some .cert⟩ }, .land sub)
      else ({ s with holder := some ⟨sub, none⟩ }, .acquire sub)
  | .tier1 id pass =>
    match s.holder with
    | some ⟨sub, none⟩ =>
      if sub.id != id then (s, .refuse .unexpected)
      else if !pass then ({ s with holder := none }, .refuse .tier1Failed)
      else if s.frozen && !sub.fix then ({ s with holder := none }, .refuse .frozen)
      else ({ s with holder := some ⟨sub, some .delta⟩, passed := (id, s.main) :: s.passed }, .land sub)
    | _ => (s, .refuse .unexpected)
  | .mainCI pass => if pass then (s, .noop) else if s.frozen then (s, .revert) else ({ s with frozen := true }, .freeze)
  | .landed sha =>
    match s.holder with
    | some ⟨sub, some how⟩ =>
      ({ s with main := sha, frozen := s.frozen && !sub.fix, holder := none, log := ⟨sub, s.main, how⟩ :: s.log }, .release)
    | _ => (s, .refuse .unexpected)
  | .revertDone sha => ({ moved s sha with frozen := false }, .release)
  | .observe sha => if sha == s.main then (s, .noop) else (moved s sha, .release)
  | .abort => ({ s with holder := none }, .release)

/-- The states the lander can be in: from `init`, by any events. -/
inductive Reach : State → Prop
  | init (m : Sha) : Reach (init m)
  | step {s : State} (e : Event) : Reach s → Reach (step s e).1

/-- What every reachable state keeps: the log is justified, and so is any order to land that is still being carried out. -/
def Inv (s : State) : Prop :=
  (∀ l ∈ s.log, (l.how = .cert ∧ certValid l.sub l.onto = true) ∨ (l.how = .delta ∧ (l.sub.id, l.onto) ∈ s.passed)) ∧
  (∀ h, s.holder = some h → h.landing = some .cert → certValid h.sub s.main = true) ∧
  (∀ h, s.holder = some h → h.landing = some .delta → (h.sub.id, s.main) ∈ s.passed)

theorem inv_init (m : Sha) : Inv (init m) := by simp [Inv, init]

theorem inv_step (s : State) (e : Event) (h : Inv s) : Inv (step s e).1 := by
  obtain ⟨h1, h2, h3⟩ := h
  cases e with
  | landed sha =>
    simp only [step]
    split
    · rename_i sub how hh
      refine ⟨fun l hl => ?_, ?_, ?_⟩
      · simp only [List.mem_cons] at hl
        rcases hl with rfl | hl
        · cases how with
          | cert => exact Or.inl ⟨rfl, h2 _ hh rfl⟩
          | delta => exact Or.inr ⟨rfl, h3 _ hh rfl⟩
        · exact h1 l hl
      · intro x hx; simp_all
      · intro x hx; simp_all
    · exact ⟨h1, h2, h3⟩
  | _ =>
    simp only [step, moved] <;> (repeat' split) <;> refine ⟨?_, ?_, ?_⟩ <;> (try intro x) <;> (try intro hx) <;>
      (try simp_all) <;> (try subst_vars) <;> (try intro hl) <;> (try simp_all) <;> (try (rcases h1 x hx with a | ⟨a, b⟩ <;> simp_all))

theorem reach_inv {s : State} (h : Reach s) : Inv s := by
  induction h with
  | init m => exact inv_init m
  | step e _ ih => exact inv_step _ e ih

/-- **One writer.** There is at most one holder in every reachable state (the type is `Option`: this is the static half) and a holder is never
handed over: a state with a holder next has none or the same submission, so the lock is released before anyone else is granted. -/
theorem holder_stable (s : State) (e : Event) (h h' : Held) (hs : s.holder = some h) (hs' : (step s e).1.holder = some h') :
    h'.sub = h.sub := by
  obtain ⟨sub, ld⟩ := h
  cases e <;> simp only [step, hs, moved] at hs' <;> (repeat' split at hs') <;>
    simp_all <;> (try subst_vars) <;> (try rfl)

theorem never_two_writers {s : State} (_h : Reach s) : s.holder.toList.length ≤ 1 := by
  cases s.holder <;> simp

/-- **Never land onto a red main** (any state, any event): an order to land is given only when main is not frozen, or the submission is the declared fix. -/
theorem never_land_onto_red (s : State) (e : Event) (sub : Submission) (s' : State) (h : step s e = (s', .land sub)) :
    s.frozen = false ∨ sub.fix = true := by
  cases e <;> simp only [step] at h <;> (repeat' split at h) <;>
    simp_all <;> (try subst_vars) <;> (cases hf : s.frozen <;> simp_all)

/-- **Landed commits are justified**: in every reachable state each landed commit had a valid certificate over the main it landed onto, or a delta
check that passed on that main. (`how` records which; `passed` only gains an entry in the `tier1` step.) -/
theorem landed_has_certificate {s : State} (h : Reach s) :
    ∀ l ∈ s.log, certValid l.sub l.onto = true ∨ (l.sub.id, l.onto) ∈ s.passed := by
  intro l hl
  rcases (reach_inv h).1 l hl with ⟨_, c⟩ | ⟨_, c⟩
  · exact Or.inl c
  · exact Or.inr c

/-- **A red main is left only by a revert or a fix**: whenever `frozen` goes from true to false the event is `revertDone` or the landing of the
holder's declared fix submission. -/
theorem red_exits_only_by_revert_or_fix (s : State) (e : Event) (hf : s.frozen = true) (hn : (step s e).1.frozen = false) :
    (∃ sha, e = .revertDone sha) ∨ (∃ sha h, e = .landed sha ∧ s.holder = some h ∧ h.sub.fix = true) := by
  cases e with
  | submit x => simp only [step] at hn; split at hn <;> (try split at hn) <;> (try split at hn) <;> simp_all
  | tier1 id pass => simp only [step] at hn; split at hn <;> (try split at hn) <;> (try split at hn) <;> (try split at hn) <;> simp_all
  | mainCI pass => simp only [step] at hn; split at hn <;> (try split at hn) <;> simp_all
  | landed sha =>
    right; refine ⟨sha, ?_⟩
    simp only [step] at hn; split at hn
    · rename_i sub how hh; exact ⟨⟨sub, some how⟩, rfl, hh, by simp_all⟩
    · simp_all
  | revertDone sha => exact Or.inl ⟨sha, rfl⟩
  | observe sha => simp only [step] at hn; split at hn <;> simp_all [moved]
  | abort => simp_all [step]

/-- **An empty delta never lands an uncertified diff**: a submit that is landed at once (no check ran) carried a certificate valid over the current main. -/
theorem delta_empty_fast_forward_sound (s : State) (sub x : Submission) (s' : State) (h : step s (.submit sub) = (s', .land x)) :
    certValid sub s.main = true ∧ x = sub := by
  simp only [step] at h; split at h <;> (try split at h) <;> (try split at h) <;> simp_all

/-- ... and the converse for the gap: a certificate over another base (a non-empty delta), or for another diff, or with a failed suite, is never
landed at once: it goes to the delta check. -/
theorem stale_certificate_is_checked (s : State) (sub : Submission) (hv : certValid sub s.main = false) (hn : s.holder = none)
    (hf : s.frozen = true → sub.fix = true) : (step s (.submit sub)).2 = .acquire sub := by
  simp only [step, hn, hv]
  split <;> simp_all

/-! ### Non-vacuity: concrete traces reach each class of state (and every action is produced) -/

/-- Fold the events; the actions in order. -/
def run (s : State) : List Event → State × List Action
  | [] => (s, [])
  | e :: es => let r := step s e; let t := run r.1 es; (t.1, r.2 :: t.2)

theorem reach_run {s : State} (h : Reach s) (es : List Event) : Reach (run s es).1 := by
  induction es generalizing s with
  | nil => exact h
  | cons e es ih => exact ih (Reach.step e h)

def sub (id base : String) (cert : Option Certificate) (fix : Bool := false) : Submission := ⟨id, base, id ++ "h", id ++ "d", cert, fix⟩
def cert (base diff : String) (pass : Bool := true) : Certificate := ⟨base, diff, pass, []⟩

/-- An empty delta: a valid certificate over main fast-forwards at once, no check; the landing is logged as a certificate landing. -/
theorem witness_fast_forward :
    run (init "m0") [.submit (sub "a" "m0" (some (cert "m0" "ad"))), .landed "m1"] =
      ((⟨"m1", false, none, [], [⟨sub "a" "m0" (some (cert "m0" "ad")), "m0", .cert⟩]⟩ : State),
       [.land (sub "a" "m0" (some (cert "m0" "ad"))), .release]) := by decide

/-- A non-empty delta (main moved on since the certificate): acquire, check, land on a green verdict; a red verdict refuses; a second submit is busy. -/
theorem witness_delta :
    (run (init "m1") [.submit (sub "b" "m0" (some (cert "m0" "bd"))), .submit (sub "c" "m1" none), .tier1 "b" true, .landed "m2",
      .submit (sub "d" "m2" none), .tier1 "d" false]).2 =
      [.acquire (sub "b" "m0" (some (cert "m0" "bd"))), .refuse .busy, .land (sub "b" "m0" (some (cert "m0" "bd"))), .release,
       .acquire (sub "d" "m2" none), .refuse .tier1Failed] := by decide

/-- A red main freezes, orders the revert, refuses an ordinary submission, lets the declared fix through, and the fix's landing unfreezes. -/
theorem witness_freeze_fix :
    (run (init "m1") [.mainCI false, .mainCI false, .submit (sub "e" "m1" none), .submit (sub "f" "m1" none true), .tier1 "f" true,
      .landed "m2"]) =
      ((⟨"m2", false, none, [("f", "m1")], [⟨sub "f" "m1" none true, "m1", .delta⟩]⟩ : State),
       [.freeze, .revert, .refuse .frozen, .acquire (sub "f" "m1" none true), .land (sub "f" "m1" none true), .release]) := by decide

/-- A revert ends the freeze and revokes the holder whose check was about the old main (which is then refused if it reports); `observe` of the same main is a no-op. -/
theorem witness_revert :
    run (init "m1") [.mainCI false, .observe "m1", .abort, .revertDone "m2", .submit (sub "g" "m2" none), .observe "m3", .tier1 "g" true] =
      ((⟨"m3", false, none, [], []⟩ : State),
       [.freeze, .noop, .release, .release, .acquire (sub "g" "m2" none), .release, .refuse .unexpected]) := by decide

theorem witness_reachable : ∃ s, Reach s ∧ s.frozen = true ∧ s.holder = none := ⟨(run (init "m1") [.mainCI false]).1, reach_run (Reach.init _) _, by decide⟩

end LungSpec.Lander
