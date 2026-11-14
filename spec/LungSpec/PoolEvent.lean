import Lean.Data.Json
import VbmDispatcher
/-! # LungSpec.PoolEvent: the event a finished item is recorded as

When a claimed item ends, the pool records ONE event: its `outcome` word, a `kind`, and the facts a reader of the pool wants (the item, the host, the commit, what it cost). Until now the claim composed it in shell from many facts it had collected. This module is the
part that DECIDES, as proved functions of the worker's typed report (`VbmDispatcher.Report`: the typed outcome and the commit the lander pushed): which outcome word and which kind. The rest of the event is carried: static facts the claim supplied when it handed the item over
(`base`), and the numbers the worker reported about itself (`Telemetry`); they are copied into the event, never decided on.

* **`landed` only with a commit on main.** A done-type outcome is `landed` (kind `verified`) if and only if the report names the commit the lander pushed. The machine reports a done outcome only after the push, so a done outcome without a commit is not expected; if it happens it
  is a blocked `noChange`, never a landed item (`word_landed_iff`).
* **A block keeps its kind.** `blocked(k)` is `blocked` with the kind's own name (`word_blocked`), so a typed stop (`unpriced`, `fuse`, `timeout`, `checksFailed`) reaches the pool as itself, never as a generic failure.
* **A request for a decision is `needsClarification`** (kind `agentAsked`), never `landed` or `blocked`.

STATUS: unwired (`lung-dispatch run` takes it). Decision 0042. -/
namespace LungSpec.PoolEvent
open VbmWork VbmDispatcher

/-- The outcome word and the kind the pool records for a worker's report. -/
def word (r : Report) : String × String :=
  match r.outcome, r.landed with
  | .done _, some _ => ("landed", "verified")
  | .doneWithAssumptions _ _, some _ => ("landed", "verified")
  | .done _, none => ("blocked", "noChange")
  | .doneWithAssumptions _ _, none => ("blocked", "noChange")
  | .blocked k _ _, _ => ("blocked", k.name)
  | .needsClarification _ _ _, _ => ("needsClarification", "agentAsked")

/-- **An item is `landed` exactly when the outcome is done-type and the report names the commit the lander pushed.** -/
theorem word_landed_iff (r : Report) :
    (word r).1 = "landed" ↔ ((∃ cs, r.outcome = .done cs) ∨ (∃ a cs, r.outcome = .doneWithAssumptions a cs)) ∧ r.landed.isSome = true := by
  obtain ⟨o, l⟩ := r
  cases o <;> cases l <;> simp [word]

/-- **A block keeps its kind**: `blocked(k)` is recorded as `blocked` with the kind's own name, whatever the commit field says. -/
theorem word_blocked (k : Kind) (why : String) (cs : List Citation) (l : Option String) :
    word ⟨.blocked k why cs, l⟩ = ("blocked", k.name) := by
  cases l <;> simp [word]

/-- **A request for a decision is never recorded as landed or blocked.** -/
theorem word_needs (q d : String) (cs : List Citation) (l : Option String) :
    word ⟨.needsClarification q d cs, l⟩ = ("needsClarification", "agentAsked") := by
  cases l <;> simp [word]

/-- Non-vacuity: a pushed done outcome is landed, an unpushed one is not, and a typed stop keeps its kind. -/
example : word ⟨.done [], some "abc1234"⟩ = ("landed", "verified") := by simp [word]
example : word ⟨.done [], none⟩ = ("blocked", "noChange") := by simp [word]
example : word ⟨.blocked .unpriced "a cost cannot be known" [], none⟩ = ("blocked", "unpriced") := by simp [word, Kind.name]

/-- What a worker reports about itself, as whole numbers (the journal's exact spend in picodollars, and counts); the commit the agent made, when it made one. A number the worker did not report is `none` and the event says `null`: never a zero that looks like a measurement. -/
structure Telemetry where
  spent : Option Nat := none
  rounds : Option Nat := none
  calls : Option Nat := none
  promptTokens : Option Nat := none
  cachedTokens : Option Nat := none
  commit : Option String := none
  deriving DecidableEq, Repr

/-- The first seven characters of a commit, as the pool has always written one. -/
def short (sha : String) : String := (sha.take 7).toString

/-- **The event.** The static facts of `base` are carried as they are (an object; anything else carries nothing), except the keys this function decides or measures, which it overwrites: `outcome`, `kind`, `sha`, `landedSha`, `orchestrated`, `spentPico`, `rounds`,
`calls`, `promptTokens`, `cachedTokens`, `wallS`. `wallS` is the run's wall time in seconds, measured by the supervisor. -/
def event (base : Lean.Json) (r : Report) (t : Telemetry) (wallS : Nat) : Lean.Json :=
  let (o, k) := word r
  let num : Option Nat → Lean.Json := fun n => match n with | some v => Lean.toJson v | none => Lean.Json.null
  let ours : List (String × Lean.Json) :=
    [("outcome", Lean.Json.str o), ("kind", Lean.Json.str k), ("sha", match t.commit with | some c => Lean.Json.str (short c) | none => Lean.Json.null),
     ("landedSha", match r.landed with | some c => Lean.Json.str (short c) | none => Lean.Json.null), ("orchestrated", Lean.Json.bool true),
     ("spentPico", num t.spent), ("rounds", num t.rounds), ("calls", num t.calls), ("promptTokens", num t.promptTokens),
     ("cachedTokens", num t.cachedTokens), ("wallS", Lean.toJson wallS)]
  let carried : List (String × Lean.Json) := match base with
    | .obj kvs => kvs.toList.filter fun (k, _) => !(ours.any fun (k', _) => k' == k)
    | _ => []
  Lean.Json.mkObj (carried ++ ours)

end LungSpec.PoolEvent
