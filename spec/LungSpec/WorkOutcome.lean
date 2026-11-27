import LeanJson.Compat
import LungSpec.JsonBridge
import LungSpec.RunFailedCause
/-! # WorkOutcome: the item's terminal outcome, from typed data, as a proved function (decision 0043)

TODAY `pool/claim` decides the item's terminal outcome in shell, in two tables. The first is under the comment "the item's terminal outcome, from TYPED DATA only": the run's typed end
(`jout`, the JSON `lung-agent outcome` prints, whose `.outcome` is one of `done`, `done_with_assumptions`, `blocked`, `needs_clarification`, and whose `.kind` names a block) and the exit of
`scripts/task` (`trc`: 0 verified, 1 the finish check failed, 2 nothing committed, 3 the check could not judge, 124 and 137 a kill by the wall, anything else a failure of the task) give the
pair `(o, k)`; then a `done` without a commit sha becomes `blocked(noChange)`, and a `done` with `trc` 0 is `verified`. The second is the
`close.json` jq program (`--argjson spec`): a landed or done item closes as `{outcome: done}`, `needsClarification` as `needs_clarification` with the question, and a block keeps its kind when
the spec's kind list holds it, else it is `runFailed` with the pool's word in the reason.

This module STATES both as pure functions; the boundary check that compares it with the real bash `case` and the real jq program is
`Lung.WorkOutcomeCheck`.

* `RunEnd` is the typed end: the tag word and, for a block, the kind word. `endOf` reads it from the JSON (an absent or non-string `outcome` is no end: jq prints a non-string as a word
  that no `case` arm knows, which is the same `noOutcome`).
* `outcomeOf e taskExit sha` is `(o, k)`, ported quirks included: a `blocked` end with no kind keeps the EMPTY kind (the shell's `jq -r '.kind // empty'`); the line that sets
  `k=verified` for a `done` with exit 0 can change nothing (the table already says so) and is kept; a sha of the empty string is no sha.
* `closeJson o k` is the object the jq program writes. A `needsClarification` question is `k` as it stands (`$k // "..."` never falls back: an argument is a string, never null).

Proved: `outcomeOf_range` (the whole pair is one of eight fixed pairs, or a `blocked` pair carrying the run's own kind: the function is
total, it has one value per input, and its range is that finite set of words plus the run's kind), `outcomeOf_noEnd` (no run end gives `(blocked, noOutcome)`),
`outcomeOf_blocked_kind` (a typed block keeps its kind verbatim), `outcomeOf_no_sha` (no sha: never `done`, never `landed`, so never `(done, verified)`), `outcomeOf_timeout` (exit 124 and exit 137 both
give `(blocked, timeout)` for a done end), `closeJson_kind_unknown` (a block whose kind is outside the spec's list closes as `runFailed`), `closeJson_kind_known` (inside it, as that kind),
`endOf_tag` and `endOf_none` (the reader), and `poolEnd_blocked`, `poolEnd_reason_carries` and `poolEnd_landed_null` (the report a worker-mode claim writes when it ends an item with a word of its own), and `poolEndCause` (the same report with the typed cause of `RunFailedCause` beside the kind, producer P1: `poolEndCause_kind`, `poolEndCause_reason`, `poolEndCause_carries`, `poolEndCause_landed_null`). Each has a concrete example beside it.

Not proved: that `Lean.Json` and jq read a document alike on every input the suite does not try, and the kind of a block when it is not a JSON string (the reader treats it as absent; jq would
print a number or `true`; `lung-agent outcome` never writes one). -/
namespace LungSpec.WorkOutcome
open LeanJson.Compat

/-- The typed end of a run: the tag word (`done`, `done_with_assumptions`, `blocked`, `needs_clarification`) and, for a block, its kind. -/
structure RunEnd where
  /-- The `.outcome` word as the run typed it. -/
  tag : String
  /-- The `.kind` word, when the run typed one. -/
  kind : Option String := none
  deriving Repr, DecidableEq

/-- **The run's typed end** from the JSON `lung-agent outcome` printed: none when `.outcome` is absent or not a string. -/
def endOf (j : Json) : Option RunEnd :=
  match j.getObjVal? "outcome" with
  | .ok (.str t) => some { tag := t, kind := match j.getObjVal? "kind" with | .ok (.str s) => some s | _ => none }
  | _ => none

/-- The shell's table on the exit of `scripts/task` for a done end: `(o, k)`. -/
def doneTable : Nat → String × String
  | 0 => ("done", "verified")
  | 1 => ("blocked", "finishCheckFailed")
  | 2 => ("blocked", "noChange")
  | 3 => ("needsClarification", "finishUnjudged")
  | 124 => ("blocked", "timeout")
  | 137 => ("blocked", "timeout")
  | _ => ("blocked", "taskFailed")

/-- The first table: the run's typed end and the task's exit give `(o, k)` (the shell's `case $(jq -r '.outcome // empty' ...)`), given the table for a done end. -/
def tableWith (tbl : Nat → String × String) (e : Option RunEnd) (trc : Nat) : String × String :=
  match e with
  | none => ("blocked", "noOutcome")
  | some r =>
    if r.tag = "done" ∨ r.tag = "done_with_assumptions" then tbl trc
    else if r.tag = "blocked" then ("blocked", r.kind.getD "")
    else if r.tag = "needs_clarification" then ("needsClarification", "agentAsked")
    else ("blocked", "noOutcome")

/-- Line 1 after the `case`: a `done` without a commit sha is `blocked(noChange)` (`[ "$o" != done ] || [ -n "$sha" ] || ...`). -/
def noShaStep (sha : Option String) (p : String × String) : String × String :=
  if p.1 = "done" ∧ sha.getD "" = "" then ("blocked", "noChange") else p

/-- Line 2: a `done` with task exit 0 is `verified` (`[ "$o" = done ] && [ "$trc" = 0 ] && k=verified`). -/
def verifiedStep (trc : Nat) (p : String × String) : String × String :=
  if p.1 = "done" ∧ trc = 0 then (p.1, "verified") else p

/-- The whole outcome, given the done table: the two lines after the `case`. -/
def outcomeWith (tbl : Nat → String × String) (e : Option RunEnd) (taskExit : Nat) (sha : Option String) : String × String :=
  verifiedStep taskExit (noShaStep sha (tableWith tbl e taskExit))

/-- **The item's terminal outcome `(o, k)`** from the run's typed end, the exit of `scripts/task`, and the commit sha (none or empty: no commit). -/
def outcomeOf (e : Option RunEnd) (taskExit : Nat) (sha : Option String) : String × String :=
  outcomeWith doneTable e taskExit sha

/-- The kinds the spec holds (`Outcome.Kind.all`), as the claim's `--argjson spec` list. -/
def specKinds : List String :=
  ["readOnlyPath", "protectedPath", "badPath", "redBase", "missingInput", "noAccess", "contradiction", "budget", "runFailed", "noFinish", "providerStall"]

/-- The close mapping, given which kinds a block keeps. -/
def closeWith (known : String → Bool) (o k : String) : Json :=
  if o = "landed" ∨ o = "done" then Json.mkObj [("outcome", Json.str "done")]
  else if o = "needsClarification" then
    Json.mkObj [("outcome", Json.str "needs_clarification"), ("question", Json.str k), ("default", Json.str "hold the item and ask")]
  else if known k then
    Json.mkObj [("outcome", Json.str "blocked"), ("kind", Json.str k), ("reason", Json.str ("the pool ended the item: " ++ k))]
  else
    Json.mkObj [("outcome", Json.str "blocked"), ("kind", Json.str "runFailed"),
      ("reason", Json.str ("the pool ended the item: " ++ o ++ " (" ++ k ++ ")"))]

/-- **The `close.json` object** the claim writes for an item whose outcome is `(o, k)`. -/
def closeJson (o k : String) : Json := closeWith (fun k => decide (k ∈ specKinds)) o k

/-- The pairs the whole function can give besides a block's own kind: eight fixed pairs for the table. -/
def fixedPairs : List (String × String) :=
  [("done", "verified"), ("blocked", "finishCheckFailed"), ("blocked", "noChange"), ("needsClarification", "finishUnjudged"),
   ("blocked", "timeout"), ("blocked", "taskFailed"), ("needsClarification", "agentAsked"), ("blocked", "noOutcome")]

/-- A pair of the range: one of the eight, or a block with any kind. -/
def InRange (p : String × String) : Prop := p ∈ fixedPairs ∨ ∃ k, p = ("blocked", k)

theorem doneTable_mem (n : Nat) : doneTable n ∈ fixedPairs := by
  unfold doneTable
  split <;> simp [fixedPairs]

theorem tableWith_range (e : Option RunEnd) (trc : Nat) : InRange (tableWith doneTable e trc) := by
  unfold InRange tableWith
  cases e with
  | none => left; simp [fixedPairs]
  | some r =>
    by_cases h1 : r.tag = "done" ∨ r.tag = "done_with_assumptions"
    · left; simp only [h1, ite_true]; exact doneTable_mem trc
    · by_cases h2 : r.tag = "blocked"
      · right; exact ⟨r.kind.getD "", by simp [h2]⟩
      · by_cases h3 : r.tag = "needs_clarification" <;> left <;> simp [h1, h2, h3, fixedPairs]

theorem noShaStep_range (sha : Option String) (p : String × String) (h : InRange p) : InRange (noShaStep sha p) := by
  unfold InRange at h ⊢
  unfold noShaStep
  split
  · left; simp [fixedPairs]
  · exact h

theorem verifiedStep_range (trc : Nat) (p : String × String) (h : InRange p) : InRange (verifiedStep trc p) := by
  unfold InRange at h ⊢
  unfold verifiedStep
  split
  · rename_i hd
    rcases h with h | ⟨k, h⟩
    · simp only [fixedPairs, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h | h | h | h | h | h | h <;> subst h <;> simp_all [fixedPairs]
    · subst h; simp at hd
  · exact h

/-- **Total, one value per input, a finite range**: the outcome is one of the eight fixed pairs (`fixedPairs`), or `blocked` with the kind the run itself typed. -/
theorem outcomeOf_range (e : Option RunEnd) (trc : Nat) (sha : Option String) : InRange (outcomeOf e trc sha) := by
  unfold outcomeOf outcomeWith
  exact verifiedStep_range _ _ (noShaStep_range _ _ (tableWith_range e trc))

/-- Witness: the range is met by an ordinary input. -/
example : InRange (outcomeOf (some { tag := "done" }) 0 (some "abc1234")) := outcomeOf_range _ _ _

example : outcomeOf (some { tag := "done" }) 0 (some "abc1234") = ("done", "verified") := by decide

/-- **No run end at all** is `(blocked, noOutcome)`, whatever the exit and the sha. -/
theorem outcomeOf_noEnd (trc : Nat) (sha : Option String) : outcomeOf none trc sha = ("blocked", "noOutcome") := by
  simp [outcomeOf, outcomeWith, tableWith, noShaStep, verifiedStep]

example : outcomeOf none 0 (some "abc") = ("blocked", "noOutcome") := outcomeOf_noEnd _ _

/-- **A typed block keeps its kind verbatim**, whatever the exit and the sha. -/
theorem outcomeOf_blocked_kind (k : String) (trc : Nat) (sha : Option String) :
    outcomeOf (some { tag := "blocked", kind := some k }) trc sha = ("blocked", k) := by
  simp [outcomeOf, outcomeWith, tableWith, noShaStep, verifiedStep]

example : outcomeOf (some { tag := "blocked", kind := some "redBase" }) 0 (some "abc") = ("blocked", "redBase") := outcomeOf_blocked_kind _ _ _

theorem tableWith_not_landed (e : Option RunEnd) (trc : Nat) : (tableWith doneTable e trc).1 ≠ "landed" := by
  have h := tableWith_range e trc
  unfold InRange at h
  rcases h with h | ⟨k, h⟩
  · simp only [fixedPairs, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h | h | h | h | h | h <;> rw [h] <;> simp
  · rw [h]; simp

/-- **A done end with no commit is never `(done, verified)`** (and never `landed`): no sha, or the empty one, makes it `blocked(noChange)` when the exit table said done. -/
theorem outcomeOf_no_sha (e : Option RunEnd) (trc : Nat) (sha : Option String) (h : sha.getD "" = "") :
    (outcomeOf e trc sha).1 ≠ "done" ∧ (outcomeOf e trc sha).1 ≠ "landed" := by
  unfold outcomeOf outcomeWith verifiedStep noShaStep
  have hl := tableWith_not_landed e trc
  generalize tableWith doneTable e trc = p at hl
  simp only [h, and_true]
  by_cases hp : p.1 = "done" <;> simp [hp, hl]

example : outcomeOf (some { tag := "done" }) 0 none = ("blocked", "noChange") := by decide

/-- **A killed task** (exit 124 or 137) of a done end is `(blocked, timeout)`. -/
theorem outcomeOf_timeout (r : RunEnd) (h : r.tag = "done" ∨ r.tag = "done_with_assumptions") (sha : Option String) :
    outcomeOf (some r) 124 sha = ("blocked", "timeout") ∧ outcomeOf (some r) 137 sha = ("blocked", "timeout") := by
  simp [outcomeOf, outcomeWith, tableWith, doneTable, h, noShaStep, verifiedStep]

example : outcomeOf (some { tag := "done_with_assumptions" }) 137 (some "abc") = ("blocked", "timeout") := by decide

/-- **A block outside the spec's list closes as `runFailed`**, with the pool's word in the reason. -/
theorem closeJson_kind_unknown (o k : String) (ho : o = "blocked") (hk : k ∉ specKinds) :
    closeJson o k = Json.mkObj [("outcome", Json.str "blocked"), ("kind", Json.str "runFailed"),
      ("reason", Json.str ("the pool ended the item: " ++ o ++ " (" ++ k ++ ")"))] := by
  subst ho
  simp [closeJson, closeWith, hk]

/-- **A block inside the list closes as that kind.** -/
theorem closeJson_kind_known (k : String) (hk : k ∈ specKinds) :
    closeJson "blocked" k = Json.mkObj [("outcome", Json.str "blocked"), ("kind", Json.str k), ("reason", Json.str ("the pool ended the item: " ++ k))] := by
  simp [closeJson, closeWith, hk]

example : closeJson "blocked" "redBase" = Json.mkObj [("outcome", Json.str "blocked"), ("kind", Json.str "redBase"), ("reason", Json.str "the pool ended the item: redBase")] :=
  closeJson_kind_known _ (by decide)

example : closeJson "blocked" "timeout" = Json.mkObj [("outcome", Json.str "blocked"), ("kind", Json.str "runFailed"),
    ("reason", Json.str "the pool ended the item: blocked (timeout)")] := closeJson_kind_unknown _ _ rfl (by decide)

/-- The reader: a run end whose `outcome` is a string is that tag. -/
theorem endOf_tag (j : Json) (t : String) (h : j.getObjVal? "outcome" = .ok (.str t)) :
    (endOf j).map RunEnd.tag = some t := by
  simp [endOf, h]

/-- The reader: an `outcome` that is absent or not a string is no end. -/
theorem endOf_none (j : Json) (h : ∀ t, j.getObjVal? "outcome" ≠ .ok (.str t)) : endOf j = none := by
  unfold endOf
  split
  · rename_i t hh; exact absurd hh (h t)
  · rfl

example : endOf (Json.mkObj [("outcome", Json.str "blocked"), ("kind", Json.str "redBase")]) = some { tag := "blocked", kind := some "redBase" } := by decide

example : endOf (Json.mkObj []) = none := by decide

/-- **The report the claim writes in worker mode** when it ends an item with a word of its own (`fin()`'s `jq -nc --argjson b "$1" '{outcome:{outcome:"blocked", kind:"runFailed", reason:("the pool ended the item: " + ($b.kind // "unknown")), citations:[]}, landed:null}'`):
a typed `runFailed` block carrying the word, and no landed sha. `kind` is the `.kind` of the claim's argument; when it has none (jq's `// "unknown"`) the caller passes `"unknown"`. -/
def poolEnd (kind : String) : Json :=
  Json.mkObj [("outcome", Json.mkObj [("outcome", Json.str "blocked"), ("kind", Json.str "runFailed"),
      ("reason", Json.str ("the pool ended the item: " ++ kind)), ("citations", Json.arr #[])]),
    ("landed", Json.null)]

/-- The inner report of `poolEnd`. -/
def poolEndOutcome (kind : String) : Json :=
  Json.mkObj [("outcome", Json.str "blocked"), ("kind", Json.str "runFailed"),
    ("reason", Json.str ("the pool ended the item: " ++ kind)), ("citations", Json.arr #[])]

/-- The `outcome` member of the report is `poolEndOutcome`. -/
theorem poolEnd_outcome (kind : String) : (poolEnd kind).getObjVal? "outcome" = .ok (poolEndOutcome kind) := by
  simp [poolEnd, poolEndOutcome, Json.mkObj, SMap.ofList, SMap.insert, SMap.insertEntry, SMap.empty, SMap.get?, SMap.lookup, Json.getObjVal?, pure, Except.pure]

/-- **The pool's end is a `runFailed` block**: its `outcome.outcome` is `"blocked"` and its `outcome.kind` is `"runFailed"`, whatever the word. -/
theorem poolEnd_blocked (kind : String) :
    ((poolEnd kind).getObjVal? "outcome").bind (fun o => o.getObjVal? "outcome") = .ok (Json.str "blocked") ∧
    ((poolEnd kind).getObjVal? "outcome").bind (fun o => o.getObjVal? "kind") = .ok (Json.str "runFailed") := by
  rw [poolEnd_outcome]
  simp [poolEndOutcome, Json.mkObj, SMap.ofList, SMap.insert, SMap.insertEntry, SMap.empty, SMap.get?, SMap.lookup, Json.getObjVal?, pure, Except.pure, Except.bind]

example : ((poolEnd "timeout").getObjVal? "outcome").bind (fun o => o.getObjVal? "outcome") = .ok (Json.str "blocked") := (poolEnd_blocked _).1

/-- **The reason is the fixed sentence followed by the word verbatim.** -/
theorem poolEnd_reason_carries (kind : String) :
    ((poolEnd kind).getObjVal? "outcome").bind (fun o => o.getObjVal? "reason") = .ok (Json.str ("the pool ended the item: " ++ kind)) := by
  rw [poolEnd_outcome]
  simp [poolEndOutcome, Json.mkObj, SMap.ofList, SMap.insert, SMap.insertEntry, SMap.empty, SMap.get?, SMap.lookup, Json.getObjVal?, pure, Except.pure, Except.bind]

example : ((poolEnd "unknown").getObjVal? "outcome").bind (fun o => o.getObjVal? "reason") = .ok (Json.str "the pool ended the item: unknown") := poolEnd_reason_carries _

/-- **No landed sha**: `landed` is null. -/
theorem poolEnd_landed_null (kind : String) : (poolEnd kind).getObjVal? "landed" = .ok Json.null := by
  simp [poolEnd, Json.mkObj, SMap.ofList, SMap.insert, SMap.insertEntry, SMap.empty, SMap.get?, SMap.lookup, Json.getObjVal?, pure, Except.pure]

example : (poolEnd "x\"y").getObjVal? "landed" = .ok Json.null := poolEnd_landed_null _

/-! ## The pool's end with its typed cause (producer P1, `RunFailedCause`)

The report of `poolEnd` with the cause beside the kind: the setup step that failed and its exit code, or `badItem`, and the item's own `retryOf`. ADDITIVE: the `outcome`, `kind` and `reason` are `poolEndOutcome`'s, byte for byte,
and every reader of the kind reads the same; the extra member `cause` is read by `RunFailedCause.ofBody`. -/

/-- The inner report with the cause. -/
def poolEndCauseOutcome (kind : String) (r : RunFailedCause.Recorded) : Json :=
  Json.mkObj [("outcome", Json.str "blocked"), ("kind", Json.str "runFailed"),
    ("reason", Json.str ("the pool ended the item: " ++ kind)), ("citations", Json.arr #[]), ("cause", JsonBridge.ofLean r.toJson)]

/-- **The report a worker writes when it ends an item with a word and a typed cause.** -/
def poolEndCause (kind : String) (r : RunFailedCause.Recorded) : Json :=
  Json.mkObj [("outcome", poolEndCauseOutcome kind r), ("landed", Json.null)]

/-- The `outcome` member of the report is `poolEndCauseOutcome`. -/
theorem poolEndCause_outcome (kind : String) (r : RunFailedCause.Recorded) : (poolEndCause kind r).getObjVal? "outcome" = .ok (poolEndCauseOutcome kind r) := by
  simp [poolEndCause, Json.mkObj, SMap.ofList, SMap.insert, SMap.insertEntry, SMap.empty, SMap.get?, SMap.lookup, Json.getObjVal?, pure, Except.pure]

/-- **Still a `runFailed` block**: the tag and the kind are those of `poolEnd`, whatever the cause, so every old reader is unchanged. -/
theorem poolEndCause_kind (kind : String) (r : RunFailedCause.Recorded) :
    (poolEndCauseOutcome kind r).getObjVal? "outcome" = .ok (Json.str "blocked") ∧ (poolEndCauseOutcome kind r).getObjVal? "kind" = .ok (Json.str "runFailed") := by
  simp [poolEndCauseOutcome, Json.mkObj, SMap.ofList, SMap.insert, SMap.insertEntry, SMap.empty, SMap.get?, SMap.lookup, Json.getObjVal?, pure, Except.pure]

/-- **The reason is `poolEnd`'s, verbatim.** -/
theorem poolEndCause_reason (kind : String) (r : RunFailedCause.Recorded) :
    (poolEndCauseOutcome kind r).getObjVal? "reason" = .ok (Json.str ("the pool ended the item: " ++ kind)) := by
  simp [poolEndCauseOutcome, Json.mkObj, SMap.ofList, SMap.insert, SMap.insertEntry, SMap.empty, SMap.get?, SMap.lookup, Json.getObjVal?, pure, Except.pure]

/-- The `cause` member of the inner report is the record's object. -/
theorem poolEndCause_cause (kind : String) (r : RunFailedCause.Recorded) : (poolEndCauseOutcome kind r).getObjVal? "cause" = .ok (JsonBridge.ofLean r.toJson) := by
  simp [poolEndCauseOutcome, Json.mkObj, SMap.ofList, SMap.insert, SMap.insertEntry, SMap.empty, SMap.get?, SMap.lookup, Json.getObjVal?, pure, Except.pure]

private theorem recorded_get_bridge (r : RunFailedCause.Recorded) {k : String} {v : Lean.Json}
    (hm : (k, v) ∈ r.fields) (hv : JsonBridge.toLean (JsonBridge.ofLean v) = v) :
    (JsonBridge.toLean (JsonBridge.ofLean r.toJson)).getObjVal? k = .ok v := by
  have hdist : r.fields.Pairwise (fun a b => ¬ compare a.1 b.1 = .eq) := by
    have hnd := r.keys_nodup
    have hk : r.fields.map Prod.fst = r.keys := by
      simp [RunFailedCause.Recorded.fields, RunFailedCause.Recorded.keys, List.map_append, RunFailedCause.RunFailedCause.keys_eq]
    rw [← hk] at hnd
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map] at hnd
    exact hnd.imp fun h hc => h (Std.compare_eq_iff_eq.mp hc)
  exact (JsonBridge.toLean_ofLean_mkObj_get r.fields k v hdist hm).trans (by rw [hv])

private theorem str_bridge (s : String) :
    JsonBridge.toLean (JsonBridge.ofLean (Lean.Json.str s)) = Lean.Json.str s := by
  rw [JsonBridge.ofLean.eq_def, JsonBridge.toLean.eq_def]

private theorem nat_bridge (n : Nat) :
    JsonBridge.toLean (JsonBridge.ofLean (n : Lean.Json)) = (n : Lean.Json) := by
  rw [JsonBridge.ofLean.eq_def, JsonBridge.toLean.eq_def]
  rfl

private theorem optJ_bridge (o : Option String) :
    JsonBridge.toLean (JsonBridge.ofLean (RunFailedCause.optJ o)) = RunFailedCause.optJ o := by
  cases o <;> simp [RunFailedCause.optJ] <;> rw [JsonBridge.ofLean.eq_def, JsonBridge.toLean.eq_def]

theorem recorded_ofJson_bridge (r : RunFailedCause.Recorded) :
    RunFailedCause.Recorded.ofJson (JsonBridge.toLean (JsonBridge.ofLean r.toJson)) = some r := by
  obtain ⟨c, ro⟩ := r
  have hr := RunFailedCause.optStr_of (recorded_get_bridge ⟨c, ro⟩ (k := "retryOf") (v := RunFailedCause.optJ ro)
    (by simp [RunFailedCause.Recorded.fields]) (optJ_bridge ro))
  cases c with
  | setupStep s e =>
    have h1 := RunFailedCause.jstrO_of (recorded_get_bridge ⟨.setupStep s e, ro⟩ (k := "cause") (v := Lean.Json.str "setupStep")
      (by simp [RunFailedCause.Recorded.fields, RunFailedCause.RunFailedCause.fields]) (str_bridge _))
    have h2 := RunFailedCause.jstrO_of (recorded_get_bridge ⟨.setupStep s e, ro⟩ (k := "step") (v := Lean.Json.str (RunFailedCause.stepName s))
      (by simp [RunFailedCause.Recorded.fields, RunFailedCause.RunFailedCause.fields]) (str_bridge _))
    have h3 := RunFailedCause.jnatO_of (recorded_get_bridge ⟨.setupStep s e, ro⟩ (k := "exit") (v := (e : Lean.Json))
      (by simp [RunFailedCause.Recorded.fields, RunFailedCause.RunFailedCause.fields]) (nat_bridge _))
    simp [RunFailedCause.Recorded.ofJson, RunFailedCause.ofCore, h1, h2, h3, hr, RunFailedCause.stepName_ofName]
  | badItem =>
    have h1 := RunFailedCause.jstrO_of (recorded_get_bridge ⟨.badItem, ro⟩ (k := "cause") (v := Lean.Json.str "badItem")
      (by simp [RunFailedCause.Recorded.fields, RunFailedCause.RunFailedCause.fields]) (str_bridge _))
    simp [RunFailedCause.Recorded.ofJson, RunFailedCause.ofCore, h1, hr]
  | leaseLapsed d h =>
    have h1 := RunFailedCause.jstrO_of (recorded_get_bridge ⟨.leaseLapsed d h, ro⟩ (k := "cause") (v := Lean.Json.str "leaseLapsed")
      (by simp [RunFailedCause.Recorded.fields, RunFailedCause.RunFailedCause.fields]) (str_bridge _))
    have h2 := RunFailedCause.jnatO_of (recorded_get_bridge ⟨.leaseLapsed d h, ro⟩ (k := "deliveries") (v := (d : Lean.Json))
      (by simp [RunFailedCause.Recorded.fields, RunFailedCause.RunFailedCause.fields]) (nat_bridge _))
    have h3 := RunFailedCause.optStr_of (recorded_get_bridge ⟨.leaseLapsed d h, ro⟩ (k := "holder") (v := RunFailedCause.optJ h)
      (by simp [RunFailedCause.Recorded.fields, RunFailedCause.RunFailedCause.fields]) (optJ_bridge h))
    simp [RunFailedCause.Recorded.ofJson, RunFailedCause.ofCore, h1, h2, h3, hr]
  | agentFailed k =>
    have h1 := RunFailedCause.jstrO_of (recorded_get_bridge ⟨.agentFailed k, ro⟩ (k := "cause") (v := Lean.Json.str "agentFailed")
      (by simp [RunFailedCause.Recorded.fields, RunFailedCause.RunFailedCause.fields]) (str_bridge _))
    have h2 := RunFailedCause.jstrO_of (recorded_get_bridge ⟨.agentFailed k, ro⟩ (k := "failure") (v := Lean.Json.str (Outcome.failureName k))
      (by simp [RunFailedCause.Recorded.fields, RunFailedCause.RunFailedCause.fields]) (str_bridge _))
    simp [RunFailedCause.Recorded.ofJson, RunFailedCause.ofCore, h1, h2, hr, RunFailedCause.failureOfName_name]
  | commitFailed e =>
    have h1 := RunFailedCause.jstrO_of (recorded_get_bridge ⟨.commitFailed e, ro⟩ (k := "cause") (v := Lean.Json.str "commitFailed")
      (by simp [RunFailedCause.Recorded.fields, RunFailedCause.RunFailedCause.fields]) (str_bridge _))
    have h2 := RunFailedCause.jnatO_of (recorded_get_bridge ⟨.commitFailed e, ro⟩ (k := "exit") (v := (e : Lean.Json))
      (by simp [RunFailedCause.Recorded.fields, RunFailedCause.RunFailedCause.fields]) (nat_bridge _))
    simp [RunFailedCause.Recorded.ofJson, RunFailedCause.ofCore, h1, h2, hr]
  | workerLeftNoReport e =>
    have h1 := RunFailedCause.jstrO_of (recorded_get_bridge ⟨.workerLeftNoReport e, ro⟩ (k := "cause") (v := Lean.Json.str "workerLeftNoReport")
      (by simp [RunFailedCause.Recorded.fields, RunFailedCause.RunFailedCause.fields]) (str_bridge _))
    have h2 := RunFailedCause.jnatO_of (recorded_get_bridge ⟨.workerLeftNoReport e, ro⟩ (k := "exit") (v := (e : Lean.Json))
      (by simp [RunFailedCause.Recorded.fields, RunFailedCause.RunFailedCause.fields]) (nat_bridge _))
    simp [RunFailedCause.Recorded.ofJson, RunFailedCause.ofCore, h1, h2, hr]
  | orchestratorNoReport e =>
    have h1 := RunFailedCause.jstrO_of (recorded_get_bridge ⟨.orchestratorNoReport e, ro⟩ (k := "cause") (v := Lean.Json.str "orchestratorNoReport")
      (by simp [RunFailedCause.Recorded.fields, RunFailedCause.RunFailedCause.fields]) (str_bridge _))
    have h2 := RunFailedCause.jnatO_of (recorded_get_bridge ⟨.orchestratorNoReport e, ro⟩ (k := "exit") (v := (e : Lean.Json))
      (by simp [RunFailedCause.Recorded.fields, RunFailedCause.RunFailedCause.fields]) (nat_bridge _))
    simp [RunFailedCause.Recorded.ofJson, RunFailedCause.ofCore, h1, h2, hr]
  | unrecorded =>
    have h1 := RunFailedCause.jstrO_of (recorded_get_bridge ⟨.unrecorded, ro⟩ (k := "cause") (v := Lean.Json.str "unrecorded")
      (by simp [RunFailedCause.Recorded.fields, RunFailedCause.RunFailedCause.fields]) (str_bridge _))
    simp [RunFailedCause.Recorded.ofJson, RunFailedCause.ofCore, h1, hr]

/-- **The cause written is the cause given**, step and exit code verbatim: the outcome's body reads back as the record. -/
theorem poolEndCause_carries (kind : String) (r : RunFailedCause.Recorded) : RunFailedCause.ofBody (JsonBridge.toLean (poolEndCauseOutcome kind r)) = some r := by
  have hm : (SMap.ofList [("outcome", Json.str "blocked"), ("kind", Json.str "runFailed"),
      ("reason", Json.str ("the pool ended the item: " ++ kind)), ("citations", Json.arr #[]),
      ("cause", JsonBridge.ofLean r.toJson)]).get? "cause" = some (JsonBridge.ofLean r.toJson) := by
    simp [SMap.ofList, SMap.insert, SMap.insertEntry, SMap.empty, SMap.get?, SMap.lookup]
  have hget : (JsonBridge.toLean (poolEndCauseOutcome kind r)).getObjVal? "cause" = .ok (JsonBridge.toLean (JsonBridge.ofLean r.toJson)) :=
    JsonBridge.toLean_getObjVal?_of_wf _ (SMap.wf_ofList _) "cause" (JsonBridge.ofLean r.toJson) hm
  simp [RunFailedCause.ofBody, hget, recorded_ofJson_bridge]

/-- **No landed sha**, as for `poolEnd`. -/
theorem poolEndCause_landed_null (kind : String) (r : RunFailedCause.Recorded) : (poolEndCause kind r).getObjVal? "landed" = .ok Json.null := by
  simp [poolEndCause, Json.mkObj, SMap.ofList, SMap.insert, SMap.insertEntry, SMap.empty, SMap.get?, SMap.lookup, Json.getObjVal?, pure, Except.pure]

/-- **The report a worker writes for an item**: the word, the typed cause, and the item's own `retryOf` (`RunFailedCause.recordFor`). -/
def poolEndFor (item : Json) (kind : String) (cause : RunFailedCause.RunFailedCause) : Json := poolEndCause kind (RunFailedCause.recordFor (JsonBridge.toLean item) cause)

/-- It carries the cause given. -/
theorem poolEndFor_cause (item : Json) (kind : String) (cause : RunFailedCause.RunFailedCause) :
    RunFailedCause.ofBody (JsonBridge.toLean (poolEndCauseOutcome kind (RunFailedCause.recordFor (JsonBridge.toLean item) cause))) = some (RunFailedCause.recordFor (JsonBridge.toLean item) cause) := poolEndCause_carries _ _

/-- Witness: a worktree step that failed with exit 128 is recorded, with the item it retries. -/
example : RunFailedCause.ofBody (JsonBridge.toLean (poolEndCauseOutcome "worktreeFailed" ⟨.setupStep .worktree 128, some "a"⟩)) = some ⟨.setupStep .worktree 128, some "a"⟩ := poolEndCause_carries _ _

example : RunFailedCause.ofBody (JsonBridge.toLean (poolEndCauseOutcome "badItem" ⟨.badItem, none⟩)) = some ⟨.badItem, none⟩ := poolEndCause_carries _ _

end LungSpec.WorkOutcome
