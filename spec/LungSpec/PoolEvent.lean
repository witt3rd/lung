import Lean.Data.Json
import LungSpec.JsonBridge
import VbmDispatcher
import LungSpec.JsonRead
import LungSpec.WorkOutcome
/-! # LungSpec.PoolEvent: the event a finished item is recorded as

When a claimed item ends, the pool records ONE event: its `outcome` word, a `kind`, and the facts a reader of the pool wants (the item, the host, the commit, what it cost). Until now the claim composed it in shell from many facts it had collected. This module is the
part that DECIDES, as proved functions of the worker's typed report (`VbmDispatcher.Report`: the typed outcome and the commit the lander pushed): which outcome word and which kind. The rest of the event is carried: static facts the claim supplied when it handed the item over
(`base`), and the numbers the worker reported about itself (`Telemetry`); they are copied into the event, never decided on.

* **`landed` only with a commit on main.** A done-type outcome is `landed` (kind `verified`) if and only if the report names the commit the lander pushed. The machine reports a done outcome only after the push, so a done outcome without a commit is not expected; if it happens it
  is a blocked `noChange`, never a landed item (`word_landed_iff`).
* **A block keeps its kind.** `blocked(k)` is `blocked` with the kind's own name (`word_blocked`), so a typed stop (`unpriced`, `fuse`, `timeout`, `checksFailed`) reaches the pool as itself, never as a generic failure.
* **A request for a decision is `needsClarification`** (kind `agentAsked`), never `landed` or `blocked`.

* **Where the wall time went** (`Stages`, additive): the body carries `stagesS`, an object of seven keys (`prepare`, `prebuild`, `agent`, `validate`, `push`, `cleanup`, and `queueWait`, `null` when not measured), each a whole number of seconds. An outcome without it
  is the outcome as it was (`Stages.ofBody_absent`, `stageFields_none`); the encoding round-trips (`Stages.roundtrip`); the six run stages sum to at most the wall time when their milliseconds do (`Stages.ofMs_within`). The worker writes it unconditionally (`stagedReport`).
* **A `runFailed` keeps its typed cause** (`RunFailedCause`, study `docs/studies/runfailed-2026-11`): the event copies the `cause` member of the worker's report (`causeOfReport`) when the kind is `runFailed` and the member decodes by the closed, fail-closed reader; an undecodable one is dropped, never guessed, and a body with none carries none (the reader says `unrecorded`). The cause is carried, never decided on (`causeField_other`, `causeOfReport_poolEnd`).

Decision 0042. -/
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

/-! ## Where the wall time went (optional, additive) -/

/-- The seconds each stage of a landing took, measured by the worker's own clock (whole seconds, rounded down per stage). `queueWait` (enqueue to claim, the database's clock) is `none` until something measures it: written `null`, never a zero that looks like a measurement. -/
structure Stages where
  prepare : Nat
  prebuild : Nat
  agent : Nat
  validate : Nat
  push : Nat
  cleanup : Nat
  queueWait : Option Nat := none
  deriving DecidableEq, Repr

/-- The seconds of the six stages the worker runs (the queue wait is before the run, so it is not part of the run's wall time). -/
def Stages.runSum (s : Stages) : Nat := s.prepare + s.prebuild + s.agent + s.validate + s.push + s.cleanup

/-- The stages from milliseconds: each rounded down to whole seconds. -/
def Stages.ofMs (prepare prebuild agent validate push cleanup : Nat) : Stages :=
  ⟨prepare / 1000, prebuild / 1000, agent / 1000, validate / 1000, push / 1000, cleanup / 1000, none⟩

/-- **The run stages are within the wall time** (plus a stated slack of whole seconds). -/
def Stages.within (s : Stages) (wallS slack : Nat) : Bool := decide (s.runSum ≤ wallS + slack)

/-- **Stages measured in milliseconds that sum to at most the wall time sum, in seconds, to at most the wall time's seconds**, with no slack: rounding each stage down never adds time. -/
theorem Stages.ofMs_within (a b c d e f wallMs : Nat) (h : a + b + c + d + e + f ≤ wallMs) :
    (Stages.ofMs a b c d e f).within (wallMs / 1000) 0 = true := by
  simp only [Stages.within, Stages.ofMs, Stages.runSum]
  exact decide_eq_true (by omega)

/-- Non-vacuity: the hypothesis can hold (1.5 s + 0.5 s of preparation, 3 s of agent; 5.2 s of wall), and the check can fail (a stage longer than the wall). -/
example : (Stages.ofMs 1500 0 3000 500 0 0).within (5200 / 1000) 0 = true := Stages.ofMs_within _ _ _ _ _ _ _ (by decide)
example : ({ prepare := 9, prebuild := 0, agent := 0, validate := 0, push := 0, cleanup := 0 } : Stages).within 5 0 = false := by decide

/-- An optional whole number as JSON: none is `null`. -/
def Stages.optNat : Option Nat → Lean.Json
  | some n => (n : Lean.Json)
  | none => Lean.Json.null

theorem Stages.jreq_optNat (j : Lean.Json) (k : String) (q : Option Nat) (h : j.getObjVal? k = .ok (Stages.optNat q)) : jreq j k = q := by
  cases q with
  | none => simp [Stages.optNat] at h; simp [jreq, h, Lean.Json.getNat?, Except.toOption]; rfl
  | some n => exact Records.jreq_of h

/-- The members of the `stagesS` object: always the seven keys. -/
def Stages.fields (s : Stages) : List (String × Lean.Json) :=
  [("prepare", (s.prepare : Lean.Json)), ("prebuild", (s.prebuild : Lean.Json)), ("agent", (s.agent : Lean.Json)), ("validate", (s.validate : Lean.Json)),
   ("push", (s.push : Lean.Json)), ("cleanup", (s.cleanup : Lean.Json)), ("queueWait", Stages.optNat s.queueWait)]

def Stages.toJson (s : Stages) : Lean.Json := Lean.Json.mkObj s.fields

/-- **The decoder**: the six run stages must be whole numbers; `queueWait` is a whole number or none (`null` or absent). -/
def Stages.ofJson (j : Lean.Json) : Option Stages := do
  let a ← jreq j "prepare"
  let b ← jreq j "prebuild"
  let c ← jreq j "agent"
  let d ← jreq j "validate"
  let e ← jreq j "push"
  let f ← jreq j "cleanup"
  pure ⟨a, b, c, d, e, f, jreq j "queueWait"⟩

/-- **A body's stages**: its `stagesS` member read by the decoder; a body without one (every outcome written before this field) has none. -/
def Stages.ofBody (body : Lean.Json) : Option Stages :=
  match body.getObjVal? "stagesS" with
  | .ok v => Stages.ofJson v
  | .error _ => none

theorem Stages.get (s : Stages) {k : String} {v : Lean.Json} (hm : (k, v) ∈ s.fields) : s.toJson.getObjVal? k = .ok v :=
  Records.mkObj_get s.fields ["prepare", "prebuild", "agent", "validate", "push", "cleanup", "queueWait"] rfl (by decide) hm

/-- **The encoding round-trips**: what `toJson` writes, `ofJson` reads back as the same stages. -/
theorem Stages.roundtrip (s : Stages) : Stages.ofJson s.toJson = some s := by
  obtain ⟨a, b, c, d, e, f, q⟩ := s
  have e1 : (Stages.toJson ⟨a, b, c, d, e, f, q⟩).getObjVal? "prepare" = .ok (a : Lean.Json) := Stages.get _ (by simp [Stages.fields])
  have e2 : (Stages.toJson ⟨a, b, c, d, e, f, q⟩).getObjVal? "prebuild" = .ok (b : Lean.Json) := Stages.get _ (by simp [Stages.fields])
  have e3 : (Stages.toJson ⟨a, b, c, d, e, f, q⟩).getObjVal? "agent" = .ok (c : Lean.Json) := Stages.get _ (by simp [Stages.fields])
  have e4 : (Stages.toJson ⟨a, b, c, d, e, f, q⟩).getObjVal? "validate" = .ok (d : Lean.Json) := Stages.get _ (by simp [Stages.fields])
  have e5 : (Stages.toJson ⟨a, b, c, d, e, f, q⟩).getObjVal? "push" = .ok (e : Lean.Json) := Stages.get _ (by simp [Stages.fields])
  have e6 : (Stages.toJson ⟨a, b, c, d, e, f, q⟩).getObjVal? "cleanup" = .ok (f : Lean.Json) := Stages.get _ (by simp [Stages.fields])
  have e7 : (Stages.toJson ⟨a, b, c, d, e, f, q⟩).getObjVal? "queueWait" = .ok (Stages.optNat q) := Stages.get _ (by simp [Stages.fields])
  have hq := Stages.jreq_optNat _ _ q e7
  simp only [Stages.ofJson, Records.jreq_of e1, Records.jreq_of e2, Records.jreq_of e3, Records.jreq_of e4, Records.jreq_of e5, Records.jreq_of e6, hq]
  rfl

/-- **An old outcome still decodes**: a body with no `stagesS` has no stages (and nothing else about it changes). -/
theorem Stages.ofBody_absent (body : Lean.Json) (e : String) (h : body.getObjVal? "stagesS" = .error e) : Stages.ofBody body = none := by
  simp [Stages.ofBody, h]

/-- A body that carries the stages is read back as them. -/
theorem Stages.ofBody_present (body : Lean.Json) (s : Stages) (h : body.getObjVal? "stagesS" = .ok s.toJson) : Stages.ofBody body = some s := by
  simp [Stages.ofBody, h, Stages.roundtrip]

/-- Non-vacuity: an outcome of before this field has none; one with the field is read. -/
example : Stages.ofBody (Lean.Json.mkObj [("outcome", "landed"), ("wallS", 7)]) = none := by decide
example : Stages.ofBody (Lean.Json.mkObj [("wallS", 7), ("stagesS", (Stages.ofMs 1000 0 2000 0 0 0).toJson)]) = some (Stages.ofMs 1000 0 2000 0 0 0) :=
  Stages.ofBody_present _ _ (Records.mkObj_get _ ["wallS", "stagesS"] rfl (by decide) (by simp))

/-- The report with `stagesS` set (an object only; any other value is left as it is, since it is no report). -/
def Stages.into (report : Lean.Json) (s : Stages) : Lean.Json :=
  match report with
  | .obj m => .obj (m.insert "stagesS" s.toJson)
  | other => other

/-- **The stages are set on a report**, and read back as written. -/
theorem Stages.into_get (m : Std.TreeMap.Raw String Lean.Json compare) (wf : m.WF) (s : Stages) : Stages.ofBody (Stages.into (.obj m) s) = some s := by
  apply Stages.ofBody_present
  simp [Stages.into, Lean.Json.getObjVal?, Std.TreeMap.Raw.get?_eq_getElem?, Std.TreeMap.Raw.getElem?_insert_self wf]
  rfl

/-- The harness's own trace line (one per action of the orchestrator: `{"action": {"action": NAME, ..}, "ms": N, ..}`) as the action's name and its milliseconds; any other value is none. -/
def spanOf (j : Lean.Json) : Option (String × Nat) :=
  match (j.getObjVal? "action").toOption.bind (fun a => (a.getObjVal? "action").toOption.bind (·.getStr?.toOption)) with
  | some name => some (name, jnat j "ms")
  | none => none

/-- The spans of a trace file: one JSON object a line; a line that is not one is no span. -/
def spansOfText (text : String) : List (String × Nat) :=
  (text.splitOn "\n").filterMap fun l => (Lean.Json.parse l).toOption.bind spanOf

/-- The milliseconds the trace spent in the actions of one name. -/
def spanMs (spans : List (String × Nat)) (name : String) : Nat := ((spans.filter (·.1 == name)).map (·.2)).sum

theorem spanMs_nil (name : String) : spanMs [] name = 0 := rfl

/-- **Spans add**: the time in an action over two traces is the sum of its time in each. -/
theorem spanMs_append (a b : List (String × Nat)) (name : String) : spanMs (a ++ b) name = spanMs a name + spanMs b name := by
  simp [spanMs, List.filter_append]

example : spanMs [("runAgent", 4000), ("validate", 90000), ("runAgent", 2500)] "runAgent" = 6500 := by decide
example : spanOf (Lean.Json.mkObj [("action", Lean.Json.mkObj [("action", "push")]), ("ms", 12)]) = some ("push", 12) := by decide

/-- **The six stages of a run from what the worker's clock and the orchestrator's trace say**: the setup (everything before the orchestrator starts, the prebuild inside it), the prebuild, the trace's `runAgent`, `validate` and `push` spans, and the worker's end (`finish`),
all in milliseconds. `prepare` is the setup without its prebuild. -/
def Stages.ofRun (setupMs prebuildMs cleanupMs : Nat) (spans : List (String × Nat)) : Stages :=
  Stages.ofMs (setupMs - prebuildMs) prebuildMs (spanMs spans "runAgent") (spanMs spans "validate") (spanMs spans "push") cleanupMs

/-- **A run's stages are within its wall time**: when the setup, the three spans and the end do not exceed the wall milliseconds (the prebuild is part of the setup), the stages sum to at most the wall seconds, with no slack. -/
theorem Stages.ofRun_within (setupMs prebuildMs cleanupMs wallMs : Nat) (spans : List (String × Nat)) (hp : prebuildMs ≤ setupMs)
    (h : setupMs + spanMs spans "runAgent" + spanMs spans "validate" + spanMs spans "push" + cleanupMs ≤ wallMs) :
    (Stages.ofRun setupMs prebuildMs cleanupMs spans).within (wallMs / 1000) 0 = true := by
  apply Stages.ofMs_within
  omega

/-- Non-vacuity: a 10 s setup with a 4 s prebuild, 3 s of agent, 2 s of validate and 1 s of push, then 1 s of cleanup, in 17.2 s of wall. -/
example : (Stages.ofRun 10000 4000 1000 [("runAgent", 3000), ("validate", 2000), ("push", 1000)]).within (17200 / 1000) 0 = true :=
  Stages.ofRun_within _ _ _ _ _ (by decide) (by decide)

example : Stages.ofRun 10000 4000 1000 [("runAgent", 3000), ("validate", 2000), ("push", 1000)] = ⟨6, 4, 3, 2, 1, 1, none⟩ := by decide

/-- **The report as the worker writes it**: it carries the stages of the run (`Stages.ofRun` over the trace's text, an unreadable trace being no spans). -/
def stagedReport (report : Lean.Json) (setupMs prebuildMs cleanupMs : Nat) (trace : Option String) : Lean.Json :=
  Stages.into report (Stages.ofRun setupMs prebuildMs cleanupMs (spansOfText (trace.getD "")))

theorem stagedReport_has_stages (m : Std.TreeMap.Raw String Lean.Json compare) (wf : m.WF) (a b c : Nat) (t : Option String) :
    Stages.ofBody (stagedReport (.obj m) a b c t) = some (Stages.ofRun a b c (spansOfText (t.getD ""))) :=
  Stages.into_get m wf _

example : Stages.ofBody (stagedReport (.obj ∅) 1000 0 2000 none) = some (Stages.ofRun 1000 0 2000 (spansOfText "")) := stagedReport_has_stages _ Std.TreeMap.Raw.WF.empty _ _ _ _

/-- The members the stages add to an event: the one `stagesS`, or nothing when the worker reported none. -/
def stageFields : Option Stages → List (String × Lean.Json)
  | some s => [("stagesS", s.toJson)]
  | none => []

/-- **No stages, no new member**: an event without them has exactly the members it had. -/
theorem stageFields_none : stageFields none = [] := rfl

/-- What a worker reports about itself, as whole numbers (the journal's exact spend in picodollars, and counts); the commit the agent made, when it made one. A number the worker did not report is `none` and the event says `null`: never a zero that looks like a measurement. -/
structure Telemetry where
  spent : Option Nat := none
  rounds : Option Nat := none
  calls : Option Nat := none
  promptTokens : Option Nat := none
  cachedTokens : Option Nat := none
  commit : Option String := none
  /-- Where the wall time went, when the worker measured it (`Stages`): the event carries it as `stagesS`. -/
  stages : Option Stages := none
  deriving DecidableEq, Repr

/-- The first seven characters of a commit, as the pool has always written one. -/
def short (sha : String) : String := (sha.take 7).toString

/-- **The cause a worker's report carries**: its `outcome.cause`, only when it decodes (`RunFailedCause.Recorded.ofJson`, fail closed), written back in the reader's own shape. -/
def causeOfReport (rj : Option Lean.Json) : Option Lean.Json :=
  rj.bind fun j => (j.getObjVal? "outcome").toOption.bind fun o => (o.getObjVal? "cause").toOption.bind fun c =>
    (RunFailedCause.Recorded.ofJson (JsonBridge.ofLean c)).map (fun rec => JsonBridge.toLean rec.toJson)

/-- The event's `cause` member: only for a `runFailed` block, and only the one the report carried. -/
def causeField (kind : String) (rj : Option Lean.Json) : List (String × Lean.Json) :=
  if kind = "runFailed" then ((causeOfReport rj).map fun c => ("cause", c)).toList else []

/-- **No other kind carries a cause** (a `landed` item or a `checksFailed` block has no `runFailed` cause to name). -/
theorem causeField_other (kind : String) (rj : Option Lean.Json) (h : kind ≠ "runFailed") : causeField kind rj = [] := by
  simp [causeField, h]

/-- **A report that has no cause gives none.** -/
theorem causeField_none (kind : String) : causeField kind none = [] := by
  unfold causeField causeOfReport; split <;> simp

private theorem recorded_get_bridge_compat (r : RunFailedCause.Recorded) {k : String} {v : LeanJson.Compat.Json}
    (hm : (k, v) ∈ r.fields) (hv : JsonBridge.ofLean (JsonBridge.toLean v) = v) :
    (JsonBridge.ofLean (JsonBridge.toLean r.toJson)).getObjVal? k = .ok v := by
  let m := LeanJson.Compat.SMap.ofList r.fields
  have hwf : m.WF := LeanJson.Compat.SMap.wf_ofList _
  have hmem : (k, v) ∈ m.entries := by
    have hg : (LeanJson.Compat.Json.obj m).getObjVal? k = .ok v := RunFailedCause.Recorded.get hm
    simp only [LeanJson.Compat.Json.getObjVal?] at hg
    split at hg
    · rename_i v' hv'
      injection hg with heqv; subst heqv
      clear hm hwf
      change LeanJson.Compat.SMap.lookup k m.entries = some v' at hv'
      generalize m.entries = es at hv' ⊢
      induction es with
      | nil => simp [LeanJson.Compat.SMap.lookup] at hv'
      | cons p t ih =>
        unfold LeanJson.Compat.SMap.lookup at hv'
        split at hv'
        · simp at hv'; rcases hv' with rfl; simp_all
        · exact List.mem_cons_of_mem _ (ih hv')
    · simp at hg
  have hmem2 : (k, JsonBridge.toLean v) ∈ JsonBridge.toLeanObj m.entries := by
    clear hm hwf
    generalize m.entries = es at hmem ⊢
    induction es with
    | nil => simp at hmem
    | cons p t ih =>
      rcases List.mem_cons.1 hmem with rfl | ht
      · rw [JsonBridge.toLeanObj.eq_def]; exact List.mem_cons_self ..
      · rw [JsonBridge.toLeanObj.eq_def]; exact List.mem_cons_of_mem _ (ih ht)
  have hkeys : (JsonBridge.toLeanObj m.entries).map Prod.fst = m.entries.map Prod.fst := by
    clear hm hwf hmem hmem2
    generalize m.entries = es
    induction es with
    | nil => rw [JsonBridge.toLeanObj.eq_def]; rfl
    | cons p t ih => rw [JsonBridge.toLeanObj.eq_def]; simp [ih]
  have hdist : (JsonBridge.toLeanObj m.entries).Pairwise (fun a b => ¬ compare a.1 b.1 = .eq) := by
    have hnd : (m.entries.map Prod.fst).Nodup := LeanJson.Compat.SMap.keys_nodup hwf
    rw [← hkeys] at hnd
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map] at hnd
    exact hnd.imp fun h hc => h (Std.compare_eq_iff_eq.mp hc)
  have hget2 := JsonBridge.ofLean_mkObj_get (JsonBridge.toLeanObj m.entries) k (JsonBridge.toLean v) hdist hmem2
  have hto : JsonBridge.toLean r.toJson = Lean.Json.mkObj (JsonBridge.toLeanObj m.entries) := by
    change JsonBridge.toLean (LeanJson.Compat.Json.obj m) = _
    rw [JsonBridge.toLean.eq_def]
  rw [hto, hget2, hv]

private theorem str_bridge_compat (s : String) :
    JsonBridge.ofLean (JsonBridge.toLean (LeanJson.Compat.Json.str s)) = LeanJson.Compat.Json.str s := by
  rw [JsonBridge.toLean.eq_def, JsonBridge.ofLean.eq_def]

private theorem nat_bridge_compat (n : Nat) :
    JsonBridge.ofLean (JsonBridge.toLean (n : LeanJson.Compat.Json)) = (n : LeanJson.Compat.Json) := by
  rw [JsonBridge.toLean.eq_def, JsonBridge.ofLean.eq_def]
  rfl

private theorem optJ_bridge_compat (o : Option String) :
    JsonBridge.ofLean (JsonBridge.toLean (RunFailedCause.optJ o)) = RunFailedCause.optJ o := by
  cases o <;> simp [RunFailedCause.optJ] <;> rw [JsonBridge.toLean.eq_def, JsonBridge.ofLean.eq_def]

private theorem recorded_ofJson_bridge_compat (r : RunFailedCause.Recorded) :
    RunFailedCause.Recorded.ofJson (JsonBridge.ofLean (JsonBridge.toLean r.toJson)) = some r := by
  obtain ⟨c, ro⟩ := r
  have hr := RunFailedCause.optStr_of (recorded_get_bridge_compat ⟨c, ro⟩ (k := "retryOf") (v := RunFailedCause.optJ ro)
    (by simp [RunFailedCause.Recorded.fields]) (optJ_bridge_compat ro))
  cases c with
  | setupStep s e =>
    have h1 := RunFailedCause.jstrO_of (recorded_get_bridge_compat ⟨.setupStep s e, ro⟩ (k := "cause") (v := LeanJson.Compat.Json.str "setupStep")
      (by simp [RunFailedCause.Recorded.fields, RunFailedCause.RunFailedCause.fields]) (str_bridge_compat _))
    have h2 := RunFailedCause.jstrO_of (recorded_get_bridge_compat ⟨.setupStep s e, ro⟩ (k := "step") (v := LeanJson.Compat.Json.str (RunFailedCause.stepName s))
      (by simp [RunFailedCause.Recorded.fields, RunFailedCause.RunFailedCause.fields]) (str_bridge_compat _))
    have h3 := RunFailedCause.jnatO_of (recorded_get_bridge_compat ⟨.setupStep s e, ro⟩ (k := "exit") (v := (e : LeanJson.Compat.Json))
      (by simp [RunFailedCause.Recorded.fields, RunFailedCause.RunFailedCause.fields]) (nat_bridge_compat _))
    simp [RunFailedCause.Recorded.ofJson, RunFailedCause.ofCore, h1, h2, h3, hr, RunFailedCause.stepName_ofName]
  | badItem =>
    have h1 := RunFailedCause.jstrO_of (recorded_get_bridge_compat ⟨.badItem, ro⟩ (k := "cause") (v := LeanJson.Compat.Json.str "badItem")
      (by simp [RunFailedCause.Recorded.fields, RunFailedCause.RunFailedCause.fields]) (str_bridge_compat _))
    simp [RunFailedCause.Recorded.ofJson, RunFailedCause.ofCore, h1, hr]
  | leaseLapsed d h =>
    have h1 := RunFailedCause.jstrO_of (recorded_get_bridge_compat ⟨.leaseLapsed d h, ro⟩ (k := "cause") (v := LeanJson.Compat.Json.str "leaseLapsed")
      (by simp [RunFailedCause.Recorded.fields, RunFailedCause.RunFailedCause.fields]) (str_bridge_compat _))
    have h2 := RunFailedCause.jnatO_of (recorded_get_bridge_compat ⟨.leaseLapsed d h, ro⟩ (k := "deliveries") (v := (d : LeanJson.Compat.Json))
      (by simp [RunFailedCause.Recorded.fields, RunFailedCause.RunFailedCause.fields]) (nat_bridge_compat _))
    have h3 := RunFailedCause.optStr_of (recorded_get_bridge_compat ⟨.leaseLapsed d h, ro⟩ (k := "holder") (v := RunFailedCause.optJ h)
      (by simp [RunFailedCause.Recorded.fields, RunFailedCause.RunFailedCause.fields]) (optJ_bridge_compat h))
    simp [RunFailedCause.Recorded.ofJson, RunFailedCause.ofCore, h1, h2, h3, hr]
  | agentFailed k =>
    have h1 := RunFailedCause.jstrO_of (recorded_get_bridge_compat ⟨.agentFailed k, ro⟩ (k := "cause") (v := LeanJson.Compat.Json.str "agentFailed")
      (by simp [RunFailedCause.Recorded.fields, RunFailedCause.RunFailedCause.fields]) (str_bridge_compat _))
    have h2 := RunFailedCause.jstrO_of (recorded_get_bridge_compat ⟨.agentFailed k, ro⟩ (k := "failure") (v := LeanJson.Compat.Json.str (Outcome.failureName k))
      (by simp [RunFailedCause.Recorded.fields, RunFailedCause.RunFailedCause.fields]) (str_bridge_compat _))
    simp [RunFailedCause.Recorded.ofJson, RunFailedCause.ofCore, h1, h2, hr, RunFailedCause.failureOfName_name]
  | commitFailed e =>
    have h1 := RunFailedCause.jstrO_of (recorded_get_bridge_compat ⟨.commitFailed e, ro⟩ (k := "cause") (v := LeanJson.Compat.Json.str "commitFailed")
      (by simp [RunFailedCause.Recorded.fields, RunFailedCause.RunFailedCause.fields]) (str_bridge_compat _))
    have h2 := RunFailedCause.jnatO_of (recorded_get_bridge_compat ⟨.commitFailed e, ro⟩ (k := "exit") (v := (e : LeanJson.Compat.Json))
      (by simp [RunFailedCause.Recorded.fields, RunFailedCause.RunFailedCause.fields]) (nat_bridge_compat _))
    simp [RunFailedCause.Recorded.ofJson, RunFailedCause.ofCore, h1, h2, hr]
  | workerLeftNoReport e =>
    have h1 := RunFailedCause.jstrO_of (recorded_get_bridge_compat ⟨.workerLeftNoReport e, ro⟩ (k := "cause") (v := LeanJson.Compat.Json.str "workerLeftNoReport")
      (by simp [RunFailedCause.Recorded.fields, RunFailedCause.RunFailedCause.fields]) (str_bridge_compat _))
    have h2 := RunFailedCause.jnatO_of (recorded_get_bridge_compat ⟨.workerLeftNoReport e, ro⟩ (k := "exit") (v := (e : LeanJson.Compat.Json))
      (by simp [RunFailedCause.Recorded.fields, RunFailedCause.RunFailedCause.fields]) (nat_bridge_compat _))
    simp [RunFailedCause.Recorded.ofJson, RunFailedCause.ofCore, h1, h2, hr]
  | orchestratorNoReport e =>
    have h1 := RunFailedCause.jstrO_of (recorded_get_bridge_compat ⟨.orchestratorNoReport e, ro⟩ (k := "cause") (v := LeanJson.Compat.Json.str "orchestratorNoReport")
      (by simp [RunFailedCause.Recorded.fields, RunFailedCause.RunFailedCause.fields]) (str_bridge_compat _))
    have h2 := RunFailedCause.jnatO_of (recorded_get_bridge_compat ⟨.orchestratorNoReport e, ro⟩ (k := "exit") (v := (e : LeanJson.Compat.Json))
      (by simp [RunFailedCause.Recorded.fields, RunFailedCause.RunFailedCause.fields]) (nat_bridge_compat _))
    simp [RunFailedCause.Recorded.ofJson, RunFailedCause.ofCore, h1, h2, hr]
  | unrecorded =>
    have h1 := RunFailedCause.jstrO_of (recorded_get_bridge_compat ⟨.unrecorded, ro⟩ (k := "cause") (v := LeanJson.Compat.Json.str "unrecorded")
      (by simp [RunFailedCause.Recorded.fields, RunFailedCause.RunFailedCause.fields]) (str_bridge_compat _))
    simp [RunFailedCause.Recorded.ofJson, RunFailedCause.ofCore, h1, hr]

/-- **What the pool's end wrote is what the event carries**: the report of `WorkOutcome.poolEndCause` gives back exactly the cause it was given. -/
theorem causeOfReport_poolEnd (kind : String) (r : RunFailedCause.Recorded) :
    causeOfReport (some (JsonBridge.toLean (WorkOutcome.poolEndCause kind r))) = some (JsonBridge.toLean r.toJson) := by
  have hm1 : (LeanJson.Compat.SMap.ofList [("outcome", WorkOutcome.poolEndCauseOutcome kind r), ("landed", LeanJson.Compat.Json.null)]).get? "outcome" =
      some (WorkOutcome.poolEndCauseOutcome kind r) := by
    simp [LeanJson.Compat.SMap.ofList, LeanJson.Compat.SMap.insert, LeanJson.Compat.SMap.insertEntry, LeanJson.Compat.SMap.empty, LeanJson.Compat.SMap.get?, LeanJson.Compat.SMap.lookup]
  have ho : (JsonBridge.toLean (WorkOutcome.poolEndCause kind r)).getObjVal? "outcome" = .ok (JsonBridge.toLean (WorkOutcome.poolEndCauseOutcome kind r)) :=
    JsonBridge.toLean_getObjVal?_of_wf _ (LeanJson.Compat.SMap.wf_ofList _) "outcome" _ hm1
  have hm2 : (LeanJson.Compat.SMap.ofList [("outcome", LeanJson.Compat.Json.str "blocked"), ("kind", LeanJson.Compat.Json.str "runFailed"),
      ("reason", LeanJson.Compat.Json.str ("the pool ended the item: " ++ kind)), ("citations", LeanJson.Compat.Json.arr #[]),
      ("cause", r.toJson)]).get? "cause" = some r.toJson := by
    simp [LeanJson.Compat.SMap.ofList, LeanJson.Compat.SMap.insert, LeanJson.Compat.SMap.insertEntry, LeanJson.Compat.SMap.empty, LeanJson.Compat.SMap.get?, LeanJson.Compat.SMap.lookup]
  have hc : (JsonBridge.toLean (WorkOutcome.poolEndCauseOutcome kind r)).getObjVal? "cause" = .ok (JsonBridge.toLean r.toJson) :=
    JsonBridge.toLean_getObjVal?_of_wf _ (LeanJson.Compat.SMap.wf_ofList _) "cause" _ hm2
  unfold causeOfReport
  simp [ho, hc, recorded_ofJson_bridge_compat, Except.toOption]

/-- **The event.** The static facts of `base` are carried as they are (an object; anything else carries nothing), except the keys this function decides or measures, which it overwrites: `outcome`, `kind`, `sha`, `landedSha`, `orchestrated`, `spentPico`, `rounds`,
`calls`, `promptTokens`, `cachedTokens`, `wallS`, (only when the worker measured them) `stagesS`, and `cause` (only for a `runFailed`, from `rj`, the worker's report as JSON, when it carried one). `wallS` is the run's wall time in seconds, measured by the supervisor. -/
def event (base : Lean.Json) (r : Report) (t : Telemetry) (wallS : Nat) (rj : Option Lean.Json := none) : Lean.Json :=
  let (o, k) := word r
  let num : Option Nat → Lean.Json := fun n => match n with | some v => Lean.toJson v | none => Lean.Json.null
  let ours : List (String × Lean.Json) :=
    [("outcome", Lean.Json.str o), ("kind", Lean.Json.str k), ("sha", match t.commit with | some c => Lean.Json.str (short c) | none => Lean.Json.null),
     ("landedSha", match r.landed with | some c => Lean.Json.str (short c) | none => Lean.Json.null), ("orchestrated", Lean.Json.bool true),
     ("spentPico", num t.spent), ("rounds", num t.rounds), ("calls", num t.calls), ("promptTokens", num t.promptTokens),
     ("cachedTokens", num t.cachedTokens), ("wallS", Lean.toJson wallS)] ++ stageFields t.stages ++ causeField k rj
  let carried : List (String × Lean.Json) := match base with
    | .obj kvs => kvs.toList.filter fun (k, _) => !(ours.any fun (k', _) => k' == k)
    | _ => []
  Lean.Json.mkObj (carried ++ ours)

end LungSpec.PoolEvent
