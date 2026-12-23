import LeanJson.Compat
import VbmDispatcher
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
open LeanJson.Compat VbmWork VbmDispatcher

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

private def jreq (j : Json) (k : String) : Option Nat := (j.getObjVal? k).toOption.bind (·.getNat?.toOption)
private def jnat (j : Json) (k : String) : Nat := ((j.getObjVal? k).toOption.bind (·.getNat?.toOption)).getD 0

private theorem jreq_of {j : Json} {k : String} {n : Nat} (h : j.getObjVal? k = .ok (n : Json)) : jreq j k = some n := by
  simp [jreq, h, Json.getNat?_nat, Except.toOption]

private theorem mkObj_get_compat (l : List (String × Json)) (ks : List String) (hk : l.map Prod.fst = ks) (hl : ks.Nodup)
    {k : String} {v : Json} (hm : (k, v) ∈ l) : (Json.mkObj l).getObjVal? k = .ok v := by
  have hp : l.Pairwise (fun a b => ¬ compare a.1 b.1 = .eq) := by
    subst hk
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map] at hl
    exact hl.imp fun h hc => h (Std.compare_eq_iff_eq.mp hc)
  exact WorkSpec.mkObj_get l k v hp hm

/-- An optional whole number as JSON: none is `null`. -/
def Stages.optNat : Option Nat → Json
  | some n => (n : Json)
  | none => Json.null

theorem Stages.jreq_optNat (j : Json) (k : String) (q : Option Nat) (h : j.getObjVal? k = .ok (Stages.optNat q)) : jreq j k = q := by
  cases q with
  | none => simp [Stages.optNat] at h; simp [jreq, h, Json.getNat?, Except.toOption]; rfl
  | some n => exact jreq_of h

/-- The members of the `stagesS` object: always the seven keys. -/
def Stages.fields (s : Stages) : List (String × Json) :=
  [("prepare", (s.prepare : Json)), ("prebuild", (s.prebuild : Json)), ("agent", (s.agent : Json)), ("validate", (s.validate : Json)),
   ("push", (s.push : Json)), ("cleanup", (s.cleanup : Json)), ("queueWait", Stages.optNat s.queueWait)]

def Stages.toJson (s : Stages) : Json := Json.mkObj s.fields

/-- **The decoder**: the six run stages must be whole numbers; `queueWait` is a whole number or none (`null` or absent). -/
def Stages.ofJson (j : Json) : Option Stages := do
  let a ← jreq j "prepare"
  let b ← jreq j "prebuild"
  let c ← jreq j "agent"
  let d ← jreq j "validate"
  let e ← jreq j "push"
  let f ← jreq j "cleanup"
  pure ⟨a, b, c, d, e, f, jreq j "queueWait"⟩

/-- **A body's stages**: its `stagesS` member read by the decoder; a body without one (every outcome written before this field) has none. -/
def Stages.ofBody (body : Json) : Option Stages :=
  match body.getObjVal? "stagesS" with
  | .ok v => Stages.ofJson v
  | .error _ => none

theorem Stages.get (s : Stages) {k : String} {v : Json} (hm : (k, v) ∈ s.fields) : s.toJson.getObjVal? k = .ok v :=
  mkObj_get_compat s.fields ["prepare", "prebuild", "agent", "validate", "push", "cleanup", "queueWait"] rfl (by decide) hm

/-- **The encoding round-trips**: what `toJson` writes, `ofJson` reads back as the same stages. -/
theorem Stages.roundtrip (s : Stages) : Stages.ofJson s.toJson = some s := by
  obtain ⟨a, b, c, d, e, f, q⟩ := s
  have e1 : (Stages.toJson ⟨a, b, c, d, e, f, q⟩).getObjVal? "prepare" = .ok (a : Json) := Stages.get _ (by simp [Stages.fields])
  have e2 : (Stages.toJson ⟨a, b, c, d, e, f, q⟩).getObjVal? "prebuild" = .ok (b : Json) := Stages.get _ (by simp [Stages.fields])
  have e3 : (Stages.toJson ⟨a, b, c, d, e, f, q⟩).getObjVal? "agent" = .ok (c : Json) := Stages.get _ (by simp [Stages.fields])
  have e4 : (Stages.toJson ⟨a, b, c, d, e, f, q⟩).getObjVal? "validate" = .ok (d : Json) := Stages.get _ (by simp [Stages.fields])
  have e5 : (Stages.toJson ⟨a, b, c, d, e, f, q⟩).getObjVal? "push" = .ok (e : Json) := Stages.get _ (by simp [Stages.fields])
  have e6 : (Stages.toJson ⟨a, b, c, d, e, f, q⟩).getObjVal? "cleanup" = .ok (f : Json) := Stages.get _ (by simp [Stages.fields])
  have e7 : (Stages.toJson ⟨a, b, c, d, e, f, q⟩).getObjVal? "queueWait" = .ok (Stages.optNat q) := Stages.get _ (by simp [Stages.fields])
  have hq := Stages.jreq_optNat _ _ q e7
  simp only [Stages.ofJson, jreq_of e1, jreq_of e2, jreq_of e3, jreq_of e4, jreq_of e5, jreq_of e6, hq]
  rfl

/-- **An old outcome still decodes**: a body with no `stagesS` has no stages (and nothing else about it changes). -/
theorem Stages.ofBody_absent (body : Json) (e : String) (h : body.getObjVal? "stagesS" = .error e) : Stages.ofBody body = none := by
  simp [Stages.ofBody, h]

/-- A body that carries the stages is read back as them. -/
theorem Stages.ofBody_present (body : Json) (s : Stages) (h : body.getObjVal? "stagesS" = .ok s.toJson) : Stages.ofBody body = some s := by
  simp [Stages.ofBody, h, Stages.roundtrip]

/-- Non-vacuity: an outcome of before this field has none; one with the field is read. -/
example : Stages.ofBody (Json.mkObj [("outcome", "landed"), ("wallS", 7)]) = none := by decide
example : Stages.ofBody (Json.mkObj [("wallS", 7), ("stagesS", (Stages.ofMs 1000 0 2000 0 0 0).toJson)]) = some (Stages.ofMs 1000 0 2000 0 0 0) :=
  Stages.ofBody_present _ _ (mkObj_get_compat _ ["wallS", "stagesS"] rfl (by decide) (by simp))

/-- The report with `stagesS` set (an object only; any other value is left as it is, since it is no report). -/
def Stages.into (report : Json) (s : Stages) : Json :=
  match report with
  | .obj m => .obj (m.insert "stagesS" s.toJson)
  | other => other

/-- **The stages are set on a report**, and read back as written. -/
theorem Stages.into_get (m : SMap Json) (s : Stages) : Stages.ofBody (Stages.into (.obj m) s) = some s := by
  apply Stages.ofBody_present
  exact Json.getObjVal?_obj _ _ _ (SMap.get?_insert m "stagesS" s.toJson)

/-- The harness's own trace line (one per action of the orchestrator: `{"action": {"action": NAME, ..}, "ms": N, ..}`) as the action's name and its milliseconds; any other value is none. -/
def spanOf (j : Json) : Option (String × Nat) :=
  match (j.getObjVal? "action").toOption.bind (fun a => (a.getObjVal? "action").toOption.bind (·.getStr?.toOption)) with
  | some name => some (name, jnat j "ms")
  | none => none

/-- The spans of a trace file: one JSON object a line; a line that is not one is no span. -/
def spansOfText (text : String) : List (String × Nat) :=
  (text.splitOn "\n").filterMap fun l => (Json.parse l).toOption.bind spanOf

/-- The milliseconds the trace spent in the actions of one name. -/
def spanMs (spans : List (String × Nat)) (name : String) : Nat := ((spans.filter (·.1 == name)).map (·.2)).sum

theorem spanMs_nil (name : String) : spanMs [] name = 0 := rfl

/-- **Spans add**: the time in an action over two traces is the sum of its time in each. -/
theorem spanMs_append (a b : List (String × Nat)) (name : String) : spanMs (a ++ b) name = spanMs a name + spanMs b name := by
  simp [spanMs, List.filter_append]

example : spanMs [("runAgent", 4000), ("validate", 90000), ("runAgent", 2500)] "runAgent" = 6500 := by decide
example : spanOf (Json.mkObj [("action", Json.mkObj [("action", "push")]), ("ms", 12)]) = some ("push", 12) := by decide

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
def stagedReport (report : Json) (setupMs prebuildMs cleanupMs : Nat) (trace : Option String) : Json :=
  Stages.into report (Stages.ofRun setupMs prebuildMs cleanupMs (spansOfText (trace.getD "")))

theorem stagedReport_has_stages (m : SMap Json) (a b c : Nat) (t : Option String) :
    Stages.ofBody (stagedReport (.obj m) a b c t) = some (Stages.ofRun a b c (spansOfText (t.getD ""))) :=
  Stages.into_get m _

example : Stages.ofBody (stagedReport (.obj ∅) 1000 0 2000 none) = some (Stages.ofRun 1000 0 2000 (spansOfText "")) := stagedReport_has_stages _ _ _ _ _

/-- Story 2.4.1, message 7864: a direct report runs the agent without an
    orchestrator trace. Its process interval is the single agent span. -/
def directReport (report : Json) (setupMs agentMs cleanupMs : Nat) : Json :=
  Stages.into report (Stages.ofRun setupMs 0 cleanupMs [("runAgent", agentMs)])

theorem directReport_stages (m : SMap Json) (setup agent cleanup : Nat) :
    Stages.ofBody (directReport (.obj m) setup agent cleanup) =
      some (Stages.ofMs setup 0 agent 0 0 cleanup) := by
  unfold directReport
  rw [Stages.into_get]
  simp [Stages.ofRun, spanMs]

example : Stages.ofBody (directReport (.obj ∅) 1200 29000 0) =
    some ⟨1, 0, 29, 0, 0, 0, none⟩ := by decide +kernel

/-- The members the stages add to an event: the one `stagesS`, or nothing when the worker reported none. -/
def stageFields : Option Stages → List (String × Json)
  | some s => [("stagesS", s.toJson)]
  | none => []

/-- **No stages, no new member**: an event without them has exactly the members it had. -/
theorem stageFields_none : stageFields none = [] := rfl

/-! ## The routing decision carried in the worker's report (`route` object) -/

/-- The routing decision as the worker's report carries it (`"route": {"class", "reasoning", "model"}`): `none` is written as `null`, never a guessed default. -/
structure RouteInfo where
  routeClass : Option String := none
  routeReasoning : Option String := none
  model : Option String := none
  deriving DecidableEq, Repr

private def RouteInfo.optStr : Option String → Json
  | some s => Json.str s
  | none => Json.null

private def jstr (j : Json) (k : String) : Option String :=
  match j.getObjVal? k with
  | .ok (.str s) => some s
  | _ => none

private theorem jstr_optStr (j : Json) (k : String) (v : Option String) (h : j.getObjVal? k = .ok (RouteInfo.optStr v)) :
    jstr j k = v := by
  cases v with
  | none => simp [RouteInfo.optStr] at h; simp [jstr, h]
  | some s => simp [RouteInfo.optStr] at h; simp [jstr, h]

/-- The members of the `route` object: always the three keys. -/
def RouteInfo.fields (r : RouteInfo) : List (String × Json) :=
  [("class", RouteInfo.optStr r.routeClass), ("reasoning", RouteInfo.optStr r.routeReasoning), ("model", RouteInfo.optStr r.model)]

def RouteInfo.toJson (r : RouteInfo) : Json := Json.mkObj r.fields

/-- **The decoder**: each of `class`, `reasoning`, `model` is a string if present as a string, else `none`. -/
def RouteInfo.ofJson (j : Json) : RouteInfo :=
  { routeClass := jstr j "class"
    routeReasoning := jstr j "reasoning"
    model := jstr j "model" }

/-- **A body's route**: its `route` member read by the decoder; a body without one (every outcome written before this field) has all three `none`. -/
def RouteInfo.ofBody (body : Json) : RouteInfo :=
  match body.getObjVal? "route" with
  | .ok v => RouteInfo.ofJson v
  | .error _ => {}

theorem RouteInfo.get (r : RouteInfo) {k : String} {v : Json} (hm : (k, v) ∈ r.fields) : r.toJson.getObjVal? k = .ok v :=
  mkObj_get_compat r.fields ["class", "reasoning", "model"] rfl (by decide) hm

/-- **The encoding round-trips**: what `toJson` writes, `ofJson` reads back as the same `RouteInfo`. -/
theorem RouteInfo.roundtrip (r : RouteInfo) : RouteInfo.ofJson r.toJson = r := by
  obtain ⟨c, re, m⟩ := r
  have e1 : (RouteInfo.toJson ⟨c, re, m⟩).getObjVal? "class" = .ok (RouteInfo.optStr c) := RouteInfo.get _ (by simp [RouteInfo.fields])
  have e2 : (RouteInfo.toJson ⟨c, re, m⟩).getObjVal? "reasoning" = .ok (RouteInfo.optStr re) := RouteInfo.get _ (by simp [RouteInfo.fields])
  have e3 : (RouteInfo.toJson ⟨c, re, m⟩).getObjVal? "model" = .ok (RouteInfo.optStr m) := RouteInfo.get _ (by simp [RouteInfo.fields])
  simp [RouteInfo.ofJson, jstr_optStr _ _ c e1, jstr_optStr _ _ re e2, jstr_optStr _ _ m e3]

/-- **An old report still decodes**: a body with no `route` has all three fields `none`. -/
theorem RouteInfo.ofBody_absent (body : Json) (e : String) (h : body.getObjVal? "route" = .error e) : RouteInfo.ofBody body = {} := by
  simp [RouteInfo.ofBody, h]

/-- A body that carries `route` is read back as it. -/
theorem RouteInfo.ofBody_present (body : Json) (r : RouteInfo) (h : body.getObjVal? "route" = .ok r.toJson) : RouteInfo.ofBody body = r := by
  simp [RouteInfo.ofBody, h, RouteInfo.roundtrip]

/-- The report with `route` set (an object only; any other value is left as it is, since it is no report). -/
def RouteInfo.into (report : Json) (r : RouteInfo) : Json :=
  match report with
  | .obj m => .obj (m.insert "route" r.toJson)
  | other => other

/-- **The route is set on a report**, and read back as written. -/
theorem RouteInfo.into_get (m : SMap Json) (r : RouteInfo) : RouteInfo.ofBody (RouteInfo.into (.obj m) r) = r := by
  apply RouteInfo.ofBody_present
  exact Json.getObjVal?_obj _ _ _ (SMap.get?_insert m "route" r.toJson)

/-- Non-vacuity: an old report without `route` decodes to empty; a routed report decodes back to its exact `RouteInfo`. -/
example : RouteInfo.ofBody (Json.mkObj [("outcome", "landed"), ("wallS", 7)]) = {} := by decide
example : RouteInfo.ofBody (RouteInfo.into (.obj ∅) ⟨some "fast", some "low", some "m1"⟩) = ⟨some "fast", some "low", some "m1"⟩ :=
  RouteInfo.into_get _ _

/-- What a worker reports about itself, as whole numbers (the journal's exact spend in picodollars, and counts), whether the spend is exact (`spentExact`), and the commit the agent made, when it made one. A measurement the worker did not report is `none` and the event says `null`: never a zero or false that looks like a measurement. -/
structure Telemetry where
  spent : Option Nat := none
  rounds : Option Nat := none
  calls : Option Nat := none
  promptTokens : Option Nat := none
  cachedTokens : Option Nat := none
  completionTokens : Option Nat := none
  reasoningTokens : Option Nat := none
  spentExact : Option Bool := none
  commit : Option String := none
  /-- Where the wall time went, when the worker measured it (`Stages`): the event carries it as `stagesS`. -/
  stages : Option Stages := none
  routeClass : Option String := none
  routeReasoning : Option String := none
  model : Option String := none
  deriving DecidableEq, Repr

/-- The first seven characters of a commit, as the pool has always written one. -/
def short (sha : String) : String := (sha.take 7).toString

/-- **The cause a worker's report carries**: its `outcome.cause`, only when it decodes (`RunFailedCause.Recorded.ofJson`, fail closed), written back in the reader's own shape. -/
def causeOfReport (rj : Option Json) : Option Json :=
  rj.bind fun j => (j.getObjVal? "outcome").toOption.bind fun o => (o.getObjVal? "cause").toOption.bind fun c =>
    (RunFailedCause.Recorded.ofJson c).map (·.toJson)

/-- The event's `cause` member: only for a `runFailed` block, and only the one the report carried. -/
def causeField (kind : String) (rj : Option Json) : List (String × Json) :=
  if kind = "runFailed" then ((causeOfReport rj).map fun c => ("cause", c)).toList else []

/-- **No other kind carries a cause** (a `landed` item or a `checksFailed` block has no `runFailed` cause to name). -/
theorem causeField_other (kind : String) (rj : Option Json) (h : kind ≠ "runFailed") : causeField kind rj = [] := by
  simp [causeField, h]

/-- **A report that has no cause gives none.** -/
theorem causeField_none (kind : String) : causeField kind none = [] := by
  unfold causeField causeOfReport; split <;> simp

/-- **What the pool's end wrote is what the event carries**: the report of `WorkOutcome.poolEndCause` gives back exactly the cause it was given. -/
theorem causeOfReport_poolEnd (kind : String) (r : RunFailedCause.Recorded) :
    causeOfReport (some (WorkOutcome.poolEndCause kind r)) = some r.toJson := by
  have ho : (WorkOutcome.poolEndCause kind r).getObjVal? "outcome" = .ok (WorkOutcome.poolEndCauseOutcome kind r) := by
    simp +decide [WorkOutcome.poolEndCause, Json.mkObj, Json.getObjVal?, SMap.ofList, SMap.insert, SMap.insertEntry, SMap.empty, SMap.get?, SMap.lookup, pure, Except.pure]
  have hc : (WorkOutcome.poolEndCauseOutcome kind r).getObjVal? "cause" = .ok r.toJson := by
    simp +decide [WorkOutcome.poolEndCauseOutcome, Json.mkObj, Json.getObjVal?, SMap.ofList, SMap.insert, SMap.insertEntry, SMap.empty, SMap.get?, SMap.lookup, pure, Except.pure]
  unfold causeOfReport
  simp [ho, hc, RunFailedCause.ofJson_toJson, Except.toOption]

/-- **The event.** The static facts of `base` are carried as they are (an object; anything else carries nothing), except the keys this function decides or measures, which it overwrites: `outcome`, `kind`, `sha`, `landedSha`, `orchestrated`, `spentPico`, `spentExact`, `rounds`,
`calls`, `promptTokens`, `cachedTokens`, `completionTokens`, `reasoningTokens`, `routeClass`, `routeReasoning`, `model`, `wallS`, (only when the worker measured them) `stagesS`, and `cause` (only for a `runFailed`, from `rj`, the worker's report as JSON, when it carried one). `wallS` is the run's wall time in seconds, measured by the supervisor. -/
def event (base : Json) (r : Report) (t : Telemetry) (wallS : Nat) (rj : Option Json := none) : Json :=
  let (o, k) := word r
  let num : Option Nat → Json := fun n => match n with | some v => toJson v | none => Json.null
  let optBool : Option Bool → Json := fun b => match b with | some v => Json.bool v | none => Json.null
  let optStr : Option String → Json := fun s => match s with | some v => Json.str v | none => Json.null
  let ours : List (String × Json) :=
    [("outcome", Json.str o), ("kind", Json.str k), ("sha", match t.commit with | some c => Json.str (short c) | none => Json.null),
     ("landedSha", match r.landed with | some c => Json.str (short c) | none => Json.null), ("orchestrated", Json.bool true),
     ("spentPico", num t.spent), ("spentExact", optBool t.spentExact), ("rounds", num t.rounds), ("calls", num t.calls),
     ("promptTokens", num t.promptTokens), ("cachedTokens", num t.cachedTokens),
     ("completionTokens", num t.completionTokens), ("reasoningTokens", num t.reasoningTokens),
     ("routeClass", optStr t.routeClass), ("routeReasoning", optStr t.routeReasoning), ("model", optStr t.model),
     ("wallS", (wallS : Json))] ++ stageFields t.stages ++ causeField k rj
  let carried : List (String × Json) := match base with
    | .obj kvs => kvs.toList.filter fun (k, _) => !(ours.any fun (k', _) => k' == k)
    | _ => []
  Json.mkObj (carried ++ ours)

private theorem lookup_insertEntry_ne {α : Type} {k k' : String} {v : α} (hne : k ≠ k') :
    ∀ l : List (String × α), SMap.lookup k (SMap.insertEntry k' v l) = SMap.lookup k l
  | [] => by simp +decide [SMap.insertEntry, SMap.lookup, hne]
  | (k'', v'') :: t => by
    unfold SMap.insertEntry
    split
    · simp [SMap.lookup, hne]
    · split
      · rename_i heq; subst heq; simp [SMap.lookup, hne]
      · by_cases h1 : k = k''
        · subst h1; simp [SMap.lookup]
        · simp [SMap.lookup, h1, lookup_insertEntry_ne hne t]

private theorem mkObj_last_wins {l : List (String × Json)} {k : String} {v : Json}
    (pre post : List (String × Json)) (hl : l = pre ++ (k, v) :: post)
    (hpost : ∀ p ∈ post, p.1 ≠ k) :
    (Json.mkObj l).getObjVal? k = .ok v := by
  subst hl
  change (Json.obj ((pre ++ (k, v) :: post).foldl (fun m p => m.insert p.1 p.2) SMap.empty)).getObjVal? k = .ok v
  have hkey : ∀ (m : SMap Json) (rest : List (String × Json)),
      (∀ p ∈ rest, p.1 ≠ k) →
      (rest.foldl (fun acc p => acc.insert p.1 p.2) m).get? k = m.get? k := by
    intro m rest
    induction rest generalizing m with
    | nil => intro _; rfl
    | cons p t ih =>
      intro hne
      rw [List.foldl_cons, ih _ (fun q hq => hne q (List.mem_cons_of_mem _ hq))]
      exact lookup_insertEntry_ne (Ne.symm (hne p (List.mem_cons_self ..))) m.entries
  have h1 : ((pre ++ (k, v) :: post).foldl (fun acc p => acc.insert p.1 p.2) SMap.empty).get? k = some v := by
    rw [List.foldl_append, List.foldl_cons, hkey _ post hpost]
    exact SMap.get?_insert _ k v
  exact Json.getObjVal?_obj _ k v h1

private theorem stageFields_no_key (s : Option Stages) (k : String)
    (hk : k ≠ "stagesS") : ∀ p ∈ stageFields s, p.1 ≠ k := by
  cases s with
  | none => simp [stageFields]
  | some st => simp [stageFields, hk.symm]

private theorem causeField_no_key (kind : String) (rj : Option Json) (k : String)
    (hk : k ≠ "cause") : ∀ p ∈ causeField kind rj, p.1 ≠ k := by
  intro p hp
  unfold causeField at hp
  split at hp
  · simp at hp; rcases hp with ⟨_, _, rfl⟩; exact hk.symm
  · simp at hp

private theorem event_ours_get (base : Json) (r : Report) (t : Telemetry) (wallS : Nat) (rj : Option Json)
    {k : String} {v : Json} (pre post : List (String × Json))
    (hhead : [("outcome", Json.str (word r).1), ("kind", Json.str (word r).2),
      ("sha", match t.commit with | some c => Json.str (short c) | none => Json.null),
      ("landedSha", match r.landed with | some c => Json.str (short c) | none => Json.null),
      ("orchestrated", Json.bool true),
      ("spentPico", match t.spent with | some n => toJson n | none => Json.null),
      ("spentExact", match t.spentExact with | some b => Json.bool b | none => Json.null),
      ("rounds", match t.rounds with | some n => toJson n | none => Json.null),
      ("calls", match t.calls with | some n => toJson n | none => Json.null),
      ("promptTokens", match t.promptTokens with | some n => toJson n | none => Json.null),
      ("cachedTokens", match t.cachedTokens with | some n => toJson n | none => Json.null),
      ("completionTokens", match t.completionTokens with | some n => toJson n | none => Json.null),
      ("reasoningTokens", match t.reasoningTokens with | some n => toJson n | none => Json.null),
      ("routeClass", match t.routeClass with | some s => Json.str s | none => Json.null),
      ("routeReasoning", match t.routeReasoning with | some s => Json.str s | none => Json.null),
      ("model", match t.model with | some s => Json.str s | none => Json.null),
      ("wallS", (wallS : Json))] = pre ++ (k, v) :: post)
    (hpost : ∀ p ∈ post, p.1 ≠ k) (hks : k ≠ "stagesS") (hkc : k ≠ "cause") :
    (event base r t wallS rj).getObjVal? k = .ok v := by
  unfold event
  dsimp only
  let ours : List (String × Json) :=
    [("outcome", Json.str (word r).1), ("kind", Json.str (word r).2),
     ("sha", match t.commit with | some c => Json.str (short c) | none => Json.null),
     ("landedSha", match r.landed with | some c => Json.str (short c) | none => Json.null),
     ("orchestrated", Json.bool true),
     ("spentPico", match t.spent with | some n => toJson n | none => Json.null),
     ("spentExact", match t.spentExact with | some b => Json.bool b | none => Json.null),
     ("rounds", match t.rounds with | some n => toJson n | none => Json.null),
     ("calls", match t.calls with | some n => toJson n | none => Json.null),
     ("promptTokens", match t.promptTokens with | some n => toJson n | none => Json.null),
     ("cachedTokens", match t.cachedTokens with | some n => toJson n | none => Json.null),
     ("completionTokens", match t.completionTokens with | some n => toJson n | none => Json.null),
     ("reasoningTokens", match t.reasoningTokens with | some n => toJson n | none => Json.null),
     ("routeClass", match t.routeClass with | some s => Json.str s | none => Json.null),
     ("routeReasoning", match t.routeReasoning with | some s => Json.str s | none => Json.null),
     ("model", match t.model with | some s => Json.str s | none => Json.null),
     ("wallS", (wallS : Json))] ++ stageFields t.stages ++ causeField (word r).2 rj
  let carried : List (String × Json) := match base with
    | .obj kvs => kvs.toList.filter fun p => !(ours.any fun q => q.1 == p.1)
    | _ => []
  have h1 : carried ++ ours = (carried ++ pre) ++ (k, v) :: (post ++ stageFields t.stages ++ causeField (word r).2 rj) := by
    simp only [ours]; rw [hhead]; simp [List.append_assoc]
  refine mkObj_last_wins (carried ++ pre) (post ++ stageFields t.stages ++ causeField (word r).2 rj) h1 ?_
  intro p hp
  simp only [List.mem_append] at hp
  rcases hp with (hp | hp) | hp
  · exact hpost p hp
  · exact stageFields_no_key _ _ hks p hp
  · exact causeField_no_key _ _ _ hkc p hp

private theorem event_completionTokens (base : Json) (r : Report) (t : Telemetry) (wallS : Nat) (rj : Option Json) :
    (event base r t wallS rj).getObjVal? "completionTokens" =
      .ok (match t.completionTokens with | some n => toJson n | none => Json.null) :=
  event_ours_get base r t wallS rj
    [("outcome", _), ("kind", _), ("sha", _), ("landedSha", _), ("orchestrated", _),
     ("spentPico", _), ("spentExact", _), ("rounds", _), ("calls", _), ("promptTokens", _), ("cachedTokens", _)]
    [("reasoningTokens", _), ("routeClass", _), ("routeReasoning", _), ("model", _), ("wallS", _)]
    rfl (fun p hp => by simp at hp; rcases hp with rfl | rfl | rfl | rfl | rfl <;> simp) (by decide) (by decide)

private theorem event_reasoningTokens (base : Json) (r : Report) (t : Telemetry) (wallS : Nat) (rj : Option Json) :
    (event base r t wallS rj).getObjVal? "reasoningTokens" =
      .ok (match t.reasoningTokens with | some n => toJson n | none => Json.null) :=
  event_ours_get base r t wallS rj
    [("outcome", _), ("kind", _), ("sha", _), ("landedSha", _), ("orchestrated", _),
     ("spentPico", _), ("spentExact", _), ("rounds", _), ("calls", _), ("promptTokens", _), ("cachedTokens", _), ("completionTokens", _)]
    [("routeClass", _), ("routeReasoning", _), ("model", _), ("wallS", _)]
    rfl (fun p hp => by simp at hp; rcases hp with rfl | rfl | rfl | rfl <;> simp) (by decide) (by decide)

private theorem event_spentExact (base : Json) (r : Report) (t : Telemetry) (wallS : Nat) (rj : Option Json) :
    (event base r t wallS rj).getObjVal? "spentExact" =
      .ok (match t.spentExact with | some b => Json.bool b | none => Json.null) :=
  event_ours_get base r t wallS rj
    [("outcome", _), ("kind", _), ("sha", _), ("landedSha", _), ("orchestrated", _), ("spentPico", _)]
    [("rounds", _), ("calls", _), ("promptTokens", _), ("cachedTokens", _), ("completionTokens", _), ("reasoningTokens", _),
     ("routeClass", _), ("routeReasoning", _), ("model", _), ("wallS", _)]
    rfl (fun p hp => by simp at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp) (by decide) (by decide)

private theorem event_routeClass (base : Json) (r : Report) (t : Telemetry) (wallS : Nat) (rj : Option Json) :
    (event base r t wallS rj).getObjVal? "routeClass" =
      .ok (match t.routeClass with | some s => Json.str s | none => Json.null) :=
  event_ours_get base r t wallS rj
    [("outcome", _), ("kind", _), ("sha", _), ("landedSha", _), ("orchestrated", _),
     ("spentPico", _), ("spentExact", _), ("rounds", _), ("calls", _), ("promptTokens", _), ("cachedTokens", _),
     ("completionTokens", _), ("reasoningTokens", _)]
    [("routeReasoning", _), ("model", _), ("wallS", _)]
    rfl (fun p hp => by simp at hp; rcases hp with rfl | rfl | rfl <;> simp) (by decide) (by decide)

private theorem event_routeReasoning (base : Json) (r : Report) (t : Telemetry) (wallS : Nat) (rj : Option Json) :
    (event base r t wallS rj).getObjVal? "routeReasoning" =
      .ok (match t.routeReasoning with | some s => Json.str s | none => Json.null) :=
  event_ours_get base r t wallS rj
    [("outcome", _), ("kind", _), ("sha", _), ("landedSha", _), ("orchestrated", _),
     ("spentPico", _), ("spentExact", _), ("rounds", _), ("calls", _), ("promptTokens", _), ("cachedTokens", _),
     ("completionTokens", _), ("reasoningTokens", _), ("routeClass", _)]
    [("model", _), ("wallS", _)]
    rfl (fun p hp => by simp at hp; rcases hp with rfl | rfl <;> simp) (by decide) (by decide)

private theorem event_model (base : Json) (r : Report) (t : Telemetry) (wallS : Nat) (rj : Option Json) :
    (event base r t wallS rj).getObjVal? "model" =
      .ok (match t.model with | some s => Json.str s | none => Json.null) :=
  event_ours_get base r t wallS rj
    [("outcome", _), ("kind", _), ("sha", _), ("landedSha", _), ("orchestrated", _),
     ("spentPico", _), ("spentExact", _), ("rounds", _), ("calls", _), ("promptTokens", _), ("cachedTokens", _),
     ("completionTokens", _), ("reasoningTokens", _), ("routeClass", _), ("routeReasoning", _)]
    [("wallS", _)]
    rfl (fun p hp => by simp at hp; rcases hp with rfl; simp) (by decide) (by decide)

/-- **Unreported telemetry is `null`, never 0 or false**: when `Telemetry` leaves `completionTokens`, `reasoningTokens`, and `spentExact` as `none`, `event` writes `Json.null` for each. -/
theorem event_unreported_null (base : Json) (r : Report) (t : Telemetry) (wallS : Nat) (rj : Option Json)
    (hc : t.completionTokens = none) (hr : t.reasoningTokens = none) (he : t.spentExact = none) :
    (event base r t wallS rj).getObjVal? "completionTokens" = .ok Json.null ∧
    (event base r t wallS rj).getObjVal? "reasoningTokens" = .ok Json.null ∧
    (event base r t wallS rj).getObjVal? "spentExact" = .ok Json.null := by
  simp [event_completionTokens, event_reasoningTokens, event_spentExact, hc, hr, he]

/-- **Reported telemetry is carried**: when `completionTokens`, `reasoningTokens`, and `spentExact` are `some`, `event` writes their values. -/
theorem event_reported_exact (base : Json) (r : Report) (t : Telemetry) (wallS : Nat) (rj : Option Json)
    (c rtok : Nat) (ex : Bool)
    (hc : t.completionTokens = some c) (hr : t.reasoningTokens = some rtok) (he : t.spentExact = some ex) :
    (event base r t wallS rj).getObjVal? "completionTokens" = .ok (c : Json) ∧
    (event base r t wallS rj).getObjVal? "reasoningTokens" = .ok (rtok : Json) ∧
    (event base r t wallS rj).getObjVal? "spentExact" = .ok (Json.bool ex) := by
  simp [event_completionTokens, event_reasoningTokens, event_spentExact, hc, hr, he]; exact ⟨rfl, rfl⟩

/-- **Unreported route is `null`**: when `Telemetry` leaves `routeClass`, `routeReasoning`, and `model` as `none`, `event` writes `Json.null` for each. -/
theorem event_route_unreported_null (base : Json) (r : Report) (t : Telemetry) (wallS : Nat) (rj : Option Json)
    (hc : t.routeClass = none) (hr : t.routeReasoning = none) (hm : t.model = none) :
    (event base r t wallS rj).getObjVal? "routeClass" = .ok Json.null ∧
    (event base r t wallS rj).getObjVal? "routeReasoning" = .ok Json.null ∧
    (event base r t wallS rj).getObjVal? "model" = .ok Json.null := by
  simp [event_routeClass, event_routeReasoning, event_model, hc, hr, hm]

/-- **Reported route is carried**: when `routeClass`, `routeReasoning`, and `model` are `some`, `event` writes their values. -/
theorem event_route_reported_exact (base : Json) (r : Report) (t : Telemetry) (wallS : Nat) (rj : Option Json)
    (cls reas mod : String)
    (hc : t.routeClass = some cls) (hr : t.routeReasoning = some reas) (hm : t.model = some mod) :
    (event base r t wallS rj).getObjVal? "routeClass" = .ok (Json.str cls) ∧
    (event base r t wallS rj).getObjVal? "routeReasoning" = .ok (Json.str reas) ∧
    (event base r t wallS rj).getObjVal? "model" = .ok (Json.str mod) := by
  simp [event_routeClass, event_routeReasoning, event_model, hc, hr, hm]

/-- Non-vacuity: unreported fields produce `Json.null`, and reported fields carry their exact values. -/
example :
    let e := event (.obj ∅) ⟨.done [], some "abc1234"⟩ {} 5
    e.getObjVal? "completionTokens" = .ok Json.null ∧
    e.getObjVal? "reasoningTokens" = .ok Json.null ∧
    e.getObjVal? "spentExact" = .ok Json.null :=
  event_unreported_null (.obj ∅) ⟨.done [], some "abc1234"⟩ {} 5 none rfl rfl rfl

example :
    let t : Telemetry := { completionTokens := some 120, reasoningTokens := some 40, spentExact := some true }
    let e := event (.obj ∅) ⟨.done [], some "abc1234"⟩ t 5
    e.getObjVal? "completionTokens" = .ok (120 : Json) ∧
    e.getObjVal? "reasoningTokens" = .ok (40 : Json) ∧
    e.getObjVal? "spentExact" = .ok (Json.bool true) :=
  event_reported_exact (.obj ∅) ⟨.done [], some "abc1234"⟩ _ 5 none 120 40 true rfl rfl rfl

example :
    let e := event (.obj ∅) ⟨.done [], some "abc1234"⟩ {} 5
    e.getObjVal? "routeClass" = .ok Json.null ∧
    e.getObjVal? "routeReasoning" = .ok Json.null ∧
    e.getObjVal? "model" = .ok Json.null :=
  event_route_unreported_null (.obj ∅) ⟨.done [], some "abc1234"⟩ {} 5 none rfl rfl rfl

example :
    let t : Telemetry := { routeClass := some "fast", routeReasoning := some "low", model := some "m1" }
    let e := event (.obj ∅) ⟨.done [], some "abc1234"⟩ t 5
    e.getObjVal? "routeClass" = .ok (Json.str "fast") ∧
    e.getObjVal? "routeReasoning" = .ok (Json.str "low") ∧
    e.getObjVal? "model" = .ok (Json.str "m1") :=
  event_route_reported_exact (.obj ∅) ⟨.done [], some "abc1234"⟩ _ 5 none "fast" "low" "m1" rfl rfl rfl

end LungSpec.PoolEvent
