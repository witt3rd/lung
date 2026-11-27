import LeanJson.Compat
import LungSpec.JsonBridge
import LungSpec.WorkSetup
import LungSpec.WorkSteps
import LungSpec.Actor
import LungSpec.JsonRead
import LungSpec.Outcome
/-! # RunFailedCause: the typed cause of every `blocked/runFailed`, recorded in the outcome

Study `docs/studies/runfailed-2026-11` (sections 2, 3, 6): 41 outcomes in a week ended `blocked/runFailed`, median 2 seconds, and the outcome said only `runFailed`: the cause was lost on the way to it (it
was in the reason's prose). This module is the closed type that names it, the object that carries it, a FAIL-CLOSED decoder, and the proofs.

* `RunFailedCause`: one constructor per producer's cause, with its typed fields (the setup step and its exit code, the lease lapse with its delivery count and last holder, the agent's `FailureKind`, the commit's
  exit code, the supervisor's two no-report ends) and `unrecorded` for a row written before the field existed. Nothing here is read from words: the fields are the machine's own exit codes, counts and typed kinds.
* `Recorded`: the cause and `retryOf` (the id of the item this one resubmits, producer P6), the object `{"cause": NAME, ...fields, "holder": ..., "retryOf": ...}` that rides in the outcome's body under the key `cause`.
* The outcome's own `kind` stays `runFailed`, so every reader of the kind is untouched: the field is ADDITIVE (`decodeRaw_withCause`), and a body without it reads as `unrecorded` (`ofBody_absent`).
* Proved: `ofJson_toJson` (the round trip), `ofJson_unknown` (an unknown cause name is refused: fail closed), `ofBody_absent`, `ofBody_toJson`, `decodeRaw_withCause`, `withCause_ofBody`, `causeOf_injective` and `causeOf_total` (every producer maps to exactly one constructor, and no producer to `unrecorded`), a witness for each.

Not proved: that the producers call it (wired in `WorkOutcome.poolEndCause`, `PoolEvent.event`, `pool/sql/lung.sql`'s `reap` and `Requeue.sends`); that `Json.compress`/`Json.parse` are inverse on text (the toolchain). -/
open LeanJson.Compat

namespace LungSpec.RunFailedCause
open LungSpec WorkSetup

/-! ## The alphabet -/

/-- The words of the setup steps (one to one: `stepName_ofName`). -/
def stepName : Step → String
  | .project => "project" | .tool => "tool" | .cache => "cache" | .repo => "repo" | .worktree => "worktree" | .hook => "hook" | .prep => "prep" | .build => "build"

def Step.ofName (n : String) : Option Step := WorkSetup.order.find? (stepName · == n)

theorem stepName_ofName (s : Step) : Step.ofName (stepName s) = some s := by cases s <;> decide

/-- The failure kinds, the closed list (`FailureKind` has sixteen constructors). -/
def failureAll : List FailureKind :=
  [.contentPolicy, .refusal, .auth, .forbidden, .overflow, .quota, .config, .provider, .doomLoop, .interrupted, .budgetExhausted, .oversized, .notAccepting, .queueFull, .providerStall, .off]

def failureOfName (n : String) : Option FailureKind := failureAll.find? (Outcome.failureName · == n)

theorem failureAll_complete (k : FailureKind) : k ∈ failureAll := by cases k <;> simp [failureAll]

theorem failureOfName_name (k : FailureKind) : failureOfName (Outcome.failureName k) = some k := by cases k <;> decide

/-! ## The type -/

/-- **Why a run ended `blocked/runFailed`**: closed, one constructor per producer's cause. -/
inductive RunFailedCause where
  /-- P1: a setup step of `lung-work` failed with this exit code. -/
  | setupStep (step : Step) (exitCode : Nat)
  /-- P1: the item or the profile gave no plan, or an unusable repository URL. -/
  | badItem
  /-- P3: the queue reaped it: the lease lapsed on every delivery (`deliveries`), the last holder when one was recorded. -/
  | leaseLapsed (deliveries : Nat) (holder : Option String)
  /-- P4: the run failed with this typed `FailureKind`. -/
  | agentFailed (kind : FailureKind)
  /-- P5: the commit failed with git's exit code. -/
  | commitFailed (exitCode : Nat)
  /-- The supervisor saw the worker leave with no report, with this exit code. -/
  | workerLeftNoReport (exitCode : Nat)
  /-- The orchestrator wrote no report line, with this exit code. -/
  | orchestratorNoReport (exitCode : Nat)
  /-- A row written before the field existed. -/
  | unrecorded
  deriving DecidableEq, Repr

/-- The cause and what it resubmits: `retryOf` is the original item's id (P6, `Requeue`). -/
structure Recorded where
  cause : RunFailedCause
  retryOf : Option String := none
  deriving DecidableEq, Repr

/-- The words of the constructors, one each. -/
def RunFailedCause.name : RunFailedCause → String
  | .setupStep .. => "setupStep" | .badItem => "badItem" | .leaseLapsed .. => "leaseLapsed" | .agentFailed _ => "agentFailed" | .commitFailed _ => "commitFailed"
  | .workerLeftNoReport _ => "workerLeftNoReport" | .orchestratorNoReport _ => "orchestratorNoReport" | .unrecorded => "unrecorded"

def names : List String := ["setupStep", "badItem", "leaseLapsed", "agentFailed", "commitFailed", "workerLeftNoReport", "orchestratorNoReport", "unrecorded"]

theorem name_mem (c : RunFailedCause) : c.name ∈ names := by cases c <;> simp [RunFailedCause.name, names]

def optJ : Option String → Json
  | some s => Json.str s
  | none => Json.null

/-- The members of the cause's own object (a missing holder is `null`, never absent). -/
def RunFailedCause.fields : RunFailedCause → List (String × Json)
  | .setupStep s e => [("cause", Json.str "setupStep"), ("step", Json.str (stepName s)), ("exit", (e : Json))]
  | .badItem => [("cause", Json.str "badItem")]
  | .leaseLapsed d h => [("cause", Json.str "leaseLapsed"), ("deliveries", (d : Json)), ("holder", optJ h)]
  | .agentFailed k => [("cause", Json.str "agentFailed"), ("failure", Json.str (Outcome.failureName k))]
  | .commitFailed e => [("cause", Json.str "commitFailed"), ("exit", (e : Json))]
  | .workerLeftNoReport e => [("cause", Json.str "workerLeftNoReport"), ("exit", (e : Json))]
  | .orchestratorNoReport e => [("cause", Json.str "orchestratorNoReport"), ("exit", (e : Json))]
  | .unrecorded => [("cause", Json.str "unrecorded")]

def Recorded.fields (r : Recorded) : List (String × Json) := r.cause.fields ++ [("retryOf", optJ r.retryOf)]

def Recorded.toJson (r : Recorded) : Json := Json.mkObj r.fields

/-! ## The fail-closed decoder -/

def jstrO (j : Json) (k : String) : Option String := (j.getObjVal? k).toOption.bind (·.getStr?.toOption)
def jnatO (j : Json) (k : String) : Option Nat := (j.getObjVal? k).toOption.bind (·.getNat?.toOption)

/-- An optional string member: absent or `null` is none, a string is itself, anything else is no reading. -/
def optStr (j : Json) (k : String) : Option (Option String) :=
  match j.getObjVal? k with
  | .error _ => some none
  | .ok .null => some none
  | .ok (.str s) => some (some s)
  | .ok _ => none

/-- The cause of a name, with its fields: a name outside `names`, or a field that does not read, is no cause. -/
def ofCore (j : Json) (n : String) : Option RunFailedCause :=
  if n = "setupStep" then (jstrO j "step").bind fun s => (Step.ofName s).bind fun st => (jnatO j "exit").map fun e => .setupStep st e
  else if n = "badItem" then some .badItem
  else if n = "leaseLapsed" then (jnatO j "deliveries").bind fun d => (optStr j "holder").map fun h => .leaseLapsed d h
  else if n = "agentFailed" then (jstrO j "failure").bind fun f => (failureOfName f).map .agentFailed
  else if n = "commitFailed" then (jnatO j "exit").map .commitFailed
  else if n = "workerLeftNoReport" then (jnatO j "exit").map .workerLeftNoReport
  else if n = "orchestratorNoReport" then (jnatO j "exit").map .orchestratorNoReport
  else if n = "unrecorded" then some .unrecorded
  else none

/-- **The cause object's reader**: fail closed, an unknown name, a missing or mistyped field is `none`. -/
def Recorded.ofJson (j : Json) : Option Recorded :=
  (jstrO j "cause").bind fun n => (ofCore j n).bind fun c => (optStr j "retryOf").map fun ro => { cause := c, retryOf := ro }

/-- **The cause of an outcome's body**: the `cause` member when there is one (fail closed), `unrecorded` when the body has none (a row written before the field existed). -/
def ofBody (body : Json) : Option Recorded :=
  match body.getObjVal? "cause" with
  | .error _ => some { cause := .unrecorded }
  | .ok v => Recorded.ofJson v

/-! ## The proofs -/

def RunFailedCause.keys : RunFailedCause → List String
  | .setupStep .. => ["cause", "step", "exit"] | .badItem => ["cause"] | .leaseLapsed .. => ["cause", "deliveries", "holder"] | .agentFailed _ => ["cause", "failure"]
  | .commitFailed _ => ["cause", "exit"] | .workerLeftNoReport _ => ["cause", "exit"] | .orchestratorNoReport _ => ["cause", "exit"] | .unrecorded => ["cause"]

theorem RunFailedCause.keys_eq (c : RunFailedCause) : c.fields.map Prod.fst = c.keys := by cases c <;> rfl

def Recorded.keys (r : Recorded) : List String := r.cause.keys ++ ["retryOf"]

theorem Recorded.keys_nodup (r : Recorded) : r.keys.Nodup := by
  obtain ⟨c, ro⟩ := r
  cases c <;> simp [Recorded.keys, RunFailedCause.keys]

private theorem lookup_insertEntry_ne {α : Type} {k k' : String} {v : α} (hne : k ≠ k') :
    ∀ l : List (String × α), SMap.lookup k (SMap.insertEntry k' v l) = SMap.lookup k l
  | [] => by simp [SMap.insertEntry, SMap.lookup, hne]
  | (k'', v'') :: t => by
    unfold SMap.insertEntry
    split
    · simp [SMap.lookup, hne]
    · split
      · rename_i heq; subst heq; simp [SMap.lookup, hne]
      · by_cases h1 : k = k''
        · subst h1; simp [SMap.lookup]
        · simp [SMap.lookup, h1, lookup_insertEntry_ne hne t]

private theorem mkObj_get_compat (l : List (String × Json)) (ks : List String) (hk : l.map Prod.fst = ks) (hl : ks.Nodup)
    {k : String} {v : Json} (hm : (k, v) ∈ l) : (Json.mkObj l).getObjVal? k = .ok v := by
  have hnd : (l.map Prod.fst).Nodup := hk ▸ hl
  have key : ∀ (m : SMap Json) (rest : List (String × Json)),
      (rest.map Prod.fst).Nodup → (∀ p ∈ rest, p.1 ≠ k) →
      (rest.foldl (fun acc p => acc.insert p.1 p.2) m).get? k = m.get? k := by
    intro m rest
    induction rest generalizing m with
    | nil => intro _ _; rfl
    | cons p t ih =>
      intro hnd' hne
      rw [List.foldl_cons, ih _ (List.nodup_cons.1 hnd').2 (fun q hq => hne q (List.mem_cons_of_mem _ hq))]
      exact lookup_insertEntry_ne (Ne.symm (hne p (List.mem_cons_self ..))) m.entries
  have go : ∀ (m : SMap Json) (rest : List (String × Json)),
      (rest.map Prod.fst).Nodup → (k, v) ∈ rest →
      (rest.foldl (fun acc p => acc.insert p.1 p.2) m).get? k = some v := by
    intro m rest hnd' hm'
    induction rest generalizing m with
    | nil => simp at hm'
    | cons p t ih =>
      rw [List.map_cons, List.nodup_cons] at hnd'
      rcases List.mem_cons.1 hm' with rfl | ht
      · rw [List.foldl_cons, key _ t hnd'.2 (fun q hq hqk => hnd'.1 (List.mem_map.2 ⟨q, hq, hqk⟩))]
        exact SMap.get?_insert m k v
      · exact ih _ hnd'.2 ht
  exact Json.getObjVal?_obj _ k v (go SMap.empty l hnd hm)

theorem Recorded.get {r : Recorded} {k : String} {v : Json} (hm : (k, v) ∈ r.fields) : r.toJson.getObjVal? k = .ok v :=
  mkObj_get_compat r.fields r.keys (by simp [Recorded.fields, Recorded.keys, List.map_append, RunFailedCause.keys_eq]) r.keys_nodup hm

theorem jstrO_of {j : Json} {k s : String} (h : j.getObjVal? k = .ok (Json.str s)) : jstrO j k = some s := by
  simp [jstrO, h, Json.getStr?, Except.toOption, pure, Except.pure]

theorem jnatO_of {j : Json} {k : String} {n : Nat} (h : j.getObjVal? k = .ok (n : Json)) : jnatO j k = some n := by
  simp [jnatO, h, Json.getNat?_nat, Except.toOption]

theorem optStr_of {j : Json} {k : String} {o : Option String} (h : j.getObjVal? k = .ok (optJ o)) : optStr j k = some o := by
  cases o <;> simp [optJ] at h <;> simp [optStr, h]

/-- **The round trip**: the cause object reads back exactly as written, with its `retryOf`. -/
theorem ofJson_toJson (r : Recorded) : Recorded.ofJson r.toJson = some r := by
  obtain ⟨c, ro⟩ := r
  have hr := optStr_of (Recorded.get (r := ⟨c, ro⟩) (k := "retryOf") (v := optJ ro) (by simp [Recorded.fields]))
  cases c with
  | setupStep s e =>
    have h1 := jstrO_of (Recorded.get (r := ⟨.setupStep s e, ro⟩) (k := "cause") (v := Json.str "setupStep") (by simp [Recorded.fields, RunFailedCause.fields]))
    have h2 := jstrO_of (Recorded.get (r := ⟨.setupStep s e, ro⟩) (k := "step") (v := Json.str (stepName s)) (by simp [Recorded.fields, RunFailedCause.fields]))
    have h3 := jnatO_of (Recorded.get (r := ⟨.setupStep s e, ro⟩) (k := "exit") (v := (e : Json)) (by simp [Recorded.fields, RunFailedCause.fields]))
    simp [Recorded.ofJson, ofCore, h1, h2, h3, hr, stepName_ofName]
  | badItem =>
    have h1 := jstrO_of (Recorded.get (r := ⟨.badItem, ro⟩) (k := "cause") (v := Json.str "badItem") (by simp [Recorded.fields, RunFailedCause.fields]))
    simp [Recorded.ofJson, ofCore, h1, hr]
  | leaseLapsed d h =>
    have h1 := jstrO_of (Recorded.get (r := ⟨.leaseLapsed d h, ro⟩) (k := "cause") (v := Json.str "leaseLapsed") (by simp [Recorded.fields, RunFailedCause.fields]))
    have h2 := jnatO_of (Recorded.get (r := ⟨.leaseLapsed d h, ro⟩) (k := "deliveries") (v := (d : Json)) (by simp [Recorded.fields, RunFailedCause.fields]))
    have h3 := optStr_of (Recorded.get (r := ⟨.leaseLapsed d h, ro⟩) (k := "holder") (v := optJ h) (by simp [Recorded.fields, RunFailedCause.fields]))
    simp [Recorded.ofJson, ofCore, h1, h2, h3, hr]
  | agentFailed k =>
    have h1 := jstrO_of (Recorded.get (r := ⟨.agentFailed k, ro⟩) (k := "cause") (v := Json.str "agentFailed") (by simp [Recorded.fields, RunFailedCause.fields]))
    have h2 := jstrO_of (Recorded.get (r := ⟨.agentFailed k, ro⟩) (k := "failure") (v := Json.str (Outcome.failureName k)) (by simp [Recorded.fields, RunFailedCause.fields]))
    simp [Recorded.ofJson, ofCore, h1, h2, hr, failureOfName_name]
  | commitFailed e =>
    have h1 := jstrO_of (Recorded.get (r := ⟨.commitFailed e, ro⟩) (k := "cause") (v := Json.str "commitFailed") (by simp [Recorded.fields, RunFailedCause.fields]))
    have h2 := jnatO_of (Recorded.get (r := ⟨.commitFailed e, ro⟩) (k := "exit") (v := (e : Json)) (by simp [Recorded.fields, RunFailedCause.fields]))
    simp [Recorded.ofJson, ofCore, h1, h2, hr]
  | workerLeftNoReport e =>
    have h1 := jstrO_of (Recorded.get (r := ⟨.workerLeftNoReport e, ro⟩) (k := "cause") (v := Json.str "workerLeftNoReport") (by simp [Recorded.fields, RunFailedCause.fields]))
    have h2 := jnatO_of (Recorded.get (r := ⟨.workerLeftNoReport e, ro⟩) (k := "exit") (v := (e : Json)) (by simp [Recorded.fields, RunFailedCause.fields]))
    simp [Recorded.ofJson, ofCore, h1, h2, hr]
  | orchestratorNoReport e =>
    have h1 := jstrO_of (Recorded.get (r := ⟨.orchestratorNoReport e, ro⟩) (k := "cause") (v := Json.str "orchestratorNoReport") (by simp [Recorded.fields, RunFailedCause.fields]))
    have h2 := jnatO_of (Recorded.get (r := ⟨.orchestratorNoReport e, ro⟩) (k := "exit") (v := (e : Json)) (by simp [Recorded.fields, RunFailedCause.fields]))
    simp [Recorded.ofJson, ofCore, h1, h2, hr]
  | unrecorded =>
    have h1 := jstrO_of (Recorded.get (r := ⟨.unrecorded, ro⟩) (k := "cause") (v := Json.str "unrecorded") (by simp [Recorded.fields, RunFailedCause.fields]))
    simp [Recorded.ofJson, ofCore, h1, hr]

/-- **Fail closed**: an object whose `cause` name is none of the eight is no cause (never a default). -/
theorem ofJson_unknown {j : Json} {n : String} (h : jstrO j "cause" = some n) (hn : n ∉ names) : Recorded.ofJson j = none := by
  have : ofCore j n = none := by
    simp only [names, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
    obtain ⟨a, b, c, d, e, f, g, i⟩ := hn
    simp [ofCore, a, b, c, d, e, f, g, i]
  simp [Recorded.ofJson, h, this]

/-- A known name whose field is missing is no cause either (here the step of a `setupStep`). -/
theorem ofJson_missing_step {j : Json} (h : jstrO j "cause" = some "setupStep") (hs : jstrO j "step" = none) : Recorded.ofJson j = none := by
  simp [Recorded.ofJson, h, ofCore, hs]

/-- **A body without the field reads as `unrecorded`** (additive: the old rows are classified, as unknown, by one total function). -/
theorem ofBody_absent {body : Json} {e : String} (h : body.getObjVal? "cause" = .error e) : ofBody body = some { cause := .unrecorded } := by
  simp [ofBody, h]

/-- A body that carries a cause object reads as it. -/
theorem ofBody_of {body : Json} {r : Recorded} (h : body.getObjVal? "cause" = .ok r.toJson) : ofBody body = some r := by
  simp [ofBody, h, ofJson_toJson]

/-! ## The outcome carries it, and every old reader reads the outcome as before -/

/-- The outcome's object with the cause beside its members. -/
def withCause (o : VbmWork.Outcome) (r : Recorded) : Json :=
  Json.mkObj (o.fields.map (fun p => (p.1, JsonBridge.ofLean p.2)) ++ [("cause", r.toJson)])

theorem withCause_keys_nodup (o : VbmWork.Outcome) : (o.keys ++ ["cause"]).Nodup := by
  have := o.keys_nodup
  cases o <;> simp [VbmWork.Outcome.keys]

theorem withCause_get_cause (o : VbmWork.Outcome) (r : Recorded) : (withCause o r).getObjVal? "cause" = .ok r.toJson :=
  mkObj_get_compat (o.fields.map (fun p => (p.1, JsonBridge.ofLean p.2)) ++ [("cause", r.toJson)]) (o.keys ++ ["cause"])
    (by simp [List.map_append, List.map_map]; cases o <;> rfl) (withCause_keys_nodup o) (by simp)

/-- Every member of the outcome's own object is found in the object with the cause beside it. -/
theorem withCause_get (o : VbmWork.Outcome) (r : Recorded) {k : String} {v : Lean.Json} (hm : (k, v) ∈ o.fields) :
    (withCause o r).getObjVal? k = .ok (JsonBridge.ofLean v) :=
  mkObj_get_compat (o.fields.map (fun p => (p.1, JsonBridge.ofLean p.2)) ++ [("cause", r.toJson)]) (o.keys ++ ["cause"])
    (by simp [List.map_append, List.map_map]; cases o <;> rfl) (withCause_keys_nodup o)
    (List.mem_append_left _ (List.mem_map.2 ⟨(k, v), hm, rfl⟩))

private theorem toLeanArr_ofLeanArr (l : List Lean.Json) (h : ∀ x ∈ l, JsonBridge.toLean (JsonBridge.ofLean x) = x) :
    (JsonBridge.toLeanArr (JsonBridge.ofLeanArr l).toList).toList = l := by
  induction l with
  | nil => rw [JsonBridge.ofLeanArr.eq_def, JsonBridge.toLeanArr.eq_def]
  | cons x xs ih =>
    rw [JsonBridge.ofLeanArr.eq_def]
    simp only [Array.toList_append, List.singleton_append]
    rw [JsonBridge.toLeanArr.eq_def]
    simp only [Array.toList_append, List.singleton_append]
    rw [h x (List.mem_cons_self ..), ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

private theorem toLean_ofLean_strArr (as : List String) :
    JsonBridge.toLean (JsonBridge.ofLean (Lean.Json.arr (as.map Lean.Json.str).toArray)) = Lean.Json.arr (as.map Lean.Json.str).toArray := by
  have h1 : JsonBridge.ofLean (Lean.Json.arr (as.map Lean.Json.str).toArray) = Json.arr (JsonBridge.ofLeanArr (as.map Lean.Json.str)) := by
    rw [JsonBridge.ofLean.eq_def]
  have h2 : JsonBridge.toLean (Json.arr (JsonBridge.ofLeanArr (as.map Lean.Json.str))) =
      Lean.Json.arr (JsonBridge.toLeanArr (JsonBridge.ofLeanArr (as.map Lean.Json.str)).toList) := by
    rw [JsonBridge.toLean.eq_def]
  rw [h1, h2]
  congr 1
  apply Array.ext'
  simpa using toLeanArr_ofLeanArr (as.map Lean.Json.str) (fun x hx => by
    obtain ⟨s, _, rfl⟩ := List.mem_map.1 hx
    rw [JsonBridge.ofLean.eq_def, JsonBridge.toLean.eq_def])

private theorem toLean_ofLean_cit_get {e : VbmWork.Citation} {k : String} {v : Lean.Json}
    (hm : (k, v) ∈ [("call", Lean.Json.str e.call), ("span", Lean.Json.str e.span)])
    (hv : JsonBridge.toLean (JsonBridge.ofLean v) = v) :
    (JsonBridge.toLean (JsonBridge.ofLean (VbmWork.Citation.toJson e))).getObjVal? k = .ok v := by
  have hdist : [("call", Lean.Json.str e.call), ("span", Lean.Json.str e.span)].Pairwise (fun a b => ¬ compare a.1 b.1 = .eq) := by
    simp only [List.pairwise_cons, List.mem_singleton, forall_eq, List.Pairwise.nil, and_true]
    decide
  exact (JsonBridge.toLean_ofLean_mkObj_get _ k v hdist hm).trans (by rw [hv])

private theorem evidenceOf_toLean_ofLean_evJson (ev : List VbmWork.Citation)
    {j : Lean.Json} (hget : j.getObjVal? "evidence" = .ok (JsonBridge.toLean (JsonBridge.ofLean (LungSpec.Outcome.evJson ev)))) :
    LungSpec.Outcome.evidenceOf j = some ev := by
  have h1 : JsonBridge.ofLean (LungSpec.Outcome.evJson ev) = Json.arr (JsonBridge.ofLeanArr (ev.map VbmWork.Citation.toJson)) := by
    unfold LungSpec.Outcome.evJson
    rw [JsonBridge.ofLean.eq_def]
  have h2 : JsonBridge.toLean (Json.arr (JsonBridge.ofLeanArr (ev.map VbmWork.Citation.toJson))) =
      Lean.Json.arr (JsonBridge.toLeanArr (JsonBridge.ofLeanArr (ev.map VbmWork.Citation.toJson)).toList) := by
    rw [JsonBridge.toLean.eq_def]
  unfold LungSpec.Outcome.evidenceOf
  rw [hget, h1, h2]
  simp only [Lean.Json.getArr?, pure, Except.pure, Except.toOption]
  change (JsonBridge.toLeanArr (JsonBridge.ofLeanArr (ev.map VbmWork.Citation.toJson)).toList).toList.mapM LungSpec.Outcome.Evidence.ofJson = some ev
  clear hget h1 h2 j
  induction ev with
  | nil => rw [List.map_nil, JsonBridge.ofLeanArr.eq_def]; simp [JsonBridge.toLeanArr.eq_def]
  | cons e es ih =>
    rw [List.map_cons, JsonBridge.ofLeanArr.eq_def]
    simp only [Array.toList_append, List.singleton_append]
    rw [JsonBridge.toLeanArr.eq_def]
    simp only [Array.toList_append, List.singleton_append, List.mapM_cons]
    have hc : (JsonBridge.toLean (JsonBridge.ofLean (VbmWork.Citation.toJson e))).getObjVal? "call" = .ok (Lean.Json.str e.call) :=
      toLean_ofLean_cit_get (by simp) (by rw [JsonBridge.ofLean.eq_def, JsonBridge.toLean.eq_def])
    have hs : (JsonBridge.toLean (JsonBridge.ofLean (VbmWork.Citation.toJson e))).getObjVal? "span" = .ok (Lean.Json.str e.span) :=
      toLean_ofLean_cit_get (by simp) (by rw [JsonBridge.ofLean.eq_def, JsonBridge.toLean.eq_def])
    have hev1 : LungSpec.Outcome.Evidence.ofJson (JsonBridge.toLean (JsonBridge.ofLean (VbmWork.Citation.toJson e))) = some e := by
      simp [LungSpec.Outcome.Evidence.ofJson, LungSpec.Outcome.getS_of hc, LungSpec.Outcome.getS_of hs, pure]
    rw [hev1, ih]
    rfl

/-- **Additive: an outcome with the `cause` member decodes to the outcome that was written** (the reader of the kind, the tag and the fields ignores the extra member). -/
theorem decodeRaw_withCause (o : VbmWork.Outcome) (r : Recorded) : LungSpec.Outcome.decodeRaw (JsonBridge.toLean (withCause o r)) = some o := by
  have hg : ∀ {k : String} {v : Lean.Json}, (k, v) ∈ o.fields →
      (JsonBridge.toLean (withCause o r)).getObjVal? k = .ok (JsonBridge.toLean (JsonBridge.ofLean v)) := by
    intro k v hm
    let entries := o.fields.map (fun p => (p.1, JsonBridge.ofLean p.2)) ++ [("cause", r.toJson)]
    have hw : (Json.obj (SMap.ofList entries)).getObjVal? k = .ok (JsonBridge.ofLean v) :=
      withCause_get o r hm
    simp only [Json.getObjVal?] at hw
    split at hw
    · rename_i v' hv'
      injection hw with heqv; subst heqv
      exact JsonBridge.toLean_getObjVal?_of_wf (SMap.ofList entries) (SMap.wf_ofList _) k (JsonBridge.ofLean v) hv'
    · simp at hw
  have hev : LungSpec.Outcome.evidenceOf (JsonBridge.toLean (withCause o r)) = some o.evidence :=
    evidenceOf_toLean_ofLean_evJson o.evidence (hg (by cases o <;> simp [VbmWork.Outcome.fields, VbmWork.Outcome.evidence, VbmWork.Outcome.citations]))
  cases o with
  | done ev =>
    have ho := LungSpec.Outcome.getS_of (by simpa [JsonBridge.ofLean, JsonBridge.toLean] using hg (k := "outcome") (v := Lean.Json.str "done") (by simp [VbmWork.Outcome.fields]))
    rw [LungSpec.Outcome.decodeRaw_of (t := VbmWork.Tag.done) hev ho]; rfl
  | doneWithAssumptions as ev =>
    have ho := LungSpec.Outcome.getS_of (by simpa [JsonBridge.ofLean, JsonBridge.toLean] using hg (k := "outcome") (v := Lean.Json.str "done_with_assumptions") (by simp [VbmWork.Outcome.fields]))
    have ha := LungSpec.Outcome.getL_of (by simpa [toLean_ofLean_strArr] using hg (k := "assumptions") (v := Lean.Json.arr (as.map Lean.Json.str).toArray) (by simp [VbmWork.Outcome.fields]))
    rw [LungSpec.Outcome.decodeRaw_of (t := VbmWork.Tag.doneWithAssumptions) hev ho]
    simp only [LungSpec.Outcome.decodeBody, ha, Option.bind_some, LungSpec.Outcome.strs_roundtrip, Option.map_some]
    rfl
  | blocked k rs ev =>
    have ho := LungSpec.Outcome.getS_of (by simpa [JsonBridge.ofLean, JsonBridge.toLean] using hg (k := "outcome") (v := Lean.Json.str "blocked") (by simp [VbmWork.Outcome.fields]))
    have hk := LungSpec.Outcome.getS_of (by simpa [JsonBridge.ofLean, JsonBridge.toLean] using hg (k := "kind") (v := Lean.Json.str k.name) (by simp [VbmWork.Outcome.fields]))
    have hr := LungSpec.Outcome.getS_of (by simpa [JsonBridge.ofLean, JsonBridge.toLean] using hg (k := "reason") (v := Lean.Json.str rs) (by simp [VbmWork.Outcome.fields]))
    rw [LungSpec.Outcome.decodeRaw_of (t := VbmWork.Tag.blocked) hev ho]
    simp only [LungSpec.Outcome.decodeBody, hk, hr, Option.bind_some, VbmWork.Kind.ofName_name, Option.map_some]
    rfl
  | needsClarification q d ev =>
    have ho := LungSpec.Outcome.getS_of (by simpa [JsonBridge.ofLean, JsonBridge.toLean] using hg (k := "outcome") (v := Lean.Json.str "needs_clarification") (by simp [VbmWork.Outcome.fields]))
    have hq := LungSpec.Outcome.getS_of (by simpa [JsonBridge.ofLean, JsonBridge.toLean] using hg (k := "question") (v := Lean.Json.str q) (by simp [VbmWork.Outcome.fields]))
    have hd := LungSpec.Outcome.getS_of (by simpa [JsonBridge.ofLean, JsonBridge.toLean] using hg (k := "default") (v := Lean.Json.str d) (by simp [VbmWork.Outcome.fields]))
    rw [LungSpec.Outcome.decodeRaw_of (t := VbmWork.Tag.needsClarification) hev ho]
    simp only [LungSpec.Outcome.decodeBody, hq, hd, Option.bind_some, Option.map_some]
    rfl

/-- **The cause is read back from the outcome that carries it.** -/
theorem withCause_ofBody (o : VbmWork.Outcome) (r : Recorded) : ofBody (withCause o r) = some r := ofBody_of (withCause_get_cause o r)

/-! ## The producers: each maps to exactly one constructor -/

/-- The producers of section 2 of the study that write a typed cause, with the typed facts each holds. -/
inductive Producer where
  | setupFailed (step : Step) (exitCode : Nat)
  | noPlan
  | leaseReaped (deliveries : Nat) (holder : Option String)
  | modelFailed (kind : FailureKind)
  | commitRefused (exitCode : Nat)
  | workerGone (exitCode : Nat)
  | orchestratorSilent (exitCode : Nat)
  deriving DecidableEq, Repr

/-- **Total**: the cause each producer records. -/
def causeOf : Producer → RunFailedCause
  | .setupFailed s e => .setupStep s e
  | .noPlan => .badItem
  | .leaseReaped d h => .leaseLapsed d h
  | .modelFailed k => .agentFailed k
  | .commitRefused e => .commitFailed e
  | .workerGone e => .workerLeftNoReport e
  | .orchestratorSilent e => .orchestratorNoReport e

/-- **Exactly one constructor, and a different one for a different fact**: the map is injective. -/
theorem causeOf_injective {a b : Producer} (h : causeOf a = causeOf b) : a = b := by
  cases a <;> cases b <;> simp_all [causeOf]

/-- **No producer is `unrecorded`**: that constructor is only for rows that predate the field. -/
theorem causeOf_recorded (p : Producer) : causeOf p ≠ .unrecorded := by cases p <;> simp [causeOf]

/-- Every constructor but `unrecorded` is some producer's. -/
theorem causeOf_surjective (c : RunFailedCause) (hc : c ≠ .unrecorded) : ∃ p, causeOf p = c := by
  cases c with
  | setupStep s e => exact ⟨.setupFailed s e, rfl⟩
  | badItem => exact ⟨.noPlan, rfl⟩
  | leaseLapsed d hd => exact ⟨.leaseReaped d hd, rfl⟩
  | agentFailed k => exact ⟨.modelFailed k, rfl⟩
  | commitFailed e => exact ⟨.commitRefused e, rfl⟩
  | workerLeftNoReport e => exact ⟨.workerGone e, rfl⟩
  | orchestratorNoReport e => exact ⟨.orchestratorSilent e, rfl⟩
  | unrecorded => exact absurd rfl hc

/-! ## Witnesses: each hypothesis can hold, each producer has its cause -/

example : causeOf (.setupFailed .worktree 128) = .setupStep .worktree 128 := rfl
example : causeOf .noPlan = .badItem := rfl
example : causeOf (.leaseReaped 2 (some "h1")) = .leaseLapsed 2 (some "h1") := rfl
example : causeOf (.modelFailed .refusal) = .agentFailed .refusal := rfl
example : causeOf (.commitRefused 1) = .commitFailed 1 := rfl
example : causeOf (.workerGone 137) = .workerLeftNoReport 137 := rfl
example : causeOf (.orchestratorSilent 2) = .orchestratorNoReport 2 := rfl
/-- The reader refuses a name outside the table (the hypothesis of `ofJson_unknown` is met). -/
example : Recorded.ofJson (Json.mkObj [("cause", Json.str "flood")]) = none := by decide
/-- A body with no `cause` member reads as `unrecorded` (the hypothesis of `ofBody_absent` is met). -/
example : ofBody (Json.mkObj [("outcome", Json.str "blocked")]) = some { cause := .unrecorded } := by decide
/-- The round trip on a concrete cause, through the text. -/
example : Recorded.ofJson (Recorded.toJson ⟨.leaseLapsed 2 (some "h1"), some "a"⟩) = some ⟨.leaseLapsed 2 (some "h1"), some "a"⟩ := ofJson_toJson _

/-! ## P1 and P6: what the worker's pool end records -/

/-- **The cause of a setup step's gate**: the step that failed and its exit code, exactly when the gate ends the item (`WorkSteps.gate`); nothing when the run goes on. -/
def gateCause (s : Step) (code : Nat) : Option RunFailedCause := (WorkSteps.gate s code).map fun _ => .setupStep s code

/-- **What a gate that ends the item says**: its kind and its cause (the step and the exit code), nothing when the run goes on. -/
def gateEnd (s : Step) (code : Nat) : Option (String × RunFailedCause) := (WorkSteps.gate s code).map fun k => (k, .setupStep s code)

theorem gateEnd_kind (s : Step) (code : Nat) : (gateEnd s code).map Prod.fst = WorkSteps.gate s code := by
  unfold gateEnd; cases WorkSteps.gate s code <;> rfl

theorem gateEnd_cause {s : Step} {code : Nat} {p : String × RunFailedCause} (h : gateEnd s code = some p) : p.2 = .setupStep s code := by
  unfold gateEnd at h; cases hg : WorkSteps.gate s code with
  | none => simp [hg] at h
  | some k => simp only [hg, Option.map_some, Option.some.injEq] at h; subst h; rfl

example : gateEnd .prep 1 = some ("prepFailed", .setupStep .prep 1) := by decide
example : gateEnd .prep 0 = none := by decide

/-- **The unusable repository URL ends the item as a clone that failed** (the cache step's refusal, exit 2), and **an item with no plan** is `badItem`. -/
def urlRefused : RunFailedCause := .setupStep .cache 2
def noPlan : RunFailedCause := .badItem

/-- **A gate that ends the item records its step and its exit code verbatim.** -/
theorem gateCause_of_gate {s : Step} {code : Nat} {k : String} (h : WorkSteps.gate s code = some k) : gateCause s code = some (.setupStep s code) := by
  simp [gateCause, h]

/-- **A step that goes on records nothing** (a success is no cause). -/
theorem gateCause_zero (s : Step) : gateCause s 0 = none := by simp [gateCause, WorkSteps.gate_zero]

/-- The linking witness to the proved gates: a failing worktree step (exit 128) and a failing prep (exit 1) end the item and record themselves; the hook never ends it. -/
example : gateCause .worktree 128 = some (.setupStep .worktree 128) ∧ gateCause .prep 1 = some (.setupStep .prep 1) ∧ gateCause .hook 1 = none := by decide

/-- **The item a retry resubmits** (P6): the `retryOf` member of the item's body, as `Requeue.stampRetry` writes it; none when the item has none or it is not a string. -/
def itemRetryOf (item : Json) : Option String := jstrO item "retryOf"

/-- **What the pool's end records**: the cause, and the item's own `retryOf`. -/
def recordFor (item : Json) (c : RunFailedCause) : Recorded := { cause := c, retryOf := itemRetryOf item }

theorem recordFor_cause (item : Json) (c : RunFailedCause) : (recordFor item c).cause = c := rfl

example : itemRetryOf (Json.mkObj [("retryOf", Json.str "a"), ("id", Json.str "a-retry")]) = some "a" := by decide
example : itemRetryOf (Json.mkObj [("id", Json.str "a")]) = none := by decide

/-! ## P6: the resubmission writes `retryOf` -/

/-- **A resubmitted body, stamped**: an object body gains `retryOf` = the original item's id (any `retryOf` it had is replaced); anything else is carried as it is. -/
def stamp (orig : String) (j : Json) : Json :=
  match j with
  | .obj kvs => .obj (kvs.insert "retryOf" (Json.str orig))
  | j => j

/-- The original body's text, stamped: a text that does not parse as JSON is carried whole (`Requeue.readBody` only gives objects, so it does not arise there). -/
def stampRetry (orig body : String) : String :=
  match Json.parse body with
  | .ok j => (stamp orig j).compress
  | .error _ => body

/-- **The stamp is read back**: an object (a well-formed map, as the parser makes) carries `retryOf` = the original id after stamping, so `itemRetryOf` of the resubmitted item is the original item. -/
theorem stamp_get (orig : String) (kvs : SMap Json) (_wf : kvs.WF) : (stamp orig (.obj kvs)).getObjVal? "retryOf" = .ok (Json.str orig) :=
  Json.getObjVal?_obj _ _ _ (SMap.get?_insert kvs "retryOf" (Json.str orig))

/-- Non-vacuity of `stamp_get`'s hypothesis: an object with a member, built by `insert` into the empty map, is well formed. -/
example : ((SMap.empty : SMap Json).insert "p" (Json.num 1)).WF := SMap.wf_insert SMap.wf_empty "p" (Json.num 1)

/-- **A body that is not an object is carried as it is.** -/
theorem stamp_other (orig : String) (j : Json) (h : ∀ kvs, j ≠ .obj kvs) : stamp orig j = j := by
  cases j <;> simp_all [stamp]

example : stamp "a" (Json.num 1) = Json.num 1 := stamp_other _ _ (by intro kvs h; cases h)

/-- A text that does not parse is carried whole. -/
theorem stampRetry_unparsed (orig body : String) (e : String) (h : Json.parse body = .error e) : stampRetry orig body = body := by
  simp [stampRetry, h]

end LungSpec.RunFailedCause
