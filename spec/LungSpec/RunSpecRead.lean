import LeanJson.Compat
import LungSpec.PoolEvent
/-! # RunSpecRead: reading the run spec of `lung-dispatch run` (decision 0042; roadmap section 3, decision 0047)

`lung-dispatch run SPEC.json` takes one typed JSON spec from the supervisor. Until now the CLI (`Lung.DispatchRunCli`) decoded it inline: which fields are required, which refusal a missing or ill-typed one earns, how the worker's
environment object becomes members, and how the worker's own numbers are read. That is decision, so it lives here as pure functions of the JSON, and the CLI only calls it and binds the result to the supervisor's ports.

* **A required field is required.** `read` refuses a spec that lacks one with `Refusal.missing` naming it (`read_missing_worker` for the first read, `readWorker_missing_command` for the worker's own, `req_missing` for the step they
  all share) and a field of the wrong type with the matching typed refusal (`nat_notNat`, `str_notString`, `strs_notList`). `deadlineMs` is the one optional field: absent, or not a whole number, it is no deadline.
* **The worker's environment** is the object's pairs, in the object's order, a string as `some`, `null` as `none` (`envVal_str`, `envVal_null`) and any other value a refusal naming the variable (`envVal_other`).
* **A number or boolean the worker did not report is none, never 0 or false** (`numField_absent`, `numField_notNumber`, `boolField_absent`, `boolField_notBool`, `telemetryOf_none`, `telemetryOf_absent`, `telemetryOf_tokens_exact_absent`); one it did report is carried exactly (`numField_carried`, `boolField_carried`, `telemetryOf_tokens_exact_carried`).
* `Refusal.text` is the one place a refusal becomes the words the CLI prints (and exits 2 with).

Not proved: that `LeanJson.Compat.Json.getObjVal?`/`getNat?` read JSON as the grammar says (the library's own contract), nor the CLI's binding of the result to the supervisor (the suite `Lung.DispatchRunCliCheck` runs it against fake workers). -/
namespace LungSpec.RunSpecRead
open LeanJson.Compat

/-- Why a run spec is refused. -/
inductive Refusal where
  | missing (key : String)
  | notNat (key : String)
  | notString (key : String)
  | notList (key : String)
  | nonString (key : String)
  | envNotObject
  | envValue (key : String)
  deriving DecidableEq, Repr

/-- The words of a refusal, as the CLI prints them. -/
def Refusal.text : Refusal → String
  | .missing k => s!"the run spec has no {k}"
  | .notNat k => s!"the run spec's {k} is not a whole number"
  | .notString k => s!"the run spec's {k} is not a string"
  | .notList k => s!"the run spec's {k} is not a list"
  | .nonString k => s!"the run spec's {k} holds a non-string"
  | .envNotObject => "the worker's env is not an object"
  | .envValue k => s!"the worker's environment variable {k} is neither a string nor null"

/-- A required field of an object. -/
def req (j : Json) (k : String) : Except Refusal Json :=
  match j.getObjVal? k with | .ok v => .ok v | .error _ => .error (.missing k)

/-- A required whole number. -/
def nat (j : Json) (k : String) : Except Refusal Nat := do
  match (← req j k).getNat? with | .ok n => pure n | .error _ => throw (.notNat k)

/-- A required string. -/
def str (j : Json) (k : String) : Except Refusal String := do
  match (← req j k).getStr? with | .ok s => pure s | .error _ => throw (.notString k)

/-- A required list of strings. -/
def strs (j : Json) (k : String) : Except Refusal (Array String) := do
  match (← req j k).getArr? with
  | .ok a => a.mapM fun x => match x.getStr? with | .ok s => pure s | .error _ => throw (.nonString k)
  | .error _ => throw (.notList k)

/-- One member of the worker's environment: a string is set, `null` is unset, anything else is a refusal naming the variable. -/
def envVal (k : String) (v : Json) : Except Refusal (String × Option String) :=
  match v with
  | .str s => pure (k, some s) | .null => pure (k, none) | _ => throw (.envValue k)

/-- The worker's environment: the object's pairs, in order. -/
def envOf (e : Json) : Except Refusal (Array (String × Option String)) :=
  match e.getObj? with
  | .ok o => o.toList.toArray.mapM fun (k, v) => envVal k v
  | .error _ => throw .envNotObject

/-- The optional deadline: absent or not a whole number is none. -/
def deadlineOf (j : Json) : Option Nat :=
  match j.getObjVal? "deadlineMs" with | .ok v => v.getNat?.toOption | .error _ => none

/-- A worker's number: the field when it is a whole number, none when it is absent or of another type. -/
def numField (j : Json) (k : String) : Option Nat :=
  match j.getObjVal? k with | .ok v => v.getNat?.toOption | .error _ => none

/-- A worker's boolean: the field when it is a boolean, none when it is absent or of another type. -/
def boolField (j : Json) (k : String) : Option Bool :=
  match j.getObjVal? k with | .ok v => v.getBool?.toOption | .error _ => none

/-- The worker's own numbers, as it printed them: a field it did not print is none. -/
def telemetryOf (j : Option Json) : LungSpec.PoolEvent.Telemetry :=
  match j with
  | none => {}
  | some j =>
    let rt := LungSpec.PoolEvent.RouteInfo.ofBody j
    { spent := numField j "spent", rounds := numField j "rounds", calls := numField j "calls", promptTokens := numField j "promptTokens",
      cachedTokens := numField j "cachedTokens", completionTokens := numField j "completionTokens",
      reasoningTokens := numField j "reasoningTokens", spentExact := boolField j "spentExact",
      commit := match j.getObjVal? "commit" with | .ok (.str s) => some s | _ => none,
      stages := LungSpec.PoolEvent.Stages.ofBody j,
      routeClass := rt.routeClass, routeReasoning := rt.routeReasoning, model := rt.model }

/-- Step 1: a worker's text reply is not a software landing. A plain code
    completion without a commit still follows `PoolEvent.word` (noChange). -/
def textResult (r : VbmDispatcher.Report) (tj : Option Json) : Option (String × String) := do
  let ⟨.done [], none⟩ := r | none
  let some j := tj | none
  let reply ← (j.getObjValAs? String "reply").toOption
  let rev ← (j.getObjValAs? String "revision").toOption
  guard (!reply.trimAscii.isEmpty && !rev.isEmpty)
  return (reply,rev)

theorem text_not_landed (r : VbmDispatcher.Report) (tj : Option Json) (x : String × String)
    (h : textResult r tj = some x) : r.landed = none := by
  cases r with
  | mk o l => cases l with
    | none => rfl
    | some sha => simp [textResult] at h

#guard textResult ⟨.done [],none⟩ (some (Json.mkObj [("reply",.str "ok"),("revision",.str "abc")])) == some ("ok","abc")

/-- Story 2.2.2: retain the recipient's landed revision, never the pre-rebase
    candidate or the seven-character display value, as a separate observation. -/
def landingObservation (r : VbmDispatcher.Report) : Json :=
  match r.landed with
  | some commit => .str commit
  | none => .null

theorem landingObservation_exact (r : VbmDispatcher.Report) (commit : String) :
    landingObservation r = .str commit ↔ r.landed = some commit := by
  unfold landingObservation
  cases r.landed <;> simp

example : landingObservation ⟨.done [], some "abcdef012345"⟩ = .str "abcdef012345" := rfl

def eventOf (base : Json) (r : VbmDispatcher.Report) (tj : Option Json) (wall : Nat) : Json := Id.run do
  let body := (LungSpec.PoolEvent.event base r (telemetryOf tj) wall tj).setObjVal! "landedCommit" (landingObservation r)
  let body := match tj.bind (fun j => boolField j "recovered") with
    | some true => body.setObjVal! "recovery" (.str "recipientObserved")
    | some false => body.setObjVal! "recovery" (.str "unconfirmedEffect")
    | none => body
  let some (reply,rev) := textResult r tj | return body
  let result := (body.setObjVal! "outcome" (.str "finding")).setObjVal! "kind" (.str "report")
  return ((result.setObjVal! "reply" (.str reply)).setObjVal! "revision" (.str rev)).setObjVal! "orchestrated" (.bool false)

/-- The worker's part of the spec: what to run, where, with what added to its environment, where its pid and typed report go. -/
structure Worker where
  command : Array String
  cwd : String
  env : Array (String × Option String)
  pidFile : String
  reportFile : String

/-- The worker object of the spec. -/
def readWorker (w : Json) : Except Refusal Worker := do
  let env ← envOf (← req w "env")
  pure { command := ← strs w "command", cwd := ← str w "cwd", env, pidFile := ← str w "pidFile", reportFile := ← str w "reportFile" }

/-- The run spec, decoded: every field but the deadline is required. -/
structure RunSpec where
  queue : String
  msg : Nat
  gen : Nat
  lease : Nat
  beatMs : Nat
  pollMs : Nat
  killAfterMs : Nat
  deadlineMs : Option Nat
  worker : Worker
  base : Json
  summaryFile : String

/-- **The decode.** The first problem in the order the fields are read (`worker` with its `env`, `command`, `cwd`, `pidFile`, `reportFile`; then `base`, `summaryFile`, `queue`, `msg`, `gen`, `lease`, `beatMs`, `pollMs`, `killAfterMs`) is the refusal. -/
def read (j : Json) : Except Refusal RunSpec := do
  let w ← readWorker (← req j "worker")
  let base ← req j "base"
  let summaryFile ← str j "summaryFile"
  pure { queue := ← str j "queue", msg := ← nat j "msg", gen := ← nat j "gen", lease := ← nat j "lease", beatMs := ← nat j "beatMs", pollMs := ← nat j "pollMs",
         killAfterMs := ← nat j "killAfterMs", deadlineMs := deadlineOf j, worker := w, base, summaryFile }

/-! ## What is proved -/

/-- A field the object lacks is refused, naming it. -/
theorem req_missing (j : Json) (k : String) (e : String) (h : j.getObjVal? k = .error e) : req j k = .error (.missing k) := by
  simp [req, h]

/-- A field the object has is returned as it is. -/
theorem req_present (j : Json) (k : String) (v : Json) (h : j.getObjVal? k = .ok v) : req j k = .ok v := by
  simp [req, h]

/-- A whole number that is not one is refused naming the field. -/
theorem nat_notNat (j : Json) (k : String) (v : Json) (h : j.getObjVal? k = .ok v) (hn : ∀ n, v.getNat? ≠ .ok n) : nat j k = .error (.notNat k) := by
  unfold nat
  rw [req_present j k v h]
  cases hv : v.getNat? with
  | ok n => exact absurd hv (hn n)
  | error e => simp [bind, Except.bind, hv]; rfl

/-- A string that is not one is refused naming the field. -/
theorem str_notString (j : Json) (k : String) (v : Json) (h : j.getObjVal? k = .ok v) (hn : ∀ s, v.getStr? ≠ .ok s) : str j k = .error (.notString k) := by
  unfold str
  rw [req_present j k v h]
  cases hv : v.getStr? with
  | ok n => exact absurd hv (hn n)
  | error e => simp [bind, Except.bind, hv]; rfl

/-- A list that is not one is refused naming the field. -/
theorem strs_notList (j : Json) (k : String) (v : Json) (h : j.getObjVal? k = .ok v) (hn : ∀ a, v.getArr? ≠ .ok a) : strs j k = .error (.notList k) := by
  unfold strs
  rw [req_present j k v h]
  cases hv : v.getArr? with
  | ok n => exact absurd hv (hn n)
  | error e => simp [bind, Except.bind, hv]; rfl

/-- A string member is set. -/
theorem envVal_str (k s : String) : envVal k (.str s) = .ok (k, some s) := rfl

/-- A `null` member is unset: the variable is removed from the environment, not set to the empty string. -/
theorem envVal_null (k : String) : envVal k .null = .ok (k, none) := rfl

/-- A number is neither: the run is refused, naming the variable. -/
theorem envVal_other (k : String) (n : JsonNumber) : envVal k (.num n) = .error (.envValue k) := rfl

/-- An environment that is not an object is refused. -/
theorem envOf_notObject (n : JsonNumber) : envOf (.num n) = .error .envNotObject := rfl

/-- The worker lacks its command: the spec is refused naming it (the earlier members are read first, so the env must be there). -/
theorem readWorker_missing_command (w env : Json) (e : String) (he : req w "env" = .ok env) (hc : w.getObjVal? "command" = .error e)
    (henv : envOf env = .ok #[]) : readWorker w = .error (.missing "command") := by
  simp [readWorker, he, henv, req_missing w "command" e hc, bind, Except.bind, strs]

/-- A spec with no `worker` is refused naming it. -/
theorem read_missing_worker (j : Json) (e : String) (h : j.getObjVal? "worker" = .error e) : read j = .error (.missing "worker") := by
  simp [read, req_missing j "worker" e h, bind, Except.bind]

/-- A number the worker did not report is none: never 0. -/
theorem numField_absent (j : Json) (k : String) (e : String) (h : j.getObjVal? k = .error e) : numField j k = none := by
  simp [numField, h]

/-- A field that is not a whole number is none: never 0. -/
theorem numField_notNumber (j : Json) (k : String) (v : Json) (h : j.getObjVal? k = .ok v) (hn : ∀ n, v.getNat? ≠ .ok n) : numField j k = none := by
  simp only [numField, h]
  cases hv : v.getNat? with
  | ok n => exact absurd hv (hn n)
  | error e => rfl

/-- A number the worker reported is carried exactly. -/
theorem numField_carried (j : Json) (k : String) (v : Json) (n : Nat) (h : j.getObjVal? k = .ok v) (hn : v.getNat? = .ok n) : numField j k = some n := by
  simp [numField, h, hn]; rfl

/-- A worker that printed no numbers has none. -/
theorem telemetryOf_none : telemetryOf none = {} := rfl

/-- A boolean the worker did not report is none: never false. -/
theorem boolField_absent (j : Json) (k : String) (e : String) (h : j.getObjVal? k = .error e) : boolField j k = none := by
  simp [boolField, h]

/-- A field that is not a boolean is none: never false. -/
theorem boolField_notBool (j : Json) (k : String) (v : Json) (h : j.getObjVal? k = .ok v) (hn : ∀ b, v.getBool? ≠ .ok b) : boolField j k = none := by
  simp only [boolField, h]
  cases hv : v.getBool? with
  | ok b => exact absurd hv (hn b)
  | error e => rfl

/-- A boolean the worker reported is carried exactly. -/
theorem boolField_carried (j : Json) (k : String) (v : Json) (b : Bool) (h : j.getObjVal? k = .ok v) (hb : v.getBool? = .ok b) : boolField j k = some b := by
  simp [boolField, h, hb]; rfl

/-- A worker that printed an object without the field has none for it (spent, here; the others are read the same way). -/
theorem telemetryOf_absent (j : Json) (e : String) (h : j.getObjVal? "spent" = .error e) : (telemetryOf (some j)).spent = none := by
  show numField j "spent" = none
  exact numField_absent j "spent" e h

/-- An old worker report without `completionTokens`, `reasoningTokens`, or `spentExact` has `none` for each. -/
theorem telemetryOf_tokens_exact_absent (j : Json) (ec er ee : String)
    (hc : j.getObjVal? "completionTokens" = .error ec)
    (hr : j.getObjVal? "reasoningTokens" = .error er)
    (he : j.getObjVal? "spentExact" = .error ee) :
    let t := telemetryOf (some j)
    t.completionTokens = none ∧ t.reasoningTokens = none ∧ t.spentExact = none :=
  ⟨numField_absent j "completionTokens" ec hc, numField_absent j "reasoningTokens" er hr, boolField_absent j "spentExact" ee he⟩

/-- A worker report with `completionTokens`, `reasoningTokens`, and `spentExact` carries them exactly. -/
theorem telemetryOf_tokens_exact_carried (j : Json) (vc vr ve : Json) (c r : Nat) (ex : Bool)
    (hc : j.getObjVal? "completionTokens" = .ok vc) (hcn : vc.getNat? = .ok c)
    (hr : j.getObjVal? "reasoningTokens" = .ok vr) (hrn : vr.getNat? = .ok r)
    (he : j.getObjVal? "spentExact" = .ok ve) (heb : ve.getBool? = .ok ex) :
    let t := telemetryOf (some j)
    t.completionTokens = some c ∧ t.reasoningTokens = some r ∧ t.spentExact = some ex :=
  ⟨numField_carried j "completionTokens" vc c hc hcn, numField_carried j "reasoningTokens" vr r hr hrn, boolField_carried j "spentExact" ve ex he heb⟩

/-- A worker report without `route` has none for `routeClass`, `routeReasoning`, and `model`. -/
theorem telemetryOf_route_absent (j : Json) (e : String) (h : j.getObjVal? "route" = .error e) :
    let t := telemetryOf (some j)
    t.routeClass = none ∧ t.routeReasoning = none ∧ t.model = none := by
  simp [telemetryOf, LungSpec.PoolEvent.RouteInfo.ofBody_absent _ e h]

/-- A worker report with `route` carries `routeClass`, `routeReasoning`, and `model`. -/
theorem telemetryOf_route_present (j : Json) (ri : LungSpec.PoolEvent.RouteInfo)
    (h : j.getObjVal? "route" = .ok ri.toJson) :
    let t := telemetryOf (some j)
    t.routeClass = ri.routeClass ∧ t.routeReasoning = ri.routeReasoning ∧ t.model = ri.model := by
  simp [telemetryOf, LungSpec.PoolEvent.RouteInfo.ofBody_present _ ri h]

/-! ### Non-vacuity: concrete specs -/

/-- A complete spec. -/
def sample : Json :=
  Json.mkObj [("queue", "pool"), ("msg", 7), ("gen", 2), ("lease", 120), ("beatMs", 150), ("pollMs", 20), ("killAfterMs", 2000), ("deadlineMs", Json.null),
    ("worker", Json.mkObj [("command", Json.arr #["sh", "-c", "true"]), ("cwd", "/tmp"), ("env", Json.mkObj [("A", "1"), ("B", Json.null)]), ("pidFile", "/tmp/pid"), ("reportFile", "/tmp/r")]),
    ("base", Json.mkObj [("id", "x")]), ("summaryFile", "/tmp/s")]

/-- The refusal of a spec, if it is refused. -/
def refusalOf (j : Json) : Option Refusal := match read j with | .error r => some r | .ok _ => none

example : ((read sample).toOption.map (fun s => (s.queue, s.msg, s.gen, s.deadlineMs, s.worker.env, s.worker.command, s.summaryFile))
    == some ("pool", 7, 2, none, #[("A", some "1"), ("B", none)], #["sh", "-c", "true"], "/tmp/s")) = true := by decide +kernel

example : refusalOf (match sample with | .obj o => Json.mkObj (o.toList.filter (·.1 != "queue")) | j => j) = some (.missing "queue") := by decide +kernel
example : refusalOf (match sample with | .obj o => Json.mkObj (o.toList.filter (·.1 != "worker")) | j => j) = some (.missing "worker") := by decide +kernel
example : refusalOf (Json.mkObj [("worker", Json.num 1)]) = some (.missing "env") := by decide +kernel

example : (telemetryOf (some (Json.mkObj [("rounds", 2), ("calls", "x")]))) = { rounds := some 2 } := by decide +kernel
example : (telemetryOf (some (Json.mkObj []))).spent = none := by decide
example :
    let rj := Json.mkObj [("rounds", 2), ("route", Json.mkObj [("class", "fast"), ("reasoning", "low"), ("model", "m1")])]
    telemetryOf (some rj) = { rounds := some 2, routeClass := some "fast", routeReasoning := some "low", model := some "m1" } := by decide +kernel
example :
    let rj := Json.mkObj [("spent", 100), ("rounds", 2), ("calls", 4), ("promptTokens", 500), ("cachedTokens", 200),
      ("completionTokens", 75), ("reasoningTokens", 25), ("spentExact", true)]
    telemetryOf (some rj) =
      { spent := some 100, rounds := some 2, calls := some 4, promptTokens := some 500,
        cachedTokens := some 200, completionTokens := some 75, reasoningTokens := some 25, spentExact := some true } := by decide +kernel
example :
    let rj := Json.mkObj [("spent", 100), ("spentExact", false)]
    telemetryOf (some rj) = { spent := some 100, spentExact := some false } := by decide +kernel
example :
    let rj := Json.mkObj [("completionTokens", "bad"), ("reasoningTokens", Json.null), ("spentExact", 1)]
    let t := telemetryOf (some rj)
    t.completionTokens = none ∧ t.reasoningTokens = none ∧ t.spentExact = none := by decide +kernel

end LungSpec.RunSpecRead
