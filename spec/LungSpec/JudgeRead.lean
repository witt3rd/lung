import Lean.Data.Json
import LungSpec.JudgeRun
import LungSpec.RoleGuard
/-! # LungSpec.JudgeRead: what `lung-agent judge` decides, as pure functions (decision 0043, roadmap section 3)

`Lung.Judge` (the interpreter of `lung-agent judge SET STATEFILE`) reads the state file, sends one request and appends one
record. Everything it used to DECIDE is here, as total functions of typed data, so that the interpreter only moves bytes:

* **The state file read** (`stateOf`): the text is JSON and a JSON object, or it is no state at all (a list, a number, a broken
  file are `none`).
* **The environment's words** (`modelOf`, `urlOf`, `keyOf`, `trailOf`, and the defaults `defaultUrl`, `defaultModel`,
  `defaultTimeoutMs`, `journalName`): an unset name is the default, an unset key is the empty one, the trail is
  `$LUNG_HOME/judgments.jsonl`, else `$HOME/.lung/judgments.jsonl`.
* **Whether a call is made at all and what it carries** (`requestFor`): no state, or no key, and nothing is sent; otherwise the
  set's request body (`JudgeRun.requestBody`).
* **What the answer settles to** (`settle`): the reply's body (absent when the call failed) is read as JSON; a body that is
  absent or does not parse gives `failed` for every question (`failedAll`, the spec's `judgmentsOf` of a reply with no
  `answers` object), and a reply that parses is judged by `judgmentsOf` and its usage read by `usageOf`.

Proved, each beside a non-vacuity witness: `stateOfJson_obj`, `stateOf_obj`, `stateOf_none_of_not_json`, `urlOf_none`, `modelOf_none`,
`keyOf_none`, `trailOf_lung_home`, `trailOf_default`, `requestFor_no_state`, `requestFor_no_key`, `requestFor_some`,
`failedAll_every`, `settleReply_none`, `settleReply_some`, `settleReply_names`, `settle_none`, `settle_unparsed`, `settle_parsed`, `settle_names`.

Not proved: that `Json.parse` accepts exactly JSON (the toolchain's reader), and that the interpreter performs the request
`requestFor` composes (`scripts/test_judge.sh` runs the binary against a mock endpoint). -/
namespace LungSpec.JudgeRead
open Lean

/-! ## The state file -/

/-- A parsed value as a state: only a JSON object is one (a list, a number, a string are not). -/
def stateOfJson (j : Json) : Option Json :=
  match j with
  | .obj _ => some j
  | _ => none

/-- The state file's object, or `none` when it is not JSON or is not a JSON object. -/
def stateOf (text : String) : Option Json := (Json.parse text).toOption.bind stateOfJson

/-- **A state is always a JSON object**: whatever `stateOfJson` returns is an `obj`. -/
theorem stateOfJson_obj {j s : Json} (h : stateOfJson j = some s) : ∃ kvs, s = Json.obj kvs := by
  cases j <;> simp only [stateOfJson, reduceCtorEq] at h
  case obj kvs => exact ⟨kvs, (Option.some.inj h).symm⟩

/-- The same for a text. -/
theorem stateOf_obj {text : String} {j : Json} (h : stateOf text = some j) : ∃ kvs, j = Json.obj kvs := by
  unfold stateOf at h
  cases hp : (Json.parse text).toOption with
  | none => rw [hp] at h; exact absurd h (by simp)
  | some v => rw [hp] at h; exact stateOfJson_obj h

/-- A text that is not JSON is no state. -/
theorem stateOf_none_of_not_json {text : String} {e : String} (h : Json.parse text = .error e) : stateOf text = none := by
  unfold stateOf
  rw [h]
  rfl

/-- Witness: an object is a state, a list and a number are not (`Json.parse` itself is the toolchain's and does not reduce in
the kernel, so the witnesses are on the parsed value). -/
example : stateOfJson (Json.mkObj [("a", Json.num 1)]) = some (Json.mkObj [("a", Json.num 1)]) := rfl
example : stateOfJson (Json.arr #[]) = none := rfl
example : stateOfJson (Json.num 1) = none := rfl
example : stateOfJson Json.null = none := rfl

/-- The state of a file that may have been unreadable: no text is no state. -/
def stateOfText (text : Option String) : Option Json := text.bind stateOf


/-! ## The environment's words -/

/-- The endpoint, measured (decision 0026): the alpha decisions endpoint, not the chat-completions one. -/
def defaultUrl : String := "https://openrouter.ai/api/alpha/decisions"

/-- The model, measured (decision 0026): a System One decisions model. -/
def defaultModel : String := "typesafe/jev-1.14"

/-- The **silence** bound of one call in milliseconds (`substrate/http.c`: every byte received restarts it): about 0.3 s is a
call, so this is ~300 times a call; it ends a connection that stops answering (`docs/limits.md`: a hung connection). -/
def defaultTimeoutMs : Nat := 100000

/-- The audit trail's file name: one typed record per call. -/
def journalName : String := "judgments.jsonl"

/-- The endpoint: `LUNG_JUDGE_URL`, else the measured one. -/
def urlOf (v : Option String) : String := v.getD defaultUrl

/-- The model: `LUNG_JUDGE_MODEL`, else the measured one. -/
def modelOf (v : Option String) : String := v.getD defaultModel

/-- The bearer: `OPENROUTER_API_KEY`, else the empty key (which makes no call). -/
def keyOf (v : Option String) : String := v.getD ""

/-- Where the audit trail lives: `$LUNG_HOME/judgments.jsonl`, else `$HOME/.lung/judgments.jsonl` (an unset `HOME` is `.`; the interpreter's old `.` default is kept). -/
def trailOf (lungHome homeEnv : Option String) : String :=
  lungHome.getD (homeEnv.getD "." ++ "/.lung") ++ "/" ++ journalName

theorem urlOf_none : urlOf none = defaultUrl := rfl

theorem modelOf_none : modelOf none = defaultModel := rfl

theorem keyOf_none : keyOf none = "" := rfl

/-- A set `LUNG_HOME` is the trail's directory, whatever `HOME` is. -/
theorem trailOf_lung_home (h : String) (o : Option String) : trailOf (some h) o = h ++ "/" ++ journalName := rfl

/-- Without `LUNG_HOME` the trail is under `$HOME/.lung`. -/
theorem trailOf_default (h : String) : trailOf none (some h) = (h ++ "/.lung") ++ "/" ++ journalName := rfl

example : urlOf (some "http://x") = "http://x" ∧ modelOf (some "m") = "m" ∧ keyOf (some "k") = "k" := ⟨rfl, rfl, rfl⟩
example : trailOf (some "/l") (some "/h") = "/l/judgments.jsonl" := rfl
example : trailOf none (some "/h") = "/h/.lung/judgments.jsonl" := rfl
example : trailOf none none = "./.lung/judgments.jsonl" := rfl

/-! ## Whether a call is made, and what it carries -/

/-- **The request body to send, or nothing to send**: with no state, or with no key, no call is made. -/
def requestFor (model key : String) (state : Option Json) (qs : List (String × JudgeWire.Question)) : Option String :=
  match state with
  | none => none
  | some st => if key = "" then none else some (JudgeRun.requestBody (JudgeRun.requestOf model st qs))

/-- No state, no call. -/
theorem requestFor_no_state (model key : String) (qs : List (String × JudgeWire.Question)) :
    requestFor model key none qs = none := rfl

/-- No key, no call, whatever the state. -/
theorem requestFor_no_key (model : String) (st : Json) (qs : List (String × JudgeWire.Question)) :
    requestFor model "" (some st) qs = none := by
  unfold requestFor
  simp

/-- A state and a key: the call carries the set's request, the one encoder's body. -/
theorem requestFor_some (model key : String) (st : Json) (qs : List (String × JudgeWire.Question)) (h : key ≠ "") :
    requestFor model key (some st) qs = some (JudgeRun.requestBody (JudgeRun.requestOf model st qs)) := by
  unfold requestFor
  simp [h]

/-- Witness: `requestFor_some`'s hypothesis holds (a key `k`), and the body is sent. -/
example : (requestFor "m" "k" (some (Json.mkObj [])) Questions.all).isSome = true := by decide +kernel
example : requestFor "m" "" (some (Json.mkObj [])) Questions.all = none := rfl

/-! ## What the answer settles to -/

/-- The text read as JSON, or nothing. -/
def parseJson (text : String) : Option Json := (Json.parse text).toOption

/-- **Every question `failed`**: the spec's `judgmentsOf` on a reply with no `answers` object. -/
def failedAll (qs : List (String × JudgeWire.Question)) : List (String × Judge.Judgment) :=
  JudgeRun.judgmentsOf "" (Json.mkObj []) qs

/-- **Every entry of `failedAll` is `failed`**, whatever the set. -/
theorem failedAll_every (qs : List (String × JudgeWire.Question)) {pair : String × Judge.Judgment}
    (h : pair ∈ failedAll qs) : pair.2 = Judge.Judgment.failed := by
  unfold failedAll at h
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp h
  rfl

/-- Witness: the set's three questions are all `failed`. -/
example : (failedAll Questions.all).map Prod.snd = [.failed, .failed, .failed] := by decide +kernel

/-- **The judgments of a call and its usage**, from the reply read as JSON: absent (the call could not be made, failed, or did
not parse) is `failedAll` and no usage; JSON is judged by `judgmentsOf` and its usage read by `usageOf`. -/
def settleReply (model : String) (qs : List (String × JudgeWire.Question)) (reply : Option Json) :
    List (String × Judge.Judgment) × JudgeRun.Usage :=
  match reply with
  | none => (failedAll qs, {})
  | some r => (JudgeRun.judgmentsOf model r qs, JudgeRun.usageOf r)

/-- The same from the reply's body: an absent body or one that is not JSON is no reply. -/
def settle (model : String) (qs : List (String × JudgeWire.Question)) (body : Option String) :
    List (String × Judge.Judgment) × JudgeRun.Usage :=
  settleReply model qs (body.bind parseJson)

/-- No reply: every question `failed`, no usage. -/
theorem settleReply_none (model : String) (qs : List (String × JudgeWire.Question)) :
    settleReply model qs none = (failedAll qs, {}) := rfl

/-- A reply that is JSON is judged by the spec's `judgmentsOf`, its usage read by `usageOf`. -/
theorem settleReply_some (model : String) (qs : List (String × JudgeWire.Question)) (r : Json) :
    settleReply model qs (some r) = (JudgeRun.judgmentsOf model r qs, JudgeRun.usageOf r) := rfl

/-- No reply body: every question `failed`, no usage. -/
theorem settle_none (model : String) (qs : List (String × JudgeWire.Question)) :
    settle model qs none = (failedAll qs, {}) := rfl

/-- A body that is not JSON: every question `failed`, no usage. -/
theorem settle_unparsed (model : String) (qs : List (String × JudgeWire.Question)) {b : String}
    (h : parseJson b = none) : settle model qs (some b) = (failedAll qs, {}) := by
  unfold settle
  simp only [Option.bind_some, h]
  rfl

/-- A body that is JSON is judged by the spec's `judgmentsOf`, its usage read by `usageOf`. -/
theorem settle_parsed (model : String) (qs : List (String × JudgeWire.Question)) {b : String} {r : Json}
    (h : parseJson b = some r) : settle model qs (some b) = (JudgeRun.judgmentsOf model r qs, JudgeRun.usageOf r) := by
  unfold settle
  simp only [Option.bind_some, h]
  rfl

/-- **One entry per question, in the set's order, whatever came back.** -/
theorem settleReply_names (model : String) (qs : List (String × JudgeWire.Question)) (reply : Option Json) :
    (settleReply model qs reply).1.map Prod.fst = qs.map Prod.fst := by
  cases reply with
  | none => exact JudgeRun.judgmentsOf_names "" (Json.mkObj []) qs
  | some r => exact JudgeRun.judgmentsOf_names model r qs

/-- The same from a body. -/
theorem settle_names (model : String) (qs : List (String × JudgeWire.Question)) (body : Option String) :
    (settle model qs body).1.map Prod.fst = qs.map Prod.fst :=
  settleReply_names model qs _

/-- Witnesses: no reply settles to every question `failed` with no usage, and a reply with no `answers` object (the
parsed `{}`) does the same through `judgmentsOf`. -/
example : (settleReply "m" Questions.all none).1.map Prod.snd = [.failed, .failed, .failed] := by decide +kernel
example : (settleReply "m" Questions.all (some (Json.mkObj []))).1 = failedAll Questions.all := rfl

end LungSpec.JudgeRead
