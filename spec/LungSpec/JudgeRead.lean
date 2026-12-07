import LeanJson.Compat
import LungSpec.CliPlan
import LungSpec.HttpPlan
import LungSpec.JudgeRun
import LungSpec.Questions
import LungSpec.RoleGuard
import Std.Data.String.ToNat
/-! # LungSpec.JudgeRead: what `lung-agent judge` decides, as pure functions (decision 0043, roadmap section 3)

`Lung.Judge` (the interpreter of `lung-agent judge SET STATEFILE`) reads the state file, sends one request and appends one
record. Everything it used to DECIDE is here, as total functions of typed data, so that the interpreter only moves bytes:

* **The state file read** (`stateOf`): the text is JSON and a JSON object, or it is no state at all (a list, a number, a broken
  file are `none`).
* **The environment's words** (`modelOf`, `urlOf`, `keyOf`, `trailOf`, and the defaults `defaultUrl`, `defaultModel`,
  `defaultTimeoutMs`, `journalName`): an unset name is the default, an unset key is the empty one, the trail is
  `$LUNG_HOME/judgments.jsonl`, else `$HOME/.lung/judgments.jsonl`.
* **The one configuration** (`configOf`): the four environment words (`LUNG_JUDGE_MODEL`, `LUNG_JUDGE_URL`, `OPENROUTER_API_KEY`,
  `LUNG_JUDGE_TIMEOUT_MS`) read once into a `Config`, which `lung-agent judge`, the router, the money step and the orchestrator's
  port all take instead of repeating the defaults; `Config.deadline` is the substrate's bound or the refusal.
* **Whether a call is made at all and what it carries** (`requestFor`): no state, or no key, and nothing is sent; otherwise the
  set's request body (`JudgeRun.requestBody`).
* **What the answer settles to** (`settle`): the reply's body (absent when the call failed) is read as JSON; a body that is
  absent or does not parse gives `failed` for every question (`failedAll`, the spec's `judgmentsOf` of a reply with no
  `answers` object), and a reply that parses is judged by `judgmentsOf` and its usage read by `usageOf`.

Proved, each beside a non-vacuity witness: `stateOfJson_obj`, `stateOf_obj`, `stateOf_none_of_not_json`, `urlOf_none`, `modelOf_none`,
`keyOf_none`, `trailOf_lung_home`, `trailOf_default`, `requestFor_no_state`, `requestFor_no_key`, `requestFor_some`,
`stateOfText_none`, `stateOfText_some`, `configOfEnv_four`, `configOf_model`, `configOf_url`, `configOf_key`, `configOf_timeout_none`, `configOf_timeout_set`,
`configOf_timeout_unreadable`, `configOf_deadline_fits`, `configOf_deadline_refused`, `configOf_none_deadline`, `parseJson_error`, `parseJson_ok`, `replyOf_error`, `replyOf_ok`, `settleReply_replyOf`,
`failedAll_every`, `settleReply_none`, `settleReply_some`, `settleReply_names`, `settle_none`, `settle_unparsed`, `settle_parsed`, `settle_names`.

Not proved: that `Json.parse` accepts exactly JSON (the toolchain's reader), and that the interpreter performs the request
`requestFor` composes (`scripts/test_judge.sh` runs the binary against a mock endpoint). -/
namespace LungSpec.JudgeRead
open LeanJson.Compat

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

/-- A state file that could not be read is no state. -/
theorem stateOfText_none : stateOfText none = none := rfl

/-- A state file that was read is the state of its text. -/
theorem stateOfText_some (text : String) : stateOfText (some text) = stateOf text := rfl

/-- Witness: a missing file and a file holding no object are both no state, and `stateOfText_some`'s text can be one. -/
example : stateOfText none = none ∧ stateOfText (some "x") = stateOf "x" := ⟨rfl, rfl⟩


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
  RoleGuard.lungHomeOf lungHome homeEnv ++ "/" ++ journalName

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

/-! ## The one configuration -/

/-- **The judge's configuration**: the model, the endpoint, the bearer (empty: no call) and the silence bound in milliseconds
(`defaultTimeoutMs` unless the operator set one). -/
structure Config where
  /-- The decisions model. -/
  model : String
  /-- The endpoint. -/
  url : String
  /-- The bearer; the empty key makes no call. -/
  key : String
  /-- The silence bound of one call, in milliseconds, as the operator set it (before the substrate's word is checked). -/
  timeoutMs : Nat
  deriving DecidableEq, Repr

/-- **The configuration from the four environment words**, each `none` when unset. The one place the defaults are applied. -/
def configOf (model url key timeout : Option String) : Config :=
  { model := modelOf model, url := urlOf url, key := keyOf key, timeoutMs := RoleGuard.parseNat timeout defaultTimeoutMs }

/-- **The environment words the configuration reads, in the order `configOfEnv` takes them.** -/
def envNames : List String := ["LUNG_JUDGE_MODEL", "LUNG_JUDGE_URL", "OPENROUTER_API_KEY", "LUNG_JUDGE_TIMEOUT_MS"]

/-- **The configuration from the values of `envNames`, in that order** (a list shorter than four reads its missing words as unset). -/
def configOfEnv (vs : List (Option String)) : Config :=
  configOf (vs.getD 0 none) (vs.getD 1 none) (vs.getD 2 none) (vs.getD 3 none)

/-- Fallback to `LUNG_CREDENTIAL_FILE` contents when `cfg.key` is empty (decision 0070: broker-minted key file). -/
def withFileKey (cfg : Config) (fileText : Option String) : Config :=
  if cfg.key.isEmpty then { cfg with key := (fileText.map (fun s => s.trimAscii.toString)).getD "" } else cfg

theorem withFileKey_nonempty (cfg : Config) (ft : Option String) (h : cfg.key.isEmpty = false) :
    withFileKey cfg ft = cfg := by simp [withFileKey, h]

theorem withFileKey_empty (cfg : Config) (s : String) (h : cfg.key = "") :
    (withFileKey cfg (some s)).key = s.trimAscii.toString := by simp [withFileKey, h]

example : (withFileKey { model := "m", url := "u", key := "", timeoutMs := 1 } none).key = "" := rfl

/-- **The bound to hand the substrate, or the refusal**: the configured bound when it fits the substrate's 32-bit word
(`JudgeRun.deadlineOf`), `none` when it does not (never wrapped). -/
def Config.deadline (c : Config) : Option UInt32 := JudgeRun.deadlineOf c.timeoutMs

theorem configOf_model (m u k t : Option String) : (configOf m u k t).model = modelOf m := rfl

theorem configOf_url (m u k t : Option String) : (configOf m u k t).url = urlOf u := rfl

theorem configOf_key (m u k t : Option String) : (configOf m u k t).key = keyOf k := rfl

/-- An unset timeout is the default. -/
theorem configOf_timeout_none (m u k : Option String) : (configOf m u k none).timeoutMs = defaultTimeoutMs := rfl

/-- A timeout that reads as a decimal is that number. -/
theorem configOf_timeout_set (m u k : Option String) (s : String) (n : Nat) (h : s.toNat? = some n) :
    (configOf m u k (some s)).timeoutMs = n := by
  simp [configOf, RoleGuard.parseNat, h]

/-- A timeout that is not a decimal is the default. -/
theorem configOf_timeout_unreadable (m u k : Option String) (s : String) (h : s.toNat? = none) :
    (configOf m u k (some s)).timeoutMs = defaultTimeoutMs := by
  simp [configOf, RoleGuard.parseNat, h]

/-- A configured bound that fits the substrate's word is handed over unchanged. -/
theorem configOf_deadline_fits (c : Config) (h : c.timeoutMs ≤ JudgeRun.maxDeadlineMs) :
    c.deadline = some c.timeoutMs.toUInt32 := JudgeRun.deadlineOf_ok h

/-- A configured bound that does not fit is refused, not wrapped. -/
theorem configOf_deadline_refused (c : Config) (h : JudgeRun.maxDeadlineMs < c.timeoutMs) : c.deadline = none :=
  JudgeRun.deadlineOf_none h

/-- The list form is the four-word form: one value per name of `envNames`. -/
theorem configOfEnv_four (m u k t : Option String) : configOfEnv [m, u, k, t] = configOf m u k t := rfl

/-- Witness: `envNames` names exactly four words, one per value `configOfEnv_four` takes. -/
example : envNames.length = 4 := rfl

/-- With nothing set, the configuration is the measured defaults, no key (so no call) and a bound that fits. -/
theorem configOf_none_deadline :
    configOf none none none none = ⟨defaultModel, defaultUrl, "", defaultTimeoutMs⟩ ∧
    (configOf none none none none).deadline = some 100000 :=
  ⟨rfl, by decide +kernel⟩

/-- `x` is not a decimal (the library's own lemmas, as `DispatchTickPlan.soon_none` does). -/
theorem x_not_nat : "x".toNat? = none := by
  rw [← String.toNat?_toSlice, String.Slice.toNat?_eq_none_iff, Bool.eq_false_iff]
  intro h
  rw [String.Slice.isNat_iff] at h
  simp at h

/-- `250` is a decimal. -/
theorem n250 : "250".toNat? = some 250 := by
  rw [← String.toNat?_toSlice]
  have h : "250".toSlice.isNat = true := by
    apply String.Slice.isNat_of_isDigit
    · decide
    · intro c hc
      simp at hc
      rcases hc with h | h | h <;> simp [h]
  rw [String.Slice.toNat?_eq_some_ofDigitChars h]
  simp
  decide

/-- Witnesses: the hypotheses of the timeout theorems and of both deadline theorems can hold. -/
example : (configOf none none none (some "250")).timeoutMs = 250 := configOf_timeout_set _ _ _ _ _ n250
example : (configOf none none none (some "x")).timeoutMs = defaultTimeoutMs := configOf_timeout_unreadable _ _ _ _ x_not_nat
example : ({ model := "m", url := "u", key := "k", timeoutMs := 4294967295 } : Config).deadline = some 4294967295 := by decide +kernel
example : ({ model := "m", url := "u", key := "k", timeoutMs := 4294967296 } : Config).deadline = none :=
  configOf_deadline_refused _ (by decide)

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

/-- **The reply's text read back**: a body that is JSON is the reply; one that is not is no reply. -/
theorem parseJson_error {text : String} {e : String} (h : Json.parse text = .error e) : parseJson text = none := by
  unfold parseJson
  rw [h]
  rfl

theorem parseJson_ok {text : String} {j : Json} (h : Json.parse text = .ok j) : parseJson text = some j := by
  unfold parseJson
  rw [h]
  rfl

/-- **Every question `failed`**: the spec's `judgmentsOf` on a reply with no `answers` object. -/
def failedAll (qs : List (String × JudgeWire.Question)) : List (String × Judge.Judgment) :=
  JudgeRun.judgmentsOf "" (Json.mkObj []) qs

/-- **Every entry of `failedAll` is `failed`**, whatever the set. -/
theorem failedAll_every (qs : List (String × JudgeWire.Question)) {pair : String × Judge.Judgment}
    (h : pair ∈ failedAll qs) : pair.2 = Judge.Judgment.failed :=
  JudgeRun.set_failed_every
    (JudgeWire.decode_notObject (by decide +kernel))
    h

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

/-- **What one call's result is as a reply**: the body of a call that was made and answered, read as JSON; a transport
failure, a TLS refusal, a non-2xx status (each an `Except.error`) and a body that is not JSON are the same thing, no reply. The one reading
that `lung-agent judge`, the router and the money step share (`Lung.Judge.send`). -/
def replyOf (r : Except String String) : Option Json := r.toOption.bind parseJson

/-- A failed call is no reply. -/
theorem replyOf_error (e : String) : replyOf (.error e) = none := rfl

/-- A call that was answered is its body read as JSON: `parseJson`, which is `none` for a body that is not JSON. -/
theorem replyOf_ok (b : String) : replyOf (.ok b) = parseJson b := rfl

/-- **The settled result of a call's reply is the settle of its body**: the two readings agree. -/
theorem settleReply_replyOf (model : String) (qs : List (String × JudgeWire.Question)) (r : Except String String) :
    settleReply model qs (replyOf r) = settle model qs r.toOption := by
  unfold settle replyOf
  rfl

/-- Witnesses: a failed call is no reply, and an answered call's reply is its body's reading (`Json.parse` does not reduce in the
kernel, so the second is the theorem at one body, and `settleReply_replyOf` at a failure is the all-`failed` set). -/
example : replyOf (.error "refused") = none := rfl
example : replyOf (.ok "{}") = parseJson "{}" := replyOf_ok _
example : (settleReply "m" Questions.all (replyOf (.error "refused"))).1.map Prod.snd = [.failed, .failed, .failed] := by decide +kernel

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
example : (settleReply "m" Questions.all (some (Json.mkObj []))).1 = failedAll Questions.all := by decide +kernel

/-! ## Effectful orchestration -/

/-- **Send one judge request over an HTTP port**: `none` makes no call; `some b` posts `b` and reads the reply through `replyOf`. -/
def sendM {m : Type → Type} [Monad m]
    (post : String → String → String → UInt32 → m (Except String String))
    (url key : String) (bound : UInt32) (body : Option String) : m (Option Json) := do
  let sent ← body.mapM fun b => post url key b bound
  pure (sent.bind replyOf)

/-- No body, no HTTP call. -/
theorem sendM_none {m : Type → Type} [Monad m] [LawfulMonad m]
    (post : String → String → String → UInt32 → m (Except String String))
    (url key : String) (bound : UInt32) :
    sendM post url key bound none = pure none := by
  simp [sendM]

/-- A transport or HTTP error yields no reply. -/
theorem sendM_some_err {m : Type → Type} [Monad m] [LawfulMonad m]
    (url key body err : String) (bound : UInt32) :
    sendM (m := m) (fun _ _ _ _ => pure (.error err)) url key bound (some body) = pure none := by
  simp [sendM, replyOf_error]

/-- A 2xx body is parsed as JSON (`none` when malformed). -/
theorem sendM_some_ok {m : Type → Type} [Monad m] [LawfulMonad m]
    (url key body resp : String) (bound : UInt32) :
    sendM (m := m) (fun _ _ _ _ => pure (.ok resp)) url key bound (some body) = pure (parseJson resp) := by
  simp [sendM, replyOf_ok]

/-- **Read the judge's configuration from environment and credential-file ports.** -/
def configM {m : Type → Type} [Monad m]
    (getEnv : String → m (Option String))
    (readText : String → m (Option String)) : m Config := do
  let cfg := configOfEnv (← envNames.mapM getEnv)
  let fileText ← match ← getEnv "LUNG_CREDENTIAL_FILE" with
    | some p => readText p
    | none => pure none
  pure (withFileKey cfg fileText)

/-- With every environment variable unset, `configM` returns the default configuration with an empty key. -/
theorem configM_const_none {m : Type → Type} [Monad m] [LawfulMonad m]
    (readText : String → m (Option String)) :
    configM (m := m) (fun _ => pure none) readText =
      pure ⟨defaultModel, defaultUrl, "", defaultTimeoutMs⟩ := by
  simp [configM, envNames, configOfEnv, configOf, modelOf, urlOf, keyOf, RoleGuard.parseNat, withFileKey]

/-- **Resolve the audit trail path from environment ports.** -/
def trailPathM {m : Type → Type} [Monad m]
    (getEnv : String → m (Option String)) : m String := do
  pure (trailOf (← getEnv "LUNG_HOME") (← getEnv "HOME"))

/-- When `LUNG_HOME` is set, `trailPathM` places the trail under it. -/
theorem trailPathM_lungHome {m : Type → Type} [Monad m] [LawfulMonad m]
    (h : String) (homeVal : Option String) :
    trailPathM (m := m) (fun n => if n = "LUNG_HOME" then pure (some h) else pure homeVal) =
      pure (h ++ "/" ++ journalName) := by
  simp [trailPathM, trailOf_lung_home]

/-- When `LUNG_HOME` is unset and `HOME` is set, `trailPathM` places the trail under `$HOME/.lung`. -/
theorem trailPathM_default {m : Type → Type} [Monad m] [LawfulMonad m] (h : String) :
    trailPathM (m := m) (fun n => if n = "HOME" then pure (some h) else pure none) =
      pure ((h ++ "/.lung") ++ "/" ++ journalName) := by
  simp [trailPathM, trailOf_default]

/-- **Read a state file through `readText` and `hash` ports into a `JudgeRun.StateReport`.** -/
def readStateM {m : Type → Type} [Monad m]
    (readText : String → m (Option String))
    (hash : String → String)
    (path : String) : m JudgeRun.StateReport := do
  match ← readText path with
  | some text => return .ofText text hash
  | none => return .absent

/-- An unreadable state file yields `.absent`. -/
theorem readStateM_absent {m : Type → Type} [Monad m] [LawfulMonad m]
    (hash : String → String) (path : String) :
    readStateM (m := m) (fun _ => pure none) hash path = pure .absent := by
  simp [readStateM]

/-- A readable state file yields `.ofText text hash`. -/
theorem readStateM_ofText {m : Type → Type} [Monad m] [LawfulMonad m]
    (hash : String → String) (path text : String) :
    readStateM (m := m) (fun _ => pure (some text)) hash path = pure (.ofText text hash) := by
  simp [readStateM]

/-- **Emit a `CliPlan.Output` through `eprintln` and `println` ports, returning its exit code.** -/
def emitM {m : Type → Type} [Monad m]
    (eprintln : String → m Unit)
    (println : String → m Unit)
    (o : CliPlan.Output) : m UInt32 := do
  o.err.forM eprintln
  o.out.forM println
  pure o.exit.toUInt32

/-- Emitting an empty output returns `o.exit.toUInt32` without printing. -/
theorem emitM_empty {m : Type → Type} [Monad m] [LawfulMonad m]
    (eprintln println : String → m Unit) (code : Nat) :
    emitM eprintln println { exit := code } = pure code.toUInt32 := by
  simp [emitM]

/-- **Orchestrate `lung-agent judge SET STATEFILE` over effect ports.**
An unknown set name or an unrepresentable deadline emits `CliPlan.usageSay .judge` (exit 2) without calling the model or
appending a record. Otherwise it reads the state, calls `sendM` when `requestFor` produces a body, settles the reply,
appends one audit record, and emits `CliPlan.judgeSay`. -/
def runM {m : Type → Type} [Monad m]
    (getEnv : String → m (Option String))
    (readText : String → m (Option String))
    (post : String → String → String → UInt32 → m (Except String String))
    (hash : String → String)
    (appendRecord : String → Json → m Unit)
    (eprintln println : String → m Unit)
    (setName stateFile : String) : m UInt32 := do
  let some qs := Questions.set setName
    | emitM eprintln println (CliPlan.usageSay .judge)
  let cfg ← configM getEnv readText
  let some bound := cfg.deadline
    | emitM eprintln println (CliPlan.usageSay .judge)
  let trail ← trailPathM getEnv
  let report ← readStateM readText hash stateFile
  let reply ← sendM post cfg.url cfg.key bound (requestFor cfg.model cfg.key (stateOfText report.text) qs)
  let (js, usage) := settleReply cfg.model qs reply
  appendRecord trail (JudgeRun.record setName report.hash js usage)
  emitM eprintln println (CliPlan.judgeSay setName js)

/-- An unknown set name refuses with `usageSay .judge` and makes no I/O calls beyond printing. -/
theorem runM_unknown_set {m : Type → Type} [Monad m]
    (getEnv : String → m (Option String))
    (readText : String → m (Option String))
    (post : String → String → String → UInt32 → m (Except String String))
    (hash : String → String)
    (appendRecord : String → Json → m Unit)
    (eprintln println : String → m Unit)
    (setName stateFile : String)
    (h : Questions.set setName = none) :
    runM getEnv readText post hash appendRecord eprintln println setName stateFile =
      emitM eprintln println (CliPlan.usageSay .judge) := by
  simp [runM, h]

/-- When the configured deadline does not fit in `UInt32`, `runM` refuses after reading config without reading state, posting, or appending. -/
theorem runM_bad_deadline {m : Type → Type} [Monad m] [LawfulMonad m]
    (readText : String → m (Option String))
    (post : String → String → String → UInt32 → m (Except String String))
    (hash : String → String)
    (appendRecord : String → Json → m Unit)
    (eprintln println : String → m Unit)
    (setName stateFile : String)
    (qs : List (String × JudgeWire.Question))
    (hqs : Questions.set setName = some qs)
    (timeoutStr : String)
    (ht : (configOfEnv [none, none, none, some timeoutStr]).deadline = none) :
    runM (m := m) (fun n => if n = "LUNG_JUDGE_TIMEOUT_MS" then pure (some timeoutStr) else pure none)
      readText post hash appendRecord eprintln println setName stateFile =
      emitM eprintln println (CliPlan.usageSay .judge) := by
  have hcfg : configM (m := m) (fun n => if n = "LUNG_JUDGE_TIMEOUT_MS" then pure (some timeoutStr) else pure none) readText =
      pure (withFileKey (configOfEnv [none, none, none, some timeoutStr]) none) := by
    simp [configM, envNames]
  have hwf : (withFileKey (configOfEnv [none, none, none, some timeoutStr]) none).deadline = none := by
    simpa [withFileKey, configOfEnv, configOf, keyOf] using ht
  simp [runM, hqs, hcfg, hwf]

/-- When the state file cannot be read, `runM` makes no HTTP call, appends the fail-closed record, and emits `judgeSay` (exit 0). -/
theorem runM_absent_state {m : Type → Type} [Monad m] [LawfulMonad m]
    (post : String → String → String → UInt32 → m (Except String String))
    (hash : String → String)
    (appendRecord : String → Json → m Unit)
    (eprintln println : String → m Unit)
    (setName stateFile : String)
    (qs : List (String × JudgeWire.Question))
    (hqs : Questions.set setName = some qs) :
    runM (m := m) (fun _ => pure none) (fun _ => pure none) post hash appendRecord eprintln println setName stateFile =
      (do
        appendRecord (trailOf none none) (JudgeRun.record setName none (failedAll qs) {})
        emitM eprintln println (CliPlan.judgeSay setName (failedAll qs))) := by
  have hd : ({ model := defaultModel, url := defaultUrl, key := "", timeoutMs := defaultTimeoutMs } : Config).deadline = some 100000 := by
    decide +kernel
  simp [runM, hqs, configM_const_none, hd, trailPathM, readStateM_absent, JudgeRun.StateReport.absent,
    stateOfText_none, requestFor_no_state, sendM_none, settleReply_none]

/-- Non-vacuity witnesses in `Id`. -/
example : Id.run (sendM (m := Id) (fun _ _ _ _ => .error "unused") "u" "k" 1 none) = none := rfl
example : Id.run (sendM (m := Id) (fun _ _ _ _ => .error "err") "u" "k" 1 (some "b")) = none := rfl
example : Id.run (configM (m := Id) (fun _ => none) (fun _ => none)) =
    ⟨defaultModel, defaultUrl, "", defaultTimeoutMs⟩ := rfl
example : Id.run (trailPathM (m := Id) (fun n => if n = "LUNG_HOME" then some "/l" else none)) =
    "/l/" ++ journalName := rfl
example : Id.run (readStateM (m := Id) (fun _ => none) (fun s => s) "p") = .absent := rfl
example : Id.run (readStateM (m := Id) (fun _ => some "hi") (fun s => s ++ "!") "p") =
    .ofText "hi" (fun s => s ++ "!") := rfl
example : Id.run (emitM (m := Id) (fun _ => ()) (fun _ => ()) (CliPlan.usageSay .judge)) = 2 := rfl
example : Id.run (runM (m := Id) (fun _ => none) (fun _ => none) (fun _ _ _ _ => .error "unused")
    (fun s => s) (fun _ _ => ()) (fun _ => ()) (fun _ => ()) "nonexistent" "f") = 2 := rfl
example : Id.run (runM (m := Id) (fun _ => none) (fun _ => none) (fun _ _ _ _ => .error "unused")
    (fun s => s) (fun _ _ => ()) (fun _ => ()) (fun _ => ()) "fidelity" "f") = 0 := by
  decide +kernel


/-! ## Raw filesystem, HTTP, and audit-trail hook wrappers (`readTextM`, `postM`, `appendRecordM`, `runLiftM`) -/

/-- **Read a file's text, returning `none` when `readFile` throws.** -/
def readTextM {m : Type → Type} {ε : Type} [Monad m] [MonadExcept ε m]
    (readFile : System.FilePath → m String) (path : String) : m (Option String) :=
  try pure (some (← readFile ⟨path⟩)) catch _ => pure none

/-- A readable file yields `some s`. -/
theorem readTextM_ok {ε : Type} (readFile : System.FilePath → Except ε String)
    (path s : String) (h : readFile ⟨path⟩ = .ok s) :
    readTextM readFile path = .ok (some s) := by
  simp [readTextM, tryCatch, MonadExcept.tryCatch, tryCatchThe, MonadExceptOf.tryCatch, Except.tryCatch, h]; rfl

/-- A file that throws on read yields `none`. -/
theorem readTextM_err {ε : Type} (readFile : System.FilePath → Except ε String)
    (path : String) (e : ε) (h : readFile ⟨path⟩ = .error e) :
    readTextM readFile path = .ok none := by
  simp [readTextM, tryCatch, MonadExcept.tryCatch, tryCatchThe, MonadExceptOf.tryCatch, Except.tryCatch, h]; rfl

/-- **Perform one judge HTTP POST, catching any transport/HTTP exception into `Except.error`.** -/
def postM {m : Type → Type} {ε : Type} [Monad m] [MonadExcept ε m] [ToString ε]
    (httpPost : String → String → String → UInt32 → m String)
    (url key body : String) (timeoutMs : UInt32) : m (Except String String) :=
  try pure (.ok (← httpPost url key body timeoutMs)) catch e => pure (.error (toString e))

/-- A successful POST returns `.ok resp` inside `Except.ok`. -/
theorem postM_ok {ε : Type} [ToString ε]
    (httpPost : String → String → String → UInt32 → Except ε String)
    (url key body resp : String) (timeoutMs : UInt32)
    (h : httpPost url key body timeoutMs = .ok resp) :
    postM httpPost url key body timeoutMs = .ok (.ok resp) := by
  simp [postM, tryCatch, MonadExcept.tryCatch, tryCatchThe, MonadExceptOf.tryCatch, Except.tryCatch, h]; rfl

/-- A failed POST catches the error into `Except.error (toString e)`. -/
theorem postM_err {ε : Type} [ToString ε]
    (httpPost : String → String → String → UInt32 → Except ε String)
    (url key body : String) (timeoutMs : UInt32) (e : ε)
    (h : httpPost url key body timeoutMs = .error e) :
    postM httpPost url key body timeoutMs = .ok (.error (toString e)) := by
  simp [postM, tryCatch, MonadExcept.tryCatch, tryCatchThe, MonadExceptOf.tryCatch, Except.tryCatch, h]; rfl

/-- **Append one JSON audit record durably, creating its parent directory and ignoring write failures.** -/
def appendRecordM {m : Type → Type} {ε : Type} [Monad m] [MonadExcept ε m]
    (createDirAll : System.FilePath → m Unit)
    (appendDurable : String → ByteArray → m Unit)
    (path : String) (j : Json) : m Unit :=
  try
    createDirAll ((System.FilePath.mk path).parent.getD ".")
    appendDurable path (j.compress ++ "\n").toUTF8
  catch _ => pure ()

/-- A failing `createDirAll` is ignored by `appendRecordM`. -/
theorem appendRecordM_dir_err {ε : Type}
    (createDirAll : System.FilePath → Except ε Unit)
    (appendDurable : String → ByteArray → Except ε Unit)
    (path : String) (j : Json) (e : ε)
    (h : createDirAll ((System.FilePath.mk path).parent.getD ".") = .error e) :
    appendRecordM createDirAll appendDurable path j = .ok () := by
  simp [appendRecordM, tryCatch, MonadExcept.tryCatch, tryCatchThe, MonadExceptOf.tryCatch, Except.tryCatch, h]; rfl

/-- A failing `appendDurable` is ignored by `appendRecordM`. -/
theorem appendRecordM_append_err {ε : Type}
    (createDirAll : System.FilePath → Except ε Unit)
    (appendDurable : String → ByteArray → Except ε Unit)
    (path : String) (j : Json) (e : ε)
    (hd : createDirAll ((System.FilePath.mk path).parent.getD ".") = .ok ())
    (ha : appendDurable path (j.compress ++ "\n").toUTF8 = .error e) :
    appendRecordM createDirAll appendDurable path j = .ok () := by
  have ha' : appendDurable path (j.compress.toByteArray ++ "\n".toByteArray) = .error e := by
    simpa [String.toUTF8, String.toByteArray_append] using ha
  simp [appendRecordM, tryCatch, MonadExcept.tryCatch, tryCatchThe, MonadExceptOf.tryCatch, Except.tryCatch,
    bind, Except.bind, hd, ha']; rfl

/-- **Orchestrate `lung-agent judge SET STATEFILE` from raw filesystem, HTTP, and lifted env hooks.** -/
def runLiftM {m base : Type → Type} {ε : Type} [Monad m] [MonadExcept ε m] [ToString ε] [MonadLiftT base m]
    (getEnv : String → base (Option String))
    (readFile : System.FilePath → m String)
    (httpPost : String → String → String → UInt32 → m String)
    (hash : String → String)
    (createDirAll : System.FilePath → m Unit)
    (appendDurable : String → ByteArray → m Unit)
    (eprintln println : String → m Unit)
    (setName stateFile : String) : m UInt32 :=
  runM (fun n => liftM (getEnv n)) (readTextM readFile) (postM httpPost) hash
    (appendRecordM createDirAll appendDurable) eprintln println setName stateFile

/-- `runLiftM` delegates directly to `runM` with `readTextM`, `postM`, and `appendRecordM`. -/
theorem runLiftM_eq {m base : Type → Type} {ε : Type} [Monad m] [MonadExcept ε m] [ToString ε] [MonadLiftT base m]
    (getEnv : String → base (Option String))
    (readFile : System.FilePath → m String)
    (httpPost : String → String → String → UInt32 → m String)
    (hash : String → String)
    (createDirAll : System.FilePath → m Unit)
    (appendDurable : String → ByteArray → m Unit)
    (eprintln println : String → m Unit)
    (setName stateFile : String) :
    runLiftM (m := m) getEnv readFile httpPost hash createDirAll appendDurable eprintln println setName stateFile =
      runM (fun n => liftM (getEnv n)) (readTextM readFile) (postM httpPost) hash
        (appendRecordM createDirAll appendDurable) eprintln println setName stateFile := rfl

/-- An unknown set name refuses via `emitM` with `usageSay .judge` without reading state or posting. -/
theorem runLiftM_unknown_set {m base : Type → Type} {ε : Type} [Monad m] [MonadExcept ε m] [ToString ε] [MonadLiftT base m]
    (getEnv : String → base (Option String))
    (readFile : System.FilePath → m String)
    (httpPost : String → String → String → UInt32 → m String)
    (hash : String → String)
    (createDirAll : System.FilePath → m Unit)
    (appendDurable : String → ByteArray → m Unit)
    (eprintln println : String → m Unit)
    (setName stateFile : String)
    (h : Questions.set setName = none) :
    runLiftM (m := m) getEnv readFile httpPost hash createDirAll appendDurable eprintln println setName stateFile =
      emitM eprintln println (CliPlan.usageSay .judge) := by
  rw [runLiftM_eq, runM_unknown_set _ _ _ _ _ _ _ _ _ h]

/-- Non-vacuity witnesses for `readTextM`, `postM`, `appendRecordM`, and `runLiftM`. -/
example : readTextM (fun _ => (Except.ok "hello" : Except String String)) "/p" = .ok (some "hello") :=
  readTextM_ok _ "/p" "hello" rfl
example : readTextM (fun _ => (Except.error "enoent" : Except String String)) "/p" = .ok none :=
  readTextM_err _ "/p" "enoent" rfl
example : postM (fun _ _ _ _ => (Except.ok "{}" : Except String String)) "u" "k" "b" 10 = .ok (.ok "{}") :=
  postM_ok _ "u" "k" "b" "{}" 10 rfl
example : postM (fun _ _ _ _ => (Except.error "timeout" : Except String String)) "u" "k" "b" 10 = .ok (.error "timeout") :=
  postM_err _ "u" "k" "b" 10 "timeout" rfl
example : appendRecordM (fun _ => (Except.error "rofs" : Except String Unit)) (fun _ _ => .ok ()) "/a/b.jsonl" (Json.mkObj []) = .ok () :=
  appendRecordM_dir_err _ _ "/a/b.jsonl" (Json.mkObj []) "rofs" rfl
example : appendRecordM (fun _ => (Except.ok () : Except String Unit)) (fun _ _ => .error "eio") "/a/b.jsonl" (Json.mkObj []) = .ok () :=
  appendRecordM_append_err _ _ "/a/b.jsonl" (Json.mkObj []) "eio" rfl rfl
example : Id.run (ExceptT.run (runLiftM (m := ExceptT String Id) (base := Id) (fun _ => none)
    (fun _ => throw "enoent") (fun _ _ _ _ => throw "unused") (fun s => s)
    (fun _ => pure ()) (fun _ _ => pure ()) (fun _ => pure ()) (fun _ => pure ())
    "nonexistent" "f")) = .ok 2 := rfl
example : Id.run (ExceptT.run (runLiftM (m := ExceptT String Id) (base := Id) (fun _ => none)
    (fun _ => throw "enoent") (fun _ _ _ _ => throw "unused") (fun s => s)
    (fun _ => pure ()) (fun _ _ => pure ()) (fun _ => pure ()) (fun _ => pure ())
    "fidelity" "f")) = .ok 0 := by
  rfl

/-! ## Concrete `IO` wrappers (`ioReadText?`, `ioPost`, `ioPostC`, `ioSend`, `ioSendC`, `ioConfig`, `ioTrailPath`, `ioAppendRecord`, `ioReadState`, `ioEmit`, `ioRun`, `ioRunC`) -/

/-- Concrete `IO` state-file reader: reads `path` via `IO.FS.readFile`, returning `none` on error. -/
def ioReadText? : String → IO (Option String) :=
  readTextM IO.FS.readFile

/-- Concrete `IO` judge HTTP POST wrapper over a raw `httpPost` hook. -/
def ioPost (httpPost : String → String → String → UInt32 → IO String) :
    String → String → String → UInt32 → IO (Except String String) :=
  postM httpPost

/-- Concrete `IO` judge HTTP POST wrapper over a cancel-parameterized `httpPost` hook (passing `HttpPlan.cancelNone`). -/
def ioPostC (httpPost : String → String → String → UInt32 → UInt32 → IO String) :
    String → String → String → UInt32 → IO (Except String String) :=
  ioPost (fun url key body timeoutMs => httpPost url key body timeoutMs HttpPlan.cancelNone)

/-- Concrete `IO` judge `send` wrapper over a raw `httpPost` hook. -/
def ioSend (httpPost : String → String → String → UInt32 → IO String) :
    String → String → UInt32 → Option String → IO (Option Json) :=
  sendM (ioPost httpPost)

/-- Concrete `IO` judge `send` wrapper over a cancel-parameterized `httpPost` hook (passing `HttpPlan.cancelNone`). -/
def ioSendC (httpPost : String → String → String → UInt32 → UInt32 → IO String) :
    String → String → UInt32 → Option String → IO (Option Json) :=
  ioSend (fun url key body timeoutMs => httpPost url key body timeoutMs HttpPlan.cancelNone)

/-- Concrete `IO` judge configuration reader using `IO.getEnv` and `ioReadText?`. -/
def ioConfig : IO Config :=
  configM (fun n => (IO.getEnv n : IO (Option String))) ioReadText?

/-- Concrete `IO` audit-trail path resolver using `IO.getEnv`. -/
def ioTrailPath : IO String :=
  trailPathM (fun n => (IO.getEnv n : IO (Option String)))

/-- Concrete `IO` durable audit-record appender over `appendDurable`. -/
def ioAppendRecord (appendDurable : String → ByteArray → IO Unit) : String → Json → IO Unit :=
  appendRecordM IO.FS.createDirAll appendDurable

/-- Concrete `IO` state-file report reader over a pure `hash` function. -/
def ioReadState (hash : String → String) : String → IO JudgeRun.StateReport :=
  readStateM ioReadText? hash

/-- Concrete `IO` CLI output emitter using `IO.eprintln` and `IO.println`. -/
def ioEmit : CliPlan.Output → IO UInt32 :=
  emitM IO.eprintln IO.println

/-- Concrete `IO` orchestrator for `lung-agent judge SET STATEFILE` over raw `httpPost`, `hash`, and `appendDurable` hooks. -/
def ioRun (httpPost : String → String → String → UInt32 → IO String) (hash : String → String)
    (appendDurable : String → ByteArray → IO Unit) : String → String → IO UInt32 :=
  runLiftM IO.getEnv IO.FS.readFile httpPost hash IO.FS.createDirAll appendDurable IO.eprintln IO.println

/-- Concrete `IO` orchestrator for `lung-agent judge SET STATEFILE` over a cancel-parameterized `httpPost` hook (passing `HttpPlan.cancelNone`). -/
def ioRunC (httpPost : String → String → String → UInt32 → UInt32 → IO String) (hash : String → String)
    (appendDurable : String → ByteArray → IO Unit) : String → String → IO UInt32 :=
  ioRun (fun url key body timeoutMs => httpPost url key body timeoutMs HttpPlan.cancelNone) hash appendDurable

theorem ioReadText?_eq : ioReadText? = readTextM IO.FS.readFile := rfl

theorem ioPost_eq (httpPost : String → String → String → UInt32 → IO String) :
    ioPost httpPost = postM httpPost := rfl

theorem ioPostC_eq (httpPost : String → String → String → UInt32 → UInt32 → IO String) :
    ioPostC httpPost = ioPost (fun url key body timeoutMs => httpPost url key body timeoutMs HttpPlan.cancelNone) := rfl

theorem ioSend_eq (httpPost : String → String → String → UInt32 → IO String) :
    ioSend httpPost = sendM (ioPost httpPost) := rfl

theorem ioSendC_eq (httpPost : String → String → String → UInt32 → UInt32 → IO String) :
    ioSendC httpPost = ioSend (fun url key body timeoutMs => httpPost url key body timeoutMs HttpPlan.cancelNone) := rfl

theorem ioSend_none (httpPost : String → String → String → UInt32 → IO String)
    (url key : String) (bound : UInt32) :
    ioSend httpPost url key bound none =
      (do let sent ← pure (none : Option (Except String String)); pure (sent.bind replyOf)) := rfl

theorem ioSendC_none (httpPost : String → String → String → UInt32 → UInt32 → IO String)
    (url key : String) (bound : UInt32) :
    ioSendC httpPost url key bound none =
      (do let sent ← pure (none : Option (Except String String)); pure (sent.bind replyOf)) := rfl

theorem ioConfig_eq :
    ioConfig = configM (fun n => (IO.getEnv n : IO (Option String))) ioReadText? := rfl

theorem ioTrailPath_eq :
    ioTrailPath = trailPathM (fun n => (IO.getEnv n : IO (Option String))) := rfl

theorem ioAppendRecord_eq (appendDurable : String → ByteArray → IO Unit) :
    ioAppendRecord appendDurable = appendRecordM IO.FS.createDirAll appendDurable := rfl

theorem ioReadState_eq (hash : String → String) :
    ioReadState hash = readStateM ioReadText? hash := rfl

theorem ioEmit_eq : ioEmit = emitM IO.eprintln IO.println := rfl

theorem ioEmit_empty (code : Nat) :
    ioEmit { exit := code } =
      (do ([] : List String).forM IO.eprintln; ([] : List String).forM IO.println; pure code.toUInt32) := rfl

theorem ioRun_eq (httpPost : String → String → String → UInt32 → IO String) (hash : String → String)
    (appendDurable : String → ByteArray → IO Unit) :
    ioRun httpPost hash appendDurable =
      runLiftM IO.getEnv IO.FS.readFile httpPost hash IO.FS.createDirAll appendDurable IO.eprintln IO.println := rfl

theorem ioRun_unknown_set (httpPost : String → String → String → UInt32 → IO String)
    (hash : String → String) (appendDurable : String → ByteArray → IO Unit)
    (setName stateFile : String) (h : Questions.set setName = none) :
    ioRun httpPost hash appendDurable setName stateFile =
      ioEmit (CliPlan.usageSay .judge) := by
  rw [ioRun_eq, ioEmit_eq, runLiftM_unknown_set IO.getEnv IO.FS.readFile httpPost hash IO.FS.createDirAll appendDurable IO.eprintln IO.println setName stateFile h]

theorem ioRunC_eq (httpPost : String → String → String → UInt32 → UInt32 → IO String)
    (hash : String → String) (appendDurable : String → ByteArray → IO Unit) :
    ioRunC httpPost hash appendDurable =
      ioRun (fun url key body timeoutMs => httpPost url key body timeoutMs HttpPlan.cancelNone) hash appendDurable := rfl

theorem ioRunC_unknown_set (httpPost : String → String → String → UInt32 → UInt32 → IO String)
    (hash : String → String) (appendDurable : String → ByteArray → IO Unit)
    (setName stateFile : String) (h : Questions.set setName = none) :
    ioRunC httpPost hash appendDurable setName stateFile =
      ioEmit (CliPlan.usageSay .judge) :=
  ioRun_unknown_set _ hash appendDurable setName stateFile h

/-- Non-vacuity witness: `ioSend_none`, `ioSendC_none`, `ioEmit_empty`, `ioRun_unknown_set`, and `ioRunC_unknown_set` hold with concrete `IO` hooks. -/
example (httpPost : String → String → String → UInt32 → IO String)
    (httpPostC : String → String → String → UInt32 → UInt32 → IO String)
    (hash : String → String) (appendDurable : String → ByteArray → IO Unit) :
    ioSend httpPost "u" "k" 1 none =
      (do let sent ← pure (none : Option (Except String String)); pure (sent.bind replyOf)) ∧
    ioSendC httpPostC "u" "k" 1 none =
      (do let sent ← pure (none : Option (Except String String)); pure (sent.bind replyOf)) ∧
    ioEmit { exit := 2 } =
      (do ([] : List String).forM IO.eprintln; ([] : List String).forM IO.println; pure (2 : UInt32)) ∧
    ioRun httpPost hash appendDurable "nonexistent" "f" = ioEmit (CliPlan.usageSay .judge) ∧
    ioRunC httpPostC hash appendDurable "nonexistent" "f" = ioEmit (CliPlan.usageSay .judge) :=
  ⟨ioSend_none httpPost "u" "k" 1, ioSendC_none httpPostC "u" "k" 1, ioEmit_empty 2,
   ioRun_unknown_set httpPost hash appendDurable "nonexistent" "f" rfl,
   ioRunC_unknown_set httpPostC hash appendDurable "nonexistent" "f" rfl⟩

end LungSpec.JudgeRead
