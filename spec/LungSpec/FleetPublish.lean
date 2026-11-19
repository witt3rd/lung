import Lean.Data.Json
import LungSpec.FleetViewRun
import LungSpec.QueueCli
import LungSpec.QueueConn
import LungSpec.ServeRun
/-! # LungSpec.FleetPublish: `lung-queue fleet-publish TENANT` as a program the interpreter only performs

The view of `fleet-view` (`LungSpec.FleetViewRun.runWith`: the same document, byte for byte) sent to the console's edge ingest as ONE authenticated `PUT` of the whole snapshot (the edge computes the deltas). The boundary (`Lung.PoolQueue`) makes the one
`PUT` (`substrate/http.c`, TLS, the same client as the model's) and writes one file; every branch is HERE. Nothing here names a host, a project, a person or a service, and nothing reads a clock.

* THE PROFILE (`settingsOf`), three typed keys read by a specified reader, none with a default of ours: `fleet_ingest_url` (the URL to `PUT` to), `fleet_ingest_token_env` (the NAME of the environment variable that holds the bearer token: a name, never a value, so no secret is in a profile, an argument or a log) and
  `fleet_publish_timeout_ms` (the transport's silence deadline, a positive whole number of milliseconds that fits the substrate's 32-bit word: the harm it prevents is a hung connection holding the timer's unit). An absent key is a refusal that names it and says it is missing; a value of the wrong type is a refusal that names it.
* THE TOKEN (`tokenOf`): the variable the profile names, read from the environment; unset or empty is a refusal that names the VARIABLE (never a value). The token goes to the transport and to nothing else: `publishPlan` has no token among its inputs, so no line it returns can hold it.
* THE PLAN (`publishPlan`, a function of the new view's canonical form, the last published canonical form (the stored file, or none) and the response; no clock): `step` is SEND or SKIP (skip only when the new form IS the last published one); an accepted response (a 2xx) stores the
  canonical form; a rejection (`rejected`, the status and the edge's body) or a transport failure (`unreachable`) stores NOTHING, so the next run sends again, and exits nonzero (10 and 3: `QueueCli.exitNo`, `exitUnreachable`). The edge's body (a 422's typed refusal list) is printed VERBATIM on its own line of stderr.
* THE RESPONSE (`responseOf`): the substrate answers a 2xx with the body and anything else as `lung:TAG:RETRY_MS:MESSAGE` (a typed record of our own transport: the tag `http<status>` carries the status); only that grammar is read, never the edge's prose.
* THE PROGRAM (`run`): the profile, the token, then the view (the first failure ends the run, exit 2 or 3, as `fleet-view`), then the stored form, then at most one `PUT`, then the plan's lines, then the store of the new form after a 2xx only.

Proved (each beside a non-vacuity witness): `step_skip_iff`, `publishPlan_skips_only_when_equal` (SKIP only when the canonical forms are equal), `publishPlan_skip_ignores_response`; `publishPlan_store` (the stored form is updated only after a 2xx, and then to the new form),
`publishPlan_failure_keeps` (a failure never updates it and exits nonzero), `publishPlan_body_verbatim`, `publishPlan_congr` (a function of its inputs); `textOf_missing`, `timeoutOf_zero`, `timeoutOf_ok`, `timeoutOf_too_big`, `settingsOf_ok` (the profile's keys); `tokenOf_unset` and `tokenOf_ok`;
`responseOf_ok`, `responseOf_rejected`, `responseOf_transport` and `responseOf_other` (the substrate's record read; their witnesses are `#guard`s, because the kernel does not evaluate `String.splitOn`). -/
namespace LungSpec.FleetPublish
open Lean

/-! ## The profile -/

/-- The host profile's key for the URL of the edge ingest. -/
def urlKey : String := "fleet_ingest_url"
/-- The host profile's key for the NAME of the environment variable that holds the bearer token. -/
def tokenEnvKey : String := "fleet_ingest_token_env"
/-- The host profile's key for the transport's silence deadline, in milliseconds. -/
def timeoutKey : String := "fleet_publish_timeout_ms"

/-- The refusal for an absent key: it names the key and says it is missing. -/
def missingText (k : String) : String := s!"lung-queue: fleet-publish: the host profile has no `{k}`: the key is missing; set it in the host profile (there is no default)"

/-- The refusal for a value of the wrong type: it names the key. -/
def badText (k want : String) : String := s!"lung-queue: fleet-publish: the host profile's `{k}` is not {want}"

/-- A non-empty text key of the profile. -/
def textOf (prof : Json) (k : String) : Except String String :=
  match prof.getObjVal? k with
  | .error _ => .error (missingText k)
  | .ok .null => .error (missingText k)
  | .ok (.str s) => if s = "" then .error (badText k "a non-empty text") else .ok s
  | .ok _ => .error (badText k "a non-empty text")

/-- The substrate's deadline is a 32-bit number of milliseconds (zero would mean ITS default, which is not ours to have). -/
def maxTimeoutMs : Nat := 4294967295

/-- The transport's deadline: a positive whole number of milliseconds that fits the substrate's word. -/
def timeoutOf (prof : Json) : Except String Nat :=
  match prof.getObjVal? timeoutKey with
  | .error _ => .error (missingText timeoutKey)
  | .ok .null => .error (missingText timeoutKey)
  | .ok v =>
    match v.getNat? with
    | .ok n => if 0 < n ∧ n ≤ maxTimeoutMs then .ok n else .error (badText timeoutKey "a positive whole number of milliseconds that fits 32 bits")
    | .error _ => .error (badText timeoutKey "a positive whole number of milliseconds that fits 32 bits")

/-- What the profile says about where and how to publish. -/
structure Settings where
  url : String
  tokenEnv : String
  timeoutMs : Nat
  deriving DecidableEq, Repr

/-- The three keys, the first one that is wrong refusing. -/
def settingsOf (prof : Json) : Except String Settings :=
  match textOf prof urlKey with
  | .error e => .error e
  | .ok url =>
    match textOf prof tokenEnvKey with
    | .error e => .error e
    | .ok tokenEnv =>
      match timeoutOf prof with
      | .error e => .error e
      | .ok timeoutMs => .ok { url, tokenEnv, timeoutMs }

theorem textOf_missing (prof : Json) (k e : String) (h : prof.getObjVal? k = .error e) : textOf prof k = .error (missingText k) := by
  simp [textOf, h]

theorem timeoutOf_zero : timeoutOf (Json.mkObj [(timeoutKey, Json.num 0)]) = .error (badText timeoutKey "a positive whole number of milliseconds that fits 32 bits") := by decide +kernel

theorem timeoutOf_ok : timeoutOf (Json.mkObj [(timeoutKey, Json.num 5000)]) = .ok 5000 := by decide +kernel

theorem timeoutOf_too_big : timeoutOf (Json.mkObj [(timeoutKey, Json.num 4294967296)]) = .error (badText timeoutKey "a positive whole number of milliseconds that fits 32 bits") := by decide +kernel

theorem settingsOf_ok : settingsOf (Json.mkObj [(urlKey, Json.str "https://e.example/in"), (tokenEnvKey, Json.str "T"), (timeoutKey, Json.num 5000)]) = .ok ⟨"https://e.example/in", "T", 5000⟩ := by decide +kernel

/-- Non-vacuity of `textOf_missing`: the empty profile lacks each key, and the refusal names it. -/
example : settingsOf (Json.mkObj []) = .error (missingText urlKey) := by decide +kernel
example : settingsOf (Json.mkObj [(urlKey, Json.str "u")]) = .error (missingText tokenEnvKey) := by decide +kernel
example : settingsOf (Json.mkObj [(urlKey, Json.str "u"), (tokenEnvKey, Json.str "T")]) = .error (missingText timeoutKey) := by decide +kernel
example : settingsOf (Json.mkObj [(urlKey, Json.num 1), (tokenEnvKey, Json.str "T"), (timeoutKey, Json.num 1)]) = .error (badText urlKey "a non-empty text") := by decide +kernel

/-! ## The token -/

/-- The token from the variable the profile names: unset or empty is a refusal that names the VARIABLE. -/
def tokenOf (name : String) (v : Option String) : Except String String :=
  match v with
  | some t => if t = "" then .error s!"lung-queue: fleet-publish: the environment variable {name} (named by `{tokenEnvKey}`) is empty" else .ok t
  | none => .error s!"lung-queue: fleet-publish: the environment variable {name} (named by `{tokenEnvKey}`) is not set"

theorem tokenOf_unset (name : String) : tokenOf name none = .error s!"lung-queue: fleet-publish: the environment variable {name} (named by `{tokenEnvKey}`) is not set" := rfl

theorem tokenOf_ok (name t : String) (h : t ≠ "") : tokenOf name (some t) = .ok t := by
  simp [tokenOf, h]

/-- Non-vacuity of `tokenOf_ok`: a token exists. -/
example : tokenOf "T" (some "abc") = .ok "abc" := by decide +kernel

/-! ## The response -/

/-- What the edge (or the transport) answered. -/
inductive Response where
  /-- A 2xx. -/
  | accepted
  /-- Any other status, with the edge's body. -/
  | rejected (status : Nat) (body : String)
  /-- No answer: the connection, the TLS handshake, the deadline or the framing failed. -/
  | unreachable (words : String)
  deriving DecidableEq, Repr

/-- The body of a refused call: the substrate's message is `http status N: BODY`. -/
def bodyOf (n : Nat) (msg : String) : String :=
  let pre := s!"http status {n}: "
  if msg.startsWith pre then (msg.drop pre.length).toString else msg

/-- The substrate's answer read: a body is a 2xx; an error is `lung:TAG:RETRY_MS:MESSAGE` and the tag `http<status>` is a refusal by the edge, every other tag (and any other text) a failure to get an answer. -/
def responseOf : Except String String → Response
  | .ok _ => .accepted
  | .error e =>
    match e.splitOn ":" with
    | "lung" :: tag :: _ :: rest =>
      let msg := ":".intercalate rest
      if tag.startsWith "http" then
        match (tag.drop 4).toNat? with
        | some n => .rejected n (bodyOf n msg)
        | none => .unreachable msg
      else .unreachable msg
    | _ => .unreachable e

theorem responseOf_ok (b : String) : responseOf (.ok b) = .accepted := rfl

/-- **A status is a refusal by the edge**: the substrate's record with an `http<status>` tag is `rejected` with that status. -/
theorem responseOf_rejected (e tag ra : String) (rest : List String) (n : Nat) (hs : e.splitOn ":" = "lung" :: tag :: ra :: rest)
    (ht : tag.startsWith "http" = true) (hn : (tag.drop 4).toNat? = some n) : responseOf (.error e) = .rejected n (bodyOf n (":".intercalate rest)) := by
  simp [responseOf, hs, ht, hn]

/-- **Any other tag is no answer**: a connection, a handshake, a deadline or a framing failure is `unreachable`. -/
theorem responseOf_transport (e tag ra : String) (rest : List String) (hs : e.splitOn ":" = "lung" :: tag :: ra :: rest)
    (ht : tag.startsWith "http" = false) : responseOf (.error e) = .unreachable (":".intercalate rest) := by
  simp [responseOf, hs, ht]

/-- A text that is not the substrate's record is no answer either, whole. -/
theorem responseOf_other (e : String) (h : ∀ tag ra rest, e.splitOn ":" ≠ "lung" :: tag :: ra :: rest) : responseOf (.error e) = .unreachable e := by
  simp only [responseOf]

/- Non-vacuity of the three (the kernel does not evaluate `String.splitOn`, so these are checked by `#guard`, which runs the compiled reader): a 422 with a refusal list, a 401 with no body, a transport failure, a deadline, a text of no grammar, a non-numeric status. -/
#guard responseOf (.error "lung:http422:-1:http status 422: [\"a: bad\",\"b\"]") == .rejected 422 "[\"a: bad\",\"b\"]"
#guard responseOf (.error "lung:http401:-1:http status 401: ") == .rejected 401 ""
#guard responseOf (.error "lung:transport:-1:connect failed") == .unreachable "connect failed"
#guard responseOf (.error "lung:timeout:-1:timeout") == .unreachable "timeout"
#guard responseOf (.error "boom") == .unreachable "boom"
#guard responseOf (.error "lung:httpx:-1:m") == .unreachable "m"



/-! ## The plan -/

/-- Send the snapshot, or not. -/
inductive Action where
  | send | skip
  deriving DecidableEq, Repr

/-- SKIP exactly when the new canonical form is the last published one. -/
def step (doc : String) (last : Option String) : Action := if last = some doc then .skip else .send

theorem step_skip_iff (doc : String) (last : Option String) : step doc last = .skip ↔ last = some doc := by
  unfold step; split <;> simp_all

/-- What the command does after the response: whether the `PUT` was made, the form to store (none: leave the stored file as it is), the lines for standard output and for standard error, and the exit code. -/
structure Plan where
  send : Bool
  store : Option String
  out : List String
  err : List String
  exit : Nat
  deriving DecidableEq, Repr

/-- The line for an unchanged view. -/
def skipText : String := "lung-queue: fleet-publish: the view is the same as the last published one: nothing sent"
/-- The line for a published view. -/
def publishedText (bytes : Nat) : String := s!"lung-queue: fleet-publish: published ({bytes} bytes)"
/-- The headline of a refusal by the edge. -/
def rejectedText (status : Nat) : String := s!"lung-queue: fleet-publish: the edge refused the view (status {status}); the stored form is unchanged"
/-- The headline of a failure to get an answer. -/
def unreachableText (words : String) : String := s!"lung-queue: fleet-publish: the edge cannot be reached: {words}; the stored form is unchanged"

/-- THE POLICY. `doc` is the new view's canonical form, `last` the last published one, `r` the response to the `PUT` (it is looked at only when the plan sends). -/
def publishPlan (doc : String) (last : Option String) (r : Response) : Plan :=
  match step doc last with
  | .skip => ⟨false, none, [skipText], [], QueueCli.exitOk⟩
  | .send =>
    match r with
    | .accepted => ⟨true, some doc, [publishedText doc.utf8ByteSize], [], QueueCli.exitOk⟩
    | .rejected n body => ⟨true, none, [], rejectedText n :: (if body = "" then [] else [body]), QueueCli.exitNo⟩
    | .unreachable w => ⟨true, none, [], [unreachableText w], QueueCli.exitUnreachable⟩

/-- **SKIP only when the canonical forms are equal** (and nothing is sent then). -/
theorem publishPlan_skips_only_when_equal (doc : String) (last : Option String) (r : Response) :
    (publishPlan doc last r).send = false ↔ last = some doc := by
  unfold publishPlan
  rw [← step_skip_iff]
  cases h : step doc last <;> cases r <;> simp

/-- A skipped view ignores the response (none was asked for), stores nothing and exits 0. -/
theorem publishPlan_skip_ignores_response (doc : String) (r r' : Response) : publishPlan doc (some doc) r = publishPlan doc (some doc) r' := by
  simp [publishPlan, step]

/-- **The stored form is updated only after a 2xx**, and then to the new canonical form of a view that was sent. -/
theorem publishPlan_store (doc : String) (last : Option String) (r : Response) (x : String) (h : (publishPlan doc last r).store = some x) :
    r = .accepted ∧ x = doc ∧ last ≠ some doc := by
  unfold publishPlan at h
  cases hs : step doc last <;> cases r <;> simp_all [step]
  all_goals first | (exact fun hl => by simp_all) | skip

/-- **A failure never updates the stored form and exits nonzero**: a refusal by the edge exits 10, an unreachable edge 3. -/
theorem publishPlan_failure_keeps (doc : String) (last : Option String) (r : Response) (h : last ≠ some doc) (hr : r ≠ .accepted) :
    (publishPlan doc last r).store = none ∧ (publishPlan doc last r).exit ≠ QueueCli.exitOk := by
  have hs : step doc last = .send := by simp [step, h]
  cases r <;> simp_all [publishPlan, QueueCli.exitNo, QueueCli.exitUnreachable, QueueCli.exitOk]

/-- **The edge's refusal list is printed verbatim**: the body is a line of stderr, as the edge wrote it. -/
theorem publishPlan_body_verbatim (doc : String) (last : Option String) (n : Nat) (body : String) (h : last ≠ some doc) (hb : body ≠ "") :
    body ∈ (publishPlan doc last (.rejected n body)).err := by
  have hs : step doc last = .send := by simp [step, h]
  simp [publishPlan, hs, hb]

/-- **A function of its inputs**: the plan is the same for the same view, the same stored form and the same response (there is no clock, no file and no environment among them). -/
theorem publishPlan_congr {d d' : String} {l l' : Option String} {r r' : Response} (hd : d = d') (hl : l = l') (hr : r = r') :
    publishPlan d l r = publishPlan d' l' r' := by subst hd hl hr; rfl

/-- Non-vacuity of every theorem above: each case the policy has, concretely. -/
example : publishPlan "d" none .accepted = ⟨true, some "d", [publishedText 1], [], QueueCli.exitOk⟩ := by decide +kernel
example : publishPlan "d" (some "d") .accepted = ⟨false, none, [skipText], [], QueueCli.exitOk⟩ := by decide +kernel
example : publishPlan "d" (some "old") (.rejected 422 "[\"x\"]") = ⟨true, none, [], [rejectedText 422, "[\"x\"]"], QueueCli.exitNo⟩ := by decide +kernel
example : publishPlan "d" (some "old") (.unreachable "w") = ⟨true, none, [], [unreachableText "w"], QueueCli.exitUnreachable⟩ := by decide +kernel
example : step "d" none = .send ∧ step "d" (some "e") = .send ∧ step "d" (some "d") = .skip := by decide +kernel

/-! ## The program -/

/-- What the program asks of the world, on top of `fleet-view`'s: the one `PUT` (URL, token, deadline in milliseconds, body: the substrate's answer) and the write of the stored form (path, text: whether it was written). -/
structure Ports (m : Type → Type) where
  view : FleetViewRun.Ports m
  put : String → String → Nat → String → m (Except String String)
  store : String → String → m Bool

/-- Where the last published canonical form is kept: a file of the home directory. -/
def storedPathOf (home : String) : String := s!"{home}/fleet-published.json"

/-- The refusal of a stored form that could not be written (the view WAS published). -/
def storeFailText (path : String) : String := s!"lung-queue: fleet-publish: the view was published but the stored form {path} could not be written"

/-- `lung-queue fleet-publish TENANT`: the profile's three keys, the token, the view, the stored form, at most one `PUT`, the plan's lines, and the new form stored after a 2xx. -/
def run {m : Type → Type} [Monad m] (p : Ports m) (tenant : String) : m Nat := do
  let home := ServeRun.homeOf (QueueCli.nonEmpty (← p.view.env "LUNG_HOME")) (← p.view.env "HOME")
  let prof ← p.view.readFile (QueueConn.profilePathOf (← p.view.env "LUNG_HOST_PROFILE") home)
  match settingsOf (QueueConn.profileJson (prof.getD "")) with
  | .error w => do p.view.errLine w; pure QueueCli.exitRefused
  | .ok s =>
    match tokenOf s.tokenEnv (← p.view.env s.tokenEnv) with
    | .error w => do p.view.errLine w; pure QueueCli.exitRefused
    | .ok token =>
      FleetViewRun.runWith p.view tenant fun doc => do
        let path := storedPathOf home
        let last ← p.view.readFile path
        let resp ← match step doc last with
          | .skip => pure Response.accepted
          | .send => do pure (responseOf (← p.put s.url token s.timeoutMs doc))
        let pl := publishPlan doc last resp
        pl.out.forM p.view.out
        pl.err.forM p.view.errLine
        match pl.store with
        | none => pure pl.exit
        | some t =>
          if ← p.store path t then pure pl.exit
          else do p.view.errLine (storeFailText path); pure QueueCli.exitRefused

end LungSpec.FleetPublish
