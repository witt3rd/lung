import LungSpec.CopilotNetRead
import LungSpec.WireError
import LeanJson.Parse
/-! # The next step and monadic orchestration of the Copilot network exchanges (decision 0043)

`Lung.CopilotNet` is a sequence of effects: minting a Copilot bearer token, and running the
device-code login (ask for a code, show it, then loop: sleep, poll, store). The pure step
decisions and the monadic orchestration (`mintM`, `pollStepM`, `pollLoopM`, `loginM`) live here,
so `Lung.CopilotNet` only binds `IO` ports (`httpRequest`, `monoMsNow`, `sleep`, `save`, `eprintln`).

* **`nap`** is the next step of the wait: `some ms` (sleep that long, then poll) while the grant is alive, `none` (the flow is over) once its lifetime has passed
  (`nap_alive`, `nap_expired`). The sleep is always the interval in force (`nap_sleeps_interval`).
* **`expiredMessage`** and **`loggedInMessage`** are the two things the flow ends by saying; the expiry is a refusal, never a default token.
* **`mintM`**: exchanges a refresh token for `(bearer, expiresAt)` over an HTTP GET port, mapping
  transport/HTTP errors through `WireError.classify` and `CopilotNetRead.mintFailure` (`mintM_ok`, `mintM_http_err`, `mintM_bad_body`).
* **`pollStepM`** / **`pollLoopM`**: performs one sleep-and-poll step (`pollStepM_expired`, `pollStepM_token`, `pollStepM_wait`, `pollStepM_bad_reply`) and repeats until a token is saved or an error is raised.
* **`httpGetExceptM` / `mintWithHttpM`**: wraps a raw HTTP request port with `tryCatch` into `Except String String` and drives `mintM` with `throw`, so `Lung.CopilotNet.mint` only passes `Lung.httpRequest` (`httpGetExceptM_ok`, `httpGetExceptM_err`, `mintWithHttpM_ok`, `mintWithHttpM_http_err`, `mintWithHttpM_bad_body`).
* **`loginM`** / **`loginWithHttpM`**: requests a device code, decodes the grant, prints the user prompt, and runs `pollLoopM` (`loginM_ok`, `loginM_bad_grant`, `loginWithHttpM_bad_grant`, `loginWithHttpM_ok`).
* **`ioMint`** / **`ioLogin`**: concrete `IO` port assembly over `IO.monoMsNow`, `IO.sleep`, `IO.eprintln`, `IO.userError`, an HTTP request port, and a credential store (`ioMint_eq`, `ioLogin_eq`, `ioLogin_bad_grant`, `ioMint_ok`, `ioMint_http_err`).

Not proved: that the `IO` interpreter's HTTP transport, monotonic clock, sleep, and credential store
behave as specified (they need the live GitHub service). `Lung.CopilotNet` is covered by `DeviceFlowCheck`
for the reading it composes.

incubating: none (specific to lung's Copilot OAuth exchange). -/
namespace LungSpec.CopilotNetFlow
open LungSpec LungSpec.CopilotLogin LungSpec.CopilotNetRead LungSpec.DeviceFlow

/-- The next step of the wait: how long to sleep before the next poll (milliseconds), or `none` when the grant's lifetime (seconds) has passed since `t0` (monotonic milliseconds). -/
def nap (t0 now expiresIn interval : Nat) : Option UInt32 :=
  (if withinLife t0 now expiresIn then some (sleepMs interval) else none)

theorem nap_alive {t0 now e i : Nat} (h : withinLife t0 now e = true) : nap t0 now e i = some (sleepMs i) := by
  simp [nap, h]

theorem nap_expired {t0 now e i : Nat} (h : withinLife t0 now e = false) : nap t0 now e i = none := by
  simp [nap, h]

theorem nap_sleeps_interval (t0 now e i : Nat) (ms : UInt32) (h : nap t0 now e i = some ms) : ms = sleepMs i := by
  unfold nap at h
  by_cases hw : withinLife t0 now e = true
  · simp [hw] at h; exact h.symm
  · simp [hw] at h

example : nap 100 100 900 5 = some 5000 := by decide
example : nap 100 900100 900 5 = none := by decide

/-- What the flow says when the grant ran out before the user approved. -/
def expiredMessage : String := "device code expired; try again"

/-- What the flow says when a token was stored. -/
def loggedInMessage : String := "Logged in."

example : loggedInMessage = "Logged in." := rfl
example : expiredMessage ≠ loggedInMessage := by decide

/-- Parse raw JSON text from an OAuth endpoint using `LeanJson.parseFast`, mapping any parse error to `DeviceFlow.notJson`. -/
def parseOAuthReply (text : String) : Except String LeanJson.Value :=
  parsedOf (LeanJson.parseFast text.toUTF8)

/-- Exchange a GitHub refresh token for a Copilot bearer token over abstract HTTP and error ports. -/
def mintM {m : Type → Type} [Monad m]
    (httpGet : String → String → String → m (Except String String))
    (fail : {α : Type} → String → m α)
    (refresh : String) : m (String × Nat) := do
  match ← httpGet tokenUrl refresh editorHeaders with
  | .error err => fail (mintFailure (WireError.classify err).1.cls)
  | .ok body =>
    match parseMint body with
    | .ok pair => pure pair
    | .error e => fail e

/-- Outcome of one device-code poll step: either finished (token saved) or continue polling at `nextInterval`. -/
inductive PollStep where
  | done
  | again (nextInterval : Nat)
  deriving DecidableEq, Repr

/-- Perform one device-code poll step: check expiry, sleep, POST poll request, decode reply, and save on token. -/
def pollStepM {m : Type → Type} [Monad m]
    (monoMsNow : m Nat)
    (sleep : UInt32 → m Unit)
    (httpPost : String → String → String → String → m String)
    (save : String → Login → m Unit)
    (eprintln : String → m Unit)
    (fail : {α : Type} → String → m α)
    (profile : String) (t0 : Nat) (g : Grant) (interval : Nat) : m PollStep := do
  let now ← monoMsNow
  match nap t0 now g.expiresIn interval with
  | none => fail expiredMessage
  | some ms =>
    sleep ms
    let r ← httpPost accessTokenUrl jsonHeaders formType (pollBody g.deviceCode)
    match (parseOAuthReply r).bind (step · interval) with
    | .error e => fail e
    | .ok (.inr next) => pure (.again next)
    | .ok (.inl tok) =>
      save profile (Login.fresh tok)
      eprintln loggedInMessage
      pure .done

/-- Repeat `pollStepM` until a token is obtained and saved or `fail` aborts the flow. -/
partial def pollLoopM {m : Type → Type} [Monad m]
    (monoMsNow : m Nat)
    (sleep : UInt32 → m Unit)
    (httpPost : String → String → String → String → m String)
    (save : String → Login → m Unit)
    (eprintln : String → m Unit)
    (fail : {α : Type} → String → m α)
    (profile : String) (t0 : Nat) (g : Grant) (interval : Nat) : m Unit := do
  match ← pollStepM monoMsNow sleep httpPost save eprintln fail profile t0 g interval with
  | .done => pure ()
  | .again next => pollLoopM monoMsNow sleep httpPost save eprintln fail profile t0 g next

/-- Full device-code login orchestration over abstract HTTP, clock, sleep, store, and stderr ports. -/
def loginM {m : Type → Type} [Monad m]
    (monoMsNow : m Nat)
    (sleep : UInt32 → m Unit)
    (httpPost : String → String → String → String → m String)
    (save : String → Login → m Unit)
    (eprintln : String → m Unit)
    (fail : {α : Type} → String → m α)
    (profile : String) : m Unit := do
  let dev ← httpPost deviceCodeUrl jsonHeaders formType deviceCodeBody
  match (parseOAuthReply dev).bind grant with
  | .error e => fail e
  | .ok g =>
    eprintln (promptLine g.uri g.userCode)
    let t0 ← monoMsNow
    pollLoopM monoMsNow sleep httpPost save eprintln fail profile t0 g g.interval

/-- Wrap an abstract HTTP request port into `Except String String` for `GET` requests, catching `ε` via `ToString`. -/
def httpGetExceptM {m : Type → Type} {ε : Type} [Monad m] [MonadExcept ε m] [ToString ε]
    (httpRequest : String → String → String → String → String → String → m String)
    (url tok hdrs : String) : m (Except String String) :=
  tryCatch (do pure (.ok (← httpRequest "GET" url tok hdrs "" "")))
    (fun e => pure (.error (toString e)))

/-- Exchange a GitHub refresh token for a Copilot bearer token over a raw HTTP request port and `MonadExcept`. -/
def mintWithHttpM {m : Type → Type} {ε : Type} [Monad m] [MonadExcept ε m] [ToString ε]
    (httpRequest : String → String → String → String → String → String → m String)
    (fail : {α : Type} → String → m α)
    (refresh : String) : m (String × Nat) :=
  mintM (httpGetExceptM httpRequest) fail refresh

/-- Full device-code login orchestration over a raw HTTP request port, clock, sleep, store, stderr, and `fail` port. -/
def loginWithHttpM {m : Type → Type} [Monad m]
    (monoMsNow : m Nat)
    (sleep : UInt32 → m Unit)
    (httpRequest : String → String → String → String → String → String → m String)
    (save : String → Login → m Unit)
    (eprintln : String → m Unit)
    (fail : {α : Type} → String → m α)
    (profile : String) : m Unit :=
  loginM monoMsNow sleep (fun url hdrs ctype body => httpRequest "POST" url "" hdrs ctype body) save eprintln fail profile

/-- Concrete `IO` port assembly for Copilot token minting over an HTTP request port and `IO.userError`. -/
def ioMint
    (httpRequest : String → String → String → String → String → String → IO String)
    (refresh : String) : IO (String × Nat) :=
  mintWithHttpM (m := IO) (ε := IO.Error) httpRequest (fun msg => throw (IO.userError msg)) refresh

/-- Concrete `IO` port assembly for device-code login over `IO.monoMsNow`, `IO.sleep`, `IO.eprintln`,
`IO.userError`, an HTTP request port, and a credential store `save`. -/
def ioLogin
    (httpRequest : String → String → String → String → String → String → IO String)
    (save : String → Login → IO Unit)
    (profile : String) : IO Unit :=
  loginWithHttpM (m := IO) IO.monoMsNow (fun ms => IO.sleep ms) httpRequest save IO.eprintln
    (fun msg => throw (IO.userError msg)) profile

/-! ### Theorems and non-vacuity witnesses -/

theorem mintM_http_err {m : Type → Type} [Monad m] [LawfulMonad m]
    (err : String) (fail : {α : Type} → String → m α) (refresh : String) :
    mintM (m := m) (fun _ _ _ => pure (.error err)) fail refresh =
      fail (mintFailure (WireError.classify err).1.cls) := by
  simp [mintM]

theorem mintM_ok {m : Type → Type} [Monad m] [LawfulMonad m]
    (body tok : String) (exp : Nat) (fail : {α : Type} → String → m α) (refresh : String)
    (hp : parseMint body = .ok (tok, exp)) :
    mintM (m := m) (fun _ _ _ => pure (.ok body)) fail refresh =
      pure (tok, exp) := by
  simp [mintM, hp]

theorem mintM_bad_body {m : Type → Type} [Monad m] [LawfulMonad m]
    (body err : String) (fail : {α : Type} → String → m α) (refresh : String)
    (hp : parseMint body = .error err) :
    mintM (m := m) (fun _ _ _ => pure (.ok body)) fail refresh =
      fail err := by
  simp [mintM, hp]

theorem pollStepM_expired {m : Type → Type} [Monad m] [LawfulMonad m]
    (now : Nat) (sleep : UInt32 → m Unit)
    (httpPost : String → String → String → String → m String)
    (save : String → Login → m Unit) (eprintln : String → m Unit)
    (fail : {α : Type} → String → m α)
    (profile : String) (t0 : Nat) (g : Grant) (interval : Nat)
    (hw : withinLife t0 now g.expiresIn = false) :
    pollStepM (pure now) sleep httpPost save eprintln fail profile t0 g interval =
      fail expiredMessage := by
  simp [pollStepM, nap_expired hw]

theorem pollStepM_token {m : Type → Type} [Monad m] [LawfulMonad m]
    (now : Nat) (sleep : UInt32 → m Unit)
    (reply tok : String)
    (save : String → Login → m Unit) (eprintln : String → m Unit)
    (fail : {α : Type} → String → m α)
    (profile : String) (t0 : Nat) (g : Grant) (interval : Nat)
    (hw : withinLife t0 now g.expiresIn = true)
    (hr : (parseOAuthReply reply).bind (step · interval) = .ok (.inl tok)) :
    pollStepM (pure now) sleep (fun _ _ _ _ => pure reply) save eprintln fail profile t0 g interval =
      (do
        sleep (sleepMs interval)
        save profile (Login.fresh tok)
        eprintln loggedInMessage
        pure .done) := by
  simp [pollStepM, nap_alive hw, hr]

theorem pollStepM_wait {m : Type → Type} [Monad m] [LawfulMonad m]
    (now : Nat) (sleep : UInt32 → m Unit)
    (reply : String) (next : Nat)
    (save : String → Login → m Unit) (eprintln : String → m Unit)
    (fail : {α : Type} → String → m α)
    (profile : String) (t0 : Nat) (g : Grant) (interval : Nat)
    (hw : withinLife t0 now g.expiresIn = true)
    (hr : (parseOAuthReply reply).bind (step · interval) = .ok (.inr next)) :
    pollStepM (pure now) sleep (fun _ _ _ _ => pure reply) save eprintln fail profile t0 g interval =
      (do
        sleep (sleepMs interval)
        pure (.again next)) := by
  simp [pollStepM, nap_alive hw, hr]

theorem pollStepM_bad_reply {m : Type → Type} [Monad m] [LawfulMonad m]
    (now : Nat) (sleep : UInt32 → m Unit)
    (reply err : String)
    (save : String → Login → m Unit) (eprintln : String → m Unit)
    (fail : {α : Type} → String → m α)
    (profile : String) (t0 : Nat) (g : Grant) (interval : Nat)
    (hw : withinLife t0 now g.expiresIn = true)
    (hr : (parseOAuthReply reply).bind (step · interval) = .error err) :
    pollStepM (pure now) sleep (fun _ _ _ _ => pure reply) save eprintln fail profile t0 g interval =
      (do
        sleep (sleepMs interval)
        fail err) := by
  simp [pollStepM, nap_alive hw, hr]

theorem loginM_bad_grant {m : Type → Type} [Monad m] [LawfulMonad m]
    (monoMsNow : m Nat) (sleep : UInt32 → m Unit)
    (dev err : String)
    (save : String → Login → m Unit) (eprintln : String → m Unit)
    (fail : {α : Type} → String → m α)
    (profile : String)
    (hg : (parseOAuthReply dev).bind grant = .error err) :
    loginM monoMsNow sleep (fun _ _ _ _ => pure dev) save eprintln fail profile =
      fail err := by
  simp [loginM, hg]

theorem loginM_ok {m : Type → Type} [Monad m] [LawfulMonad m]
    (t0 : Nat) (sleep : UInt32 → m Unit)
    (dev : String) (g : Grant)
    (save : String → Login → m Unit) (eprintln : String → m Unit)
    (fail : {α : Type} → String → m α)
    (profile : String)
    (hg : (parseOAuthReply dev).bind grant = .ok g) :
    loginM (pure t0) sleep (fun _ _ _ _ => pure dev) save eprintln fail profile =
      (do
        eprintln (promptLine g.uri g.userCode)
        pollLoopM (pure t0) sleep (fun _ _ _ _ => pure dev) save eprintln fail profile t0 g g.interval) := by
  simp [loginM, hg]

theorem httpGetExceptM_ok {ε : Type} [ToString ε]
    (body url tok hdrs : String) :
    httpGetExceptM (m := Except ε) (fun _ _ _ _ _ _ => pure body) url tok hdrs =
      pure (.ok body) := by
  rfl

theorem httpGetExceptM_err {ε : Type} [ToString ε]
    (err : ε) (url tok hdrs : String) :
    httpGetExceptM (m := Except ε) (fun _ _ _ _ _ _ => throw err) url tok hdrs =
      pure (.error (toString err)) := by
  rfl

theorem mintWithHttpM_http_err {ε : Type} [ToString ε]
    (err : ε) (fail : {α : Type} → String → Except ε α) (refresh : String) :
    mintWithHttpM (m := Except ε) (fun _ _ _ _ _ _ => throw err) fail refresh =
      fail (mintFailure (WireError.classify (toString err)).1.cls) := by
  simp [mintWithHttpM, mintM, httpGetExceptM_err]

theorem mintWithHttpM_ok {ε : Type} [ToString ε]
    (body tok : String) (exp : Nat) (fail : {α : Type} → String → Except ε α) (refresh : String)
    (hp : parseMint body = .ok (tok, exp)) :
    mintWithHttpM (m := Except ε) (fun _ _ _ _ _ _ => pure body) fail refresh =
      pure (tok, exp) := by
  simp [mintWithHttpM, mintM, httpGetExceptM_ok, hp]

theorem mintWithHttpM_bad_body {ε : Type} [ToString ε]
    (body msg : String) (fail : {α : Type} → String → Except ε α) (refresh : String)
    (hp : parseMint body = .error msg) :
    mintWithHttpM (m := Except ε) (fun _ _ _ _ _ _ => pure body) fail refresh =
      fail msg := by
  simp [mintWithHttpM, mintM, httpGetExceptM_ok, hp]

theorem loginWithHttpM_bad_grant {m : Type → Type} [Monad m] [LawfulMonad m]
    (monoMsNow : m Nat) (sleep : UInt32 → m Unit)
    (dev err : String)
    (save : String → Login → m Unit) (eprintln : String → m Unit)
    (fail : {α : Type} → String → m α)
    (profile : String)
    (hg : (parseOAuthReply dev).bind grant = .error err) :
    loginWithHttpM monoMsNow sleep (fun _ _ _ _ _ _ => pure dev) save eprintln fail profile =
      fail err :=
  loginM_bad_grant monoMsNow sleep dev err save eprintln fail profile hg

theorem loginWithHttpM_ok {m : Type → Type} [Monad m] [LawfulMonad m]
    (t0 : Nat) (sleep : UInt32 → m Unit)
    (dev : String) (g : Grant)
    (save : String → Login → m Unit) (eprintln : String → m Unit)
    (fail : {α : Type} → String → m α)
    (profile : String)
    (hg : (parseOAuthReply dev).bind grant = .ok g) :
    loginWithHttpM (pure t0) sleep (fun _ _ _ _ _ _ => pure dev) save eprintln fail profile =
      (do
        eprintln (promptLine g.uri g.userCode)
        pollLoopM (pure t0) sleep (fun _ _ _ _ => pure dev) save eprintln fail profile t0 g g.interval) :=
  loginM_ok t0 sleep dev g save eprintln fail profile hg

theorem ioMint_eq
    (httpRequest : String → String → String → String → String → String → IO String)
    (refresh : String) :
    ioMint httpRequest refresh =
      mintWithHttpM (m := IO) (ε := IO.Error) httpRequest (fun msg => throw (IO.userError msg)) refresh := rfl

theorem ioLogin_eq
    (httpRequest : String → String → String → String → String → String → IO String)
    (save : String → Login → IO Unit)
    (profile : String) :
    ioLogin httpRequest save profile =
      loginWithHttpM (m := IO) IO.monoMsNow (fun ms => IO.sleep ms) httpRequest save IO.eprintln
        (fun msg => throw (IO.userError msg)) profile := rfl

theorem ioMint_ok
    (body tok : String) (exp : Nat) (refresh : String)
    (hp : parseMint body = .ok (tok, exp)) :
    ioMint (fun _ _ _ _ _ _ => pure body) refresh = pure (tok, exp) := by
  change (match parseMint body with
    | .ok pair => (pure pair : IO (String × Nat))
    | .error e => throw (IO.userError e)) = pure (tok, exp)
  rw [hp]

theorem ioMint_http_err
    (err : IO.Error) (refresh : String) :
    ioMint (fun _ _ _ _ _ _ => throw err) refresh =
      throw (IO.userError (mintFailure (WireError.classify (toString err)).1.cls)) := by
  rfl

theorem ioLogin_bad_grant
    (dev err : String) (save : String → Login → IO Unit) (profile : String)
    (hg : (parseOAuthReply dev).bind grant = .error err) :
    ioLogin (fun _ _ _ _ _ _ => pure dev) save profile = throw (IO.userError err) := by
  change (match (parseOAuthReply dev).bind grant with
    | .error e => (throw (IO.userError e) : IO Unit)
    | .ok g => do
      IO.eprintln (promptLine g.uri g.userCode)
      let t0 ← IO.monoMsNow
      pollLoopM IO.monoMsNow (fun ms => IO.sleep ms) (fun _ _ _ _ => pure dev) save IO.eprintln
        (fun msg => throw (IO.userError msg)) profile t0 g g.interval) = throw (IO.userError err)
  rw [hg]

/-! ### Non-vacuity witnesses -/

example :
    mintM (m := Except String) (fun _ _ _ => pure (.error "connection refused")) (fun e => .error e) "gh" =
      .error (mintFailure .transport) := by
  rw [mintM_http_err (m := Except String)]
  have hc : (WireError.classify "connection refused").1.cls == .transport := by native_decide
  have heq : (WireError.classify "connection refused").1.cls = .transport := eq_of_beq hc
  rw [heq]

example :
    mintM (m := Except String) (fun _ _ _ => pure (.ok "not json")) (fun e => .error e) "gh" =
      .error "copilot token exchange: bad response" := by
  have hp : parseMint "not json" = .error "copilot token exchange: bad response" := by
    have h1 : (match parseMint "not json" with | .error e => e == "copilot token exchange: bad response" | _ => false) = true := by native_decide
    revert h1
    cases parseMint "not json" <;> simp
  exact mintM_bad_body (m := Except String) "not json" _ _ "gh" hp

example :
    mintM (m := Except String) (fun _ _ _ => pure (.ok "{\"token\":\"tok\",\"expires_at\":400}")) (fun e => .error e) "gh" =
      .ok ("tok", 100000) := by
  have hp : parseMint "{\"token\":\"tok\",\"expires_at\":400}" = .ok ("tok", 100000) := by
    have h1 : (match parseMint "{\"token\":\"tok\",\"expires_at\":400}" with | .ok p => p == ("tok", 100000) | _ => false) = true := by native_decide
    revert h1
    cases parseMint "{\"token\":\"tok\",\"expires_at\":400}" <;> simp
  exact mintM_ok (m := Except String) "{\"token\":\"tok\",\"expires_at\":400}" "tok" 100000 _ "gh" hp

private def sampleGrant : Grant :=
  { deviceCode := "dc", userCode := "UC", uri := "https://github.com/login/device", interval := 5, expiresIn := 900 }

example :
    pollStepM (m := Except String) (pure 900100) (fun _ => pure ())
      (fun _ _ _ _ => pure "") (fun _ _ => pure ()) (fun _ => pure ()) (fun e => .error e)
      "p" 100 sampleGrant 5 =
      .error expiredMessage := by
  have hw : withinLife 100 900100 sampleGrant.expiresIn = false := by decide
  exact pollStepM_expired (m := Except String) 900100 _ _ _ _ _ "p" 100 sampleGrant 5 hw

example :
    pollStepM (m := Except String) (pure 100) (fun _ => pure ())
      (fun _ _ _ _ => pure "{\"error\":\"slow_down\"}") (fun _ _ => pure ()) (fun _ => pure ()) (fun e => .error e)
      "p" 100 sampleGrant 5 =
      .ok (.again 10) := by
  have hw : withinLife 100 100 sampleGrant.expiresIn = true := by decide
  have hr : (parseOAuthReply "{\"error\":\"slow_down\"}").bind (step · 5) = .ok (.inr 10) := by
    have h1 : (match (parseOAuthReply "{\"error\":\"slow_down\"}").bind (step · 5) with | .ok (.inr n) => n == 10 | _ => false) = true := by native_decide
    revert h1
    cases (parseOAuthReply "{\"error\":\"slow_down\"}").bind (step · 5) with
    | error _ => simp
    | ok s =>
      cases s with
      | inl _ => simp
      | inr n => simp [beq_iff_eq]
  rw [pollStepM_wait (m := Except String) 100 _ "{\"error\":\"slow_down\"}" 10 _ _ _ "p" 100 sampleGrant 5 hw hr]
  rfl

example :
    pollStepM (m := Except String) (pure 100) (fun _ => pure ())
      (fun _ _ _ _ => pure "{\"access_token\":\"tok\"}") (fun _ _ => pure ()) (fun _ => pure ()) (fun e => .error e)
      "p" 100 sampleGrant 5 =
      .ok .done := by
  have hw : withinLife 100 100 sampleGrant.expiresIn = true := by decide
  have hr : (parseOAuthReply "{\"access_token\":\"tok\"}").bind (step · 5) = .ok (.inl "tok") := by
    have h1 : (match (parseOAuthReply "{\"access_token\":\"tok\"}").bind (step · 5) with | .ok (.inl t) => t == "tok" | _ => false) = true := by native_decide
    revert h1
    cases (parseOAuthReply "{\"access_token\":\"tok\"}").bind (step · 5) with
    | error _ => simp
    | ok s =>
      cases s with
      | inl t => simp [beq_iff_eq]
      | inr _ => simp
  rw [pollStepM_token (m := Except String) 100 _ "{\"access_token\":\"tok\"}" "tok" _ _ _ "p" 100 sampleGrant 5 hw hr]
  rfl

example :
    loginM (m := Except String) (pure 0) (fun _ => pure ())
      (fun _ _ _ _ => pure "not json") (fun _ _ => pure ()) (fun _ => pure ()) (fun e => .error e) "p" =
      .error notJson := by
  have hg : (parseOAuthReply "not json").bind grant = .error notJson := by
    have h1 : (match (parseOAuthReply "not json").bind grant with | .error e => e == notJson | _ => false) = true := by native_decide
    revert h1
    cases (parseOAuthReply "not json").bind grant <;> simp
  exact loginM_bad_grant (m := Except String) (pure 0) _ "not json" notJson _ _ _ "p" hg

example :
    httpGetExceptM (m := Except String) (fun _ _ _ _ _ _ => pure "ok") "u" "t" "h" = .ok (.ok "ok") :=
  httpGetExceptM_ok "ok" "u" "t" "h"

example :
    httpGetExceptM (m := Except String) (fun _ _ _ _ _ _ => throw "boom") "u" "t" "h" = .ok (.error "boom") :=
  httpGetExceptM_err "boom" "u" "t" "h"

example :
    mintWithHttpM (m := Except String) (fun _ _ _ _ _ _ => throw "connection refused") (fun e => .error e) "gh" =
      .error (mintFailure .transport) := by
  rw [mintWithHttpM_http_err (ε := String)]
  have hc : (WireError.classify (toString "connection refused")).1.cls == .transport := by native_decide
  have heq : (WireError.classify (toString "connection refused")).1.cls = .transport := eq_of_beq hc
  rw [heq]

example :
    mintWithHttpM (m := Except String) (fun _ _ _ _ _ _ => pure r#"{"token":"tok","expires_at":400}"#) (fun e => .error e) "gh" =
      .ok ("tok", 100000) := by
  have hp : parseMint r#"{"token":"tok","expires_at":400}"# = .ok ("tok", 100000) := by
    have h1 : (match parseMint r#"{"token":"tok","expires_at":400}"# with | .ok p => p == ("tok", 100000) | _ => false) = true := by native_decide
    revert h1
    cases parseMint r#"{"token":"tok","expires_at":400}"# <;> simp
  exact mintWithHttpM_ok (ε := String) r#"{"token":"tok","expires_at":400}"# "tok" 100000 _ "gh" hp

example :
    loginWithHttpM (m := Except String) (pure 0) (fun _ => pure ())
      (fun _ _ _ _ _ _ => pure "not json") (fun _ _ => pure ()) (fun _ => pure ()) (fun e => .error e) "p" =
      .error notJson := by
  have hg : (parseOAuthReply "not json").bind grant = .error notJson := by
    have h1 : (match (parseOAuthReply "not json").bind grant with | .error e => e == notJson | _ => false) = true := by native_decide
    revert h1
    cases (parseOAuthReply "not json").bind grant <;> simp
  exact loginWithHttpM_bad_grant (m := Except String) (pure 0) _ "not json" notJson _ _ _ "p" hg

example :
    ioMint (fun _ _ _ _ _ _ => pure "ok") "gh" =
      mintWithHttpM (m := IO) (ε := IO.Error) (fun _ _ _ _ _ _ => pure "ok") (fun msg => throw (IO.userError msg)) "gh" ∧
    ioLogin (fun _ _ _ _ _ _ => pure "ok") (fun _ _ => pure ()) "p" =
      loginWithHttpM (m := IO) IO.monoMsNow (fun ms => IO.sleep ms) (fun _ _ _ _ _ _ => pure "ok")
        (fun _ _ => pure ()) IO.eprintln (fun msg => throw (IO.userError msg)) "p" :=
  ⟨rfl, rfl⟩

example :
    ioMint (fun _ _ _ _ _ _ => pure r#"{"token":"tok","expires_at":400}"#) "gh" =
      pure ("tok", 100000) := by
  have hp : parseMint r#"{"token":"tok","expires_at":400}"# = .ok ("tok", 100000) := by
    have h1 : (match parseMint r#"{"token":"tok","expires_at":400}"# with | .ok p => p == ("tok", 100000) | _ => false) = true := by native_decide
    revert h1
    cases parseMint r#"{"token":"tok","expires_at":400}"# <;> simp
  exact ioMint_ok r#"{"token":"tok","expires_at":400}"# "tok" 100000 "gh" hp

example :
    ioLogin (fun _ _ _ _ _ _ => pure "not json") (fun _ _ => pure ()) "p" =
      throw (IO.userError notJson) := by
  have hg : (parseOAuthReply "not json").bind grant = .error notJson := by
    have h1 : (match (parseOAuthReply "not json").bind grant with | .error e => e == notJson | _ => false) = true := by native_decide
    revert h1
    cases (parseOAuthReply "not json").bind grant <;> simp
  exact ioLogin_bad_grant "not json" notJson (fun _ _ => pure ()) "p" hg

end LungSpec.CopilotNetFlow
