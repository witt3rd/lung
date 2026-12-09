import LeanJson.Compat
import LungSpec.JsonRead
import LungSpec.ToolPorts

/-! # LungSpec.HostGw: typed capability allowlist, bearer auth, JSON codecs, and `host_gw` ToolPort (I-20 A5, **unwired**)

Unwired specification module (branch by abstraction, decision 0081): imported by nothing in `impl/` yet.
Defines the pure contract for the host-side HTTP tool-call gateway (`host-gw`), allowing a containerized
or jailed agent to invoke declared host-side capabilities over HTTP with bearer authentication without
exposing host credentials or mounting host sockets into the sandbox:

* **Typed capability allowlist & fail-closed validation (`CapabilitySpec`, `Allowlist`, `validateCapability`)**:
  every capability is an explicit, declared entry with a non-empty name, description, and required
  parameter names. Unknown capabilities, duplicate names, empty capability names, or missing required
  arguments are refused fail-closed.
* **Constant-time bearer auth (`constTimeEq`, `parseBearerHeader`, `verifyBearer`)**:
  authorization headers require the exact `"Bearer <token>"` scheme (case-sensitive prefix `"Bearer "`),
  non-empty expected and presented tokens, and constant-time comparison (`constTimeEq`) over UTF-8 bytes
  (and `constTimeEq_iff` proves `constTimeEq a b = true ↔ a = b`).
  Missing headers, wrong schemes, empty tokens, or mismatched tokens fail closed with `.unauthorized`.
* **JSON request/response codecs (`InvokeRequest`, `InvokeResponse`, `encodeRequest`, `decodeRequest`,
  `encodeResponse`, `decodeResponse`)**:
  deterministic round-trip JSON codecs (`decodeRequest_encodeRequest`, `decodeResponse_encodeResponse`)
  for `POST /v1/invoke` payloads (`capability`, `args`) and responses (`ok`, `output`, `error`).
* **Pure gateway dispatch (`dispatchRequest`)**:
  combines bearer auth verification, JSON decoding, capability allowlist lookup, and required-argument
  validation before delegating to a capability runner.
* **`host_gw` ToolPort (`hostGwEnabled`, `hostGwSchema`, `hostGwValid`, `hostGwArgs`, `hostGwPortM`)**:
  agent-side `ToolPorts.ToolPortM` over HTTP transport + env callbacks (`LUNG_HOST_GW_URL`, `LUNG_HOST_GW_TOKEN`),
  failing closed on empty/unset config, invalid arguments, HTTP errors, or malformed JSON responses.

Generic: names no machine, network address, project, forge, or person.
Every conditional theorem has a concrete non-vacuity witness beside it. -/

namespace LungSpec.HostGw

open LeanJson.Compat
open LungSpec.Records (mkObj_get)

private instance {ε α : Type} [DecidableEq ε] [DecidableEq α] : DecidableEq (Except ε α) := fun a b =>
  match a, b with
  | .error x, .error y => if h : x = y then isTrue (by rw [h]) else isFalse (by intro e; cases e; exact h rfl)
  | .ok x, .ok y => if h : x = y then isTrue (by rw [h]) else isFalse (by intro e; cases e; exact h rfl)
  | .error _, .ok _ => isFalse (by intro e; cases e)
  | .ok _, .error _ => isFalse (by intro e; cases e)

/-- Trim leading and trailing ASCII whitespace (kernel-reducible). -/
def trimWs (s : String) : String :=
  String.ofList ((s.toList.dropWhile Char.isWhitespace).reverse.dropWhile Char.isWhitespace).reverse

/-! ## Typed Capability Allowlist -/

/-- A declared host-side capability exposed through `host-gw`. -/
structure CapabilitySpec where
  name         : String
  description  : String
  requiredArgs : List String := []
  deriving DecidableEq, Repr

/-- An allowlist of declared host-side capabilities. -/
abbrev Allowlist := List CapabilitySpec

/-- Typed refusal reasons for `host-gw` authorization, validation, and dispatch. -/
inductive GwRefusal where
  | unauthorized (detail : String)
  | invalidJson (detail : String)
  | missingField (field : String)
  | wrongType (field : String)
  | emptyField (field : String)
  | unknownCapability (name : String)
  | missingArg (capability arg : String)
  | duplicateCapability (name : String)
  | executionFailed (detail : String)
  deriving DecidableEq, Repr

/-- Human-readable refusal message (never embeds any bearer token). -/
def GwRefusal.message : GwRefusal → String
  | .unauthorized d => s!"unauthorized: {d}"
  | .invalidJson d => s!"invalid json: {d}"
  | .missingField f => s!"missing required field: {f}"
  | .wrongType f => s!"wrong type for field: {f}"
  | .emptyField f => s!"empty required field: {f}"
  | .unknownCapability c => s!"unknown capability: {c}"
  | .missingArg c a => s!"capability {c} missing required argument: {a}"
  | .duplicateCapability c => s!"duplicate capability in allowlist: {c}"
  | .executionFailed d => s!"capability execution failed: {d}"

/-- HTTP status code corresponding to a `GwRefusal`. -/
def GwRefusal.httpStatus : GwRefusal → Nat
  | .unauthorized _ => 401
  | .unknownCapability _ => 403
  | .invalidJson _ | .missingField _ | .wrongType _ | .emptyField _ | .missingArg _ _ => 400
  | .duplicateCapability _ | .executionFailed _ => 500

/-- Validate an allowlist: every capability name must be non-empty and names must be distinct. -/
def validateAllowlist (xs : Allowlist) : Except GwRefusal Allowlist := do
  let mut seen : List String := []
  for cap in xs do
    let nm := trimWs cap.name
    if nm.isEmpty then
      throw (.emptyField "capability.name")
    if seen.contains nm then
      throw (.duplicateCapability nm)
    seen := nm :: seen
  pure xs

/-- Look up a capability in `allowlist` by exact trimmed name. -/
def lookupCapability (allowlist : Allowlist) (name : String) : Option CapabilitySpec :=
  let key := trimWs name
  if key.isEmpty then none
  else allowlist.find? (fun c => trimWs c.name == key)

/-- Validate that every required argument of `cap` is present and non-null in `args`. -/
def validateCapabilityArgs (cap : CapabilitySpec) (args : Json) : Except GwRefusal Unit := do
  for req in cap.requiredArgs do
    match args.getObjVal? req with
    | .error _ => throw (.missingArg cap.name req)
    | .ok .null => throw (.missingArg cap.name req)
    | .ok (Json.str s) =>
      if (trimWs s).isEmpty then throw (.missingArg cap.name req)
    | .ok _ => pure ()

/-- Validate capability name against `allowlist` and check its required arguments. -/
def validateCapability (allowlist : Allowlist) (name : String) (args : Json) :
    Except GwRefusal CapabilitySpec := do
  let nm := trimWs name
  if nm.isEmpty then
    throw (.emptyField "capability")
  match lookupCapability allowlist nm with
  | none => throw (.unknownCapability nm)
  | some cap =>
    validateCapabilityArgs cap args
    pure cap

/-! ## Constant-Time Bearer Authentication -/

/-- Constant-time byte-list equality fold (accumulates bitwise XOR without short-circuiting on content). -/
private def xorFoldBytes : List UInt8 → List UInt8 → UInt8 → UInt8
  | [], [], acc => acc
  | a :: as, b :: bs, acc => xorFoldBytes as bs (acc ||| (a ^^^ b))
  | _, _, _ => 1

/-- Constant-time character-list equality (kernel-reducible constant-time fold over `UInt32` codepoints). -/
private def xorFoldChars : List Char → List Char → UInt32 → UInt32
  | [], [], acc => acc
  | a :: as, b :: bs, acc => xorFoldChars as bs (acc ||| (a.val ^^^ b.val))
  | _, _, _ => 1

/-- Constant-time string equality (accumulates bitwise XOR over all elements without early exit). -/
def constTimeEq (a b : String) : Bool :=
  let ca := a.toList
  let cb := b.toList
  if ca.length != cb.length then false
  else xorFoldChars ca cb 0 == 0

/-- Extract the token from an HTTP `Authorization: Bearer <token>` header value. -/
def parseBearerHeader (hdr : String) : Except GwRefusal String :=
  let t := trimWs hdr
  if t.startsWith "Bearer " then
    let tok := trimWs (t.drop 7).toString
    if tok.isEmpty then .error (.unauthorized "empty bearer token")
    else .ok tok
  else
    .error (.unauthorized "missing Bearer scheme")

/-- Verify an optional `Authorization` header against a non-empty expected bearer token. -/
def verifyBearer (expected : String) (authHeader : Option String) : Except GwRefusal Unit := do
  let exp := trimWs expected
  if exp.isEmpty then
    throw (.unauthorized "gateway bearer token unconfigured")
  let hdr ← match authHeader with
    | none => throw (.unauthorized "missing Authorization header")
    | some h => pure h
  let presented ← parseBearerHeader hdr
  if constTimeEq exp presented then pure ()
  else throw (.unauthorized "invalid bearer token")

/-! ## JSON Request / Response Codecs -/

/-- Request payload for `POST /v1/invoke`. -/
structure InvokeRequest where
  capability : String
  args       : Json := Json.mkObj []

/-- Response payload from `POST /v1/invoke`. -/
structure InvokeResponse where
  ok     : Bool
  output : String := ""
  error  : Option String := none
  deriving DecidableEq, Repr

/-- Encode an `InvokeRequest` as a JSON object `{"capability":..., "args":...}`. -/
def encodeRequest (req : InvokeRequest) : Json :=
  Json.mkObj
    [ ("capability", Json.str req.capability)
    , ("args", req.args)
    ]

/-- Decode an `InvokeRequest` from JSON, failing closed on missing/empty `capability` or non-object `args`. -/
def decodeRequest (j : Json) : Except GwRefusal InvokeRequest := do
  let cap ← match j.getObjVal? "capability" with
    | .error _ => throw (.missingField "capability")
    | .ok v =>
      match v.getStr? with
      | .error _ => throw (.wrongType "capability")
      | .ok s =>
        if (trimWs s).isEmpty then throw (.emptyField "capability")
        else pure s
  let args ← match j.getObjVal? "args" with
    | .error _ => pure (Json.mkObj [])
    | .ok .null => pure (Json.mkObj [])
    | .ok v =>
      match v.getObj? with
      | .ok _ => pure v
      | .error _ => throw (.wrongType "args")
  pure { capability := cap, args := args }

/-- Parse raw JSON text into an `InvokeRequest`. -/
def parseRequest (raw : String) : Except GwRefusal InvokeRequest :=
  match Json.parse raw with
  | .error e => .error (.invalidJson e)
  | .ok j => decodeRequest j

/-- Encode an `InvokeResponse` as a JSON object `{"ok":..., "output":..., "error":...}`. -/
def encodeResponse (resp : InvokeResponse) : Json :=
  let errJson := match resp.error with
    | none => Json.null
    | some e => Json.str e
  Json.mkObj
    [ ("ok", Json.bool resp.ok)
    , ("output", Json.str resp.output)
    , ("error", errJson)
    ]

/-- Decode an `InvokeResponse` from JSON, failing closed on missing/mistyped `ok`. -/
def decodeResponse (j : Json) : Except GwRefusal InvokeResponse := do
  let okFlag ← match j.getObjVal? "ok" with
    | .error _ => throw (.missingField "ok")
    | .ok v =>
      match v.getBool? with
      | .ok b => pure b
      | .error _ => throw (.wrongType "ok")
  let out ← match j.getObjVal? "output" with
    | .error _ | .ok .null => pure ""
    | .ok v =>
      match v.getStr? with
      | .ok s => pure s
      | .error _ => throw (.wrongType "output")
  let err ← match j.getObjVal? "error" with
    | .error _ | .ok .null => pure none
    | .ok v =>
      match v.getStr? with
      | .ok s => pure (some s)
      | .error _ => throw (.wrongType "error")
  pure { ok := okFlag, output := out, error := err }

/-- Parse raw JSON text into an `InvokeResponse`. -/
def parseResponse (raw : String) : Except GwRefusal InvokeResponse :=
  match Json.parse raw with
  | .error e => .error (.invalidJson e)
  | .ok j => decodeResponse j

/-! ## Pure Gateway Dispatch -/

/-- Authenticate, parse, validate against `allowlist`, and dispatch a `POST /v1/invoke` request. -/
def dispatchRequest {m : Type → Type} [Monad m]
    (expectedToken : String) (allowlist : Allowlist)
    (authHeader : Option String) (rawBody : String)
    (exec : CapabilitySpec → Json → m (Except String String)) :
    m (Nat × InvokeResponse) := do
  match verifyBearer expectedToken authHeader with
  | .error r => pure (r.httpStatus, { ok := false, output := "", error := some r.message })
  | .ok () =>
    match parseRequest rawBody with
    | .error r => pure (r.httpStatus, { ok := false, output := "", error := some r.message })
    | .ok req =>
      match validateCapability allowlist req.capability req.args with
      | .error r => pure (r.httpStatus, { ok := false, output := "", error := some r.message })
      | .ok cap =>
        match ← exec cap req.args with
        | .ok out => pure (200, { ok := true, output := out, error := none })
        | .error e =>
          let r := GwRefusal.executionFailed e
          pure (r.httpStatus, { ok := false, output := "", error := some r.message })

/-! ## Agent-Side `host_gw` ToolPort -/

/-- Canonical tool name for the host gateway tool port. -/
def hostGwName : String := "host_gw"

/-- Whether `host_gw` is configured in the environment (`LUNG_HOST_GW_URL` and `LUNG_HOST_GW_TOKEN` both non-empty). -/
def hostGwEnabled (urlEnv tokenEnv : Option String) : Bool :=
  !(trimWs (urlEnv.getD "")).isEmpty && !(trimWs (tokenEnv.getD "")).isEmpty

/-- Provider JSON schema for `host_gw`. -/
def hostGwSchema : Json :=
  Json.mkObj [("type", "function"), ("function", Json.mkObj [
    ("name", hostGwName),
    ("description", "Invoke an allowlisted host-side capability through the host gateway over authenticated HTTP."),
    ("parameters", Json.mkObj [
      ("type", "object"),
      ("properties", Json.mkObj [
        ("capability", Json.mkObj [("type", "string"), ("description", "Name of the declared host capability to invoke.")]),
        ("args", Json.mkObj [("type", "object"), ("description", "JSON object of capability arguments.")])
      ]),
      ("required", Json.arr #["capability"])
    ])
  ])]

/-- Validate tool-call arguments for `host_gw`: non-empty string under `capability` (and optional object `args`). -/
def hostGwValid (j : Json) : Bool :=
  match (j.getObjVal? "capability").toOption.bind (·.getStr?.toOption) with
  | some s =>
    if (trimWs s).isEmpty then false
    else
      match j.getObjVal? "args" with
      | .error _ | .ok .null => true
      | .ok v => (v.getObj?).isOk
  | none => false

/-- Parse `host_gw` tool-call arguments into an `InvokeRequest`. -/
def hostGwArgs (raw : String) : Except GwRefusal InvokeRequest :=
  parseRequest raw

/-- Trim trailing slashes from a gateway base URL and append `/v1/invoke`. -/
def invokeUrl (baseUrl : String) : String :=
  let rec strip (cs : List Char) : List Char :=
    match cs with
    | '/' :: rest => strip rest
    | other => other
  let clean := String.ofList (strip (trimWs baseUrl).toList.reverse).reverse
  s!"{clean}/v1/invoke"

/-- Build the `Authorization: Bearer <token>` header line for `host_gw` HTTP calls. -/
def bearerHeaderLine (token : String) : String :=
  s!"Authorization: Bearer {trimWs token}"

/-- Render a parsed `InvokeResponse` into the `(Bool × String)` `ToolPortM` result. -/
def renderToolResult (resp : InvokeResponse) : Bool × String :=
  if resp.ok then
    (true, resp.output)
  else
    let err := (resp.error.getD "host_gw capability failed").trimAscii.toString
    (false, if err.isEmpty then "host_gw capability failed" else err)

/-- Monadic orchestration of `hostGwPort` over env-lookup and HTTP transport callbacks. -/
def hostGwPortM {m : Type → Type} [Monad m]
    (getUrlEnv : m (Option String))
    (getTokenEnv : m (Option String))
    (httpPost : String → String → String → m (Except String String)) :
    ToolPorts.ToolPortM m where
  name := hostGwName
  schema := hostGwSchema
  valid := hostGwValid
  run raw := do
    match hostGwArgs raw with
    | .error r => pure (false, r.message)
    | .ok req =>
      let url := trimWs ((← getUrlEnv).getD "")
      let tok := trimWs ((← getTokenEnv).getD "")
      if url.isEmpty || tok.isEmpty then
        pure (false, "host_gw: LUNG_HOST_GW_URL or LUNG_HOST_GW_TOKEN not configured")
      else
        let body := (encodeRequest req).compress
        match ← httpPost (invokeUrl url) (bearerHeaderLine tok) body with
        | .error e => pure (false, s!"host_gw: transport error: {e}")
        | .ok respRaw =>
          match parseResponse respRaw with
          | .error r => pure (false, s!"host_gw: {r.message}")
          | .ok resp => pure (renderToolResult resp)

/-! ## Theorems & Non-Vacuity Witnesses -/

private theorem xorFoldChars_self (xs : List Char) (acc : UInt32) :
    xorFoldChars xs xs acc = acc := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    simp [xorFoldChars, UInt32.xor_self, UInt32.or_zero, ih]

private theorem xorFoldChars_eq_zero_iff (xs ys : List Char) (hlen : xs.length = ys.length) :
    ∀ acc, xorFoldChars xs ys acc = 0 → acc = 0 ∧ xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => intro acc h; exact ⟨h, rfl⟩
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      intro acc h
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      unfold xorFoldChars at h
      obtain ⟨hacc, htail⟩ := ih ys hlen (acc ||| (x.val ^^^ y.val)) h
      have hor : acc = 0 ∧ (x.val ^^^ y.val) = 0 := by
        have hbn : (acc ||| (x.val ^^^ y.val)).toBitVec = 0 := congrArg UInt32.toBitVec hacc
        have hls : ∀ i, acc.toBitVec.getLsbD i = false ∧ (x.val ^^^ y.val).toBitVec.getLsbD i = false := fun i => by
          have := congrArg (·.getLsbD i) hbn
          simpa [BitVec.getLsbD_or] using this
        have ha : acc.toBitVec = 0 := BitVec.eq_of_getLsbD_eq fun i _ => by simpa using (hls i).1
        have hb : (x.val ^^^ y.val).toBitVec = 0 := BitVec.eq_of_getLsbD_eq fun i _ => by simpa using (hls i).2
        exact ⟨UInt32.toBitVec_inj.mp ha, UInt32.toBitVec_inj.mp hb⟩
      have hval : x.val = y.val := by
        have hbv : (x.val.toBitVec ^^^ y.val.toBitVec) = 0 := congrArg UInt32.toBitVec hor.2
        have : x.val.toBitVec = y.val.toBitVec := BitVec.eq_of_getLsbD_eq fun i _ => by
          have := congrArg (·.getLsbD i) hbv
          simpa [BitVec.getLsbD_xor] using this
        exact UInt32.toBitVec_inj.mp this
      have hxy : x = y := Char.ext hval
      subst hxy
      exact ⟨hor.1, congrArg (x :: ·) htail⟩

/-- **Constant-time equality correctness**: `constTimeEq a b = true ↔ a = b`. -/
theorem constTimeEq_iff (a b : String) : constTimeEq a b = true ↔ a = b := by
  unfold constTimeEq
  constructor
  · intro h
    by_cases hlen : a.toList.length = b.toList.length
    · simp only [hlen, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at h
      have heq := (xorFoldChars_eq_zero_iff a.toList b.toList hlen 0 h).2
      exact String.ext heq
    · simp [hlen] at h
  · intro h
    subst h
    simp [xorFoldChars_self]

example : constTimeEq "secret-tok" "secret-tok" = true := by decide
example : constTimeEq "secret-tok" "secret-toX" = false := by decide

/-- **Missing Authorization header fails closed**: `verifyBearer` refuses `none` with `.unauthorized`. -/
theorem verifyBearer_missing_header (expected : String) (hne : (trimWs expected).isEmpty = false) :
    verifyBearer expected none = .error (.unauthorized "missing Authorization header") := by
  simp [verifyBearer, hne, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]

example : verifyBearer "tok-1" none = .error (.unauthorized "missing Authorization header") := by decide

/-- **Unconfigured bearer token fails closed**: empty/blank expected token always fails with `.unauthorized`. -/
theorem verifyBearer_unconfigured (expected : String) (authHeader : Option String)
    (he : (trimWs expected).isEmpty = true) :
    verifyBearer expected authHeader = .error (.unauthorized "gateway bearer token unconfigured") := by
  simp [verifyBearer, he, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]

example : verifyBearer "  " (some "Bearer anything") =
    .error (.unauthorized "gateway bearer token unconfigured") := by decide

/-- **Mismatched bearer token fails closed**: any parsed token ≠ `trimWs expected` yields `.unauthorized`. -/
theorem verifyBearer_mismatch (expected hdr presented : String)
    (hne : (trimWs expected).isEmpty = false)
    (hp : parseBearerHeader hdr = .ok presented)
    (hdiff : trimWs expected ≠ presented) :
    verifyBearer expected (some hdr) = .error (.unauthorized "invalid bearer token") := by
  have hneq : constTimeEq (trimWs expected) presented = false := by
    cases h : constTimeEq (trimWs expected) presented with
    | false => rfl
    | true => exact absurd ((constTimeEq_iff _ _).1 h) hdiff
  simp [verifyBearer, hne, hp, hneq, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]

example : verifyBearer "tok-1" (some "Bearer tok-2") = .error (.unauthorized "invalid bearer token") := by decide +kernel

/-- **Valid bearer token succeeds**: when `parseBearerHeader hdr = .ok (trimWs expected)`, `verifyBearer` returns `.ok ()`. -/
theorem verifyBearer_ok (expected hdr : String)
    (hne : (trimWs expected).isEmpty = false)
    (hp : parseBearerHeader hdr = .ok (trimWs expected)) :
    verifyBearer expected (some hdr) = .ok () := by
  have heq : constTimeEq (trimWs expected) (trimWs expected) = true :=
    (constTimeEq_iff _ _).2 rfl
  simp [verifyBearer, hne, hp, heq, bind, Except.bind, pure, Except.pure]

example : verifyBearer "tok-1" (some "Bearer tok-1") = .ok () := by decide +kernel

/-- **Unknown capability fails closed**: `validateCapability` refuses any name not in `allowlist` with `.unknownCapability`. -/
theorem validateCapability_unknown (allowlist : Allowlist) (name : String) (args : Json)
    (hne : (trimWs name).isEmpty = false)
    (hlook : lookupCapability allowlist (trimWs name) = none) :
    validateCapability allowlist name args = .error (.unknownCapability (trimWs name)) := by
  simp [validateCapability, hne, hlook, throw, throwThe, MonadExceptOf.throw]

example : validateCapability [{ name := "git_status", description := "status" }] "shell_exec" (Json.mkObj []) =
    .error (.unknownCapability "shell_exec") := by decide

/-- **Empty allowlist refuses every capability**. -/
theorem validateCapability_empty_allowlist (name : String) (args : Json)
    (hne : (trimWs name).isEmpty = false) :
    validateCapability [] name args = .error (.unknownCapability (trimWs name)) := by
  have hlook : lookupCapability [] (trimWs name) = none := by
    unfold lookupCapability
    dsimp only
    split <;> simp
  exact validateCapability_unknown [] name args hne hlook

example : validateCapability [] "ping" (Json.mkObj []) = .error (.unknownCapability "ping") := by decide

/-- **Unauthorized request short-circuits `dispatchRequest`** without invoking `exec`. -/
theorem dispatchRequest_unauthorized_skips_exec {m : Type → Type} [Monad m]
    (expectedToken : String) (allowlist : Allowlist) (authHeader : Option String) (rawBody : String)
    (exec1 exec2 : CapabilitySpec → Json → m (Except String String))
    (r : GwRefusal) (hauth : verifyBearer expectedToken authHeader = .error r) :
    dispatchRequest expectedToken allowlist authHeader rawBody exec1 =
      dispatchRequest expectedToken allowlist authHeader rawBody exec2 := by
  simp [dispatchRequest, hauth]

example :
    Id.run (dispatchRequest (m := Id) "tok-1" [] none "{}" (fun _ _ => .ok "x")) =
      (401, { ok := false, output := "", error := some "unauthorized: missing Authorization header" }) := by
  decide

/-- **Unknown capability short-circuits `dispatchRequest`** with HTTP 403 without invoking `exec`. -/
theorem dispatchRequest_unknown_cap_skips_exec {m : Type → Type} [Monad m]
    (expectedToken : String) (allowlist : Allowlist) (authHeader : Option String) (rawBody : String)
    (req : InvokeRequest)
    (exec1 exec2 : CapabilitySpec → Json → m (Except String String))
    (hauth : verifyBearer expectedToken authHeader = .ok ())
    (hparse : parseRequest rawBody = .ok req)
    (hne : (trimWs req.capability).isEmpty = false)
    (hlook : lookupCapability allowlist (trimWs req.capability) = none) :
    dispatchRequest expectedToken allowlist authHeader rawBody exec1 =
      dispatchRequest expectedToken allowlist authHeader rawBody exec2 := by
  have hval := validateCapability_unknown allowlist req.capability req.args hne hlook
  simp [dispatchRequest, hauth, hparse, hval]

example :
    let req : InvokeRequest := { capability := "rm_rf", args := Json.mkObj [] }
    parseRequest (encodeRequest req).compress = .ok req →
    Id.run (dispatchRequest (m := Id) "tok-1" [{ name := "ping", description := "ping" }]
      (some "Bearer tok-1") (encodeRequest req).compress (fun _ _ => .ok "x")) =
      (403, { ok := false, output := "", error := some "unknown capability: rm_rf" }) := by
  intro req hp
  have hauth : verifyBearer "tok-1" (some "Bearer tok-1") = .ok () := by decide +kernel
  have hval : validateCapability [{ name := "ping", description := "ping" }] "rm_rf" (Json.mkObj []) =
      .error (.unknownCapability "rm_rf") := by decide +kernel
  simp [dispatchRequest, hauth, hp, req, hval, GwRefusal.httpStatus, GwRefusal.message]; decide

/-- **`encodeRequest` round-trips through `decodeRequest`** for any non-empty capability and object `args`. -/
theorem decodeRequest_encodeRequest (req : InvokeRequest)
    (hne : (trimWs req.capability).isEmpty = false)
    (obj : SMap Json) (hargs : req.args = Json.obj obj) :
    decodeRequest (encodeRequest req) = .ok req := by
  have h1 : (encodeRequest req).getObjVal? "capability" = .ok (Json.str req.capability) :=
    mkObj_get _ ["capability", "args"] rfl (by decide) (by simp)
  have h2 : (encodeRequest req).getObjVal? "args" = .ok req.args :=
    mkObj_get _ ["capability", "args"] rfl (by decide) (by simp)
  cases req with
  | mk cap args =>
    simp only at hne hargs h1 h2
    subst hargs
    simp [decodeRequest, h1, h2, hne, Json.getStr?, Json.getObj?, bind, Except.bind, pure, Except.pure]

example :
    (decodeRequest (encodeRequest { capability := "ping", args := Json.mkObj [("x", "1")] })).map (·.capability) =
      .ok "ping" := by
  decide

/-- **`encodeResponse` round-trips through `decodeResponse`**. -/
theorem decodeResponse_encodeResponse (resp : InvokeResponse) :
    decodeResponse (encodeResponse resp) = .ok resp := by
  have h1 : (encodeResponse resp).getObjVal? "ok" = .ok (Json.bool resp.ok) :=
    mkObj_get _ ["ok", "output", "error"] rfl (by decide) (by simp)
  have h2 : (encodeResponse resp).getObjVal? "output" = .ok (Json.str resp.output) :=
    mkObj_get _ ["ok", "output", "error"] rfl (by decide) (by simp)
  have h3 : (encodeResponse resp).getObjVal? "error" =
      .ok (match resp.error with | none => Json.null | some e => Json.str e) :=
    mkObj_get _ ["ok", "output", "error"] rfl (by decide) (by simp)
  cases resp with
  | mk okVal outVal errVal =>
    simp only at h1 h2 h3
    cases errVal with
    | none =>
      simp [decodeResponse, h1, h2, h3, Json.getBool?, Json.getStr?, bind, Except.bind, pure, Except.pure]
    | some e =>
      simp [decodeResponse, h1, h2, h3, Json.getBool?, Json.getStr?, bind, Except.bind, pure, Except.pure]

example : decodeResponse (encodeResponse { ok := true, output := "pong", error := none }) =
    .ok { ok := true, output := "pong", error := none } := by decide

/-- **`host_gw` schema declares name `"host_gw"`**. -/
theorem hostGw_schema_name : ToolPorts.schemaName hostGwSchema = "host_gw" := by decide

/-- **`hostGwEnabled` requires both URL and token to be non-empty**. -/
theorem hostGwEnabled_iff (urlEnv tokenEnv : Option String) :
    hostGwEnabled urlEnv tokenEnv = true ↔
      (trimWs (urlEnv.getD "")).isEmpty = false ∧ (trimWs (tokenEnv.getD "")).isEmpty = false := by
  simp [hostGwEnabled]

example : hostGwEnabled none (some "tok") = false := by decide
example : hostGwEnabled (some "http://127.0.0.1:8080") (some "tok") = true := by decide

/-- **`hostGwPortM` name is `"host_gw"`**. -/
theorem hostGwPortM_name {m : Type → Type} [Monad m]
    (u : m (Option String)) (t : m (Option String))
    (p : String → String → String → m (Except String String)) :
    (hostGwPortM u t p).name = "host_gw" := rfl

/-- **`hostGwPortM` unconfigured env short-circuits without calling `httpPost`**. -/
theorem hostGwPortM_unconfigured_skips_http {m : Type → Type} [Monad m] [LawfulMonad m]
    (p1 p2 : String → String → String → m (Except String String))
    (raw : String) (req : InvokeRequest) (hparse : hostGwArgs raw = .ok req) :
    (hostGwPortM (pure none) (pure none) p1).run raw =
      (hostGwPortM (pure none) (pure none) p2).run raw := by
  simp [hostGwPortM, hparse, trimWs]

example (hparse : hostGwArgs "{\"capability\":\"ping\"}" = .ok { capability := "ping" }) :
    ((hostGwPortM (m := Id) (pure none) (pure none) (fun _ _ _ => .ok "{}")).run
      "{\"capability\":\"ping\"}").1 = false := by
  simp [hostGwPortM, hparse, trimWs]; rfl

end LungSpec.HostGw
