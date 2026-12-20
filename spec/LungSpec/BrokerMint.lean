import LeanJson.Compat
import LungSpec.ProviderProfile
import LungSpec.AllowanceLedger
import LungSpec.HostCredentials
import LungSpec.ScopeMinimal
import LungSpec.Money

/-! # LungSpec.BrokerMint: per-run credential broker minting and end-of-run revocation (0072 §4 I10, §6, §7 slice 7)

The HTTP port runs in `ScopePreflight`. `mintRequestOf` models the ledger relation;
`WorkMain` constructs its own request after worker admission, not via that theorem.

Specifies the pure contract between the harness and a per-run credential broker:
* `MintRequest` and `mintRequestOf`: builds a per-run mint request from a resolved `.broker` provider
  entry, host `.broker` binding, and the item's live reservation in `AllowanceLedger`.
  * **I10 (`broker_limit_eq_reservation`)**: the minted key's `limit` equals the item's live
    reservation in `entry.allowance.unit` (strictly positive).
  * **I10 (`broker_request_is_own`)**: the request names this `project`, this `runId`, and this
    `allowanceId` (and the host binding belongs to `project`), never another's.
  * **`minted_named_by_run`**: the broker key name is `project ++ ":" ++ runId`.
  * **`mint_requires_broker_source`** and **`mint_refuses_zero_reservation`**: fail-closed guards.
* `endRevokes`: maps every `RunEndEvent` of a run's life-cycle (completion, failure, worker gone/stopped,
  lapsed lease / reaper, deadline, or broker unreachable) to the `RevokeRequest` it requires.
  * **`revoke_total`**: every end path of the run's life-cycle produces a `RevokeRequest` for the
    minted key's `keyHash`, `runId`, and `project`.
* `BrokerOutcome` / `brokerBlockKind`: a broker that cannot be reached or refuses maps to the typed
  infrastructure block `"noAccess"`, never a fallback to a shared key.

Generic: no machine, network address, project, vendor, or person is named. -/

namespace LungSpec.BrokerMint

open LeanJson.Compat
open LungSpec.ProviderProfile (AllowanceUnit CredentialSource ProviderEntry)
open LungSpec.AllowanceLedger (Ledger itemReserved)
open LungSpec.HostCredentials (CredentialBinding BindingKind)

/-- Per-run credential mint request sent by the harness to the broker before agent launch. -/
structure MintRequest where
  project     : String
  runId       : String
  allowanceId : String
  unit        : AllowanceUnit
  limit       : Nat
  expiresBy   : Nat
  deriving DecidableEq, Repr

/-- Typed refusals when constructing a `MintRequest` (fail closed). -/
inductive MintRefusal where
  | emptyId
  | notBrokerSource
  | bindingNotYours
  | kindMismatch
  | allowanceMismatch
  | zeroReservation
  deriving DecidableEq, Repr

instance {ε α : Type} [DecidableEq ε] [DecidableEq α] : DecidableEq (Except ε α) := fun a b =>
  match a, b with
  | .error x, .error y => if h : x = y then isTrue (by rw [h]) else isFalse (by intro e; cases e; exact h rfl)
  | .ok x, .ok y => if h : x = y then isTrue (by rw [h]) else isFalse (by intro e; cases e; exact h rfl)
  | .error _, .ok _ => isFalse (by intro e; cases e)
  | .ok _, .error _ => isFalse (by intro e; cases e)

/-- Canonical broker key name for a run (`project:runId`). -/
def mintedKeyName (req : MintRequest) : String :=
  req.project ++ ":" ++ req.runId

/-- Construct a `MintRequest` from a resolved `.broker` provider entry, host `.broker` binding,
and the item's live reservation in `ledger`. Fails closed on any mismatch or zero reservation. -/
def mintRequestOf (project runId itemId : String) (entry : ProviderEntry)
    (binding : CredentialBinding) (ledger : Ledger) (expiresBy : Nat) :
    Except MintRefusal MintRequest :=
  if project.isEmpty || runId.isEmpty || itemId.isEmpty || entry.allowance.id.isEmpty then
    .error .emptyId
  else
    match entry.credential with
    | .scope _ | .login _ => .error .notBrokerSource
    | .broker ref =>
      if binding.project != project || binding.ref != ref.val then
        .error .bindingNotYours
      else
        match binding.kind with
        | .broker _ _ =>
          if ledger.allowance.id != entry.allowance.id || ledger.allowance.unit != entry.allowance.unit then
            .error .allowanceMismatch
          else
            let res := itemReserved ledger.entries itemId
            if res == 0 then
              .error .zeroReservation
            else
              .ok { project     := project
                    runId       := runId
                    allowanceId := entry.allowance.id
                    unit        := entry.allowance.unit
                    limit       := res
                    expiresBy   := expiresBy }
        | _ => .error .kindMismatch

/-- Metadata of a minted per-run key returned by the broker. -/
structure MintedKey where
  project     : String
  runId       : String
  allowanceId : String
  keyHash     : String
  keyName     : String
  limit       : Nat
  expiresBy   : Nat
  deriving DecidableEq, BEq, Repr

/-- Closed set of run end paths in the life-cycle (worker completion, failure, disappearance,
eviction, lapsed lease / reaper, wall deadline, or broker unreachable). -/
inductive RunEndEvent where
  | completed (outcomeTag : String)
  | workerFailed (exitCode : Nat)
  | workerGone
  | workerStopped
  | leaseLapsed
  | deadline
  | brokerUnreachable
  deriving DecidableEq, Repr

/-- Revocation request sent to the broker when a run ends. -/
structure RevokeRequest where
  project : String
  runId   : String
  keyHash : String
  reason  : RunEndEvent
  deriving DecidableEq, Repr

/-- Every run end path requires revoking the minted key (`some` for every `RunEndEvent`). -/
def endRevokes (key : MintedKey) (ev : RunEndEvent) : Option RevokeRequest :=
  some { project := key.project, runId := key.runId, keyHash := key.keyHash, reason := ev }

/-- Broker minting outcome: either a minted per-run key or a typed `noAccess` infrastructure block. -/
inductive BrokerOutcome where
  | minted (key : MintedKey)
  | blockedNoAccess (detail : String)
  deriving DecidableEq, Repr

/-- A broker that cannot be reached or refuses is the typed infrastructure block `"noAccess"`,
never a fallback to a shared key. -/
def brokerBlockKind : BrokerOutcome → Option String
  | .minted _ => none
  | .blockedNoAccess _ => some "noAccess"

/-- Encode a `MintRequest` as JSON for the broker HTTP port. -/
def MintRequest.toJson (req : MintRequest) : Json :=
  Json.mkObj
    [ ("project", Json.str req.project)
    , ("run_id", Json.str req.runId)
    , ("allowance_id", Json.str req.allowanceId)
    , ("limit", (req.limit : Json))
    , ("expires_by", (req.expiresBy : Json)) ]

/-- Encode a `RevokeRequest` as JSON for the broker HTTP port. -/
def RevokeRequest.toJson (req : RevokeRequest) : Json :=
  Json.mkObj
    [ ("project", Json.str req.project)
    , ("run_id", Json.str req.runId)
    , ("key_hash", Json.str req.keyHash) ]

/-- Normalize broker base URL by stripping trailing slashes. -/
def normalizeEndpoint (endpoint : String) : String :=
  let rec strip (cs : List Char) : List Char :=
    match cs with
    | '/' :: rest => strip rest
    | other => other
  String.ofList (strip endpoint.trimAscii.toString.toList.reverse).reverse

/-- OpenRouter money is counted in picodollars internally. Preserve the decimal
    USD fields for existing brokers and carry the exact integer as a string so
    that a JS recipient can reject a lossy conversion before provider I/O. -/
def mintRequestBody (req : MintRequest) (ttlSeconds : Option Nat := none) : Json :=
  let usd := (Json.parse (Money.toDecimal req.limit)).toOption.getD .null
  let base :=
    [ ("project", Json.str req.project)
    , ("run_id", Json.str req.runId)
    , ("allowance_id", Json.str req.allowanceId)
    , ("limit", usd)
    , ("limit_usd", usd)
    , ("limit_pico", Json.str (toString req.limit))
    , ("expires_by", (req.expiresBy : Json)) ]
  let withTtl := match ttlSeconds with
    | some ttl => base ++ [("ttl_seconds", (ttl : Json))]
    | none => base
  Json.mkObj withTtl

/-- Mint request URL & compressed body, or fail-closed `.blockedNoAccess` when endpoint/bearer is empty. -/
def prepareMint (endpoint bearer : String) (req : MintRequest) (ttlSeconds : Option Nat := none) :
    Except BrokerOutcome (String × String) :=
  let base := normalizeEndpoint endpoint
  if base.isEmpty then .error (.blockedNoAccess "empty broker endpoint")
  else if bearer.trimAscii.toString.isEmpty then .error (.blockedNoAccess "empty broker bearer token")
  else if req.unit != .money "USD" || req.limit == 0 then .error (.blockedNoAccess "expected positive USD exposure")
  else .ok (base ++ "/v1/openrouter/mint", (mintRequestBody req ttlSeconds).compress)

/-- Decode a broker `/v1/openrouter/mint` JSON response into `(BrokerOutcome × String)` (key metadata + secret). -/
def decodeMintOutcome (req : MintRequest) (raw : String) : BrokerOutcome × String :=
  match Json.parse raw with
  | .error e => (.blockedNoAccess e, "")
  | .ok j =>
    let okFlag := (j.getObjValAs? Bool "ok").toOption.getD false
    if !okFlag then (.blockedNoAccess "broker mint response ok != true", "")
    else
      match j.getObjValAs? String "key", j.getObjValAs? String "hash" with
      | .ok key, .ok hash =>
        if key.isEmpty || hash.isEmpty then (.blockedNoAccess "broker mint response missing key or hash", "")
        else
          let keyName := (j.getObjValAs? String "name").toOption.getD (mintedKeyName req)
          let meta_ : MintedKey :=
            { project := req.project, runId := req.runId, allowanceId := req.allowanceId,
              keyHash := hash, keyName := keyName, limit := req.limit, expiresBy := req.expiresBy }
          (.minted meta_, key)
      | .error e, _ => (.blockedNoAccess e, "")
      | _, .error e => (.blockedNoAccess e, "")

/-- Revoke request URL & compressed body, or fail-closed error when endpoint/bearer is empty. -/
def prepareRevoke (endpoint bearer : String) (req : RevokeRequest) : Except String (String × String) :=
  let base := normalizeEndpoint endpoint
  if base.isEmpty then .error "empty broker endpoint"
  else if bearer.trimAscii.toString.isEmpty then .error "empty broker bearer token"
  else .ok (base ++ "/v1/openrouter/revoke", req.toJson.compress)

/-- Decode a broker `/v1/openrouter/revoke` JSON response. -/
def decodeRevokeOutcome (raw : String) : Except String Unit :=
  match Json.parse raw with
  | .error e => .error s!"broker revoke response invalid JSON: {e}"
  | .ok j =>
    if (j.getObjValAs? Bool "ok").toOption.getD false then .ok ()
    else .error "broker revoke response ok != true"

/-- Project a `(BrokerOutcome × String)` into `Except String (MintedKey × String)` so I/O callers branch only on `Except`. -/
def mintResult : BrokerOutcome × String → Except String (MintedKey × String)
  | (.minted mk, secret) => .ok (mk, secret)
  | (.blockedNoAccess detail, _) => .error detail

/-- Prepare and decode into `Except String (MintedKey × String)`. -/
def mintOutcomeOf (raw : String) (req : MintRequest) : Except String (MintedKey × String) :=
  mintResult (decodeMintOutcome req raw)

/-- Authorization header value for broker HTTP requests. -/
def brokerAuthHeader (bearer : String) : String :=
  "Authorization: Bearer " ++ bearer

/-- Monadic orchestration of `mintKeyWith`: validates endpoint/bearer and builds the mint
payload via `prepareMint`, sends `POST` via `send`, and decodes the response via `mintOutcomeOf`.
Fails closed on any pre-flight, transport, or decode refusal. -/
def mintKeyWithM {m : Type → Type} [Monad m]
    (send : String → String → String → String → String → UInt32 → m (Except String String))
    (endpoint bearer : String) (req : MintRequest)
    (ttlSeconds : Option Nat := none) (timeoutMs : UInt32 := 15000) :
    m (Except String (MintedKey × String)) := do
  match prepareMint endpoint bearer req ttlSeconds with
  | .error b => pure (mintResult (b, ""))
  | .ok (url, body) =>
    match ← send "POST" url (brokerAuthHeader bearer) "application/json" body timeoutMs with
    | .error e => pure (.error e)
    | .ok resp => pure (mintOutcomeOf resp req)

/-- Monadic orchestration of `revokeKeyWith`: validates endpoint/bearer and builds the revoke
payload via `prepareRevoke`, sends `POST` via `send`, and decodes the response via
`decodeRevokeOutcome`. Fails closed on any pre-flight, transport, or decode refusal. -/
def revokeKeyWithM {m : Type → Type} [Monad m]
    (send : String → String → String → String → String → UInt32 → m (Except String String))
    (endpoint bearer : String) (req : RevokeRequest)
    (timeoutMs : UInt32 := 15000) : m (Except String Unit) := do
  match prepareRevoke endpoint bearer req with
  | .error e => pure (.error e)
  | .ok (url, body) =>
    match ← send "POST" url (brokerAuthHeader bearer) "application/json" body timeoutMs with
    | .error e => pure (.error e)
    | .ok resp => pure (decodeRevokeOutcome resp)

/-- Monadic orchestration of `writeKeyFile`: creates the parent directory if present, writes
`ScopeMinimal.keyFileContents secret` to `ScopeMinimal.keyFilePath path`, and sets
`ScopeMinimal.keyFileRights` (`0600`). -/
def writeKeyFileM {m : Type → Type} [Monad m]
    (mkDir : System.FilePath → m Unit)
    (writeFile : System.FilePath → String → m Unit)
    (setRights : System.FilePath → IO.FileRight → m Unit)
    (path secret : String) : m Unit := do
  (LungSpec.ScopeMinimal.keyFileParent? path).forM mkDir
  let fp := LungSpec.ScopeMinimal.keyFilePath path
  writeFile fp (LungSpec.ScopeMinimal.keyFileContents secret)
  setRights fp LungSpec.ScopeMinimal.keyFileRights

/-! ## Theorems -/

private theorem mintRequestOf_ok_inv {project runId itemId : String} {entry : ProviderEntry}
    {binding : CredentialBinding} {ledger : Ledger} {expiresBy : Nat} {req : MintRequest}
    (h : mintRequestOf project runId itemId entry binding ledger expiresBy = .ok req) :
    ∃ ref ep id,
      entry.credential = .broker ref ∧
      binding.project = project ∧
      binding.ref = ref.val ∧
      binding.kind = .broker ep id ∧
      ledger.allowance.id = entry.allowance.id ∧
      ledger.allowance.unit = entry.allowance.unit ∧
      itemReserved ledger.entries itemId ≠ 0 ∧
      req = { project     := project
              runId       := runId
              allowanceId := entry.allowance.id
              unit        := entry.allowance.unit
              limit       := itemReserved ledger.entries itemId
              expiresBy   := expiresBy } := by
  unfold mintRequestOf at h
  split at h
  · cases h
  · cases hc : entry.credential with
    | scope r => simp [hc] at h
    | login r => simp [hc] at h
    | broker ref =>
      rw [hc] at h
      dsimp only at h
      split at h
      · cases h
      · rename_i hbind
        cases hbk : binding.kind with
        | scope _ _ => simp [hbk] at h
        | login _ => simp [hbk] at h
        | broker ep id =>
          rw [hbk] at h
          dsimp only at h
          by_cases hall : (ledger.allowance.id != entry.allowance.id || ledger.allowance.unit != entry.allowance.unit) = true
          · simp [hall] at h
          · simp only [hall, Bool.false_eq_true, ↓reduceIte] at h
            by_cases hres : (itemReserved ledger.entries itemId == 0) = true
            · simp [hres] at h
            · simp only [hres, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at h
              simp only [Bool.not_eq_true, Bool.or_eq_false_iff, bne, Bool.not_eq_false',
                beq_iff_eq] at hbind hall hres
              exact ⟨ref, ep, id, rfl, hbind.1, hbind.2, rfl, hall.1, hall.2, hres, h.symm⟩

/-- **I10 (`broker_limit_eq_reservation`)**: the limit of a minted key request equals the item's live
reservation in `entry.allowance.unit` and is strictly positive. -/
theorem broker_limit_eq_reservation (project runId itemId : String) (entry : ProviderEntry)
    (binding : CredentialBinding) (ledger : Ledger) (expiresBy : Nat) (req : MintRequest)
    (h : mintRequestOf project runId itemId entry binding ledger expiresBy = .ok req) :
    req.limit = itemReserved ledger.entries itemId ∧
    req.unit = entry.allowance.unit ∧
    0 < req.limit := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hnz, rfl⟩ := mintRequestOf_ok_inv h
  exact ⟨rfl, rfl, Nat.pos_of_ne_zero hnz⟩

/-- **I10 (`broker_request_is_own`)**: the mint request names this `project`, this `runId`, and this
`allowanceId`, and the host binding belongs to `project`, never another's. -/
theorem broker_request_is_own (project runId itemId : String) (entry : ProviderEntry)
    (binding : CredentialBinding) (ledger : Ledger) (expiresBy : Nat) (req : MintRequest)
    (h : mintRequestOf project runId itemId entry binding ledger expiresBy = .ok req) :
    req.project = project ∧
    req.runId = runId ∧
    req.allowanceId = entry.allowance.id ∧
    binding.project = project := by
  obtain ⟨_, _, _, _, hbp, _, _, _, _, _, rfl⟩ := mintRequestOf_ok_inv h
  exact ⟨rfl, rfl, rfl, hbp⟩

/-- **Key naming**: every minted key name is formatted as `project:runId`. -/
theorem minted_named_by_run (req : MintRequest) :
    mintedKeyName req = req.project ++ ":" ++ req.runId := rfl

/-- Non-broker credential sources (`scope`, `login`) are refused with `.notBrokerSource`. -/
theorem mint_requires_broker_source (project runId itemId : String) (entry : ProviderEntry)
    (binding : CredentialBinding) (ledger : Ledger) (expiresBy : Nat)
    (hne : project.isEmpty = false) (hrne : runId.isEmpty = false)
    (hine : itemId.isEmpty = false) (hane : entry.allowance.id.isEmpty = false)
    (hnot : ∀ r, entry.credential ≠ .broker r) :
    mintRequestOf project runId itemId entry binding ledger expiresBy = .error .notBrokerSource := by
  unfold mintRequestOf
  simp only [hne, hrne, hine, hane, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  cases hc : entry.credential with
  | scope _ => rfl
  | login _ => rfl
  | broker r => exact absurd hc (hnot r)

/-- Zero reservation is always refused (never mints a 0-limit key). -/
theorem mint_refuses_zero_reservation (project runId itemId : String) (entry : ProviderEntry)
    (binding : CredentialBinding) (ledger : Ledger) (expiresBy : Nat)
    (hz : itemReserved ledger.entries itemId = 0) :
    ∃ e, mintRequestOf project runId itemId entry binding ledger expiresBy = .error e := by
  cases hm : mintRequestOf project runId itemId entry binding ledger expiresBy with
  | error e => exact ⟨e, rfl⟩
  | ok req =>
    obtain ⟨_, _, _, _, _, _, _, _, _, hnz, _⟩ := mintRequestOf_ok_inv hm
    exact absurd hz hnz

/-- **`revoke_total`**: every end path of the run's life-cycle has a `RevokeRequest` from `endRevokes`
naming the minted key's `keyHash`, `runId`, and `project`. -/
theorem revoke_total (key : MintedKey) (ev : RunEndEvent) :
    ∃ req, endRevokes key ev = some req ∧
      req.keyHash = key.keyHash ∧
      req.runId = key.runId ∧
      req.project = key.project :=
  ⟨{ project := key.project, runId := key.runId, keyHash := key.keyHash, reason := ev },
    rfl, rfl, rfl, rfl⟩

/-- **Fail closed on broker unavailability**: `blockedNoAccess` maps to `"noAccess"`. -/
theorem broker_unreachable_noAccess (detail : String) :
    brokerBlockKind (.blockedNoAccess detail) = some "noAccess" := rfl

/-- `mintKeyWithM` fails closed pre-flight without calling `send` when `prepareMint` refuses. -/
theorem mintKeyWithM_preflight_refusal {m : Type → Type} [Monad m]
    (send : String → String → String → String → String → UInt32 → m (Except String String))
    (endpoint bearer : String) (req : MintRequest) (ttlSeconds : Option Nat) (timeoutMs : UInt32)
    (b : BrokerOutcome) (h : prepareMint endpoint bearer req ttlSeconds = .error b) :
    mintKeyWithM send endpoint bearer req ttlSeconds timeoutMs = pure (mintResult (b, "")) := by
  simp [mintKeyWithM, h]

/-- `mintKeyWithM` fails closed on transport error without decoding. -/
theorem mintKeyWithM_send_error {m : Type → Type} [Monad m] [LawfulMonad m]
    (send : String → String → String → String → String → UInt32 → m (Except String String))
    (endpoint bearer : String) (req : MintRequest) (ttlSeconds : Option Nat) (timeoutMs : UInt32)
    (url body err : String)
    (hprep : prepareMint endpoint bearer req ttlSeconds = .ok (url, body))
    (hsend : send "POST" url (brokerAuthHeader bearer) "application/json" body timeoutMs = pure (.error err)) :
    mintKeyWithM send endpoint bearer req ttlSeconds timeoutMs = pure (.error err) := by
  simp [mintKeyWithM, hprep, hsend]

/-- `mintKeyWithM` decodes the transport reply via `mintOutcomeOf` when `prepareMint` and `send` succeed. -/
theorem mintKeyWithM_send_ok {m : Type → Type} [Monad m] [LawfulMonad m]
    (send : String → String → String → String → String → UInt32 → m (Except String String))
    (endpoint bearer : String) (req : MintRequest) (ttlSeconds : Option Nat) (timeoutMs : UInt32)
    (url body resp : String)
    (hprep : prepareMint endpoint bearer req ttlSeconds = .ok (url, body))
    (hsend : send "POST" url (brokerAuthHeader bearer) "application/json" body timeoutMs = pure (.ok resp)) :
    mintKeyWithM send endpoint bearer req ttlSeconds timeoutMs = pure (mintOutcomeOf resp req) := by
  simp [mintKeyWithM, hprep, hsend]

/-- `revokeKeyWithM` fails closed pre-flight without calling `send` when `prepareRevoke` refuses. -/
theorem revokeKeyWithM_preflight_refusal {m : Type → Type} [Monad m]
    (send : String → String → String → String → String → UInt32 → m (Except String String))
    (endpoint bearer : String) (req : RevokeRequest) (timeoutMs : UInt32)
    (err : String) (h : prepareRevoke endpoint bearer req = .error err) :
    revokeKeyWithM send endpoint bearer req timeoutMs = pure (.error err) := by
  simp [revokeKeyWithM, h]

/-- `revokeKeyWithM` fails closed on transport error without decoding. -/
theorem revokeKeyWithM_send_error {m : Type → Type} [Monad m] [LawfulMonad m]
    (send : String → String → String → String → String → UInt32 → m (Except String String))
    (endpoint bearer : String) (req : RevokeRequest) (timeoutMs : UInt32)
    (url body err : String)
    (hprep : prepareRevoke endpoint bearer req = .ok (url, body))
    (hsend : send "POST" url (brokerAuthHeader bearer) "application/json" body timeoutMs = pure (.error err)) :
    revokeKeyWithM send endpoint bearer req timeoutMs = pure (.error err) := by
  simp [revokeKeyWithM, hprep, hsend]

/-- `revokeKeyWithM` decodes the transport reply via `decodeRevokeOutcome` when `prepareRevoke` and `send` succeed. -/
theorem revokeKeyWithM_send_ok {m : Type → Type} [Monad m] [LawfulMonad m]
    (send : String → String → String → String → String → UInt32 → m (Except String String))
    (endpoint bearer : String) (req : RevokeRequest) (timeoutMs : UInt32)
    (url body resp : String)
    (hprep : prepareRevoke endpoint bearer req = .ok (url, body))
    (hsend : send "POST" url (brokerAuthHeader bearer) "application/json" body timeoutMs = pure (.ok resp)) :
    revokeKeyWithM send endpoint bearer req timeoutMs = pure (decodeRevokeOutcome resp) := by
  simp [revokeKeyWithM, hprep, hsend]

/-- `writeKeyFileM` writes `keyFileContents secret` and sets `0600` (`keyFileRights`) when the path has no parent directory. -/
theorem writeKeyFileM_no_parent {m : Type → Type} [Monad m] [LawfulMonad m]
    (mkDir : System.FilePath → m Unit)
    (writeFile : System.FilePath → String → m Unit)
    (setRights : System.FilePath → IO.FileRight → m Unit)
    (path secret : String)
    (hno : LungSpec.ScopeMinimal.keyFileParent? path = none) :
    writeKeyFileM mkDir writeFile setRights path secret =
      (writeFile (LungSpec.ScopeMinimal.keyFilePath path) (LungSpec.ScopeMinimal.keyFileContents secret) >>= fun _ =>
        setRights (LungSpec.ScopeMinimal.keyFilePath path) LungSpec.ScopeMinimal.keyFileRights) := by
  simp [writeKeyFileM, hno, Option.forM]

/-! ## Non-vacuity witnesses -/

private def sampleAllow : ProviderProfile.Allowance :=
  { id := "allow-broker-1"
    unit := .money "USD"
    grant := .balance (some 5000)
    period := .none
    source := .bothLower
    overage := .refused
    floor := 100
    check := [.claim] }

private def sampleEntry : ProviderEntry :=
  { ref := ⟨"broker-primary", by decide⟩
    kind := "provider-a"
    credential := .broker ⟨"cred-proj-a", by decide⟩
    allowance := sampleAllow }

private def sampleScopeEntry : ProviderEntry :=
  { sampleEntry with credential := .scope ⟨"cred-proj-a", by decide⟩ }

private def sampleBinding : CredentialBinding :=
  { ref := "cred-proj-a"
    project := "proj-a"
    kind := .broker "broker-endpoint" "worker-id-1" }

private def sampleLedger : Ledger :=
  { allowance := sampleAllow
    version := 1
    entries :=
      [{ allowanceId := "allow-broker-1"
         version := 1
         kind := .reserve
         unit := .money "USD"
         amount := 750
         itemId := "item-42"
         host := "host-1"
         periodId := "p-1"
         atSec := 100 }] }

private def emptyLedger : Ledger :=
  { allowance := sampleAllow, version := 0, entries := [] }

private def sampleMinted : MintedKey :=
  { project := "proj-a"
    runId := "run-99"
    allowanceId := "allow-broker-1"
    keyHash := "kh_abc123"
    keyName := "proj-a:run-99"
    limit := 750
    expiresBy := 22600 }

-- Witness: mintRequestOf succeeds with limit = 750 (the item's reservation) and own project/run/allowance.
example :
    mintRequestOf "proj-a" "run-99" "item-42" sampleEntry sampleBinding sampleLedger 22600 =
      .ok { project := "proj-a"
            runId := "run-99"
            allowanceId := "allow-broker-1"
            unit := .money "USD"
            limit := 750
            expiresBy := 22600 } := by decide

-- Witness: mintedKeyName formats project:runId.
example :
    (match mintRequestOf "proj-a" "run-99" "item-42" sampleEntry sampleBinding sampleLedger 22600 with
     | .ok req => mintedKeyName req
     | .error _ => "") = "proj-a:run-99" := by decide

-- Witness: non-broker credential source is refused.
example :
    mintRequestOf "proj-a" "run-99" "item-42" sampleScopeEntry sampleBinding sampleLedger 22600 =
      .error .notBrokerSource := by decide

-- Witness: zero reservation is refused.
example :
    mintRequestOf "proj-a" "run-99" "item-42" sampleEntry sampleBinding emptyLedger 22600 =
      .error .zeroReservation := by decide

-- Witness: every RunEndEvent produces a RevokeRequest for sampleMinted.
example :
    (endRevokes sampleMinted (.completed "done")).isSome = true ∧
    (endRevokes sampleMinted (.workerFailed 1)).isSome = true ∧
    (endRevokes sampleMinted .workerGone).isSome = true ∧
    (endRevokes sampleMinted .workerStopped).isSome = true ∧
    (endRevokes sampleMinted .leaseLapsed).isSome = true ∧
    (endRevokes sampleMinted .deadline).isSome = true ∧
    (endRevokes sampleMinted .brokerUnreachable).isSome = true := by decide

-- Witness: broker unavailability maps to "noAccess".
example : brokerBlockKind (.blockedNoAccess "connection refused") = some "noAccess" := rfl

private def sampleMintReq : MintRequest :=
  { project := "proj-a", runId := "run-99", allowanceId := "allow-broker-1",
    unit := .money "USD", limit := 750, expiresBy := 22600 }

private def sampleRevokeReq : RevokeRequest :=
  { project := "proj-a", runId := "run-99", keyHash := "kh_abc123", reason := .completed "done" }

-- Witness: mintKeyWithM fails closed pre-flight on empty endpoint.
#guard ((mintKeyWithM (m := Id) (fun _ _ _ _ _ _ => .ok "{\"ok\":true}") "" "tok" sampleMintReq none 15000).run == .error "empty broker endpoint")

-- Witness: mintKeyWithM fails closed on transport error.
#guard ((mintKeyWithM (m := Id) (fun _ _ _ _ _ _ => .error "conn refused") "http://127.0.0.1:8787" "tok" sampleMintReq none 15000).run == .error "conn refused")

-- Witness: mintKeyWithM decodes a valid broker reply.
#guard ((mintKeyWithM (m := Id) (fun _ _ _ _ _ _ => .ok "{\"ok\":true,\"key\":\"sk-1\",\"hash\":\"h-1\"}") "http://127.0.0.1:8787" "tok" sampleMintReq none 15000).run == .ok ({ project := "proj-a", runId := "run-99", allowanceId := "allow-broker-1", keyHash := "h-1", keyName := "proj-a:run-99", limit := 750, expiresBy := 22600 }, "sk-1"))

-- Witness: revokeKeyWithM fails closed pre-flight on empty bearer.
#guard ((revokeKeyWithM (m := Id) (fun _ _ _ _ _ _ => .ok "{\"ok\":true}") "http://127.0.0.1:8787" "" sampleRevokeReq 15000).run == .error "empty broker bearer token")

-- Witness: revokeKeyWithM succeeds on ok=true reply.
#guard ((revokeKeyWithM (m := Id) (fun _ _ _ _ _ _ => .ok "{\"ok\":true}") "http://127.0.0.1:8787" "tok" sampleRevokeReq 15000).run == .ok ())

-- Witness: writeKeyFileM executes without error for a bare filename (no parent directory).
example :
    writeKeyFileM (m := Id) (fun _ => ()) (fun _ _ => ()) (fun _ _ => ()) "broker.key" "sk-1" = () := rfl

end LungSpec.BrokerMint
