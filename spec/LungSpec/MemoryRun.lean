import LeanJson.Compat
import LungSpec.MemoryWire
import LungSpec.MemoryPlan
import LungSpec.WireError
import LungSpec.FleetPublish
/-! # MemoryRun: what the memory handler does with the provider's bytes, as functions (slice 6 of the Prospecta-as-memory plan)

`MemoryWire` is the protocol, `MemoryPlan` the lifecycle. This module is the middle: the plan EXECUTED. The handler (`Lung.Memory`) is `post` and nothing else (`ask`, `retain` take it as a parameter, in any monad), so
every decision between "the bytes of a request" and "the typed outcome of a recall or a retain" is here:

* **What may be sent** (`askPlan`, `retainPlan`): a request over banks that are not all attached, or a note for a bank that is not, is NOT sent (`askPlan_foreign`, `retainPlan_foreign`): the outcome is `unavailable scope`.
* **What a failed call is** (`reasonOfError`): the substrate's tagged error (`WireError.classify`, a typed record of our own transport, never the provider's prose): a silence deadline is `timeout`, every other failure `transport`.
  A call that could not even be made because the bearer variable is unset or empty (`bearerOf`, `noBearerText`) is the same kind of failure, and nothing is sent.
* **What a reply is** (`recallReplyOf`, `retainReplyOf`): the body through the spec's decoder (`decodeText`, `decodeRetain`); a body that does not parse is `unavailable malformed` (`askOutcome_garbage`), a failed call is `unavailable` with its reason
  (`askOutcome_error`: one failed lookup makes the whole recall unavailable, never a partial result).
* **What survives** (`askOutcome`): each lookup's reply gets the provider's order as its score (`lookupOf`: the provider lists best first; lung adds no judgement and `MemoryWire.Record` carries no score yet), then
  `MemoryPlan.recallOutcome` (ZDR, scope, the merge). `askOutcome_scope_safe`: whatever the replies, a found recall holds only records of attached banks.
* **The host profile** (`settingsOf`): three typed keys; two have no default of ours (a missing one refuses): `memory_url`, `memory_token_env` (the NAME of the environment variable that holds the bearer: a name, never a value, so no secret is in a profile or a log)
  and `memory_timeout_ms` (the transport's silence deadline, a positive whole number of milliseconds that fits the substrate's word: `settingsOf_timeout`; the harm is a hung connection holding the run's start, `docs/limits.md`).
  **The deadline alone has a documented default**, `defaultTimeoutMs` = 30000 ms, used when the key is absent (owner, 2026-11-21: a recall takes about 5 s); `settingsOf_timeout` holds either way (`defaultTimeoutMs_fits`).

A leaf: this module imports the umbrella, so the umbrella does not import it; `lung-agent` links it through `Lung.Memory` (slice 7). NOT proved: that the substrate writes the tagged error for the failure it saw (the C boundary,
H4), that the provider's order is its ranking, that the provider reports a bank, a source or its retention truthfully (a confidentiality assumption of the trust ledger). No limit of ours on any text. Pure: no I/O, no heuristic. -/
open LeanJson.Compat

namespace LungSpec.MemoryRun
open LungSpec.MemoryWire (Record Reason Request RetainOutcome RecallReply RetainReply Attestation settleRetain decodeText decodeRetain)
open LungSpec.MemoryPlan (Config Hit Lookup LookupReply Note recallOutcome lookups)

/-! ## The host profile -/

def urlKey : String := "memory_url"
def tokenEnvKey : String := "memory_token_env"
def timeoutKey : String := "memory_timeout_ms"

def missingText (k : String) : String := s!"lung: memory: the host profile has no `{k}`: the key is missing; set it in the host profile (there is no default)"
def badText (k want : String) : String := s!"lung: memory: the host profile's `{k}` is not {want}"

/-- A non-empty text key of the profile. -/
def textOf (prof : Json) (k : String) : Except String String :=
  match prof.getObjVal? k with
  | .error _ => .error (missingText k)
  | .ok .null => .error (missingText k)
  | .ok (.str s) => if s = "" then .error (badText k "a non-empty text") else .ok s
  | .ok _ => .error (badText k "a non-empty text")

/-- **The default silence deadline**: 30000 ms, used when the profile has no `memory_timeout_ms` (owner, 2026-11-21: the first live run showed a recall takes about 5 s, because the provider runs a query-writer model, so a short deadline
would turn a healthy recall into `unavailable timeout`). This one key replaces the rule "absent is a refusal" the other keys keep. The harm the number prevents is the same as ever: a hung connection holding the run's start (`docs/limits.md`). -/
def defaultTimeoutMs : Nat := 30000

theorem defaultTimeoutMs_fits : 0 < defaultTimeoutMs ∧ defaultTimeoutMs ≤ FleetPublish.maxTimeoutMs := by
  unfold defaultTimeoutMs FleetPublish.maxTimeoutMs; decide

/-- The silence deadline: absent (or `null`) is `defaultTimeoutMs`; present, a positive whole number of milliseconds that fits the substrate's 32-bit word (zero would be the substrate's own default, which is not ours to have). -/
def timeoutOf (prof : Json) : Except String Nat :=
  match prof.getObjVal? timeoutKey with
  | .error _ => .ok defaultTimeoutMs
  | .ok .null => .ok defaultTimeoutMs
  | .ok v =>
    match v.getNat? with
    | .ok n => if 0 < n ∧ n ≤ FleetPublish.maxTimeoutMs then .ok n else .error (badText timeoutKey "a positive whole number of milliseconds that fits 32 bits")
    | .error _ => .error (badText timeoutKey "a positive whole number of milliseconds that fits 32 bits")

/-- Where and how to reach the provider: the URL, the NAME of the bearer's variable, the silence deadline. -/
structure Settings where
  url : String
  tokenEnv : String
  timeoutMs : Nat
  deriving DecidableEq, Repr

/-- The three keys; the first one that is wrong refuses. -/
def settingsOf (prof : Json) : Except String Settings := do
  let url ← textOf prof urlKey
  let tokenEnv ← textOf prof tokenEnvKey
  let timeoutMs ← timeoutOf prof
  pure { url, tokenEnv, timeoutMs }

theorem settingsOf_ok : settingsOf (Json.mkObj [(urlKey, Json.str "u"), (tokenEnvKey, Json.str "T"), (timeoutKey, Json.num 5000)]) = .ok ⟨"u", "T", 5000⟩ := by decide +kernel
example : settingsOf (Json.mkObj []) = .error (missingText urlKey) := by decide +kernel
-- the deadline is the one key with a default: absent (or null) is 30000 ms, a wrong one is still a refusal
example : settingsOf (Json.mkObj [(urlKey, Json.str "u"), (tokenEnvKey, Json.str "T")]) = .ok ⟨"u", "T", 30000⟩ := by decide +kernel
example : settingsOf (Json.mkObj [(urlKey, Json.str "u"), (tokenEnvKey, Json.str "T"), (timeoutKey, Json.null)]) = .ok ⟨"u", "T", 30000⟩ := by decide +kernel
example : settingsOf (Json.mkObj [(urlKey, Json.str "u"), (tokenEnvKey, Json.str "T"), (timeoutKey, Json.str "5s")]) = .error (badText timeoutKey "a positive whole number of milliseconds that fits 32 bits") := by decide +kernel
example : settingsOf (Json.mkObj [(urlKey, Json.str "u"), (tokenEnvKey, Json.str "T"), (timeoutKey, Json.num 0)]) = .error (badText timeoutKey "a positive whole number of milliseconds that fits 32 bits") := by decide +kernel

theorem timeoutOf_fits (prof : Json) (n : Nat) (h : timeoutOf prof = .ok n) : 0 < n ∧ n ≤ FleetPublish.maxTimeoutMs := by
  unfold timeoutOf at h
  split at h
  · cases h; exact defaultTimeoutMs_fits
  · cases h; exact defaultTimeoutMs_fits
  · split at h
    · split at h
      · rename_i hn; simp at h; subst h; exact hn
      · simp at h
    · simp at h

/-- **The deadline is the default when the profile names none**. -/
theorem timeoutOf_absent (prof : Json) (e : String) (h : prof.getObjVal? timeoutKey = .error e) : timeoutOf prof = .ok defaultTimeoutMs := by
  simp [timeoutOf, h]

/-- **The deadline the handler is given is always one the substrate can be given**: positive and within its word, never wrapped and never zero. -/
theorem settingsOf_timeout (prof : Json) (s : Settings) (h : settingsOf prof = .ok s) : 0 < s.timeoutMs ∧ s.timeoutMs ≤ FleetPublish.maxTimeoutMs := by
  unfold settingsOf at h
  cases h1 : textOf prof urlKey <;> cases h2 : textOf prof tokenEnvKey <;> cases h3 : timeoutOf prof <;> simp [h1, h2, h3, bind, Except.bind, pure, Except.pure] at h
  subst h
  exact timeoutOf_fits prof _ h3

/-! ## The bearer -/

/-- The bearer, from what the variable the profile names holds: unset or empty is none, and nothing is sent. -/
def bearerOf : Option String → Option String
  | some t => if t = "" then none else some t
  | none => none

/-- The failure of a call that was never made for want of a bearer: the substrate's own record, so it reads as a transport failure; it names the VARIABLE, never a value. -/
def noBearerText (name : String) : String := s!"lung:transport:-1:memory: the environment variable {name} (named by `{tokenEnvKey}`) is not set or is empty"

theorem bearerOf_none : bearerOf none = none ∧ bearerOf (some "") = none := ⟨rfl, rfl⟩
theorem bearerOf_some (t : String) (h : t ≠ "") : bearerOf (some t) = some t := by simp [bearerOf, h]
/-- Non-vacuity of `bearerOf_some`. -/
example : bearerOf (some "k") = some "k" := bearerOf_some "k" (by decide)

/-! ## What a failure is, and what a reply is -/

/-- A failed call's reason: a silence deadline is `timeout`; any other failure (a transport error, a TLS refusal, a non-2xx status, no bearer) is `transport`. -/
def reasonOfError (e : String) : Reason :=
  match (WireError.classify e).1.cls with
  | .timeout => .timeout
  | _ => .transport

#guard reasonOfError "lung:timeout:-1:no data for 30000 ms" == .timeout
#guard reasonOfError "lung:transport:-1:connection refused" == .transport
#guard reasonOfError "lung:http503:-1:overloaded" == .transport
#guard reasonOfError "anything else" == .transport
#guard reasonOfError (noBearerText "V") == .transport

/-- A recall or search reply from a call's result: the body through the decoder, a failed call as `unavailable` with its reason. -/
def recallReplyOf : Except String String → RecallReply
  | .ok body => decodeText body
  | .error e => ⟨.unavailable (reasonOfError e), .unattested⟩

/-- A retain reply from a call's result. -/
def retainReplyOf : Except String String → RetainReply
  | .ok body =>
    match Json.parse body with
    | .ok j => decodeRetain j
    | .error _ => ⟨.unavailable .malformed, .unattested⟩
  | .error e => ⟨.unavailable (reasonOfError e), .unattested⟩

/-- The scores of a provider's list: its order, best first (`n` for the first, one less for each next). -/
def scored : Nat → List Record → List Hit
  | _, [] => []
  | n, r :: rs => ⟨n, r⟩ :: scored (n - 1) rs

theorem scored_records (n : Nat) (rs : List Record) : (scored n rs).map (·.record) = rs := by
  induction rs generalizing n with
  | nil => rfl
  | cons r rs ih => simp [scored, ih]

/-- A reply as the plan's lookup reply: the provider's order as its score; the outcome and the attestation unchanged. -/
def lookupOf (rep : RecallReply) : LookupReply :=
  ⟨match rep.outcome with
   | .found rs => .found (scored rs.length rs)
   | .empty => .empty
   | .unavailable r => .unavailable r, rep.retention⟩

/-- **No judgement added**: lifting a reply keeps its outcome and its attestation exactly. -/
theorem lookupOf_keeps (rep : RecallReply) : (lookupOf rep).lookup.outcome = rep.outcome ∧ (lookupOf rep).retention = rep.retention := by
  unfold lookupOf
  cases ho : rep.outcome <;> simp [MemoryPlan.Lookup.outcome, scored_records]

/-! ## What may be sent, and what comes of the replies -/

/-- The requests to send: all of them, or none when one asks a bank that is not attached. -/
def askPlan (c : Config) (reqs : List Request) : Option (List Request) :=
  if reqs.all (·.permitted c.banks) then some reqs else none

/-- A recall's requests: one single-bank lookup per attached bank (`MemoryPlan.lookups`). -/
def recallPlan (c : Config) (msg : String) : Option (List Request) := askPlan c (lookups c msg)

/-- A search's requests: the query over each attached bank, one bank per call as the provider takes it. -/
def searches (c : Config) (query : String) : List Request := c.banks.map fun b => Request.search query [b]

theorem searches_scoped (c : Config) (query : String) : askPlan c (searches c query) = some (searches c query) := by
  unfold askPlan
  have : (searches c query).all (·.permitted c.banks) = true := by
    simp [searches, Request.permitted, List.all_eq_true]
  simp [this]

/-- The outcome of a recall or a search from the results of its calls, one per request. -/
def askOutcome (c : Config) (rs : List (Except String String)) : MemoryWire.Outcome := recallOutcome c (rs.map fun r => lookupOf (recallReplyOf r))

/-- The request of a retain: the note's, only for an attached bank and a request the provider may act on. -/
def retainPlan (c : Config) (n : Note) : Option Request :=
  if n.request.permitted c.banks && n.request.ok then some n.request else none

/-- The outcome of a retain from its call's result: ZDR applied to the reply (`settleRetain`). -/
def retainOutcome (c : Config) (r : Except String String) : RetainOutcome := settleRetain c.zdr (retainReplyOf r)

theorem askPlan_permitted (c : Config) (reqs qs : List Request) (h : askPlan c reqs = some qs) : qs = reqs ∧ ∀ q ∈ qs, q.permitted c.banks = true := by
  unfold askPlan at h
  split at h
  · rename_i ha; cases h; exact ⟨rfl, by simpa using ha⟩
  · simp at h

/-- **A request outside the attached banks is never sent**: one such request makes the plan none. -/
theorem askPlan_foreign (c : Config) (reqs : List Request) (q : Request) (hq : q ∈ reqs) (hp : q.permitted c.banks = false) : askPlan c reqs = none := by
  unfold askPlan
  have : reqs.all (·.permitted c.banks) = false := by
    rw [Bool.eq_false_iff]; intro h; have := List.all_eq_true.1 h q hq; simp_all
  simp [this]

/-- Non-vacuity of both: a request over an attached bank is sent, one over another bank is not. -/
example : askPlan ⟨true, false, ["b"], some "b"⟩ [Request.search "q" ["b"]] = some [Request.search "q" ["b"]] := by decide +kernel
example : askPlan ⟨true, false, ["b"], some "b"⟩ [Request.search "q" ["b"], Request.search "q" ["x"]] = none := by decide +kernel

/-- The recall of a configuration is always sendable: its lookups are scoped (`MemoryPlan.lookups_scoped`). -/
theorem recallPlan_some (c : Config) (msg : String) : recallPlan c msg = some (lookups c msg) := by
  unfold recallPlan askPlan
  have : (lookups c msg).all (·.permitted c.banks) = true := by
    simpa using fun q hq => (MemoryPlan.lookups_scoped c msg q hq).2
  simp [this]

theorem retainPlan_permitted (c : Config) (n : Note) (q : Request) (h : retainPlan c n = some q) : q = n.request ∧ q.permitted c.banks = true ∧ q.ok = true := by
  unfold retainPlan at h
  split at h
  · rename_i hb; cases h; simp at hb; exact ⟨rfl, hb.1, hb.2⟩
  · simp at h

/-- **A note for a bank that is not attached is never sent.** -/
theorem retainPlan_foreign (c : Config) (n : Note) (h : n.bank ∉ c.banks) : retainPlan c n = none := by
  unfold retainPlan
  have : n.request.permitted c.banks = false := by
    simp [Note.request, Request.permitted, h]
  simp [this]

/-- Non-vacuity: a note for an attached bank is sent as the wire's retain; one for another bank is not. -/
example : retainPlan ⟨true, false, ["b"], some "b"⟩ ⟨"b", "t", "k"⟩ = some (Request.retain "b" "t" "k") := by decide +kernel
example : retainPlan ⟨true, false, ["b"], some "b"⟩ ⟨"x", "t", "k"⟩ = none := by decide +kernel

/-- **Scope safety, over whatever the provider answers**: a found recall holds only records of attached banks. -/
theorem askOutcome_scope_safe (c : Config) (rs : List (Except String String)) (xs : List Record) (h : askOutcome c rs = MemoryWire.Outcome.found xs) : ∀ r ∈ xs, r.bank ∈ c.banks :=
  MemoryPlan.combine_scope_safe c _ xs h

/-- **A failed call fails the recall**: with one failed result among the calls, the outcome is `unavailable`, never a partial find. -/
theorem askOutcome_error (c : Config) (rs : List (Except String String)) (e : String) (he : Except.error e ∈ rs) : ∃ r, askOutcome c rs = MemoryWire.Outcome.unavailable r := by
  unfold askOutcome recallOutcome MemoryPlan.combine
  have hr : ((rs.map fun r => lookupOf (recallReplyOf r)).map (MemoryPlan.settleLookup c.zdr c.banks)).findSome? MemoryPlan.Lookup.reason? ≠ none := by
    intro hn
    have := List.findSome?_eq_none_iff.1 hn (MemoryPlan.settleLookup c.zdr c.banks (lookupOf (recallReplyOf (.error e))))
      (List.mem_map.2 ⟨_, List.mem_map.2 ⟨_, he, rfl⟩, rfl⟩)
    simp [recallReplyOf, lookupOf, MemoryPlan.settleLookup, MemoryWire.settle, MemoryPlan.Lookup.outcome, MemoryPlan.Lookup.reason?] at this
  cases hf : ((rs.map fun r => lookupOf (recallReplyOf r)).map (MemoryPlan.settleLookup c.zdr c.banks)).findSome? MemoryPlan.Lookup.reason? with
  | none => exact absurd hf hr
  | some r => exact ⟨r, by simp⟩

/-- **A body that is not JSON is `unavailable malformed`**, as a recall's only reply. -/
theorem askOutcome_garbage (c : Config) (s e : String) (h : Json.parse s = .error e) : askOutcome c [.ok s] = MemoryWire.Outcome.unavailable .malformed := by
  simp [askOutcome, recallOutcome, MemoryPlan.combine, recallReplyOf, MemoryWire.decodeText_error s e h, MemoryWire.bad, lookupOf, MemoryPlan.settleLookup,
    MemoryWire.settle, MemoryPlan.Lookup.outcome, MemoryPlan.Lookup.reason?]

/-- A retain call that failed is `unavailable` with the failure's reason; a reply is read by the decoder and ZDR only. -/
theorem retainOutcome_error (c : Config) (e : String) : retainOutcome c (.error e) = .unavailable (reasonOfError e) := by
  simp [retainOutcome, retainReplyOf, settleRetain]

/-! ## The handler's two programs: the calls are the parameter -/

/-- **A recall or a search**: the plan's requests posted one by one (the first refusal of the plan sends nothing), the results settled. `post` takes a request's bytes. -/
def ask {m : Type → Type} [Monad m] (post : String → m (Except String String)) (c : Config) (reqs : List Request) : m MemoryWire.Outcome :=
  match askPlan c reqs with
  | none => pure (MemoryWire.Outcome.unavailable .scope)
  | some qs => do pure (askOutcome c (← qs.mapM fun q => post (q.forTransport c.zdr).compress))

/-- **A retain**: the note's request posted once, the result settled. -/
def retain {m : Type → Type} [Monad m] (post : String → m (Except String String)) (c : Config) (n : Note) : m RetainOutcome :=
  match retainPlan c n with
  | none => pure (.unavailable .scope)
  | some q => do pure (retainOutcome c (← post (q.forTransport c.zdr).compress))

/-! ## Transport and connection orchestration -/

/-- One POST in an arbitrary effect monad `m`: url, bearer, body, silence deadline in ms. -/
abbrev TransportM (m : Type → Type) := String → String → String → UInt32 → m String

/-- One call in an arbitrary effect monad `m`: body in, typed result or error text out (never an exception). -/
abbrev PostM (m : Type → Type) := String → m (Except String String)

/-- **The call with a bearer in hand**: a transport failure becomes `.error (toString e)` via `MonadExcept`;
no bearer sends nothing and returns `.error (noBearerText s.tokenEnv)`. -/
def posterM {m : Type → Type} {ε : Type} [Monad m] [MonadExcept ε m] [ToString ε]
    (tr : TransportM m) (s : Settings) (token : Option String) (body : String) : m (Except String String) :=
  match token with
  | none => pure (.error (noBearerText s.tokenEnv))
  | some t => tryCatch (do pure (.ok (← tr s.url t body s.timeoutMs.toUInt32))) (fun e => pure (.error (toString e)))

/-- **The connection**: the bearer is read from the environment variable the profile names, now, and held by the returned call alone. -/
def connectM {m : Type → Type} {ε : Type} [Monad m] [MonadExcept ε m] [ToString ε]
    (getEnv : String → m (Option String)) (tr : TransportM m) (s : Settings) : m (PostM m) := do
  pure (posterM tr s (bearerOf (← getEnv s.tokenEnv)))

/-- **No bearer sends nothing**: whatever the transport, `posterM` with `none` returns `.error (noBearerText s.tokenEnv)` without calling it. -/
theorem posterM_none {m : Type → Type} {ε : Type} [Monad m] [MonadExcept ε m] [ToString ε]
    (tr : TransportM m) (s : Settings) (body : String) :
    posterM tr s none body = pure (.error (noBearerText s.tokenEnv)) := rfl

/-- **A transport success is `.ok`**, in `Except ε`: `posterM` passes the settings' url, token, body, and 32-bit timeout. -/
theorem posterM_some_ok {ε : Type} [ToString ε] (tr : TransportM (Except ε)) (s : Settings) (t body resp : String)
    (h : tr s.url t body s.timeoutMs.toUInt32 = .ok resp) :
    posterM tr s (some t) body = .ok (.ok resp) := by
  simp [posterM, tryCatch, MonadExcept.tryCatch, tryCatchThe, MonadExceptOf.tryCatch, Except.tryCatch, h, pure, Except.pure, bind, Except.bind]

/-- **A transport exception becomes `.error (toString e)`**, never an uncaught exception. -/
theorem posterM_some_err {ε : Type} [ToString ε] (tr : TransportM (Except ε)) (s : Settings) (t body : String) (e : ε)
    (h : tr s.url t body s.timeoutMs.toUInt32 = .error e) :
    posterM tr s (some t) body = .ok (.error (toString e)) := by
  simp [posterM, tryCatch, MonadExcept.tryCatch, tryCatchThe, MonadExceptOf.tryCatch, Except.tryCatch, h, pure, Except.pure, bind, Except.bind]

/-- Non-vacuity witnesses for `posterM_some_ok` and `posterM_some_err`. -/
example : posterM (m := Except String) (fun _ _ _ _ => .ok "hello") ⟨"u", "T", 5000⟩ (some "tok") "{}" = .ok (.ok "hello") :=
  posterM_some_ok (fun _ _ _ _ => .ok "hello") ⟨"u", "T", 5000⟩ "tok" "{}" "hello" rfl
example : posterM (m := Except String) (fun _ _ _ _ => .error "boom") ⟨"u", "T", 5000⟩ (some "tok") "{}" = .ok (.error "boom") :=
  posterM_some_err (fun _ _ _ _ => .error "boom") ⟨"u", "T", 5000⟩ "tok" "{}" "boom" rfl

/-- **An unset or empty bearer variable connects to a no-op poster**: calling it sends nothing. -/
theorem connectM_unset {m : Type → Type} {ε : Type} [Monad m] [LawfulMonad m] [MonadExcept ε m] [ToString ε]
    (getEnv : String → m (Option String)) (tr : TransportM m) (s : Settings)
    (h : getEnv s.tokenEnv = pure none) :
    connectM getEnv tr s = pure (posterM tr s none) := by
  simp [connectM, h, bearerOf]

theorem connectM_empty {m : Type → Type} {ε : Type} [Monad m] [LawfulMonad m] [MonadExcept ε m] [ToString ε]
    (getEnv : String → m (Option String)) (tr : TransportM m) (s : Settings)
    (h : getEnv s.tokenEnv = pure (some "")) :
    connectM getEnv tr s = pure (posterM tr s none) := by
  simp [connectM, h, bearerOf]

/-- **A non-empty bearer variable connects to `posterM` with that token**. -/
theorem connectM_some {m : Type → Type} {ε : Type} [Monad m] [LawfulMonad m] [MonadExcept ε m] [ToString ε]
    (getEnv : String → m (Option String)) (tr : TransportM m) (s : Settings) (t : String)
    (he : getEnv s.tokenEnv = pure (some t)) (ht : t ≠ "") :
    connectM getEnv tr s = pure (posterM tr s (some t)) := by
  simp [connectM, he, bearerOf_some t ht]

/-- Non-vacuity witnesses for `connectM_unset`, `connectM_empty`, `connectM_some`. -/
example : connectM (m := Except String) (fun _ => pure none) (fun _ _ _ _ => .ok "") ⟨"u", "T", 5000⟩ =
    pure (posterM (fun _ _ _ _ => .ok "") ⟨"u", "T", 5000⟩ none) :=
  connectM_unset _ _ _ rfl
example : connectM (m := Except String) (fun _ => pure (some "")) (fun _ _ _ _ => .ok "") ⟨"u", "T", 5000⟩ =
    pure (posterM (fun _ _ _ _ => .ok "") ⟨"u", "T", 5000⟩ none) :=
  connectM_empty _ _ _ rfl
example : connectM (m := Except String) (fun _ => pure (some "k")) (fun _ _ _ _ => .ok "") ⟨"u", "T", 5000⟩ =
    pure (posterM (fun _ _ _ _ => .ok "") ⟨"u", "T", 5000⟩ (some "k")) :=
  connectM_some _ _ _ "k" rfl (by decide)

/-! ## Observation, task wrappers, and `IO` hook-bundle assembly -/

/-- Wrap a `PostM m` call with monotonic timing and optional journal accounting (`obsEntry` produces the record). -/
def observePostM {m : Type → Type} {EntryT : Type} [Monad m]
    (monoMsNow : m Nat) (obsEntry : String → Except String String → Nat → Option EntryT)
    (append : EntryT → m Unit) (p : PostM m) : PostM m := fun body => do
  let t0 ← monoMsNow
  let res ← p body
  let ms := (← monoMsNow) - t0
  match obsEntry body res ms with
  | some e => append e
  | none => pure ()
  pure res

/-- **Recall for the task** in any monad `m`: one lookup per attached bank (`MemoryPlan.lookups`), the outcome the spec settles. -/
def recallTaskM {m : Type → Type} [Monad m] (p : PostM m) (c : Config) (msg : String) : m MemoryWire.Outcome :=
  ask p c (lookups c msg)

/-- **Search** the attached banks for a query in any monad `m`. -/
def searchBanksM {m : Type → Type} [Monad m] (p : PostM m) (c : Config) (query : String) : m MemoryWire.Outcome :=
  ask p c (searches c query)

/-- **Retain** a note in any monad `m`: the key makes a retry write nothing twice. -/
def retainNoteM {m : Type → Type} [Monad m] (p : PostM m) (c : Config) (n : Note) : m RetainOutcome :=
  retain p c n

/-- When `obsEntry` returns `none`, `observePostM` returns `p body` without calling `append`. -/
theorem observePostM_none {m : Type → Type} {EntryT : Type} [Monad m] [LawfulMonad m]
    (monoMsNow : m Nat) (obsEntry : String → Except String String → Nat → Option EntryT)
    (append : EntryT → m Unit) (p : PostM m) (body : String)
    (h : ∀ res ms, obsEntry body res ms = none) :
    observePostM monoMsNow obsEntry append p body =
      (do let _ ← monoMsNow; let res ← p body; let _ ← monoMsNow; pure res) := by
  simp [observePostM, h]

/-- When `obsEntry` returns `some e`, `observePostM` appends `e` and returns `res`. -/
theorem observePostM_some {EntryT : Type}
    (t0 : Nat) (obsEntry : String → Except String String → Nat → Option EntryT)
    (append : EntryT → Id Unit) (p : PostM Id) (body : String) (e : EntryT)
    (h : obsEntry body (Id.run (p body)) 0 = some e) :
    Id.run (observePostM (m := Id) (pure t0) obsEntry append p body) = Id.run (p body) := by
  simp [observePostM, h]

theorem recallTaskM_eq {m : Type → Type} [Monad m] (p : PostM m) (c : Config) (msg : String) :
    recallTaskM p c msg = ask p c (lookups c msg) := rfl

theorem searchBanksM_eq {m : Type → Type} [Monad m] (p : PostM m) (c : Config) (query : String) :
    searchBanksM p c query = ask p c (searches c query) := rfl

theorem retainNoteM_eq {m : Type → Type} [Monad m] (p : PostM m) (c : Config) (n : Note) :
    retainNoteM p c n = retain p c n := rfl

/-- Non-vacuity witnesses for `observePostM_none`, `observePostM_some`, `recallTaskM_eq`, `searchBanksM_eq`, `retainNoteM_eq`. -/
example :
    Id.run (observePostM (m := Id) (pure 10) (fun _ _ _ => none) (fun (_ : Unit) => pure ()) (fun _ => pure (.ok "x")) "{}") = .ok "x" := by
  decide
example :
    Id.run (observePostM (m := Id) (pure 10) (fun _ _ ms => some ms) (fun (_ : Nat) => pure ()) (fun _ => pure (.ok "x")) "{}") = .ok "x" :=
  observePostM_some 10 (fun _ _ ms => some ms) (fun _ => pure ()) (fun _ => pure (.ok "x")) "{}" 0 rfl
example :
    Id.run (recallTaskM (m := Id) (fun _ => pure (.error "down")) ⟨true, false, [], none⟩ "t") = .empty := by
  simp [recallTaskM, ask, askPlan, lookups, askOutcome, recallOutcome, MemoryPlan.combine, MemoryPlan.ranked]

/-- Effect hooks for `Lung.Memory` `IO` wrappers, parameterized over the wiring, entry, payload, and tool-port types
so `LungSpec.MemoryRun` remains a leaf module. -/
structure MemoryIOHooks (Wiring Entry Payload ToolPort : Type) where
  getEnv : String → IO (Option String)
  monoMsNow : IO Nat
  eprintln : String → IO Unit
  refGet : IO.Ref Nat → IO Nat
  refInc : IO.Ref Nat → IO Unit
  obsEntryOfCall : Bool → List String → String → Except String String → Nat → Option Entry
  wiringConfig : Wiring → Config
  wiringSettings : Wiring → Settings
  mkSearchPort : IO (PostM IO) → Config → (Entry → IO Unit) → (String → IO Unit) → ToolPort
  mkRetainPort : IO (PostM IO) → Config → String → IO Nat → IO Unit → (String → IO Payload) → (Entry → IO Unit) → (String → IO Unit) → IO Unit → ToolPort
  toolsOf : Option Wiring → (Wiring → ToolPort) → (Wiring → ToolPort) → List ToolPort

/-- Assemble `MemoryIOHooks` with standard `IO.getEnv`, `IO.monoMsNow`, `IO.eprintln`, and `ST.Ref` callbacks. -/
def mkMemoryIOHooks {Wiring Entry Payload ToolPort : Type}
    (obsEntryOfCall : Bool → List String → String → Except String String → Nat → Option Entry)
    (wiringConfig : Wiring → Config)
    (wiringSettings : Wiring → Settings)
    (mkSearchPort : IO (PostM IO) → Config → (Entry → IO Unit) → (String → IO Unit) → ToolPort)
    (mkRetainPort : IO (PostM IO) → Config → String → IO Nat → IO Unit → (String → IO Payload) → (Entry → IO Unit) → (String → IO Unit) → IO Unit → ToolPort)
    (toolsOf : Option Wiring → (Wiring → ToolPort) → (Wiring → ToolPort) → List ToolPort) :
    MemoryIOHooks Wiring Entry Payload ToolPort where
  getEnv := fun k => IO.getEnv k
  monoMsNow := IO.monoMsNow
  eprintln := fun s => IO.eprintln s
  refGet := fun r => r.get
  refInc := fun r => r.modify (· + 1)
  obsEntryOfCall := obsEntryOfCall
  wiringConfig := wiringConfig
  wiringSettings := wiringSettings
  mkSearchPort := mkSearchPort
  mkRetainPort := mkRetainPort
  toolsOf := toolsOf

/-- `IO` poster wrapper over `posterM`. -/
def ioPoster (tr : TransportM IO) (s : Settings) (token : Option String) (body : String) : IO (Except String String) :=
  posterM tr s token body

/-- `IO` connection wrapper over `connectM` and `h.getEnv`. -/
def ioConnect {Wiring Entry Payload ToolPort : Type} (h : MemoryIOHooks Wiring Entry Payload ToolPort)
    (tr : TransportM IO) (s : Settings) : IO (PostM IO) :=
  connectM h.getEnv tr s

/-- `IO` observed-post wrapper over `observePostM`, `h.monoMsNow`, and `h.obsEntryOfCall`. -/
def ioObservePost {Wiring Entry Payload ToolPort : Type} (h : MemoryIOHooks Wiring Entry Payload ToolPort)
    (zdr : Bool) (banks : List String) (append : Entry → IO Unit) (p : PostM IO) : PostM IO :=
  observePostM h.monoMsNow (h.obsEntryOfCall zdr banks) append p

/-- `IO` observed connection wrapper over `ioObservePost` and `ioConnect`. -/
def ioConnectObserved {Wiring Entry Payload ToolPort : Type} (h : MemoryIOHooks Wiring Entry Payload ToolPort)
    (tr : TransportM IO) (zdr : Bool) (banks : List String) (append : Entry → IO Unit) (s : Settings) : IO (PostM IO) := do
  pure (ioObservePost h zdr banks append (← ioConnect h tr s))

/-- `IO` optional-wiring connection wrapper: observed when `w` is `some x`, plain `ioConnect` when `none`. -/
def ioConnectFor {Wiring Entry Payload ToolPort : Type} (h : MemoryIOHooks Wiring Entry Payload ToolPort)
    (tr : TransportM IO) (w : Option Wiring) (append : Entry → IO Unit) (s : Settings) : IO (PostM IO) :=
  match w with
  | some x =>
    let cfg := h.wiringConfig x
    ioConnectObserved h tr cfg.zdr cfg.banks append s
  | none => ioConnect h tr s

/-- `IO` task recall wrapper over `recallTaskM`. -/
def ioRecallTask (p : PostM IO) (c : Config) (msg : String) : IO MemoryWire.Outcome :=
  recallTaskM p c msg

/-- `IO` bank search wrapper over `searchBanksM`. -/
def ioSearchBanks (p : PostM IO) (c : Config) (query : String) : IO MemoryWire.Outcome :=
  searchBanksM p c query

/-- `IO` note retain wrapper over `retainNoteM`. -/
def ioRetainNote (p : PostM IO) (c : Config) (n : Note) : IO RetainOutcome :=
  retainNoteM p c n

/-- `IO` search tool port wrapper over `h.mkSearchPort` and `h.eprintln`. -/
def ioSearchPort {Wiring Entry Payload ToolPort : Type} (h : MemoryIOHooks Wiring Entry Payload ToolPort)
    (conn : IO (PostM IO)) (c : Config) (append : Entry → IO Unit) : ToolPort :=
  h.mkSearchPort conn c append h.eprintln

/-- `IO` retain tool port wrapper over `h.mkRetainPort`, `h.refGet`, `h.refInc`, and `h.eprintln`. -/
def ioRetainPort {Wiring Entry Payload ToolPort : Type} (h : MemoryIOHooks Wiring Entry Payload ToolPort)
    (conn : IO (PostM IO)) (c : Config) (runId : String) (count : IO.Ref Nat) (store : String → IO Payload)
    (append : Entry → IO Unit) (hook : IO Unit) : ToolPort :=
  h.mkRetainPort conn c runId (h.refGet count) (h.refInc count) store append h.eprintln hook

/-- `IO` tool port list assembly over `h.toolsOf`, `ioSearchPort`, `ioRetainPort`, and `ioConnectObserved`. -/
def ioPortsOf {Wiring Entry Payload ToolPort : Type} (h : MemoryIOHooks Wiring Entry Payload ToolPort)
    (tr : TransportM IO) (w : Option Wiring) (runId : String) (count : IO.Ref Nat) (store : String → IO Payload)
    (append : Entry → IO Unit) (hook : IO Unit) : Array ToolPort :=
  (h.toolsOf w
    (fun x =>
      let cfg := h.wiringConfig x
      ioSearchPort h (ioConnectObserved h tr cfg.zdr cfg.banks append (h.wiringSettings x)) cfg append)
    (fun x =>
      let cfg := h.wiringConfig x
      ioRetainPort h (ioConnectObserved h tr cfg.zdr cfg.banks append (h.wiringSettings x)) cfg runId count store append hook)).toArray

theorem ioPoster_eq (tr : TransportM IO) (s : Settings) (token : Option String) (body : String) :
    ioPoster tr s token body = posterM tr s token body := rfl

theorem ioConnect_eq {Wiring Entry Payload ToolPort : Type} (h : MemoryIOHooks Wiring Entry Payload ToolPort)
    (tr : TransportM IO) (s : Settings) :
    ioConnect h tr s = connectM h.getEnv tr s := rfl

theorem ioConnectFor_none {Wiring Entry Payload ToolPort : Type} (h : MemoryIOHooks Wiring Entry Payload ToolPort)
    (tr : TransportM IO) (append : Entry → IO Unit) (s : Settings) :
    ioConnectFor h tr none append s = ioConnect h tr s := rfl

theorem ioConnectFor_some {Wiring Entry Payload ToolPort : Type} (h : MemoryIOHooks Wiring Entry Payload ToolPort)
    (tr : TransportM IO) (x : Wiring) (append : Entry → IO Unit) (s : Settings) :
    ioConnectFor h tr (some x) append s =
      ioConnectObserved h tr (h.wiringConfig x).zdr (h.wiringConfig x).banks append s := rfl

theorem ioRecallTask_eq (p : PostM IO) (c : Config) (msg : String) :
    ioRecallTask p c msg = recallTaskM p c msg := rfl

theorem ioSearchBanks_eq (p : PostM IO) (c : Config) (query : String) :
    ioSearchBanks p c query = searchBanksM p c query := rfl

theorem ioRetainNote_eq (p : PostM IO) (c : Config) (n : Note) :
    ioRetainNote p c n = retainNoteM p c n := rfl

theorem mkMemoryIOHooks_fields {Wiring Entry Payload ToolPort : Type}
    (obsEntryOfCall : Bool → List String → String → Except String String → Nat → Option Entry)
    (wiringConfig : Wiring → Config)
    (wiringSettings : Wiring → Settings)
    (mkSearchPort : IO (PostM IO) → Config → (Entry → IO Unit) → (String → IO Unit) → ToolPort)
    (mkRetainPort : IO (PostM IO) → Config → String → IO Nat → IO Unit → (String → IO Payload) → (Entry → IO Unit) → (String → IO Unit) → IO Unit → ToolPort)
    (toolsOf : Option Wiring → (Wiring → ToolPort) → (Wiring → ToolPort) → List ToolPort) :
    let h := mkMemoryIOHooks obsEntryOfCall wiringConfig wiringSettings mkSearchPort mkRetainPort toolsOf
    h.obsEntryOfCall = obsEntryOfCall ∧ h.wiringConfig = wiringConfig ∧ h.wiringSettings = wiringSettings ∧
      h.mkSearchPort = mkSearchPort ∧ h.mkRetainPort = mkRetainPort ∧ h.toolsOf = toolsOf :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem ioObservePost_eq {Wiring Entry Payload ToolPort : Type} (h : MemoryIOHooks Wiring Entry Payload ToolPort)
    (zdr : Bool) (banks : List String) (append : Entry → IO Unit) (p : PostM IO) :
    ioObservePost h zdr banks append p = observePostM h.monoMsNow (h.obsEntryOfCall zdr banks) append p := rfl

theorem ioConnectObserved_eq {Wiring Entry Payload ToolPort : Type} (h : MemoryIOHooks Wiring Entry Payload ToolPort)
    (tr : TransportM IO) (zdr : Bool) (banks : List String) (append : Entry → IO Unit) (s : Settings) :
    ioConnectObserved h tr zdr banks append s =
      (do pure (ioObservePost h zdr banks append (← ioConnect h tr s))) := rfl

theorem ioSearchPort_eq {Wiring Entry Payload ToolPort : Type} (h : MemoryIOHooks Wiring Entry Payload ToolPort)
    (conn : IO (PostM IO)) (c : Config) (append : Entry → IO Unit) :
    ioSearchPort h conn c append = h.mkSearchPort conn c append h.eprintln := rfl

theorem ioRetainPort_eq {Wiring Entry Payload ToolPort : Type} (h : MemoryIOHooks Wiring Entry Payload ToolPort)
    (conn : IO (PostM IO)) (c : Config) (runId : String) (count : IO.Ref Nat) (store : String → IO Payload)
    (append : Entry → IO Unit) (hook : IO Unit) :
    ioRetainPort h conn c runId count store append hook =
      h.mkRetainPort conn c runId (h.refGet count) (h.refInc count) store append h.eprintln hook := rfl

theorem ioPortsOf_eq {Wiring Entry Payload ToolPort : Type} (h : MemoryIOHooks Wiring Entry Payload ToolPort)
    (tr : TransportM IO) (w : Option Wiring) (runId : String) (count : IO.Ref Nat) (store : String → IO Payload)
    (append : Entry → IO Unit) (hook : IO Unit) :
    ioPortsOf h tr w runId count store append hook =
      (h.toolsOf w
        (fun x =>
          let cfg := h.wiringConfig x
          ioSearchPort h (ioConnectObserved h tr cfg.zdr cfg.banks append (h.wiringSettings x)) cfg append)
        (fun x =>
          let cfg := h.wiringConfig x
          ioRetainPort h (ioConnectObserved h tr cfg.zdr cfg.banks append (h.wiringSettings x)) cfg runId count store append hook)).toArray := rfl

/-- Non-vacuity witnesses for `ioPoster_eq`, `ioConnectFor_none`, and `ioPortsOf_eq`. -/
example :
    ioPoster (fun _ _ _ _ => pure "") ⟨"u", "T", 5000⟩ none "{}" =
      pure (.error (noBearerText "T")) := rfl
example :
    let h := mkMemoryIOHooks (Wiring := Unit) (Entry := Unit) (Payload := Unit) (ToolPort := Unit)
      (fun _ _ _ _ _ => none) (fun _ => ⟨false, false, [], none⟩) (fun _ => ⟨"u", "T", 5000⟩)
      (fun _ _ _ _ => ()) (fun _ _ _ _ _ _ _ _ _ => ()) (fun _ _ _ => [])
    ioConnectFor h (fun _ _ _ _ => pure "") none (fun _ => pure ()) ⟨"u", "T", 5000⟩ =
      ioConnect h (fun _ _ _ _ => pure "") ⟨"u", "T", 5000⟩ :=
  ioConnectFor_none _ _ _ _

end LungSpec.MemoryRun
