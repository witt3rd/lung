import LungSpec.WireError

/-! # HttpPlan: HTTP request, progress snapshot, and cancel wrappers in `LungSpec`

`Lung.Http` binds the C23 substrate (`substrate/http.c`). All pure data, constants, and monadic
wrapper logic live here so `impl/Lung/Http.lean` only declares the `@[extern]` substrate bindings
and thin `ioHooks` / `abbrev` exports:

* `Snapshot` and `snapshotOfTuple`: the atomic progress counters (`bytesReceived`, `connected`,
  `status`, `lastEventMs`) read from an in-flight call.
* `cancelNone` (`0xFFFFFFFF`) and `defaultTimeoutMs` (`120000` ms): the substrate sentinel for no
  cancel handle and the default silence deadline.
* `HttpHooks`, `mkHttpHooks`, and `readProgressM` / `postM` / `requestM` / `postWatchedM` /
  `requestWatchedM`: generic monadic wrappers over any effect monad `m` (`IO` in production, `Id`
  or a writer in proofs/tests).
* `ioHooks`, `ioReadProgress`, `ioPost`, `ioRequest`, `ioPostWatched`, `ioRequestWatched`:
  concrete `IO` wrappers parameterized by the substrate's raw request/progress ports. -/

namespace LungSpec.HttpPlan

/-- Snapshot of an in-flight HTTP call's live progress counters:
    `bytesReceived` (raw HTTP bytes read so far), `connected` (whether TCP/TLS is established),
    `status` (HTTP status code once headers are parsed), and `lastEventMs` (`CLOCK_MONOTONIC` ms of the last progress event). -/
structure Snapshot where
  bytesReceived : Nat
  connected : Bool
  status : Option Nat
  lastEventMs : Option Nat
  deriving DecidableEq, Repr

/-- Convert the 4-tuple returned by `lung_http_progress_read` into a `Snapshot`. -/
def snapshotOfTuple (raw : Nat × Bool × Option Nat × Option Nat) : Snapshot :=
  { bytesReceived := raw.1
  , connected := raw.2.1
  , status := raw.2.2.1
  , lastEventMs := raw.2.2.2 }

theorem snapshotOfTuple_fields (b : Nat) (c : Bool) (st ev : Option Nat) :
    snapshotOfTuple (b, c, st, ev) = ⟨b, c, st, ev⟩ := rfl

theorem snapshotOfTuple_bytes (raw : Nat × Bool × Option Nat × Option Nat) :
    (snapshotOfTuple raw).bytesReceived = raw.1 := rfl

theorem snapshotOfTuple_connected (raw : Nat × Bool × Option Nat × Option Nat) :
    (snapshotOfTuple raw).connected = raw.2.1 := rfl

theorem snapshotOfTuple_status (raw : Nat × Bool × Option Nat × Option Nat) :
    (snapshotOfTuple raw).status = raw.2.2.1 := rfl

theorem snapshotOfTuple_lastEventMs (raw : Nat × Bool × Option Nat × Option Nat) :
    (snapshotOfTuple raw).lastEventMs = raw.2.2.2 := rfl

/-- Sentinel cancel fd representing no cancel handle (`0xFFFFFFFF`). -/
def cancelNone : UInt32 := 0xFFFFFFFF

/-- Default silence deadline for HTTP calls (`120000` ms). -/
def defaultTimeoutMs : UInt32 := 120000

theorem cancelNone_val : cancelNone.toNat = 0xFFFFFFFF := rfl
theorem defaultTimeoutMs_val : defaultTimeoutMs.toNat = 120000 := rfl

/-- Effect ports for HTTP requests and live progress snapshots (`IO` or a deterministic test monad). -/
structure HttpHooks (m : Type → Type) (Progress : Type) where
  progressRead   : Progress → m (Nat × Bool × Option Nat × Option Nat)
  request        : String → String → String → String → String → String → UInt32 → UInt32 → m String
  requestWatched : String → String → String → String → String → String → UInt32 → UInt32 → Progress → m String

/-- Assemble an `HttpHooks` bundle from its effect ports. -/
def mkHttpHooks {m : Type → Type} {Progress : Type}
    (progressRead : Progress → m (Nat × Bool × Option Nat × Option Nat))
    (request : String → String → String → String → String → String → UInt32 → UInt32 → m String)
    (requestWatched : String → String → String → String → String → String → UInt32 → UInt32 → Progress → m String) :
    HttpHooks m Progress :=
  { progressRead, request, requestWatched }

/-- Read a consistent atomic `Snapshot` of `progress` through `h`. -/
def readProgressM {m : Type → Type} {Progress : Type} [Monad m]
    (h : HttpHooks m Progress) (progress : Progress) : m Snapshot := do
  pure (snapshotOfTuple (← h.progressRead progress))

/-- POST JSON `body` to `url` through `h`. -/
def postM {m : Type → Type} {Progress : Type}
    (h : HttpHooks m Progress) (url bearer body : String)
    (timeoutMs : UInt32 := defaultTimeoutMs) (cancel : UInt32 := cancelNone) : m String :=
  h.request "POST" url bearer "" "application/json" body timeoutMs cancel

/-- General HTTP request through `h`. -/
def requestM {m : Type → Type} {Progress : Type}
    (h : HttpHooks m Progress) (method url bearer headers ctype body : String)
    (timeoutMs : UInt32 := defaultTimeoutMs) (cancel : UInt32 := cancelNone) : m String :=
  h.request method url bearer headers ctype body timeoutMs cancel

/-- Watched JSON POST through `h`, updating `progress` atomically during the call. -/
def postWatchedM {m : Type → Type} {Progress : Type}
    (h : HttpHooks m Progress) (url bearer body : String) (progress : Progress)
    (timeoutMs : UInt32 := defaultTimeoutMs) (cancel : UInt32 := cancelNone) : m String :=
  h.requestWatched "POST" url bearer "" "application/json" body timeoutMs cancel progress

/-- Watched general HTTP request through `h`, updating `progress` atomically during the call. -/
def requestWatchedM {m : Type → Type} {Progress : Type}
    (h : HttpHooks m Progress) (method url bearer headers ctype body : String) (progress : Progress)
    (timeoutMs : UInt32 := defaultTimeoutMs) (cancel : UInt32 := cancelNone) : m String :=
  h.requestWatched method url bearer headers ctype body timeoutMs cancel progress

theorem readProgressM_eq {m : Type → Type} {Progress : Type} [Monad m] [LawfulMonad m]
    (h : HttpHooks m Progress) (progress : Progress)
    (raw : Nat × Bool × Option Nat × Option Nat)
    (hread : h.progressRead progress = pure raw) :
    readProgressM h progress = pure (snapshotOfTuple raw) := by
  simp [readProgressM, hread]

theorem postM_eq_request {m : Type → Type} {Progress : Type}
    (h : HttpHooks m Progress) (url bearer body : String) (timeoutMs cancel : UInt32) :
    postM h url bearer body timeoutMs cancel =
      requestM h "POST" url bearer "" "application/json" body timeoutMs cancel := rfl

theorem postWatchedM_eq_requestWatched {m : Type → Type} {Progress : Type}
    (h : HttpHooks m Progress) (url bearer body : String) (progress : Progress)
    (timeoutMs cancel : UInt32) :
    postWatchedM h url bearer body progress timeoutMs cancel =
      requestWatchedM h "POST" url bearer "" "application/json" body progress timeoutMs cancel := rfl

theorem postM_defaults {m : Type → Type} {Progress : Type}
    (h : HttpHooks m Progress) (url bearer body : String) :
    postM h url bearer body = h.request "POST" url bearer "" "application/json" body defaultTimeoutMs cancelNone := rfl

theorem requestM_defaults {m : Type → Type} {Progress : Type}
    (h : HttpHooks m Progress) (method url bearer headers ctype body : String) :
    requestM h method url bearer headers ctype body =
      h.request method url bearer headers ctype body defaultTimeoutMs cancelNone := rfl

theorem postWatchedM_defaults {m : Type → Type} {Progress : Type}
    (h : HttpHooks m Progress) (url bearer body : String) (progress : Progress) :
    postWatchedM h url bearer body progress =
      h.requestWatched "POST" url bearer "" "application/json" body defaultTimeoutMs cancelNone progress := rfl

theorem requestWatchedM_defaults {m : Type → Type} {Progress : Type}
    (h : HttpHooks m Progress) (method url bearer headers ctype body : String) (progress : Progress) :
    requestWatchedM h method url bearer headers ctype body progress =
      h.requestWatched method url bearer headers ctype body defaultTimeoutMs cancelNone progress := rfl

/-- Classify a substrate `lung:<tag>:<retry_after_ms>:<message>` error text via `WireError.classify`. -/
def classifyError (e : String) : LungSpec.ProviderFailure × String :=
  LungSpec.WireError.classify e

theorem classifyError_eq (e : String) :
    classifyError e = LungSpec.WireError.classify e := rfl

/-- Non-vacuity: concrete `Id` hooks witness `readProgressM_eq`, `postM_eq_request`,
    `postWatchedM_eq_requestWatched`, and `classifyError_eq`. -/
example :
    let h : HttpHooks Id Unit :=
      mkHttpHooks
        (fun _ => (42, true, some 200, some 900))
        (fun m u _ _ ct b t c => s!"{m} {u} {ct} {b} {t.toNat} {c.toNat}")
        (fun m u _ _ ct b t c _ => s!"W {m} {u} {ct} {b} {t.toNat} {c.toNat}")
    readProgressM h () = ⟨42, true, some 200, some 900⟩ ∧
      postM h "https://x" "tok" "{}" =
        requestM h "POST" "https://x" "tok" "" "application/json" "{}" defaultTimeoutMs cancelNone ∧
      postWatchedM h "https://x" "tok" "{}" () =
        requestWatchedM h "POST" "https://x" "tok" "" "application/json" "{}" () defaultTimeoutMs cancelNone ∧
      classifyError "lung:timeout:-1:stall" = LungSpec.WireError.classify "lung:timeout:-1:stall" := by
  refine ⟨?_, rfl, rfl, rfl⟩
  exact readProgressM_eq _ () (42, true, some 200, some 900) rfl

end LungSpec.HttpPlan
