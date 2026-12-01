import LungSpec.Outcome
import LungSpec.RunFailedCause
import LungSpec.FlightRecord
import LungSpec.WorkSetup
import LungSpec.Actor
import VbmWork

/-! # LungSpec.IncidentSignature: total, deterministic, prose-free incident signatures (decision 0078 §2; design §2.2, §10.1)

Every failure, performance anomaly, process repetition, or meta-failure is projected through a total,
deterministic function `signatureOf : IncidentInput → IncidentSignature` over closed typed fields.
`signatureOf` **never** reads prose (`reason`, `summary`, `logText`) and **never** includes per-instance
identifiers (`itemId`, `runId`, `msgId`, `hostId`, `commit`, `image`), so concurrent or consecutive
occurrences of the same root pattern (a provider outage across 30 items, 11 `conflictUnresolved` blocks
across commits, 6 `fuse` blocks) collapse to one signature.

## What is proved (each with a non-vacuity witness)
* `signatureOf_total`: `signatureOf` terminates and yields a value for every input (`∀ x, ∃ s, signatureOf x = s`).
* `signatureOf_deterministic`: pure function of typed fields (`x = y → signatureOf x = signatureOf y`).
* `signatureOf_ignores_prose`: changing `reason`, `summary`, `itemId`, `runId`, `msgId`, `hostId`, `commit`,
  or `image` leaves `signatureOf` unchanged.
* `signatureOf_groups_provider_outage`: two distinct items on the same `(project, model, provider, stage)`
  with `runFailed` / `agentFailed .provider` produce equal signatures (plus witnesses for C1 `conflictUnresolved`,
  C2 `providerStall`, and C4 `fuse`).

incubating: candidate vbm-self-heal (general incident signature projection over typed outcomes and stages). -/

namespace LungSpec.IncidentSignature

open LungSpec.RunFailedCause (RunFailedCause)
open LungSpec.FlightRecord (Phase)
open LungSpec.WorkSetup (Step)
open VbmWork (Kind)
open LungSpec (FailureKind)

abbrev Stage := LungSpec.FlightRecord.Phase

/-- Closed classification of incident sources (decision 0078 §2.1). -/
inductive IncidentKind where
  /-- A run ended `blocked`. -/
  | failure
  /-- A typed `HealthReport` or `TelemetryEvent` anomaly. -/
  | performance
  /-- Manual repetition or process duty (`0053` duty 11). -/
  | process
  /-- A failed investigation or fix-loop failure (`0078` §9: never opens nested investigation). -/
  | «meta»
  deriving DecidableEq, Repr

def IncidentKind.all : List IncidentKind := [.failure, .performance, .process, .«meta»]

def IncidentKind.name : IncidentKind → String
  | .failure => "failure"
  | .performance => "performance"
  | .process => "process"
  | .«meta» => "meta"

def IncidentKind.ofName (s : String) : Option IncidentKind :=
  IncidentKind.all.find? (·.name == s)

theorem IncidentKind.mem_all (k : IncidentKind) : k ∈ IncidentKind.all := by
  cases k <;> simp [IncidentKind.all]

theorem IncidentKind.ofName_name (k : IncidentKind) : IncidentKind.ofName k.name = some k := by
  cases k <;> decide

/-- Projected cause key for `RunFailedCause` without per-instance `holder`, `deliveries`, or `retryOf`. -/
inductive CauseKey where
  | setupStep (step : Step) (exitCode : Nat)
  | badItem
  | leaseLapsed
  | agentFailed (kind : FailureKind)
  | commitFailed (exitCode : Nat)
  | workerLeftNoReport (exitCode : Nat)
  | orchestratorNoReport (exitCode : Nat)
  | unrecorded
  deriving DecidableEq, Repr

/-- Project `RunFailedCause` to `CauseKey`, stripping per-instance `deliveries` and `holder`. -/
def causeKeyOf : RunFailedCause → CauseKey
  | .setupStep step exitCode => .setupStep step exitCode
  | .badItem => .badItem
  | .leaseLapsed _ _ => .leaseLapsed
  | .agentFailed kind => .agentFailed kind
  | .commitFailed exitCode => .commitFailed exitCode
  | .workerLeftNoReport exitCode => .workerLeftNoReport exitCode
  | .orchestratorNoReport exitCode => .orchestratorNoReport exitCode
  | .unrecorded => .unrecorded

/-- Whether a `VbmWork.Kind` is model/provider-routed (`runFailed`, `providerStall`, `fuse`, `noProgress`, `unpriced`, `budget`).
    Non-model blocks (`conflictUnresolved`, `checksFailed`, `redBase`, etc.) drop `model`/`provider` from the signature
    so a shared baseline conflict across models groups into one incident. -/
def usesModelRoute : Kind → Bool
  | .runFailed | .providerStall | .fuse | .noProgress | .unpriced | .budget => true
  | _ => false

/-- The typed primary deduplication key for an incident (design §2.2).
    Never contains prose or per-instance identifiers (`itemId`, `runId`, `msgId`, `hostId`, `commit`, `image`). -/
structure IncidentSignature where
  project : String
  incidentKind : IncidentKind
  blockKind : Option Kind
  causeKey : Option CauseKey
  model : Option String
  provider : Option String
  hostClass : Option String
  failingStage : LungSpec.FlightRecord.Phase
  deriving DecidableEq, Repr

/-- Typed input to `signatureOf`.
    `reason`, `summary`, `itemId`, `runId`, `msgId`, `hostId`, `commit`, and `image` are carried as
    audit/occurrence metadata only and are strictly ignored by `signatureOf`. -/
structure IncidentInput where
  project : String
  incidentKind : IncidentKind
  blockKind : Option Kind := none
  runFailedCause : Option RunFailedCause := none
  model : Option String := none
  provider : Option String := none
  hostClass : Option String := none
  failingStage : LungSpec.FlightRecord.Phase
  -- Contextual / per-occurrence fields (excluded from primary signature):
  commit : Option String := none
  image : String := ""
  itemId : String := ""
  runId : String := ""
  msgId : String := ""
  hostId : String := ""
  -- Carried prose fields (never read by signatureOf):
  reason : String := ""
  summary : String := ""
  deriving DecidableEq, Repr

/-- Compute the `causeKey` component: only populated when `incidentKind = .failure` and `blockKind = some .runFailed`. -/
def projectCauseKey (ik : IncidentKind) (bk : Option Kind) (rfc : Option RunFailedCause) : Option CauseKey :=
  match ik, bk, rfc with
  | .failure, some .runFailed, some c => some (causeKeyOf c)
  | _, _, _ => none

/-- Compute the `(model, provider)` pair: only populated when `blockKind` is model/provider-routed. -/
def projectModelRoute (bk : Option Kind) (model provider : Option String) : Option String × Option String :=
  match bk with
  | some k => if usesModelRoute k then (model, provider) else (none, none)
  | none => (none, none)

/-- Total, deterministic, prose-free projection from `IncidentInput` to `IncidentSignature`. -/
def signatureOf (x : IncidentInput) : IncidentSignature :=
  let (m, p) := projectModelRoute x.blockKind x.model x.provider
  { project := x.project
    incidentKind := x.incidentKind
    blockKind := x.blockKind
    causeKey := projectCauseKey x.incidentKind x.blockKind x.runFailedCause
    model := m
    provider := p
    hostClass := x.hostClass
    failingStage := x.failingStage }

/-! ## Theorems and non-vacuity witnesses -/

/-- `signatureOf` is total over all inputs. -/
theorem signatureOf_total (x : IncidentInput) : ∃ s : IncidentSignature, signatureOf x = s :=
  ⟨signatureOf x, rfl⟩

/-- `signatureOf` is a pure deterministic function of its typed input. -/
theorem signatureOf_deterministic (x y : IncidentInput) (h : x = y) : signatureOf x = signatureOf y :=
  congrArg signatureOf h

/-- Changing prose (`reason`, `summary`) or per-instance identifiers (`commit`, `image`, `itemId`, `runId`, `msgId`, `hostId`)
    leaves `signatureOf` completely unchanged. -/
theorem signatureOf_ignores_prose
    (x : IncidentInput)
    (commit' : Option String) (image' itemId' runId' msgId' hostId' reason' summary' : String) :
    signatureOf { x with
      commit := commit'
      image := image'
      itemId := itemId'
      runId := runId'
      msgId := msgId'
      hostId := hostId'
      reason := reason'
      summary := summary' } = signatureOf x := rfl

/-- Changing `leaseLapsed` per-instance `deliveries` or `holder` leaves `signatureOf` unchanged. -/
theorem signatureOf_ignores_lease_details
    (x : IncidentInput) (d₁ d₂ : Nat) (h₁ h₂ : Option String) :
    signatureOf { x with runFailedCause := some (.leaseLapsed d₁ h₁) } =
    signatureOf { x with runFailedCause := some (.leaseLapsed d₂ h₂) } := by
  cases x.incidentKind <;> cases x.blockKind <;> simp [signatureOf, projectCauseKey]
  case failure.some k => cases k <;> simp [causeKeyOf]

/-- Two items failing with `runFailed` / `agentFailed .provider` on the same `(project, model, provider, hostClass, stage)`
    but different `itemId`, `runId`, `commit`, `reason`, `summary` have identical signatures. -/
theorem signatureOf_groups_provider_outage
    (proj mod prov hc reason₁ reason₂ sum₁ sum₂ item₁ item₂ run₁ run₂ c₁ c₂ : String) :
    signatureOf
      { project := proj, incidentKind := .failure, blockKind := some .runFailed,
        runFailedCause := some (.agentFailed .provider), model := some mod, provider := some prov,
        hostClass := some hc, failingStage := .rounds,
        commit := some c₁, itemId := item₁, runId := run₁, reason := reason₁, summary := sum₁ } =
    signatureOf
      { project := proj, incidentKind := .failure, blockKind := some .runFailed,
        runFailedCause := some (.agentFailed .provider), model := some mod, provider := some prov,
        hostClass := some hc, failingStage := .rounds,
        commit := some c₂, itemId := item₂, runId := run₂, reason := reason₂, summary := sum₂ } := rfl

/-! ### Non-vacuity witnesses (worked cases C1, C2, C3, C4 from design §0) -/

/-- Witness (C3 / provider outage): two distinct items with different prose and commits produce the same signature. -/
example :
    signatureOf
      { project := "proj-a", incidentKind := .failure, blockKind := some .runFailed,
        runFailedCause := some (.agentFailed .provider), model := some "m1", provider := some "p1",
        hostClass := some "omarchy", failingStage := .rounds,
        commit := some "sha1", itemId := "item-1", runId := "run-1", reason := "TLS read error", summary := "failed" } =
    signatureOf
      { project := "proj-a", incidentKind := .failure, blockKind := some .runFailed,
        runFailedCause := some (.agentFailed .provider), model := some "m1", provider := some "p1",
        hostClass := some "omarchy", failingStage := .rounds,
        commit := some "sha2", itemId := "item-2", runId := "run-2", reason := "EOF", summary := "aborted" } := by
  decide

/-- Witness (C1): `conflictUnresolved` across different models, hosts, commits, and items collapses to one signature. -/
example :
    signatureOf
      { project := "proj-a", incidentKind := .failure, blockKind := some .conflictUnresolved,
        model := some "m1", provider := some "p1", hostClass := some "omarchy", failingStage := .landing,
        commit := some "c1", itemId := "i1", hostId := "h1", reason := "merge conflict in baseline" } =
    signatureOf
      { project := "proj-a", incidentKind := .failure, blockKind := some .conflictUnresolved,
        model := some "m2", provider := some "p2", hostClass := some "omarchy", failingStage := .landing,
        commit := some "c2", itemId := "i2", hostId := "h2", reason := "CONFLICT (content)" } := by
  decide

/-- Witness (C2 & C4): `providerStall` preserves model/provider while `fuse` groups across items. -/
example :
    (signatureOf
      { project := "proj-a", incidentKind := .failure, blockKind := some .providerStall,
        model := some "thinking-m", provider := some "p1", failingStage := .rounds,
        itemId := "i1", reason := "first byte timeout" }).model = some "thinking-m"
    ∧
    signatureOf
      { project := "proj-a", incidentKind := .failure, blockKind := some .fuse,
        model := some "m1", provider := some "p1", failingStage := .rounds, itemId := "i1" } =
    signatureOf
      { project := "proj-a", incidentKind := .failure, blockKind := some .fuse,
        model := some "m1", provider := some "p1", failingStage := .rounds, itemId := "i2" } := by
  decide

end LungSpec.IncidentSignature
