import LeanJson.Compat
import LungSpec.ScopeSweep
import LungSpec.ScratchSweep
import LungSpec.StewardWakes
import LungSpec.StewardAskPersist
import LungSpec.ImpactClasses
import LungSpec.PlanState

/-! # LungSpec.StewardHygieneWake: Duty 10 `hygiene_wake` over `ScopeSweep`, `ScratchSweep`, and non-secret host/repo cleanup (I-07, **unwired**)

Pure, total specification for Duty 10 (`docs/studies/self-governance/duties.md`, `handover.md` Order 7):
1. Decodes/encodes typed `pgmq` inbox wakes (`hygiene_wake`) with deterministic `idempotencyKey` and
   non-chaining `Addressing` (`replyTo = none`).
2. Plans non-secret host and repo hygiene over:
   - `LungSpec.ScopeSweep` (unclaimed orphan `lung-*.scope` units past `orphan_scope_grace_s`);
   - `LungSpec.ScratchSweep` (unclaimed stale scratch directories past `scratch_grace_s`);
   - merged/clean/inactive worktree pruning (`WorktreeCandidate`);
   - archived or grace-expired inactive repo cache pruning (`RepoCacheCandidate`).
   All grace periods and thresholds are caller-supplied `Option Nat` data (`docs/limits.md`: no defaults).
3. Enforces `.shadow` (dry-run sweep: logs planned actions only, zero host/repo mutations) vs `.live` mode.
4. Enforces constitutive `floor-credential` (`ImpactClasses.ActionClass.secretManage`): any request touching
   secrets, Doppler scopes, OAuth logins, or SSH keys routes to `.human`, emits a deduplicated 7-part
   `StewardAskPersist.AskPersistRow` card, and never executes autonomously.

Unwired spec module (branch by abstraction, decision 0081): imported by nothing in `impl/`.
Generic: names no machine, network address, project, vendor, or person.
Every conditional theorem has a concrete `witness_*` non-vacuity example beside it. -/

namespace LungSpec.StewardHygieneWake

open LeanJson.Compat
open LungSpec.StewardWakes
open LungSpec.StewardAskPersist
open LungSpec.ImpactClasses
open LungSpec.PlanState

/-! ## Typed Duty 10 `hygiene_wake` message -/

/-- Closed kind string for `hygiene_wake`. -/
def hygieneWakeKind : String := "hygiene_wake"

/-- Trigger reason carried by a Duty 10 `hygiene_wake`. -/
inductive HygieneTrigger where
  | scheduledSlot (period slot : Nat)
  | diskPressure (freeBytes : Nat)
  | retiredRepo (repoId : String)
  deriving DecidableEq, Repr

/-- Typed Duty 10 wake message received by a steward through `pgmq`. -/
structure HygieneWake where
  steward : String
  projectId : String
  hostId : String
  wakeId : String
  trigger : HygieneTrigger
  atSec : Nat
  deriving DecidableEq, Repr

/-- Deterministic idempotency key so duplicate `pgmq` deliveries collapse to one wake. -/
def HygieneWake.idempotencyKey (w : HygieneWake) : String :=
  match w.trigger with
  | .scheduledSlot period slot => s!"hygiene:{w.steward}:{w.hostId}:slot:{period}:{slot}"
  | .diskPressure _ => s!"hygiene:{w.steward}:{w.hostId}:disk:{w.wakeId}"
  | .retiredRepo repoId => s!"hygiene:{w.steward}:{w.hostId}:retired:{repoId}:{w.wakeId}"

/-- Inbox addressing: always `to = some steward`, never `replyTo` (a wake never chains). -/
def HygieneWake.address (w : HygieneWake) : Addressing.Addressing :=
  { to := some w.steward }

/-- Encode `HygieneTrigger` as a closed `(tag, ...)` JSON pair. -/
def encodeTrigger : HygieneTrigger → List (String × Json)
  | .scheduledSlot period slot =>
    [("trigger_kind", .str "scheduled_slot"), ("period", toJson period), ("slot", toJson slot)]
  | .diskPressure freeBytes =>
    [("trigger_kind", .str "disk_pressure"), ("free_bytes", toJson freeBytes)]
  | .retiredRepo repoId =>
    [("trigger_kind", .str "retired_repo"), ("repo_id", .str repoId)]

private def getStr? (j : Json) (k : String) : Option String :=
  match (j.getObjVal? k).toOption with
  | some (.str s) => some s
  | _ => none

private def getNat? (j : Json) (k : String) : Option Nat :=
  (j.getObjVal? k).toOption >>= (·.getNat?.toOption)

/-- Fail-closed decoder for `HygieneTrigger`. -/
def decodeTrigger? (j : Json) : Option HygieneTrigger := do
  let kind ← getStr? j "trigger_kind"
  if kind == "scheduled_slot" then
    let period ← getNat? j "period"
    let slot ← getNat? j "slot"
    pure (.scheduledSlot period slot)
  else if kind == "disk_pressure" then
    let freeBytes ← getNat? j "free_bytes"
    pure (.diskPressure freeBytes)
  else if kind == "retired_repo" then
    let repoId ← getStr? j "repo_id"
    pure (.retiredRepo repoId)
  else
    none

/-- Serialize a `HygieneWake` as a `pgmq` JSON message. -/
def encodeWake (w : HygieneWake) : Json :=
  Json.mkObj
    ([ ("id", .str w.idempotencyKey)
     , ("kind", .str hygieneWakeKind)
     , ("to", .str w.steward)
     , ("steward", .str w.steward)
     , ("project_id", .str w.projectId)
     , ("host_id", .str w.hostId)
     , ("wake_id", .str w.wakeId)
     , ("at_sec", toJson w.atSec) ] ++ encodeTrigger w.trigger)

/-- Fail-closed decoder for `hygiene_wake` JSON payloads. -/
def decodeWake? (j : Json) : Option HygieneWake := do
  let kind ← getStr? j "kind"
  if kind != hygieneWakeKind then none
  else
    let steward ← getStr? j "steward"
    let projectId ← getStr? j "project_id"
    let hostId ← getStr? j "host_id"
    let wakeId ← getStr? j "wake_id"
    let atSec ← getNat? j "at_sec"
    let trigger ← decodeTrigger? j
    pure { steward, projectId, hostId, wakeId, trigger, atSec }

/-- Recognise an encoded Duty 10 `hygiene_wake` JSON payload. -/
def isHygieneWake (j : Json) : Bool :=
  getStr? j "kind" == some hygieneWakeKind

/-! ## Non-secret host & repo cleanup candidates -/

/-- A git worktree candidate evaluated for non-secret hygiene pruning. -/
structure WorktreeCandidate where
  path : String
  branch : String
  mergedIntoMain : Bool
  hasUncommittedChanges : Bool
  hasActiveWorker : Bool
  safePath : Bool
  deriving DecidableEq, Repr

/-- Eligible to prune iff safe, merged into `main`, clean, and not used by an active worker. -/
def worktreeEligible (c : WorktreeCandidate) : Bool :=
  c.safePath && !c.path.isEmpty && c.mergedIntoMain && !c.hasUncommittedChanges && !c.hasActiveWorker

/-- A repository cache directory candidate evaluated for non-secret hygiene pruning. -/
structure RepoCacheCandidate where
  repoId : String
  path : String
  archived : Bool
  hasActiveWorker : Bool
  lastUsedSec : Option Nat
  safePath : Bool
  deriving DecidableEq, Repr

/-- Eligible to prune iff safe, no active worker, and either archived or strictly past `cacheGrace`. -/
def repoCacheEligible (cacheGrace : Option Nat) (now : Nat) (c : RepoCacheCandidate) : Bool :=
  c.safePath && !c.path.isEmpty && !c.hasActiveWorker &&
    (c.archived ||
      match cacheGrace, c.lastUsedSec with
      | some g, some t => decide (g < now - t)
      | _, _ => false)

/-! ## Constitutive `floor-credential` routing -/

/-- Route any credential/secret/OAuth/SSH request through `ImpactClasses.routeClass` on `.secretManage`. -/
def hygieneCredentialRoute (cut assessedRank : Nat) (delegateMayAnswer : Bool) : ImpactClasses.Route :=
  routeClass { delegateMayAnswer := delegateMayAnswer } cut .secretManage assessedRank

/-- Deterministic `thread_key` for a Duty 10 `floor-credential` ask card. -/
def credentialThreadKey (projectId hostId wakeId : String) : String :=
  s!"steward:{projectId}:hygiene_floor_credential:{hostId}:{wakeId}"

/-- Build a 7-part `lung.asks` card for Duty 10 `floor-credential` (secrets, Doppler, OAuth, SSH). -/
def mkCredentialFloorAsk (ctx : AskContext) (w : HygieneWake) : AskPersistRow :=
  let tkey := credentialThreadKey ctx.projectId w.hostId w.wakeId
  { askId := uuidFromTag s!"ask:{ctx.projectId}:{tkey}"
    tenantId := ctx.tenantId
    projectId := ctx.projectId
    question := s!"Host '{w.hostId}' hygiene touched a credential/secret/OAuth/SSH boundary; handle manually?"
    reasonCode := "floor_credential"
    whyYours := "Secret scopes, SSH keys, and OAuth device-code logins are constitutively floored (floor-credential) to human operators."
    worstConsequence :=
      { likelihood := "certain"
        severity := "high"
        reversibility := "unrecoverable"
        summary := "Autonomous secret or credential mutation risks irreversible lockout or credential exposure." }
    options :=
      [ { id := "handle_credential_manually", label := "Handle credential/secret step manually", recommended := true }
      , { id := "decline_and_park", label := "Skip credential step and park", recommended := false } ]
    silenceDefault := .wait
    controls := ["handle_credential_manually", "decline_and_park"]
    evidenceRefs :=
      [ ("project_id", ctx.projectId)
      , ("steward_identity_id", ctx.stewardIdentityId)
      , ("wake_id", ctx.wakeId)
      , ("host_id", w.hostId)
      , ("ask_kind", "floor_credential") ]
    status := .open
    stage := .proposed
    floored := true
    priorityRank := 0
    threadKey := tkey }

/-! ## Hygiene wake inputs, planned effects, and step function -/

/-- Typed inputs for planning a Duty 10 `hygiene_wake`. -/
structure HygieneInputs where
  mode : StewardWakes.Mode
  askCtx : AskContext
  existingAsks : List ExistingAsk
  scopeSlice : Option String
  orphanScopeGraceS : Option Nat
  claimedScopes : List String
  listedScopes : Option (List ScopeSweep.Scope)
  scratchRoot : Option String
  scratchGraceS : Option Nat
  claimedScratch : List String
  scratchCandidates : Option (List ScratchSweep.Candidate)
  worktrees : List WorktreeCandidate
  repoCaches : List RepoCacheCandidate
  repoCacheGraceS : Option Nat
  includesCredentialAction : Bool := false

/-- Dry-run summary record emitted in `.shadow` mode without mutating host or repo state. -/
structure DryRunSummary where
  hostId : String
  wouldStopScopes : List String
  wouldRemoveScratch : List String
  wouldPruneWorktrees : List String
  wouldPruneRepoCaches : List String
  deriving DecidableEq, Repr

/-- Typed effects emitted by `stepHygieneWake`. -/
inductive HygieneEffect where
  | say (line : String)
  | logDryRun (summary : DryRunSummary)
  | stopScope (unit : String)
  | removeScratch (path : String)
  | pruneWorktree (path : String)
  | pruneRepoCache (path : String)
  | updateHostProfileTimestamp (hostId : String) (atSec : Nat)
  | askOwner (row : AskPersistRow)
  deriving DecidableEq, Repr

/-- Whether an effect mutates host or repository state. -/
def HygieneEffect.isMutation : HygieneEffect → Bool
  | .stopScope _ => true
  | .removeScratch _ => true
  | .pruneWorktree _ => true
  | .pruneRepoCache _ => true
  | .updateHostProfileTimestamp _ _ => true
  | _ => false

/-- Pure Duty 10 `hygiene_wake` planner:
    1. If `includesCredentialAction = true`, routes to `.human` via a deduplicated 7-part
       `floor_credential` `askOwner` card and emits zero host/repo mutations.
    2. Computes orphan-scope stops (`ScopeSweep.entries`), stale scratch removals (`ScratchSweep.entries`),
       eligible merged/clean worktree prunes, and eligible archived/expired repo cache prunes.
    3. In `.shadow` mode, emits only `say` lines and a `logDryRun` summary (zero mutations).
    4. In `.live` mode, emits `say`, `stopScope`, `removeScratch`, `pruneWorktree`, `pruneRepoCache`,
       and `updateHostProfileTimestamp` when any non-secret cleanup action is planned. -/
def stepHygieneWake (w : HygieneWake) (inp : HygieneInputs) : List HygieneEffect :=
  if inp.includesCredentialAction then
    let row := mkCredentialFloorAsk inp.askCtx w
    let deduped := dedupRows inp.existingAsks [row]
    deduped.map HygieneEffect.askOwner
  else
    let scopeEntries :=
      ScopeSweep.entries inp.scopeSlice inp.orphanScopeGraceS w.atSec inp.claimedScopes inp.listedScopes
    let scratchEntries :=
      ScratchSweep.entries inp.scratchRoot inp.scratchGraceS w.atSec inp.claimedScratch inp.scratchCandidates
    let scopeSays := scopeEntries.filterMap (·.say) |>.map HygieneEffect.say
    let scratchSays := scratchEntries.filterMap (·.say) |>.map HygieneEffect.say
    let stopUnits := scopeEntries.filterMap (·.stop)
    let removePaths := scratchEntries.filterMap (·.remove)
    let worktreePaths := (inp.worktrees.filter worktreeEligible).map (·.path)
    let cachePaths := (inp.repoCaches.filter (repoCacheEligible inp.repoCacheGraceS w.atSec)).map (·.path)
    match inp.mode with
    | .shadow =>
      scopeSays ++ scratchSays ++
        [.logDryRun
          { hostId := w.hostId
            wouldStopScopes := stopUnits
            wouldRemoveScratch := removePaths
            wouldPruneWorktrees := worktreePaths
            wouldPruneRepoCaches := cachePaths }]
    | .live =>
      let muts : List HygieneEffect :=
        (stopUnits.map HygieneEffect.stopScope) ++
        (removePaths.map HygieneEffect.removeScratch) ++
        (worktreePaths.map HygieneEffect.pruneWorktree) ++
        (cachePaths.map HygieneEffect.pruneRepoCache)
      let tsEff := if muts.isEmpty then [] else [.updateHostProfileTimestamp w.hostId w.atSec]
      scopeSays ++ scratchSays ++ muts ++ tsEff

/-! ## Theorems -/

/-- **Non-chaining wake addressing**: every `HygieneWake` addresses `to = some steward` and `replyTo = none`. -/
theorem wake_never_chains (w : HygieneWake) :
    w.address.to = some w.steward ∧ w.address.replyTo = none :=
  ⟨rfl, rfl⟩

private theorem getNat_fromNat (n : Nat) :
    (Json.num (JsonNumber.fromNat n)).getNat? = Except.ok n := by
  rfl

/-- **Trigger JSON roundtrip**: decoding an encoded `HygieneTrigger` recovers it losslessly. -/
theorem decodeTrigger_encodeTrigger (t : HygieneTrigger) :
    decodeTrigger? (Json.mkObj (encodeTrigger t)) = some t := by
  cases t <;>
    simp +decide [decodeTrigger?, encodeTrigger, getStr?, getNat?,
      Json.mkObj, SMap.ofList, SMap.insert, SMap.insertEntry, SMap.empty,
      Json.getObjVal?, SMap.get?, SMap.lookup, Except.toOption, toJson, getNat_fromNat,
      pure, Except.pure, bind, Option.bind]

/-- **Wake JSON roundtrip**: `decodeWake? (encodeWake w) = some w` and `isHygieneWake (encodeWake w) = true`. -/
theorem decodeWake_encodeWake (w : HygieneWake) :
    decodeWake? (encodeWake w) = some w ∧ isHygieneWake (encodeWake w) = true := by
  rcases w with ⟨s, p, h, wid, trig, atSec⟩
  cases trig <;>
    simp +decide [decodeWake?, encodeWake, isHygieneWake, hygieneWakeKind, decodeTrigger?, encodeTrigger,
      getStr?, getNat?, Json.mkObj, SMap.ofList, SMap.insert, SMap.insertEntry, SMap.empty,
      Json.getObjVal?, SMap.get?, SMap.lookup, Except.toOption, toJson, getNat_fromNat,
      pure, Except.pure, bind, Option.bind]

private theorem string_append_isEmpty_left {a b : String} (ha : a.isEmpty = false) :
    (a ++ b).isEmpty = false := by
  have ha_ne : a ≠ "" := by
    intro h
    subst h
    simp at ha
  have hlen : 0 < (a ++ b).length := by
    rw [String.length_append]
    have : a.length ≠ 0 := fun h0 => ha_ne (String.length_eq_zero_iff.mp h0)
    omega
  rw [Bool.eq_false_iff]
  intro he
  have h0 : (a ++ b).length = 0 := String.length_eq_zero_iff.mpr (by simpa [String.isEmpty] using he)
  omega

/-- **7-part ask well-formedness**: `mkCredentialFloorAsk` always produces a well-formed 7-part `AskPersistRow`. -/
theorem mkCredentialFloorAsk_wellFormed (ctx : AskContext) (w : HygieneWake) :
    (mkCredentialFloorAsk ctx w).wellFormed = true := by
  have hq : ("Host '" ++ w.hostId ++ "' hygiene touched a credential/secret/OAuth/SSH boundary; handle manually?").isEmpty = false :=
    string_append_isEmpty_left (string_append_isEmpty_left (by decide))
  have htk : ("steward:" ++ ctx.projectId ++ ":hygiene_floor_credential:" ++ w.hostId ++ ":" ++ w.wakeId).isEmpty = false :=
    string_append_isEmpty_left (string_append_isEmpty_left (string_append_isEmpty_left
      (string_append_isEmpty_left (string_append_isEmpty_left (by decide)))))
  unfold mkCredentialFloorAsk AskPersistRow.wellFormed credentialThreadKey
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨hq, by decide⟩, by decide⟩, by decide⟩, ?_⟩, ?_⟩, trivial⟩, trivial⟩, trivial⟩, htk⟩
  · simp [List.filter]
  · simp [List.any]

/-- **Every `askOwner` emitted by `stepHygieneWake` is 7-part `wellFormed`.** -/
theorem all_emitted_asks_wellFormed (w : HygieneWake) (inp : HygieneInputs) :
    ∀ e ∈ stepHygieneWake w inp, ∀ row, e = .askOwner row → row.wellFormed = true := by
  intro e he row hEq
  subst hEq
  unfold stepHygieneWake at he
  split at he
  · rcases List.mem_map.1 he with ⟨r, hr, hmap⟩
    have hrEq : r = mkCredentialFloorAsk inp.askCtx w := by
      simp [dedupRows, dedupRows.go] at hr
      exact hr.2
    subst hrEq
    cases hmap
    exact mkCredentialFloorAsk_wellFormed inp.askCtx w
  · cases hmode : inp.mode <;> simp only [hmode] at he
    · rcases List.mem_append.1 he with h1 | h2
      · rcases List.mem_append.1 h1 with hs | hs
        · obtain ⟨_, _, h⟩ := List.mem_map.1 hs; cases h
        · obtain ⟨_, _, h⟩ := List.mem_map.1 hs; cases h
      · simp at h2
    · rcases List.mem_append.1 he with h1 | h2
      · rcases List.mem_append.1 h1 with h1a | h1b
        · rcases List.mem_append.1 h1a with hs | hs
          · obtain ⟨_, _, h⟩ := List.mem_map.1 hs; cases h
          · obtain ⟨_, _, h⟩ := List.mem_map.1 hs; cases h
        · rcases List.mem_append.1 h1b with h1b1 | h1b2
          · rcases List.mem_append.1 h1b1 with h1b1a | h1b1b
            · rcases List.mem_append.1 h1b1a with hs | hs
              · obtain ⟨_, _, h⟩ := List.mem_map.1 hs; cases h
              · obtain ⟨_, _, h⟩ := List.mem_map.1 hs; cases h
            · obtain ⟨_, _, h⟩ := List.mem_map.1 h1b1b; cases h
          · obtain ⟨_, _, h⟩ := List.mem_map.1 h1b2; cases h
      · split at h2 <;> simp at h2

/-- **Shadow (dry-run) mode safety**: in `.shadow` mode, `stepHygieneWake` emits zero host/repo mutations. -/
theorem shadow_never_mutates (w : HygieneWake) (inp : HygieneInputs) (hshad : inp.mode = .shadow) :
    ∀ e ∈ stepHygieneWake w inp, e.isMutation = false := by
  intro e he
  unfold stepHygieneWake at he
  split at he
  · obtain ⟨_, _, rfl⟩ := List.mem_map.1 he
    rfl
  · simp only [hshad] at he
    rcases List.mem_append.1 he with h1 | h2
    · rcases List.mem_append.1 h1 with hs | hs
      · obtain ⟨_, _, rfl⟩ := List.mem_map.1 hs; rfl
      · obtain ⟨_, _, rfl⟩ := List.mem_map.1 hs; rfl
    · simp at h2; subst h2; rfl

/-- **Constitutive `floor-credential` safety**: when `includesCredentialAction = true`,
    `hygieneCredentialRoute` always routes to `.human` (regardless of `cut`, `assessedRank`, or
    `delegateMayAnswer`) and `stepHygieneWake` never emits any mutation. -/
theorem credential_floor_routes_human_and_never_executes (w : HygieneWake) (inp : HygieneInputs)
    (cut assessedRank : Nat) (delegateMayAnswer : Bool) (hcred : inp.includesCredentialAction = true) :
    hygieneCredentialRoute cut assessedRank delegateMayAnswer = .human ∧
    (∀ e ∈ stepHygieneWake w inp, e.isMutation = false) := by
  refine ⟨(constitutive_classes_floored { delegateMayAnswer := delegateMayAnswer } cut .secretManage assessedRank rfl).2, ?_⟩
  intro e he
  unfold stepHygieneWake at he
  simp only [hcred, ↓reduceIte] at he
  obtain ⟨_, _, rfl⟩ := List.mem_map.1 he
  rfl

/-- **Deduplication against open `lung.asks`**: if an open ask with `credentialThreadKey` already exists,
    `stepHygieneWake` emits no `askOwner` row. -/
theorem ask_dedup_no_reask_open (w : HygieneWake) (inp : HygieneInputs) (ea : ExistingAsk)
    (hea : ea ∈ inp.existingAsks) (hopen : ea.status = .open)
    (htkey : ea.threadKey = credentialThreadKey inp.askCtx.projectId w.hostId w.wakeId) :
    ∀ e ∈ stepHygieneWake w inp, ∀ row, e ≠ .askOwner row := by
  intro e he row hEq
  subst hEq
  unfold stepHygieneWake at he
  split at he
  · have hhas : hasOpenAsk inp.existingAsks (mkCredentialFloorAsk inp.askCtx w).threadKey = true := by
      unfold hasOpenAsk mkCredentialFloorAsk
      rw [List.any_eq_true]
      exact ⟨ea, hea, by simp [hopen, htkey]⟩
    simp [dedupRows, dedupRows.go, hhas] at he
  · cases hmode : inp.mode <;> simp only [hmode] at he
    · rcases List.mem_append.1 he with h1 | h2
      · rcases List.mem_append.1 h1 with hs | hs
        · obtain ⟨_, _, h⟩ := List.mem_map.1 hs; cases h
        · obtain ⟨_, _, h⟩ := List.mem_map.1 hs; cases h
      · simp at h2
    · rcases List.mem_append.1 he with h1 | h2
      · rcases List.mem_append.1 h1 with h1a | h1b
        · rcases List.mem_append.1 h1a with hs | hs
          · obtain ⟨_, _, h⟩ := List.mem_map.1 hs; cases h
          · obtain ⟨_, _, h⟩ := List.mem_map.1 hs; cases h
        · rcases List.mem_append.1 h1b with h1b1 | h1b2
          · rcases List.mem_append.1 h1b1 with h1b1a | h1b1b
            · rcases List.mem_append.1 h1b1a with hs | hs
              · obtain ⟨_, _, h⟩ := List.mem_map.1 hs; cases h
              · obtain ⟨_, _, h⟩ := List.mem_map.1 hs; cases h
            · obtain ⟨_, _, h⟩ := List.mem_map.1 h1b1b; cases h
          · obtain ⟨_, _, h⟩ := List.mem_map.1 h1b2; cases h
      · split at h2 <;> simp at h2

private theorem stopScope_in_step_implies (w : HygieneWake) (inp : HygieneInputs) (u : String)
    (h : HygieneEffect.stopScope u ∈ stepHygieneWake w inp) :
    ∃ s g, inp.scopeSlice = some s ∧ inp.orphanScopeGraceS = some g ∧
      u ∈ (match ScopeSweep.plan (some s) (some g) w.atSec inp.claimedScopes (inp.listedScopes.getD []) with
           | .stop us => us | .off _ => []) := by
  unfold stepHygieneWake at h
  split at h
  · obtain ⟨_, _, hEq⟩ := List.mem_map.1 h; cases hEq
  · cases hmode : inp.mode <;> simp only [hmode] at h
    · rcases List.mem_append.1 h with h1 | h2
      · rcases List.mem_append.1 h1 with hs | hs
        · obtain ⟨_, _, hEq⟩ := List.mem_map.1 hs; cases hEq
        · obtain ⟨_, _, hEq⟩ := List.mem_map.1 hs; cases hEq
      · simp at h2
    · rcases List.mem_append.1 h with h1 | h2
      · rcases List.mem_append.1 h1 with h1a | h1b
        · rcases List.mem_append.1 h1a with hs | hs
          · obtain ⟨_, _, hEq⟩ := List.mem_map.1 hs; cases hEq
          · obtain ⟨_, _, hEq⟩ := List.mem_map.1 hs; cases hEq
        · rcases List.mem_append.1 h1b with h1b1 | h1b2
          · rcases List.mem_append.1 h1b1 with h1b1a | h1b1b
            · rcases List.mem_append.1 h1b1a with hs | hs
              · obtain ⟨_, hmem, hEq⟩ := List.mem_map.1 hs
                cases hEq
                rcases List.mem_filterMap.1 hmem with ⟨en, hen, hstop⟩
                cases hsl : inp.scopeSlice with
                | none => simp [hsl, ScopeSweep.entries, ScopeSweep.plan] at hen
                | some s =>
                  cases hgr : inp.orphanScopeGraceS with
                  | none =>
                    have := ScopeSweep.entries_off_no_stop (some s) w.atSec inp.claimedScopes inp.listedScopes en (by simpa [hsl, hgr] using hen)
                    rw [this] at hstop; cases hstop
                  | some g =>
                    refine ⟨s, g, rfl, rfl, ?_⟩
                    simp only [ScopeSweep.plan]
                    rw [← ScopeSweep.entries_stops s g w.atSec inp.claimedScopes (inp.listedScopes.getD [])]
                    have hen' : en ∈ ScopeSweep.entries (some s) (some g) w.atSec inp.claimedScopes (some (inp.listedScopes.getD [])) := by
                      simpa [ScopeSweep.entries, ScopeSweep.plan, hsl, hgr] using hen
                    exact List.mem_filterMap.2 ⟨en, hen', hstop⟩
              · obtain ⟨_, _, hEq⟩ := List.mem_map.1 hs; cases hEq
            · obtain ⟨_, _, hEq⟩ := List.mem_map.1 h1b1b; cases hEq
          · obtain ⟨_, _, hEq⟩ := List.mem_map.1 h1b2; cases hEq
      · split at h2 <;> simp at h2

/-- **Claimed scope safety**: a scope claimed by any live run record is never stopped by `stepHygieneWake`. -/
theorem claimed_scope_never_stopped (w : HygieneWake) (inp : HygieneInputs) (u : String)
    (hclaimed : u ∈ inp.claimedScopes) :
    HygieneEffect.stopScope u ∉ stepHygieneWake w inp := by
  intro hm
  obtain ⟨s, g, _, _, hu⟩ := stopScope_in_step_implies w inp u hm
  exact ScopeSweep.plan_never_claimed s g w.atSec inp.claimedScopes (inp.listedScopes.getD []) u hclaimed hu

private theorem removeScratch_in_step_implies (w : HygieneWake) (inp : HygieneInputs) (p : String)
    (h : HygieneEffect.removeScratch p ∈ stepHygieneWake w inp) :
    ∃ r g, inp.scratchRoot = some r ∧ inp.scratchGraceS = some g ∧
      p ∈ (match ScratchSweep.plan (some r) (some g) w.atSec inp.claimedScratch (inp.scratchCandidates.getD []) with
           | .remove ps => ps | .off _ => []) := by
  unfold stepHygieneWake at h
  split at h
  · obtain ⟨_, _, hEq⟩ := List.mem_map.1 h; cases hEq
  · cases hmode : inp.mode <;> simp only [hmode] at h
    · rcases List.mem_append.1 h with h1 | h2
      · rcases List.mem_append.1 h1 with hs | hs
        · obtain ⟨_, _, hEq⟩ := List.mem_map.1 hs; cases hEq
        · obtain ⟨_, _, hEq⟩ := List.mem_map.1 hs; cases hEq
      · simp at h2
    · rcases List.mem_append.1 h with h1 | h2
      · rcases List.mem_append.1 h1 with h1a | h1b
        · rcases List.mem_append.1 h1a with hs | hs
          · obtain ⟨_, _, hEq⟩ := List.mem_map.1 hs; cases hEq
          · obtain ⟨_, _, hEq⟩ := List.mem_map.1 hs; cases hEq
        · rcases List.mem_append.1 h1b with h1b1 | h1b2
          · rcases List.mem_append.1 h1b1 with h1b1a | h1b1b
            · rcases List.mem_append.1 h1b1a with hs | hs
              · obtain ⟨_, _, hEq⟩ := List.mem_map.1 hs; cases hEq
              · obtain ⟨_, _, hEq⟩ := List.mem_map.1 hs
                cases hEq
                rcases List.mem_filterMap.1 (by assumption) with ⟨en, hen, hrem⟩
                cases hrt : inp.scratchRoot with
                | none => simp [hrt, ScratchSweep.entries, ScratchSweep.plan] at hen
                | some r =>
                  cases hgr : inp.scratchGraceS with
                  | none =>
                    have := ScratchSweep.entries_off_no_remove (some r) w.atSec inp.claimedScratch inp.scratchCandidates en (by simpa [hrt, hgr] using hen)
                    rw [this] at hrem; cases hrem
                  | some g =>
                    refine ⟨r, g, rfl, rfl, ?_⟩
                    simp only [ScratchSweep.plan]
                    rw [← ScratchSweep.entries_removes r g w.atSec inp.claimedScratch (inp.scratchCandidates.getD [])]
                    have hen' : en ∈ ScratchSweep.entries (some r) (some g) w.atSec inp.claimedScratch (some (inp.scratchCandidates.getD [])) := by
                      simpa [ScratchSweep.entries, ScratchSweep.plan, hrt, hgr] using hen
                    exact List.mem_filterMap.2 ⟨en, hen', hrem⟩
            · obtain ⟨_, _, hEq⟩ := List.mem_map.1 h1b1b; cases hEq
          · obtain ⟨_, _, hEq⟩ := List.mem_map.1 h1b2; cases hEq
      · split at h2 <;> simp at h2

/-- **Claimed scratch safety**: a scratch directory claimed by any live run record is never removed by `stepHygieneWake`. -/
theorem claimed_scratch_never_removed (w : HygieneWake) (inp : HygieneInputs) (p : String)
    (hclaimed : p ∈ inp.claimedScratch) :
    HygieneEffect.removeScratch p ∉ stepHygieneWake w inp := by
  intro hm
  obtain ⟨r, g, _, _, hp⟩ := removeScratch_in_step_implies w inp p hm
  exact ScratchSweep.plan_never_claimed r g w.atSec inp.claimedScratch (inp.scratchCandidates.getD []) p hclaimed hp

/-- **Worktree safety**: an unmerged, dirty (`hasUncommittedChanges = true`), active-worker, or disallowed-path worktree is never eligible to prune. -/
theorem worktree_protected_never_eligible (c : WorktreeCandidate)
    (h : c.mergedIntoMain = false ∨ c.hasUncommittedChanges = true ∨ c.hasActiveWorker = true ∨ c.safePath = false) :
    worktreeEligible c = false := by
  rcases h with h | h | h | h <;> simp [worktreeEligible, h]

/-- **Repo cache safety**: an active-worker or disallowed-path repo cache is never eligible to prune. -/
theorem repoCache_active_never_eligible (g : Option Nat) (now : Nat) (c : RepoCacheCandidate)
    (h : c.hasActiveWorker = true ∨ c.safePath = false) :
    repoCacheEligible g now c = false := by
  rcases h with h | h <;> simp [repoCacheEligible, h]

/-! ## Non-vacuity witnesses -/

private def sampleAskCtx : AskContext :=
  { tenantId := "00000000-0000-4000-8000-000000000001"
    projectId := "00000000-0000-4000-8000-000000000002"
    stewardIdentityId := "00000000-0000-4000-8000-000000000003"
    wakeId := "wake-hygiene-1" }

private def sampleWake : HygieneWake :=
  { steward := "steward:proj"
    projectId := "proj"
    hostId := "host-a"
    wakeId := "wake-hygiene-1"
    trigger := .scheduledSlot 3600 10
    atSec := 1000 }

private def sampleInputs (mode : StewardWakes.Mode) : HygieneInputs :=
  { mode := mode
    askCtx := sampleAskCtx
    existingAsks := []
    scopeSlice := some "p.slice"
    orphanScopeGraceS := some 60
    claimedScopes := ["lung-claimed-1-1.scope"]
    listedScopes := some
      [ { unit := "lung-orphan-1-1.scope", slice := "p.slice", active := true, since := some 100 }
      , { unit := "lung-claimed-1-1.scope", slice := "p.slice", active := true, since := some 100 } ]
    scratchRoot := some "/var/tmp"
    scratchGraceS := some 60
    claimedScratch := ["/var/tmp/lung-run.claimed"]
    scratchCandidates := some
      [ { name := "lung-run.stale", isDir := true, isSymlink := false, hasActivePid := false, mtime := some 100 }
      , { name := "lung-run.claimed", isDir := true, isSymlink := false, hasActivePid := false, mtime := some 100 } ]
    worktrees :=
      [ { path := "/wt/merged-clean", branch := "agent/done", mergedIntoMain := true, hasUncommittedChanges := false, hasActiveWorker := false, safePath := true }
      , { path := "/wt/dirty", branch := "agent/wip", mergedIntoMain := true, hasUncommittedChanges := true, hasActiveWorker := false, safePath := true } ]
    repoCaches :=
      [ { repoId := "r-arch", path := "/cache/r-arch", archived := true, hasActiveWorker := false, lastUsedSec := none, safePath := true }
      , { repoId := "r-busy", path := "/cache/r-busy", archived := true, hasActiveWorker := true, lastUsedSec := none, safePath := true } ]
    repoCacheGraceS := some 60
    includesCredentialAction := false }

/-- Witness: JSON roundtrip and non-chaining addressing across all three `HygieneTrigger` variants. -/
theorem witness_wake_roundtrip_and_nonchain :
    let wDisk : HygieneWake := { sampleWake with trigger := .diskPressure 1024 }
    let wRet : HygieneWake := { sampleWake with trigger := .retiredRepo "repo-old" }
    decodeWake? (encodeWake sampleWake) = some sampleWake ∧
    decodeWake? (encodeWake wDisk) = some wDisk ∧
    decodeWake? (encodeWake wRet) = some wRet ∧
    isHygieneWake (encodeWake sampleWake) = true ∧
    sampleWake.address.replyTo = none := by
  decide +kernel

/-- Witness: `.shadow` (dry-run) mode logs exact planned sweeps and emits zero mutations. -/
theorem witness_shadow_dry_run_no_mutations :
    let effs := stepHygieneWake sampleWake (sampleInputs .shadow)
    (effs.all (fun e => !e.isMutation)) = true ∧
    HygieneEffect.logDryRun
      { hostId := "host-a"
        wouldStopScopes := ["lung-orphan-1-1.scope"]
        wouldRemoveScratch := ["/var/tmp/lung-run.stale"]
        wouldPruneWorktrees := ["/wt/merged-clean"]
        wouldPruneRepoCaches := ["/cache/r-arch"] } ∈ effs := by
  decide +kernel

/-- Witness: `.live` mode stops unclaimed orphan scopes, removes unclaimed stale scratch, prunes
    merged clean worktrees and archived inactive caches, updates host timestamp, and spares claimed/dirty/active items. -/
theorem witness_live_cleanup_and_safety :
    let effs := stepHygieneWake sampleWake (sampleInputs .live)
    HygieneEffect.stopScope "lung-orphan-1-1.scope" ∈ effs ∧
    HygieneEffect.stopScope "lung-claimed-1-1.scope" ∉ effs ∧
    HygieneEffect.removeScratch "/var/tmp/lung-run.stale" ∈ effs ∧
    HygieneEffect.removeScratch "/var/tmp/lung-run.claimed" ∉ effs ∧
    HygieneEffect.pruneWorktree "/wt/merged-clean" ∈ effs ∧
    HygieneEffect.pruneWorktree "/wt/dirty" ∉ effs ∧
    HygieneEffect.pruneRepoCache "/cache/r-arch" ∈ effs ∧
    HygieneEffect.pruneRepoCache "/cache/r-busy" ∉ effs ∧
    HygieneEffect.updateHostProfileTimestamp "host-a" 1000 ∈ effs := by
  decide +kernel

/-- Witness: `includesCredentialAction = true` routes `.secretManage` to `.human` even at `cut = 3` and
    `delegateMayAnswer = true`, emits a 7-part well-formed `floor_credential` ask, and emits zero mutations. -/
theorem witness_credential_floor_escalates_human :
    let inp : HygieneInputs := { sampleInputs .live with includesCredentialAction := true }
    let effs := stepHygieneWake sampleWake inp
    hygieneCredentialRoute 3 0 true = .human ∧
    (effs.all (fun e => !e.isMutation)) = true ∧
    (effs.any (fun e => match e with | .askOwner row => row.wellFormed && row.reasonCode == "floor_credential" | _ => false)) = true := by
  refine ⟨by decide, by decide, ?_⟩
  have hwf := mkCredentialFloorAsk_wellFormed sampleAskCtx sampleWake
  have hrc : ((mkCredentialFloorAsk sampleAskCtx sampleWake).reasonCode == "floor_credential") = true := by decide
  have heq : stepHygieneWake sampleWake (let __src := sampleInputs Mode.live;
      { __src with includesCredentialAction := true }) =
      [.askOwner (mkCredentialFloorAsk sampleAskCtx sampleWake)] := by
    simp [stepHygieneWake, sampleInputs, dedupRows, dedupRows.go, hasOpenAsk]
  rw [heq]
  simp [hwf, hrc]

/-- Witness: duplicate open `floor_credential` ask in `existingAsks` is deduplicated to `[]`. -/
theorem witness_credential_ask_dedup :
    let tkey := credentialThreadKey sampleAskCtx.projectId sampleWake.hostId sampleWake.wakeId
    let inp : HygieneInputs :=
      { sampleInputs .live with
        includesCredentialAction := true
        existingAsks := [{ askId := "a1", threadKey := tkey, status := .open }] }
    stepHygieneWake sampleWake inp = [] := by
  decide

end LungSpec.StewardHygieneWake
