import LeanJson.Compat
import LungSpec.ServiceDecl
import LungSpec.StewardWakes
import LungSpec.StewardAskPersist
import LungSpec.ImpactClasses

/-! # LungSpec.StewardOnboardWake: Duty 8 `onboard_request` wake routing over `ServiceDecl` (I-07, **unwired**)

Pure, total specification for Duty 8 (`docs/studies/cloud-parity/onboarding.md`,
`docs/studies/self-governance/handover.md` Order 9):
1. Decodes/encodes typed `pgmq` inbox wakes (`onboard_request`) with deterministic `idempotencyKey`
   and non-chaining `Addressing` (`replyTo = none`).
2. Plans onboarding and deactivation over `LungSpec.ServiceDecl` (`decode`, `planOnboard`, `deactivateSql`):
   - In `.shadow` mode, emits only `logDryRun` (zero DB/migration mutations).
   - Fails closed (`refuse`) on invalid `ServiceDecl` (including inline secrets), failed preflight probes,
     or migration order/checksum errors.
   - In `.live` mode for dev/staging additive onboarding, emits `applyOnboardSql` and `applyAdditiveMigration`.
3. Enforces constitutive `floor-credential` (`ActionClass.secretManage` when `requiresProvisioning = true`)
   and `floor-unrecoverable` (`schema.migrate` reserved when any planned migration has `requiresOwnerCard = true`
   or `isProd = true`): routes to `.human`, emits a deduplicated 7-part `StewardAskPersist.AskPersistRow` card,
   and never executes mutations autonomously.

Unwired spec module (branch by abstraction, decision 0081): imported by nothing in `impl/` or `StewardRun`.
Generic: names no machine, network address, project, forge, vendor, or person.
Every conditional theorem has a concrete `witness_*` non-vacuity example beside it. -/

namespace LungSpec.StewardOnboardWake

open LeanJson.Compat
open LungSpec.ServiceDecl
open LungSpec.StewardWakes
open LungSpec.StewardAskPersist
open LungSpec.ImpactClasses

/-! ## Typed Duty 8 `onboard_request` wake message -/

/-- Closed kind string for `onboard_request`. -/
def onboardRequestKind : String := "onboard_request"

/-- Requested Duty 8 lifecycle operation carried by an `onboard_request` wake. -/
inductive OnboardAction where
  | onboard
  | deactivate
  deriving DecidableEq, Repr

/-- Closed wire string for `OnboardAction`. -/
def OnboardAction.toName : OnboardAction → String
  | .onboard => "onboard"
  | .deactivate => "deactivate"

/-- Fail-closed decoder for `OnboardAction`. -/
def OnboardAction.ofName? : String → Option OnboardAction
  | "onboard" => some .onboard
  | "deactivate" => some .deactivate
  | _ => none

/-- Typed Duty 8 wake message received by a steward through `pgmq`. -/
structure OnboardWake where
  steward : String
  projectId : String
  wakeId : String
  projectSlug : String
  action : OnboardAction
  atSec : Nat
  deriving DecidableEq, Repr

/-- Deterministic idempotency key so duplicate `pgmq` deliveries collapse to one wake. -/
def OnboardWake.idempotencyKey (w : OnboardWake) : String :=
  match w.action with
  | .onboard => s!"onboard_req:{w.steward}:{w.projectSlug}:{w.wakeId}"
  | .deactivate => s!"deactivate_req:{w.steward}:{w.projectSlug}:{w.wakeId}"

/-- Inbox addressing: always `to = some steward`, never `replyTo` (a wake never chains). -/
def OnboardWake.address (w : OnboardWake) : Addressing.Addressing :=
  { to := some w.steward }

private def getStr? (j : Json) (k : String) : Option String :=
  match (j.getObjVal? k).toOption with
  | some (.str s) => some s
  | _ => none

private def getNat? (j : Json) (k : String) : Option Nat :=
  (j.getObjVal? k).toOption >>= (·.getNat?.toOption)

/-- Serialize an `OnboardWake` as a `pgmq` JSON message. -/
def encodeWake (w : OnboardWake) : Json :=
  Json.mkObj
    [ ("id", .str w.idempotencyKey)
    , ("kind", .str onboardRequestKind)
    , ("to", .str w.steward)
    , ("steward", .str w.steward)
    , ("project_id", .str w.projectId)
    , ("wake_id", .str w.wakeId)
    , ("project_slug", .str w.projectSlug)
    , ("action", .str w.action.toName)
    , ("at_sec", toJson w.atSec) ]

/-- Fail-closed decoder for `onboard_request` JSON payloads. -/
def decodeWake? (j : Json) : Option OnboardWake := do
  let kind ← getStr? j "kind"
  if kind != onboardRequestKind then none
  else
    let steward ← getStr? j "steward"
    let projectId ← getStr? j "project_id"
    let wakeId ← getStr? j "wake_id"
    let projectSlug ← getStr? j "project_slug"
    let actionStr ← getStr? j "action"
    let action ← OnboardAction.ofName? actionStr
    let atSec ← getNat? j "at_sec"
    pure { steward, projectId, wakeId, projectSlug, action, atSec }

/-- Recognise an encoded Duty 8 `onboard_request` JSON payload. -/
def isOnboardWake (j : Json) : Bool :=
  getStr? j "kind" == some onboardRequestKind

/-! ## Impact routing & constitutive floors (`floor-credential`, `floor-unrecoverable`) -/

/-- Effective `ActionClass` for Duty 8 wake routing: `secret.manage` when provisioning is required
    (`floor-credential`), otherwise `schema.migrate`. -/
def onboardActionClass (requiresProvisioning : Bool) : ActionClass :=
  if requiresProvisioning then .secretManage else .schemaMigrate

/-- Effective `ClassPolicy` reserving `schema.migrate` when non-additive migrations are present
    (`floor-unrecoverable`) or when targeting production (`isProd`). -/
def onboardClassPolicy (delegateMayAnswer hasNonAdditive isProd : Bool) : ClassPolicy :=
  { delegateMayAnswer := delegateMayAnswer
    extraReserved := fun c =>
      match c with
      | .schemaMigrate => hasNonAdditive || isProd
      | _ => false }

/-- Route a Duty 8 decision through `ImpactClasses.routeClass`. -/
def onboardImpactRoute (cut assessedRank : Nat)
    (delegateMayAnswer requiresProvisioning hasNonAdditive isProd : Bool) : ImpactClasses.Route :=
  routeClass
    (onboardClassPolicy delegateMayAnswer hasNonAdditive isProd)
    cut
    (onboardActionClass requiresProvisioning)
    assessedRank

/-! ## 7-part `lung.asks` cards for Duty 8 floors -/

/-- Deterministic `thread_key` for a Duty 8 `floor-credential` provisioning ask. -/
def provisioningThreadKey (projectId projectSlug wakeId : String) : String :=
  s!"steward:{projectId}:onboard_floor_credential:{projectSlug}:{wakeId}"

/-- Deterministic `thread_key` for a Duty 8 `floor-unrecoverable` non-additive migration ask. -/
def nonAdditiveThreadKey (projectId projectSlug wakeId : String) : String :=
  s!"steward:{projectId}:onboard_non_additive:{projectSlug}:{wakeId}"

/-- Deterministic `thread_key` for a Duty 8 production onboarding ask. -/
def prodOnboardThreadKey (projectId projectSlug wakeId : String) : String :=
  s!"steward:{projectId}:onboard_prod:{projectSlug}:{wakeId}"

/-- Deterministic `thread_key` for a Duty 8 production deactivation ask. -/
def deactivateThreadKey (projectId projectSlug wakeId : String) : String :=
  s!"steward:{projectId}:deactivate_prod:{projectSlug}:{wakeId}"

private def onboardEvidenceRefs (ctx : AskContext) (w : OnboardWake) (askKind : String) :
    List (String × String) :=
  [ ("project_id", ctx.projectId)
  , ("steward_identity_id", ctx.stewardIdentityId)
  , ("wake_id", ctx.wakeId)
  , ("project_slug", w.projectSlug)
  , ("action", w.action.toName)
  , ("ask_kind", askKind) ]

/-- Build a 7-part `lung.asks` card for Duty 8 `floor-credential` (external account/secret provisioning). -/
def mkProvisioningFloorAsk (ctx : AskContext) (w : OnboardWake) : AskPersistRow :=
  let tkey := provisioningThreadKey ctx.projectId w.projectSlug w.wakeId
  { askId := uuidFromTag s!"ask:{ctx.projectId}:{tkey}"
    tenantId := ctx.tenantId
    projectId := ctx.projectId
    question := s!"Service '{w.projectSlug}' requires external account/secret provisioning before onboarding; complete provisioning?"
    reasonCode := "floor_credential"
    whyYours := "External provider workspaces, GitHub App keys, and secret store scopes are constitutively floored (floor-credential) to human operators."
    worstConsequence :=
      { likelihood := "certain"
        severity := "high"
        reversibility := "unrecoverable"
        summary := "Autonomous secret or external account provisioning risks credential exposure or orphaned billing accounts." }
    options :=
      [ { id := "complete_provisioning", label := "Complete provisioning and re-submit wake", recommended := true }
      , { id := "decline_and_park", label := "Decline provisioning and park onboarding", recommended := false } ]
    silenceDefault := .wait
    controls := ["complete_provisioning", "decline_and_park"]
    evidenceRefs := onboardEvidenceRefs ctx w "floor_credential"
    status := .open
    stage := .proposed
    floored := true
    priorityRank := 0
    threadKey := tkey }

/-- Build a 7-part `lung.asks` card for Duty 8 `floor-unrecoverable` (non-additive schema migration). -/
def mkNonAdditiveFloorAsk (ctx : AskContext) (w : OnboardWake) (nonAdditive : List MigrationImpact) :
    AskPersistRow :=
  let tkey := nonAdditiveThreadKey ctx.projectId w.projectSlug w.wakeId
  { askId := uuidFromTag s!"ask:{ctx.projectId}:{tkey}"
    tenantId := ctx.tenantId
    projectId := ctx.projectId
    question := s!"Service '{w.projectSlug}' has {nonAdditive.length} non-additive migration(s); approve irreversible schema change?"
    reasonCode := "floor_unrecoverable"
    whyYours := "Non-additive schema drops or destructive migrations are constitutively floored (floor-unrecoverable) to human operators."
    worstConsequence :=
      { likelihood := "high"
        severity := "high"
        reversibility := "unrecoverable"
        summary := "Applying non-additive DDL autonomously can drop columns or corrupt live state irreversibly." }
    options :=
      [ { id := "approve_non_additive", label := "Approve non-additive migration plan", recommended := true }
      , { id := "decline_and_park", label := "Block non-additive migration and park", recommended := false } ]
    silenceDefault := .wait
    controls := ["approve_non_additive", "decline_and_park"]
    evidenceRefs := onboardEvidenceRefs ctx w "floor_unrecoverable"
    status := .open
    stage := .proposed
    floored := true
    priorityRank := 0
    threadKey := tkey }

/-- Build a 7-part `lung.asks` card for Duty 8 production onboarding. -/
def mkProdOnboardAsk (ctx : AskContext) (w : OnboardWake) : AskPersistRow :=
  let tkey := prodOnboardThreadKey ctx.projectId w.projectSlug w.wakeId
  { askId := uuidFromTag s!"ask:{ctx.projectId}:{tkey}"
    tenantId := ctx.tenantId
    projectId := ctx.projectId
    question := s!"Approve production onboarding for service '{w.projectSlug}'?"
    reasonCode := "prod_onboard"
    whyYours := "Production service onboarding and schema migrations require human approval."
    worstConsequence :=
      { likelihood := "medium"
        severity := "high"
        reversibility := "costly"
        summary := "Seeding production hierarchy, charter, and migrations alters live service routing." }
    options :=
      [ { id := "approve_prod_onboard", label := "Approve production onboarding", recommended := true }
      , { id := "decline_and_park", label := "Hold production onboarding and park", recommended := false } ]
    silenceDefault := .wait
    controls := ["approve_prod_onboard", "decline_and_park"]
    evidenceRefs := onboardEvidenceRefs ctx w "prod_onboard"
    status := .open
    stage := .proposed
    floored := true
    priorityRank := 0
    threadKey := tkey }

/-- Build a 7-part `lung.asks` card for Duty 8 production deactivation. -/
def mkDeactivateAsk (ctx : AskContext) (w : OnboardWake) : AskPersistRow :=
  let tkey := deactivateThreadKey ctx.projectId w.projectSlug w.wakeId
  { askId := uuidFromTag s!"ask:{ctx.projectId}:{tkey}"
    tenantId := ctx.tenantId
    projectId := ctx.projectId
    question := s!"Approve production deactivation (soft-archive + project hold) for '{w.projectSlug}'?"
    reasonCode := "deactivate_prod"
    whyYours := "Deactivating a production project pauses all assignments and places a project hold."
    worstConsequence :=
      { likelihood := "certain"
        severity := "high"
        reversibility := "undoable"
        summary := "Production project workers and steward assignments will stop immediately." }
    options :=
      [ { id := "approve_deactivate", label := "Approve production deactivation", recommended := true }
      , { id := "decline_and_park", label := "Keep project active and park", recommended := false } ]
    silenceDefault := .wait
    controls := ["approve_deactivate", "decline_and_park"]
    evidenceRefs := onboardEvidenceRefs ctx w "deactivate_prod"
    status := .open
    stage := .proposed
    floored := true
    priorityRank := 0
    threadKey := tkey }

/-! ## Onboarding wake inputs, planned effects, and step function -/

/-- Typed inputs for planning a Duty 8 `onboard_request` wake over `ServiceDecl`. -/
structure OnboardInputs where
  mode : StewardWakes.Mode
  askCtx : AskContext
  existingAsks : List ExistingAsk
  serviceJson : Json
  localMigrations : List MigrationEntry
  appliedMigrations : List MigrationEntry
  preflightOk : Bool
  preflightError : Option String := none
  requiresProvisioning : Bool := false
  isProd : Bool := false
  impactCut : Nat := 1
  assessedRank : Nat := 1
  delegateMayAnswer : Bool := false

/-- Dry-run summary record emitted in `.shadow` mode without mutating DB or migration state. -/
structure OnboardDryRunSummary where
  projectSlug : String
  action : OnboardAction
  projectId : String
  wakeKey : String
  additiveMigrationCount : Nat
  nonAdditiveMigrationCount : Nat
  sql : String
  deriving DecidableEq, Repr

/-- Typed effects emitted by `stepOnboardWake`. -/
inductive OnboardEffect where
  | logDryRun (summary : OnboardDryRunSummary)
  | applyOnboardSql (plan : OnboardPlan)
  | applyAdditiveMigration (version : Nat) (name checksum : String)
  | applyDeactivateSql (projectSlug sql : String)
  | askOwner (row : AskPersistRow)
  | refuse (reason : String)
  deriving DecidableEq, Repr

/-- Whether an effect mutates database or schema state. -/
def OnboardEffect.isMutation : OnboardEffect → Bool
  | .applyOnboardSql _ => true
  | .applyAdditiveMigration _ _ _ => true
  | .applyDeactivateSql _ _ => true
  | _ => false

private def emitDedupAsk (existing : List ExistingAsk) (row : AskPersistRow) : List OnboardEffect :=
  (dedupRows existing [row]).map OnboardEffect.askOwner

/-- Pure Duty 8 `onboard_request` planner over `ServiceDecl`:
    1. If `requiresProvisioning = true`, routes to `.human` via a deduplicated 7-part `floor_credential`
       `askOwner` card and emits zero mutations.
    2. For `.deactivate`: in `.shadow` mode emits `logDryRun`; in `.live` mode escalates to `.human`
       when `isProd = true`, otherwise emits `applyDeactivateSql`.
    3. For `.onboard`:
       - Decodes `serviceJson` via `ServiceDecl.decode` (refusing inline secrets and malformed declarations).
       - Verifies `preflightOk = true` (failing closed with `refuse` otherwise).
       - Plans migrations and SQL via `ServiceDecl.planOnboard`.
       - In `.shadow` mode emits `logDryRun` (zero mutations).
       - In `.live` mode: if any planned migration has `requiresOwnerCard = true`, emits a deduplicated
         7-part `floor_unrecoverable` `askOwner` card (zero mutations); if `isProd = true`, emits a
         deduplicated `prod_onboard` `askOwner` card; otherwise emits `applyOnboardSql` plus one
         `applyAdditiveMigration` per additive migration. -/
def stepOnboardWake (w : OnboardWake) (inp : OnboardInputs) : List OnboardEffect :=
  if inp.requiresProvisioning then
    emitDedupAsk inp.existingAsks (mkProvisioningFloorAsk inp.askCtx w)
  else
    match w.action with
    | .deactivate =>
      let sql := deactivateSql w.projectSlug
      match inp.mode with
      | .shadow =>
        [.logDryRun
          { projectSlug := w.projectSlug
            action := .deactivate
            projectId := ""
            wakeKey := ""
            additiveMigrationCount := 0
            nonAdditiveMigrationCount := 0
            sql := sql }]
      | .live =>
        if inp.isProd then
          emitDedupAsk inp.existingAsks (mkDeactivateAsk inp.askCtx w)
        else
          [.applyDeactivateSql w.projectSlug sql]
    | .onboard =>
      match ServiceDecl.decode inp.serviceJson with
      | .error r => [.refuse r.message]
      | .ok decl =>
        if !inp.preflightOk then
          [.refuse (inp.preflightError.getD "preflight probe failed")]
        else
          match planOnboard decl inp.localMigrations inp.appliedMigrations with
          | .error r => [.refuse r.message]
          | .ok plan =>
            let nonAdditive := plan.migrations.filter (·.requiresOwnerCard)
            let additive := plan.migrations.filter (fun m => !m.requiresOwnerCard)
            match inp.mode with
            | .shadow =>
              [.logDryRun
                { projectSlug := decl.project.slug.val
                  action := .onboard
                  projectId := plan.keys.projectId
                  wakeKey := plan.keys.wakeKey
                  additiveMigrationCount := additive.length
                  nonAdditiveMigrationCount := nonAdditive.length
                  sql := plan.sql }]
            | .live =>
              if !nonAdditive.isEmpty then
                emitDedupAsk inp.existingAsks (mkNonAdditiveFloorAsk inp.askCtx w nonAdditive)
              else if inp.isProd then
                emitDedupAsk inp.existingAsks (mkProdOnboardAsk inp.askCtx w)
              else
                let migEffs := additive.filterMap fun m =>
                  match m with
                  | .additiveStep v n c => some (.applyAdditiveMigration v n c)
                  | .floorUnrecoverable .. => none
                [.applyOnboardSql plan] ++ migEffs

/-! ## Theorems -/

/-- **Non-chaining wake addressing**: every `OnboardWake` addresses `to = some steward` and `replyTo = none`. -/
theorem wake_never_chains (w : OnboardWake) :
    w.address.to = some w.steward ∧ w.address.replyTo = none :=
  ⟨rfl, rfl⟩

private theorem getNat_fromNat (n : Nat) :
    (Json.num (JsonNumber.fromNat n)).getNat? = Except.ok n := by
  rfl

/-- **Wake JSON roundtrip**: `decodeWake? (encodeWake w) = some w` and `isOnboardWake (encodeWake w) = true`. -/
theorem decodeWake_encodeWake (w : OnboardWake) :
    decodeWake? (encodeWake w) = some w ∧ isOnboardWake (encodeWake w) = true := by
  rcases w with ⟨s, pid, wid, slug, act, atSec⟩
  cases act <;>
    simp +decide [decodeWake?, encodeWake, isOnboardWake, onboardRequestKind,
      OnboardAction.toName, OnboardAction.ofName?,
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

/-- **7-part ask well-formedness** for all four Duty 8 ask constructors. -/
theorem mkProvisioningFloorAsk_wellFormed (ctx : AskContext) (w : OnboardWake) :
    (mkProvisioningFloorAsk ctx w).wellFormed = true := by
  have hq : ("Service '" ++ w.projectSlug ++ "' requires external account/secret provisioning before onboarding; complete provisioning?").isEmpty = false :=
    string_append_isEmpty_left (string_append_isEmpty_left (by decide))
  have htk : ("steward:" ++ ctx.projectId ++ ":onboard_floor_credential:" ++ w.projectSlug ++ ":" ++ w.wakeId).isEmpty = false :=
    string_append_isEmpty_left (string_append_isEmpty_left (string_append_isEmpty_left
      (string_append_isEmpty_left (string_append_isEmpty_left (by decide)))))
  unfold mkProvisioningFloorAsk AskPersistRow.wellFormed provisioningThreadKey
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨hq, by decide +kernel⟩, by decide +kernel⟩, by decide +kernel⟩, ?_⟩, ?_⟩, trivial⟩, trivial⟩, trivial⟩, htk⟩
  · simp [List.filter]
  · simp [List.any]

theorem mkNonAdditiveFloorAsk_wellFormed (ctx : AskContext) (w : OnboardWake) (ms : List MigrationImpact) :
    (mkNonAdditiveFloorAsk ctx w ms).wellFormed = true := by
  have hq : ("Service '" ++ w.projectSlug ++ "' has " ++ toString ms.length ++ " non-additive migration(s); approve irreversible schema change?").isEmpty = false :=
    string_append_isEmpty_left (string_append_isEmpty_left (string_append_isEmpty_left
      (string_append_isEmpty_left (by decide))))
  have htk : ("steward:" ++ ctx.projectId ++ ":onboard_non_additive:" ++ w.projectSlug ++ ":" ++ w.wakeId).isEmpty = false :=
    string_append_isEmpty_left (string_append_isEmpty_left (string_append_isEmpty_left
      (string_append_isEmpty_left (string_append_isEmpty_left (by decide)))))
  unfold mkNonAdditiveFloorAsk AskPersistRow.wellFormed nonAdditiveThreadKey
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨hq, by decide +kernel⟩, by decide +kernel⟩, by decide +kernel⟩, ?_⟩, ?_⟩, trivial⟩, trivial⟩, trivial⟩, htk⟩
  · simp [List.filter]
  · simp [List.any]

theorem mkProdOnboardAsk_wellFormed (ctx : AskContext) (w : OnboardWake) :
    (mkProdOnboardAsk ctx w).wellFormed = true := by
  have hq : ("Approve production onboarding for service '" ++ w.projectSlug ++ "'?").isEmpty = false :=
    string_append_isEmpty_left (string_append_isEmpty_left (by decide))
  have htk : ("steward:" ++ ctx.projectId ++ ":onboard_prod:" ++ w.projectSlug ++ ":" ++ w.wakeId).isEmpty = false :=
    string_append_isEmpty_left (string_append_isEmpty_left (string_append_isEmpty_left
      (string_append_isEmpty_left (string_append_isEmpty_left (by decide)))))
  unfold mkProdOnboardAsk AskPersistRow.wellFormed prodOnboardThreadKey
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨hq, by decide +kernel⟩, by decide +kernel⟩, by decide +kernel⟩, ?_⟩, ?_⟩, trivial⟩, trivial⟩, trivial⟩, htk⟩
  · simp [List.filter]
  · simp [List.any]

theorem mkDeactivateAsk_wellFormed (ctx : AskContext) (w : OnboardWake) :
    (mkDeactivateAsk ctx w).wellFormed = true := by
  have hq : ("Approve production deactivation (soft-archive + project hold) for '" ++ w.projectSlug ++ "'?").isEmpty = false :=
    string_append_isEmpty_left (string_append_isEmpty_left (by decide))
  have htk : ("steward:" ++ ctx.projectId ++ ":deactivate_prod:" ++ w.projectSlug ++ ":" ++ w.wakeId).isEmpty = false :=
    string_append_isEmpty_left (string_append_isEmpty_left (string_append_isEmpty_left
      (string_append_isEmpty_left (string_append_isEmpty_left (by decide)))))
  unfold mkDeactivateAsk AskPersistRow.wellFormed deactivateThreadKey
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨hq, by decide +kernel⟩, by decide +kernel⟩, by decide +kernel⟩, ?_⟩, ?_⟩, trivial⟩, trivial⟩, trivial⟩, htk⟩
  · simp [List.filter]
  · simp [List.any]

private theorem emitDedupAsk_nonMutation (existing : List ExistingAsk) (row : AskPersistRow) :
    ∀ e ∈ emitDedupAsk existing row, e.isMutation = false := by
  intro e he
  obtain ⟨_, _, rfl⟩ := List.mem_map.1 he
  rfl

private theorem emitDedupAsk_wellFormed (existing : List ExistingAsk) (row : AskPersistRow)
    (hwf : row.wellFormed = true) :
    ∀ e ∈ emitDedupAsk existing row, ∀ r, e = .askOwner r → r.wellFormed = true := by
  intro e he r hEq
  subst hEq
  rcases List.mem_map.1 he with ⟨r', hr', hmap⟩
  have hrEq : r' = row := by
    simp [dedupRows, dedupRows.go] at hr'
    exact hr'.2
  subst hrEq
  cases hmap
  exact hwf

/-- **Every `askOwner` emitted by `stepOnboardWake` is 7-part `wellFormed`.** -/
theorem all_emitted_asks_wellFormed (w : OnboardWake) (inp : OnboardInputs) :
    ∀ e ∈ stepOnboardWake w inp, ∀ row, e = .askOwner row → row.wellFormed = true := by
  intro e he row hEq
  unfold stepOnboardWake at he
  split at he
  · exact emitDedupAsk_wellFormed _ _ (mkProvisioningFloorAsk_wellFormed _ _) e he row hEq
  · cases hact : w.action <;> simp only [hact] at he
    · cases hdec : ServiceDecl.decode inp.serviceJson with
      | error r => simp [hdec] at he; subst he; cases hEq
      | ok decl =>
        simp only [hdec] at he
        by_cases hpre : inp.preflightOk = true
        · simp only [hpre, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at he
          cases hplan : planOnboard decl inp.localMigrations inp.appliedMigrations <;> simp only [hplan] at he
          · simp at he; subst he; cases hEq
          · cases hmode : inp.mode <;> simp only [hmode] at he
            · simp at he; subst he; cases hEq
            · split at he
              · exact emitDedupAsk_wellFormed _ _ (mkNonAdditiveFloorAsk_wellFormed _ _ _) e he row hEq
              · split at he
                · exact emitDedupAsk_wellFormed _ _ (mkProdOnboardAsk_wellFormed _ _) e he row hEq
                · rcases List.mem_cons.1 he with rfl | hmem
                  · cases hEq
                  · obtain ⟨m, _, hm⟩ := List.mem_filterMap.1 hmem
                    cases m <;> simp at hm <;> subst hm <;> cases hEq
        · have hpre' : inp.preflightOk = false := Bool.eq_false_iff.mpr hpre
          simp only [hpre', Bool.not_false, ↓reduceIte] at he
          simp at he; subst he; cases hEq
    · cases hmode : inp.mode <;> simp only [hmode] at he
      · simp at he; subst he; cases hEq
      · split at he
        · exact emitDedupAsk_wellFormed _ _ (mkDeactivateAsk_wellFormed _ _) e he row hEq
        · simp at he; subst he; cases hEq

/-- **Shadow (dry-run) mode safety**: in `.shadow` mode, `stepOnboardWake` emits zero mutations. -/
theorem shadow_never_mutates (w : OnboardWake) (inp : OnboardInputs) (hshad : inp.mode = .shadow) :
    ∀ e ∈ stepOnboardWake w inp, e.isMutation = false := by
  intro e he
  unfold stepOnboardWake at he
  split at he
  · exact emitDedupAsk_nonMutation _ _ e he
  · cases hact : w.action <;> simp only [hact] at he
    · cases hdec : ServiceDecl.decode inp.serviceJson with
      | error r => simp [hdec] at he; subst he; rfl
      | ok decl =>
        simp only [hdec] at he
        by_cases hpre : inp.preflightOk = true
        · simp only [hpre, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at he
          cases hplan : planOnboard decl inp.localMigrations inp.appliedMigrations <;> simp only [hplan] at he
          · simp at he; subst he; rfl
          · simp only [hshad] at he; simp at he; subst he; rfl
        · have hpre' : inp.preflightOk = false := Bool.eq_false_iff.mpr hpre
          simp only [hpre', Bool.not_false, ↓reduceIte] at he
          simp at he; subst he; rfl
    · simp only [hshad] at he; simp at he; subst he; rfl

/-- **Constitutive `floor-credential` safety**: when `requiresProvisioning = true`, `onboardImpactRoute`
    always routes to `.human` (regardless of `cut`, `assessedRank`, or `delegateMayAnswer`) and
    `stepOnboardWake` never emits any mutation. -/
theorem provisioning_floor_routes_human_and_never_mutates (w : OnboardWake) (inp : OnboardInputs)
    (cut assessedRank : Nat) (delegateMayAnswer hasNonAdditive isProd : Bool)
    (hprov : inp.requiresProvisioning = true) :
    onboardImpactRoute cut assessedRank delegateMayAnswer true hasNonAdditive isProd = .human ∧
    (∀ e ∈ stepOnboardWake w inp, e.isMutation = false) := by
  refine ⟨(constitutive_classes_floored _ cut .secretManage assessedRank rfl).2, ?_⟩
  intro e he
  unfold stepOnboardWake at he
  simp only [hprov, ↓reduceIte] at he
  exact emitDedupAsk_nonMutation _ _ e he

/-- **Constitutive `floor-unrecoverable` safety**: when `hasNonAdditive = true` (or `isProd = true`),
    `onboardImpactRoute` always routes to `.human` (never `.agent` or `.delegate`), and when
    `planOnboard` produces any `m ∈ plan.migrations` with `m.requiresOwnerCard = true`,
    `stepOnboardWake` never emits any mutation. -/
theorem nonAdditive_floor_routes_human_and_never_mutates (w : OnboardWake) (inp : OnboardInputs)
    (decl : ServiceDecl) (plan : OnboardPlan) (m : MigrationImpact)
    (hact : w.action = .onboard)
    (hdec : ServiceDecl.decode inp.serviceJson = .ok decl)
    (hpre : inp.preflightOk = true)
    (hplan : planOnboard decl inp.localMigrations inp.appliedMigrations = .ok plan)
    (hm : m ∈ plan.migrations) (hreq : m.requiresOwnerCard = true)
    (cut assessedRank : Nat) (delegateMayAnswer requiresProvisioning isProd : Bool) :
    onboardImpactRoute cut assessedRank delegateMayAnswer requiresProvisioning true isProd = .human ∧
    (∀ e ∈ stepOnboardWake w inp, e.isMutation = false) := by
  constructor
  · by_cases hp : requiresProvisioning = true
    · subst hp
      exact (constitutive_classes_floored _ cut .secretManage assessedRank rfl).2
    · have hp' : requiresProvisioning = false := Bool.eq_false_iff.mpr hp
      have hfl : isFloored (onboardClassPolicy delegateMayAnswer true isProd)
          (onboardActionClass requiresProvisioning) = true := by
        simp [hp', onboardActionClass, onboardClassPolicy, isFloored]
      have hrank : classRank (onboardClassPolicy delegateMayAnswer true isProd)
          (onboardActionClass requiresProvisioning) assessedRank = 4 := by
        simp [classRank, hfl]
      have hnot : ¬ (classRank (onboardClassPolicy delegateMayAnswer true isProd)
          (onboardActionClass requiresProvisioning) assessedRank < min cut 3) := by
        omega
      simp [onboardImpactRoute, routeClass, hnot, hfl]
  · intro e he
    unfold stepOnboardWake at he
    split at he
    · exact emitDedupAsk_nonMutation _ _ e he
    · simp only [hact, hdec, hpre, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hplan] at he
      cases hmode : inp.mode <;> simp only [hmode] at he
      · simp at he; subst he; rfl
      · have hne : (plan.migrations.filter (·.requiresOwnerCard)).isEmpty = false := by
          rw [Bool.eq_false_iff]
          intro hEmp
          have hnil : plan.migrations.filter (·.requiresOwnerCard) = [] := by
            cases hf : plan.migrations.filter (·.requiresOwnerCard) with
            | nil => rfl
            | cons x xs => simp [hf] at hEmp
          have hmem : m ∈ plan.migrations.filter (·.requiresOwnerCard) :=
            List.mem_filter.2 ⟨hm, hreq⟩
          rw [hnil] at hmem
          cases hmem
        simp [hne] at he
        exact emitDedupAsk_nonMutation _ _ e he

/-- **Inline secret refusal**: if `ServiceDecl.decode inp.serviceJson = .error (.inlineSecret k)` and
    `requiresProvisioning = false` and `w.action = .onboard`, `stepOnboardWake` emits exactly
    `[.refuse (Refusal.inlineSecret k).message]` and zero mutations. -/
theorem inline_secret_refused_and_never_mutates (w : OnboardWake) (inp : OnboardInputs) (k : String)
    (hprov : inp.requiresProvisioning = false) (hact : w.action = .onboard)
    (hdec : ServiceDecl.decode inp.serviceJson = .error (.inlineSecret k)) :
    stepOnboardWake w inp = [.refuse (Refusal.inlineSecret k).message] ∧
    (∀ e ∈ stepOnboardWake w inp, e.isMutation = false) := by
  have heq : stepOnboardWake w inp = [.refuse (Refusal.inlineSecret k).message] := by
    simp [stepOnboardWake, hprov, hact, hdec]
  refine ⟨heq, ?_⟩
  intro e he
  rw [heq] at he
  simp at he
  subst he
  rfl

/-- **Deduplication against open `lung.asks`**: if an open ask with `provisioningThreadKey` already exists,
    `stepOnboardWake` with `requiresProvisioning = true` emits `[]` (no duplicate ask). -/
theorem ask_dedup_no_reask_open_provisioning (w : OnboardWake) (inp : OnboardInputs) (ea : ExistingAsk)
    (hprov : inp.requiresProvisioning = true)
    (hea : ea ∈ inp.existingAsks) (hopen : ea.status = .open)
    (htkey : ea.threadKey = provisioningThreadKey inp.askCtx.projectId w.projectSlug w.wakeId) :
    stepOnboardWake w inp = [] := by
  have hhas : hasOpenAsk inp.existingAsks (mkProvisioningFloorAsk inp.askCtx w).threadKey = true := by
    unfold hasOpenAsk mkProvisioningFloorAsk
    rw [List.any_eq_true]
    exact ⟨ea, hea, by simp [hopen, htkey]⟩
  simp [stepOnboardWake, hprov, emitDedupAsk, dedupRows, dedupRows.go, hhas]

/-! ## Non-vacuity witnesses -/

private def sampleAskCtx : AskContext :=
  { tenantId := "00000000-0000-4000-8000-000000000001"
    projectId := "00000000-0000-4000-8000-000000000002"
    stewardIdentityId := "00000000-0000-4000-8000-000000000003"
    wakeId := "wake-onboard-1" }

private def sampleWake : OnboardWake :=
  { steward := "steward:demo-svc"
    projectId := "00000000-0000-4000-8000-000000000002"
    wakeId := "wake-onboard-1"
    projectSlug := "demo-svc"
    action := .onboard
    atSec := 1000 }

private def sampleServiceJson : Json :=
  ServiceDecl.sampleServiceJson "operational_no_repo" false

private def sampleSecretServiceJson : Json :=
  Json.mkObj
    [ ("version", (1 : Json))
    , ("tenant", Json.str ("sk" ++ "-live-12345")) ]

private def sampleAdditiveMig : MigrationEntry :=
  { version := 1, name := "0001_init", additive := true, checksum := "cs1" }

private def sampleNonAdditiveMig : MigrationEntry :=
  { version := 2, name := "0002_drop_col", additive := false, checksum := "cs2" }

private def sampleInputs (mode : StewardWakes.Mode) : OnboardInputs :=
  { mode := mode
    askCtx := sampleAskCtx
    existingAsks := []
    serviceJson := sampleServiceJson
    localMigrations := [sampleAdditiveMig]
    appliedMigrations := []
    preflightOk := true
    requiresProvisioning := false
    isProd := false }

/-- Witness: JSON roundtrip and non-chaining addressing across both `OnboardAction` variants. -/
theorem witness_wake_roundtrip_and_nonchain :
    let wDeact : OnboardWake := { sampleWake with action := .deactivate }
    decodeWake? (encodeWake sampleWake) = some sampleWake ∧
    decodeWake? (encodeWake wDeact) = some wDeact ∧
    isOnboardWake (encodeWake sampleWake) = true ∧
    sampleWake.address.replyTo = none := by
  decide +kernel

/-- Witness: `.shadow` mode emits `logDryRun` with exact counts and zero mutations. -/
theorem witness_shadow_dry_run_no_mutations :
    let effs := stepOnboardWake sampleWake (sampleInputs .shadow)
    (effs.all (fun e => !e.isMutation)) = true ∧
    (effs.any (fun e => match e with
      | .logDryRun s => s.projectSlug == "demo-app" && s.additiveMigrationCount == 1 && s.nonAdditiveMigrationCount == 0
      | _ => false)) = true := by
  decide +kernel

/-- Witness: `.live` dev/staging additive onboarding emits `applyOnboardSql` and `applyAdditiveMigration`. -/
theorem witness_live_additive_onboard :
    let effs := stepOnboardWake sampleWake (sampleInputs .live)
    (effs.any (fun e => match e with | .applyOnboardSql _ => true | _ => false)) = true ∧
    OnboardEffect.applyAdditiveMigration 1 "0001_init" "cs1" ∈ effs := by
  decide +kernel

/-- Witness: `requiresProvisioning = true` routes `.secretManage` to `.human` even at `cut = 3` and
    `delegateMayAnswer = true`, emits a 7-part well-formed `floor_credential` ask, and emits zero mutations. -/
theorem witness_provisioning_floor_escalates_human :
    let inp : OnboardInputs := { sampleInputs .live with requiresProvisioning := true }
    let effs := stepOnboardWake sampleWake inp
    onboardImpactRoute 3 0 true true false false = .human ∧
    (effs.all (fun e => !e.isMutation)) = true ∧
    (effs.any (fun e => match e with
      | .askOwner row => row.wellFormed && row.reasonCode == "floor_credential"
      | _ => false)) = true := by
  decide +kernel

/-- Witness: a non-additive migration (`additive = false`) routes to `.human`, emits a 7-part well-formed
    `floor_unrecoverable` ask, and emits zero mutations. -/
theorem witness_nonAdditive_floor_escalates_human :
    let inp : OnboardInputs :=
      { sampleInputs .live with localMigrations := [sampleAdditiveMig, sampleNonAdditiveMig] }
    let effs := stepOnboardWake sampleWake inp
    onboardImpactRoute 3 0 true false true false = .human ∧
    (effs.all (fun e => !e.isMutation)) = true ∧
    (effs.any (fun e => match e with
      | .askOwner row => row.wellFormed && row.reasonCode == "floor_unrecoverable"
      | _ => false)) = true := by
  decide +kernel

/-- Witness: inline secret in `serviceJson` is refused fail-closed with zero mutations. -/
theorem witness_inline_secret_refused :
    let inp : OnboardInputs := { sampleInputs .live with serviceJson := sampleSecretServiceJson }
    let effs := stepOnboardWake sampleWake inp
    (effs.all (fun e => !e.isMutation)) = true ∧
    (effs.any (fun e => match e with | .refuse _ => true | _ => false)) = true := by
  decide +kernel

/-- Witness: duplicate open `floor_credential` ask in `existingAsks` is deduplicated to `[]`. -/
theorem witness_provisioning_ask_dedup :
    let tkey := provisioningThreadKey sampleAskCtx.projectId sampleWake.projectSlug sampleWake.wakeId
    let inp : OnboardInputs :=
      { sampleInputs .live with
        requiresProvisioning := true
        existingAsks := [{ askId := "a1", threadKey := tkey, status := .open }] }
    stepOnboardWake sampleWake inp = [] := by
  decide

end LungSpec.StewardOnboardWake
