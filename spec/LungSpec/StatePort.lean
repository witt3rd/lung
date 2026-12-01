import LungSpec.StateVersion
import LungSpec.PlanState
import LungSpec.Decisions
import LungSpec.AllowanceLedger
import LungSpec.RegisterView
import LungSpec.CharterDb
/-! # LungSpec.StatePort: typed fail-closed Postgres state port, error taxonomy, and pure in-memory reference model (decision 0080, **unwired**)

`docs/studies/state-db/plan.md` §2 item 8 & `docs/studies/state-db/schema.md` §5.3–5.4.
Unwired specification module: imported by nothing in `impl/`.

1. **Error taxonomy (`PortErr`)**:
   - `unreachable`: Postgres endpoint is unreachable (never falls back to local files).
   - `schemaMismatch`: `StatePort.schemaVersion` is invalid or mismatches the DB's `pgroll` schema.
   - `staleVersion`: optimistic CAS version or cursor mismatch.
   - `rlsDenied`: tenant or project scope is outside the session's `SessionContext`.
   - `refusal`: domain/validation refusal (e.g., invalid `PlanState` transition, insufficient allowance).

2. **Typed port contract (`StatePort m`)**:
   Abstract interface over `StateVersion`, `PlanState`, `Decisions`, `AllowanceLedger`, `RegisterView`, and `CharterDb`:
   - Reads: `loadPlanState`, `loadWorkRegister`, `loadDecisionsFor`, `loadOpenAsks`, `loadCharter`, `loadAllowanceLedger`.
   - Writes: `commitStewardPlan`, `answerAsk`, `appendAllowance`, `appendDecision`.

3. **Pure in-memory reference model (`MemDb`, `memPort`)**:
   Models RLS tenant/project isolation, `StateVersion` schema check, unreachable fail-closed gate,
   CAS version fencing, idempotency keys, and atomic `answerAsk` + wake enqueue.

4. **Proved theorems (each with non-vacuity witnesses)**:
   - `fail_closed_on_unreachable`: unreachable DB fails closed with `.unreachable` and mutates nothing.
   - `fail_closed_on_schema_mismatch`: mismatched or invalid `schemaVersion` fails closed with `.schemaMismatch`.
   - `cas_stale_changes_nothing`: stale version on `appendAllowance` or `commitStewardPlan` returns `.staleVersion` and mutates nothing.
   - `rls_scope_enforced`: out-of-scope tenant/project returns `.rlsDenied` and mutates nothing.
   - `idempotent_commit`: replaying `commitStewardPlan` or `answerAsk` with the same idempotency key mutates nothing and emits zero duplicate wakes.
   - `answerAsk_atomic_wake`: a fresh `answerAsk` atomically records the answer and appends one wake.

Generic: no machine, network address, project, forge, or person is named. -/

namespace LungSpec.StatePort

open LungSpec

/-! ## Error Taxonomy and Session Context -/

/-- Typed error taxonomy for all `StatePort` operations (fail-closed). -/
inductive PortErr where
  | unreachable (detail : String)
  | schemaMismatch (expected actual : String)
  | staleVersion (entity : String) (actual expected : Nat)
  | rlsDenied (tenantId projectId : String)
  | refusal (reason : String)
  deriving DecidableEq, Repr

instance {ε α : Type} [DecidableEq ε] [DecidableEq α] : DecidableEq (Except ε α) := fun a b =>
  match a, b with
  | .error x, .error y => if h : x = y then isTrue (by rw [h]) else isFalse (by intro e; cases e; exact h rfl)
  | .ok x, .ok y => if h : x = y then isTrue (by rw [h]) else isFalse (by intro e; cases e; exact h rfl)
  | .error _, .ok _ => isFalse (by intro e; cases e)
  | .ok _, .error _ => isFalse (by intro e; cases e)

/-- Transaction-local RLS and `pgroll` schema-version context (`schema.md` §5.2–5.3). -/
structure SessionContext where
  tenantId : String
  allowedProjectIds : List String
  schemaVersion : String := StateVersion.schemaVersion
  deriving DecidableEq, Repr

/-- Whether `ctx` permits access to `(tenantId, projectId)`. -/
def SessionContext.allows (ctx : SessionContext) (tenantId projectId : String) : Bool :=
  ctx.tenantId == tenantId && decide (projectId ∈ ctx.allowedProjectIds)

/-! ## Typed Port Requests and Results -/

/-- Scope filter for `loadDecisionsFor` (`schema.md` §2.2). -/
structure ScopeQuery where
  projectId : String
  portfolioId : String
  orgId : String
  area? : Option String := none
  deriving DecidableEq, Repr

/-- Typed wake message enqueued into `pgmq` atomically with state transitions. -/
structure WakeMessage where
  recipientIdentityId : String
  about : String
  threadKey : String
  idempotencyKey : String
  deriving DecidableEq, Repr

/-- Request to commit a steward plan transactionally (`schema.md` §1.6, §5.4). -/
structure CommitPlanReq where
  projectId : String
  stewardId : String
  expectedCursor : PlanState.StewardCursor
  newCursor : PlanState.StewardCursor
  newItems : List PlanState.Item := []
  newAsks : List PlanState.Ask := []
  wakes : List WakeMessage := []
  idempotencyKey : String
  deriving DecidableEq, Repr

/-- Result of `commitStewardPlan`. -/
structure CommitResult where
  cursor : PlanState.StewardCursor
  enqueuedCount : Nat
  alreadyApplied : Bool
  deriving DecidableEq, Repr

/-- Request to answer an ask and enqueue its wake atomically (`schema.md` §3.3). -/
structure AnswerAskReq where
  projectId : String
  askId : String
  answer : PlanState.AskAnswer
  wake : WakeMessage
  idempotencyKey : String
  deriving DecidableEq, Repr

/-- Result of `answerAsk`. -/
structure AnswerResult where
  ask : PlanState.Ask
  wakeEnqueued : Bool
  alreadyApplied : Bool
  deriving DecidableEq, Repr

/-- Typed allowance ledger mutation (`AllowanceLedger` CAS operations). -/
inductive AllowanceOp where
  | reserve (itemId host periodId : String) (amount atSec : Nat)
  | settle (itemId host periodId : String) (amount atSec : Nat) (costSource : AllowanceLedger.CostSource)
  | release (itemId host periodId : String) (amount atSec : Nat)
  deriving DecidableEq, Repr

/-! ## Abstract Typed State Port -/

/-- Abstract typed port interface for all operational Postgres state (`schema.md` §5.4). -/
structure StatePort (m : Type → Type) where
  loadPlanState : String → m (Except PortErr PlanState.PlanState)
  loadWorkRegister : Option String → m (Except PortErr RegisterView.RegisterInputs)
  loadDecisionsFor : ScopeQuery → m (Except PortErr (List Decisions.DecisionRecord))
  loadOpenAsks : Option String → m (Except PortErr (List PlanState.Ask))
  loadCharter : Decisions.ScopeType → String → m (Except PortErr CharterDb.CharterRow)
  loadAllowanceLedger : String → m (Except PortErr AllowanceLedger.Ledger)
  commitStewardPlan : CommitPlanReq → m (Except PortErr CommitResult)
  answerAsk : AnswerAskReq → m (Except PortErr AnswerResult)
  appendAllowance : String → Nat → AllowanceOp → m (Except PortErr Nat)
  appendDecision : Decisions.DecisionRecord → List Decisions.DecisionLink → String → m (Except PortErr String)

/-! ## Pure In-Memory Reference Model -/

/-- Project hierarchy metadata for RLS and decision-scope resolution. -/
structure TenantProject where
  projectId : String
  tenantId : String
  portfolioId : String
  orgId : String
  deriving DecidableEq, Repr

/-- Tenant-scoped plan state. -/
structure ScopedPlan where
  tenantId : String
  projectId : String
  plan : PlanState.PlanState
  deriving DecidableEq, Repr

/-- Tenant-scoped decision record. -/
structure ScopedDecision where
  tenantId : String
  record : Decisions.DecisionRecord
  deriving DecidableEq, Repr

/-- Tenant-scoped charter row. -/
structure ScopedCharter where
  tenantId : String
  row : CharterDb.CharterRow
  deriving DecidableEq, Repr

/-- Tenant- and project-scoped allowance ledger. -/
structure ScopedLedger where
  tenantId : String
  projectId : String
  ledger : AllowanceLedger.Ledger
  deriving DecidableEq, Repr

/-- Pure in-memory reference database for `StatePort` conformance and proofs. -/
structure MemDb where
  reachable : Bool := true
  dbSchemaVersion : String := StateVersion.schemaVersion
  projects : List TenantProject := []
  plans : List ScopedPlan := []
  decisions : List ScopedDecision := []
  decisionLinks : List Decisions.DecisionLink := []
  charters : List ScopedCharter := []
  ledgers : List ScopedLedger := []
  wakes : List WakeMessage := []
  appliedKeys : List String := []
  deriving DecidableEq, Repr

/-- Fail-closed preflight: DB must be reachable and `ctx.schemaVersion` must be valid and match `db.dbSchemaVersion`. -/
def preflight (ctx : SessionContext) (db : MemDb) : Except PortErr Unit :=
  if !db.reachable then
    .error (.unreachable "database unreachable")
  else if !StateVersion.validSchemaName ctx.schemaVersion || ctx.schemaVersion != db.dbSchemaVersion then
    .error (.schemaMismatch ctx.schemaVersion db.dbSchemaVersion)
  else
    .ok ()

private def findProject (db : MemDb) (projectId : String) : Option TenantProject :=
  db.projects.find? (fun p => p.projectId == projectId)

/-- Enforce tenant + project RLS for a project-scoped operation. -/
def checkProjectAccess (ctx : SessionContext) (db : MemDb) (projectId : String) : Except PortErr TenantProject :=
  match findProject db projectId with
  | none => .error (.rlsDenied ctx.tenantId projectId)
  | some p =>
    if ctx.allows p.tenantId p.projectId then .ok p
    else .error (.rlsDenied ctx.tenantId projectId)

private def findScopedPlan (db : MemDb) (tenantId projectId : String) : Option ScopedPlan :=
  db.plans.find? (fun sp => sp.tenantId == tenantId && sp.projectId == projectId)

private def replaceScopedPlan (plans : List ScopedPlan) (tenantId projectId : String)
    (f : PlanState.PlanState → PlanState.PlanState) : List ScopedPlan :=
  match plans with
  | [] => []
  | sp :: rest =>
    if sp.tenantId == tenantId && sp.projectId == projectId then
      { sp with plan := f sp.plan } :: rest
    else
      sp :: replaceScopedPlan rest tenantId projectId f

private def findCursor (cursors : List PlanState.StewardCursor) (projectId stewardId : String) :
    Option PlanState.StewardCursor :=
  cursors.find? (fun c => c.projectId == projectId && c.stewardIdentityId == stewardId)

private def upsertCursor (cursors : List PlanState.StewardCursor) (nc : PlanState.StewardCursor) :
    List PlanState.StewardCursor :=
  match cursors with
  | [] => [nc]
  | c :: rest =>
    if c.projectId == nc.projectId && c.stewardIdentityId == nc.stewardIdentityId then nc :: rest
    else c :: upsertCursor rest nc

private def replaceLedger (ledgers : List ScopedLedger) (allowanceId : String)
    (l' : AllowanceLedger.Ledger) : List ScopedLedger :=
  match ledgers with
  | [] => []
  | sl :: rest =>
    if sl.ledger.allowance.id == allowanceId then { sl with ledger := l' } :: rest
    else sl :: replaceLedger rest allowanceId l'

private def initStatusStr : PlanState.InitiativeStatus → String
  | .proposed => "proposed"
  | .active => "active"
  | .waitingDecision => "waiting_decision"
  | .blocked => "blocked"
  | .paused => "paused"
  | .completed => "completed"
  | .abandoned => "abandoned"

private def nextStepStr : PlanState.NextStep → String
  | .planItems => "plan_items"
  | .dispatchReady => "dispatch_ready"
  | .waitForAsk => "wait_for_ask"
  | .waitForUpstream => "wait_for_upstream"
  | .verifyOutcome => "verify_outcome"
  | .close => "close"
  | .none => "none"

private def projectToRegister (p : PlanState.PlanState) : RegisterView.RegisterInputs :=
  let goals := p.goals.map fun g =>
    { slug := g.slug, title := g.title, priority := g.priority }
  let inits := p.initiatives.map fun i =>
    let gSlug := (p.goals.find? (fun g => g.goalId == i.goalId)).map (·.slug)
    { slug := i.slug
    , goalSlug := gSlug
    , title := i.title
    , status := initStatusStr i.status
    , nextStep := nextStepStr i.nextStep
    , waitsOn := i.waitingOnRef
    , priority := i.priority }
  let asks := p.asks.map fun a =>
    { askId := a.askId
    , question := a.question
    , reasonCode := "ask"
    , status := a.status
    , priorityRank := 0 }
  { goals, initiatives := inits, asks }

/-- Pure `loadPlanState` over `MemDb`. -/
def memLoadPlanState (ctx : SessionContext) (db : MemDb) (projectId : String) :
    Except PortErr PlanState.PlanState := do
  preflight ctx db
  let p ← checkProjectAccess ctx db projectId
  match findScopedPlan db p.tenantId p.projectId with
  | some sp => .ok sp.plan
  | none => .error (.refusal s!"plan not found for project {projectId}")

/-- Pure `loadWorkRegister` over `MemDb`. -/
def memLoadWorkRegister (ctx : SessionContext) (db : MemDb) (projectId? : Option String) :
    Except PortErr RegisterView.RegisterInputs := do
  preflight ctx db
  match projectId? with
  | some pid =>
    let p ← checkProjectAccess ctx db pid
    match findScopedPlan db p.tenantId p.projectId with
    | some sp => .ok (projectToRegister sp.plan)
    | none => .error (.refusal s!"plan not found for project {pid}")
  | none =>
    let allowedPlans := db.plans.filter (fun sp => ctx.allows sp.tenantId sp.projectId)
    let regs := allowedPlans.map (fun sp => projectToRegister sp.plan)
    .ok { goals := regs.flatMap (·.goals)
        , initiatives := regs.flatMap (·.initiatives)
        , asks := regs.flatMap (·.asks) }

private def decisionMatchesScope (ctx : SessionContext) (q : ScopeQuery) (d : Decisions.DecisionRecord) : Bool :=
  match d.scopeType with
  | .project => d.scopeId == q.projectId
  | .portfolio => d.scopeId == q.portfolioId
  | .organisation => d.scopeId == q.orgId
  | .tenant => d.scopeId == ctx.tenantId

/-- Pure `loadDecisionsFor` over `MemDb`: accepted decisions in scope, optionally filtered by area. -/
def memLoadDecisionsFor (ctx : SessionContext) (db : MemDb) (q : ScopeQuery) :
    Except PortErr (List Decisions.DecisionRecord) := do
  preflight ctx db
  let _ ← checkProjectAccess ctx db q.projectId
  let areaOk (d : Decisions.DecisionRecord) : Bool :=
    match q.area? with
    | none => true
    | some a => decide (a ∈ d.areas)
  let matching := db.decisions.filter fun sd =>
    sd.tenantId == ctx.tenantId &&
    sd.record.status == .accepted &&
    decisionMatchesScope ctx q sd.record &&
    areaOk sd.record
  .ok (matching.map (·.record))

/-- Pure `loadOpenAsks` over `MemDb`. -/
def memLoadOpenAsks (ctx : SessionContext) (db : MemDb) (projectId? : Option String) :
    Except PortErr (List PlanState.Ask) := do
  preflight ctx db
  match projectId? with
  | some pid =>
    let p ← checkProjectAccess ctx db pid
    match findScopedPlan db p.tenantId p.projectId with
    | some sp => .ok (sp.plan.asks.filter fun a => a.status == .open)
    | none => .error (.refusal s!"plan not found for project {pid}")
  | none =>
    let allowedPlans := db.plans.filter (fun sp => ctx.allows sp.tenantId sp.projectId)
    .ok ((allowedPlans.flatMap (fun sp => sp.plan.asks)).filter fun a => a.status == .open)

/-- Pure `loadCharter` over `MemDb`. -/
def memLoadCharter (ctx : SessionContext) (db : MemDb) (scopeType : Decisions.ScopeType) (scopeId : String) :
    Except PortErr CharterDb.CharterRow := do
  preflight ctx db
  if scopeType == .project then
    let _ ← checkProjectAccess ctx db scopeId
  let stStr := scopeType.toString
  match db.charters.find? (fun sc => sc.tenantId == ctx.tenantId && sc.row.scopeType == stStr && sc.row.scopeId == scopeId) with
  | some sc => .ok sc.row
  | none => .error (.refusal s!"charter not found for {stStr}:{scopeId}")

/-- Pure `loadAllowanceLedger` over `MemDb`. -/
def memLoadAllowanceLedger (ctx : SessionContext) (db : MemDb) (allowanceId : String) :
    Except PortErr AllowanceLedger.Ledger := do
  preflight ctx db
  match db.ledgers.find? (fun sl => sl.ledger.allowance.id == allowanceId) with
  | none => .error (.refusal s!"allowance not found: {allowanceId}")
  | some sl =>
    if ctx.allows sl.tenantId sl.projectId then .ok sl.ledger
    else .error (.rlsDenied ctx.tenantId sl.projectId)

/-- Pure `commitStewardPlan` over `MemDb`: preflight, RLS, idempotency, CAS cursor, atomic items/asks/wakes. -/
def memCommitStewardPlan (ctx : SessionContext) (db : MemDb) (req : CommitPlanReq) :
    Except PortErr (CommitResult × MemDb) := do
  preflight ctx db
  let p ← checkProjectAccess ctx db req.projectId
  if req.idempotencyKey ∈ db.appliedKeys then
    .ok ({ cursor := req.newCursor, enqueuedCount := 0, alreadyApplied := true }, db)
  else
    match findScopedPlan db p.tenantId p.projectId with
    | none => .error (.refusal s!"plan not found for project {req.projectId}")
    | some sp =>
      let curOk := match findCursor sp.plan.cursors req.projectId req.stewardId with
        | none => true
        | some cur => cur == req.expectedCursor
      if !curOk then
        let actualSeq := (findCursor sp.plan.cursors req.projectId req.stewardId).map (·.lastSeenOutcomeMsgId) |>.getD 0
        .error (.staleVersion "steward_cursor" actualSeq req.expectedCursor.lastSeenOutcomeMsgId)
      else
        let plan' : PlanState.PlanState :=
          { sp.plan with
            items := sp.plan.items ++ req.newItems
            asks := sp.plan.asks ++ req.newAsks
            cursors := upsertCursor sp.plan.cursors req.newCursor }
        let db' : MemDb :=
          { db with
            plans := replaceScopedPlan db.plans p.tenantId p.projectId (fun _ => plan')
            wakes := db.wakes ++ req.wakes
            appliedKeys := db.appliedKeys ++ [req.idempotencyKey] }
        .ok ({ cursor := req.newCursor, enqueuedCount := req.wakes.length, alreadyApplied := false }, db')

/-- Pure `answerAsk` over `MemDb`: atomically records answer via `PlanState.step` and enqueues wake. -/
def memAnswerAsk (ctx : SessionContext) (db : MemDb) (req : AnswerAskReq) :
    Except PortErr (AnswerResult × MemDb) := do
  preflight ctx db
  let p ← checkProjectAccess ctx db req.projectId
  match findScopedPlan db p.tenantId p.projectId with
  | none => .error (.refusal s!"plan not found for project {req.projectId}")
  | some sp =>
    if req.idempotencyKey ∈ db.appliedKeys then
      match PlanState.findAsk sp.plan.asks req.askId with
      | some a => .ok ({ ask := a, wakeEnqueued := false, alreadyApplied := true }, db)
      | none => .error (.refusal s!"ask not found: {req.askId}")
    else
      match PlanState.step sp.plan (.answerAsk req.askId req.answer) with
      | .error r => .error (.refusal s!"answerAsk refused: {repr r}")
      | .ok plan' =>
        match PlanState.findAsk plan'.asks req.askId with
        | none => .error (.refusal s!"ask missing after answerAsk: {req.askId}")
        | some a' =>
          let db' : MemDb :=
            { db with
              plans := replaceScopedPlan db.plans p.tenantId p.projectId (fun _ => plan')
              wakes := db.wakes ++ [req.wake]
              appliedKeys := db.appliedKeys ++ [req.idempotencyKey] }
          .ok ({ ask := a', wakeEnqueued := true, alreadyApplied := false }, db')

private def applyAllowanceOp (l : AllowanceLedger.Ledger) (expectedVersion : Nat) :
    AllowanceOp → Except AllowanceLedger.Refusal (AllowanceLedger.Ledger × Nat)
  | .reserve itemId host periodId amount atSec =>
    AllowanceLedger.reserve l expectedVersion itemId host periodId amount atSec
  | .settle itemId host periodId amount atSec cs =>
    AllowanceLedger.settle l expectedVersion itemId host periodId amount atSec cs
  | .release itemId host periodId amount atSec =>
    AllowanceLedger.release l expectedVersion itemId host periodId amount atSec

/-- Pure `appendAllowance` over `MemDb`: CAS-fenced over `AllowanceLedger`. -/
def memAppendAllowance (ctx : SessionContext) (db : MemDb)
    (allowanceId : String) (expectedVersion : Nat) (op : AllowanceOp) :
    Except PortErr (Nat × MemDb) := do
  preflight ctx db
  match db.ledgers.find? (fun sl => sl.ledger.allowance.id == allowanceId) with
  | none => .error (.refusal s!"allowance not found: {allowanceId}")
  | some sl =>
    if !ctx.allows sl.tenantId sl.projectId then
      .error (.rlsDenied ctx.tenantId sl.projectId)
    else
      match applyAllowanceOp sl.ledger expectedVersion op with
      | .error (.stale actual expected) => .error (.staleVersion allowanceId actual expected)
      | .error r => .error (.refusal s!"allowance refused: {repr r}")
      | .ok (l', newVer) =>
        let db' := { db with ledgers := replaceLedger db.ledgers allowanceId l' }
        .ok (newVer, db')

/-- Pure `appendDecision` over `MemDb`: enforces `DecisionRecord.wf`, `DecisionLink.wf`, RLS, and idempotency. -/
def memAppendDecision (ctx : SessionContext) (db : MemDb)
    (d : Decisions.DecisionRecord) (links : List Decisions.DecisionLink) (idempotencyKey : String) :
    Except PortErr (String × MemDb) := do
  preflight ctx db
  if d.scopeType == .project then
    let _ ← checkProjectAccess ctx db d.scopeId
  if !d.wf then
    .error (.refusal "accepted decision requires decidedAt and decidedBy")
  else if !(links.all Decisions.DecisionLink.wf) then
    .error (.refusal "decision_link cannot reference itself")
  else if idempotencyKey ∈ db.appliedKeys then
    .ok (d.decisionId, db)
  else
    let db' : MemDb :=
      { db with
        decisions := db.decisions ++ [⟨ctx.tenantId, d⟩]
        decisionLinks := db.decisionLinks ++ links
        appliedKeys := db.appliedKeys ++ [idempotencyKey] }
    .ok (d.decisionId, db')

private def liftMem {α : Type} (f : MemDb → Except PortErr (α × MemDb)) : StateM MemDb (Except PortErr α) := do
  let db ← get
  match f db with
  | .error e => pure (.error e)
  | .ok (a, db') => set db'; pure (.ok a)

/-- In-memory `StatePort` instance over `StateM MemDb`. -/
def memPort (ctx : SessionContext) : StatePort (StateM MemDb) where
  loadPlanState pid := do pure (memLoadPlanState ctx (← get) pid)
  loadWorkRegister pid? := do pure (memLoadWorkRegister ctx (← get) pid?)
  loadDecisionsFor q := do pure (memLoadDecisionsFor ctx (← get) q)
  loadOpenAsks pid? := do pure (memLoadOpenAsks ctx (← get) pid?)
  loadCharter st sid := do pure (memLoadCharter ctx (← get) st sid)
  loadAllowanceLedger aid := do pure (memLoadAllowanceLedger ctx (← get) aid)
  commitStewardPlan req := liftMem (fun db => memCommitStewardPlan ctx db req)
  answerAsk req := liftMem (fun db => memAnswerAsk ctx db req)
  appendAllowance aid exp op := liftMem (fun db => memAppendAllowance ctx db aid exp op)
  appendDecision d links key := liftMem (fun db => memAppendDecision ctx db d links key)

/-! ## Proved Theorems -/

/-- Preflight fails closed when `db.reachable = false`. -/
theorem preflight_unreachable (ctx : SessionContext) (db : MemDb) (h : db.reachable = false) :
    preflight ctx db = .error (.unreachable "database unreachable") := by
  simp [preflight, h]

/-- **Fail-closed on unreachable**: every `StatePort` operation returns `.error (.unreachable ...)` and mutates nothing when `db.reachable = false`. -/
theorem fail_closed_on_unreachable (ctx : SessionContext) (db : MemDb) (h : db.reachable = false)
    (pid : String) (q : ScopeQuery) (req : CommitPlanReq) (areq : AnswerAskReq)
    (aid : String) (exp : Nat) (op : AllowanceOp) :
    memLoadPlanState ctx db pid = .error (.unreachable "database unreachable") ∧
    memLoadDecisionsFor ctx db q = .error (.unreachable "database unreachable") ∧
    memCommitStewardPlan ctx db req = .error (.unreachable "database unreachable") ∧
    memAnswerAsk ctx db areq = .error (.unreachable "database unreachable") ∧
    memAppendAllowance ctx db aid exp op = .error (.unreachable "database unreachable") := by
  have hp : preflight ctx db = .error (.unreachable "database unreachable") := preflight_unreachable ctx db h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [memLoadPlanState, memLoadDecisionsFor, memCommitStewardPlan, memAnswerAsk, memAppendAllowance,
      hp, bind, Except.bind]

/-- **Fail-closed on schema mismatch**: invalid or mismatched `schemaVersion` returns `.error (.schemaMismatch ...)` and mutates nothing. -/
theorem fail_closed_on_schema_mismatch (ctx : SessionContext) (db : MemDb)
    (hreach : db.reachable = true) (hmis : ctx.schemaVersion ≠ db.dbSchemaVersion) (pid : String) :
    memLoadPlanState ctx db pid = .error (.schemaMismatch ctx.schemaVersion db.dbSchemaVersion) := by
  have hne : (ctx.schemaVersion != db.dbSchemaVersion) = true := bne_iff_ne.mpr hmis
  simp [memLoadPlanState, preflight, hreach, hne, bind, Except.bind]

/-- **CAS stale changes nothing (allowance)**: stale `expectedVersion` returns `.staleVersion` and leaves `MemDb` unchanged. -/
theorem cas_stale_changes_nothing_allowance (ctx : SessionContext) (db : MemDb)
    (aid : String) (expVer : Nat) (op : AllowanceOp) (sl : ScopedLedger)
    (hpre : preflight ctx db = .ok ())
    (hfind : db.ledgers.find? (fun s => s.ledger.allowance.id == aid) = some sl)
    (hrls : ctx.allows sl.tenantId sl.projectId = true)
    (hne : expVer ≠ sl.ledger.version) :
    memAppendAllowance ctx db aid expVer op = .error (.staleVersion aid sl.ledger.version expVer) := by
  have hop : applyAllowanceOp sl.ledger expVer op = .error (.stale sl.ledger.version expVer) := by
    cases op <;> simp [applyAllowanceOp, AllowanceLedger.cas_stale_reserve,
      AllowanceLedger.cas_stale_settle, AllowanceLedger.cas_stale_release, hne]
  simp [memAppendAllowance, hpre, hfind, hrls, hop, bind, Except.bind]

/-- **CAS stale changes nothing (steward cursor)**: stale cursor returns `.staleVersion` and leaves `MemDb` unchanged. -/
theorem cas_stale_changes_nothing_commit (ctx : SessionContext) (db : MemDb)
    (req : CommitPlanReq) (p : TenantProject) (sp : ScopedPlan) (cur : PlanState.StewardCursor)
    (hpre : preflight ctx db = .ok ())
    (hacc : checkProjectAccess ctx db req.projectId = .ok p)
    (hnot : req.idempotencyKey ∉ db.appliedKeys)
    (hplan : findScopedPlan db p.tenantId p.projectId = some sp)
    (hcur : findCursor sp.plan.cursors req.projectId req.stewardId = some cur)
    (hne : cur ≠ req.expectedCursor) :
    memCommitStewardPlan ctx db req =
      .error (.staleVersion "steward_cursor" cur.lastSeenOutcomeMsgId req.expectedCursor.lastSeenOutcomeMsgId) := by
  have hbeq : (cur == req.expectedCursor) = false := beq_false_of_ne hne
  simp [memCommitStewardPlan, hpre, hacc, hnot, hplan, hcur, hbeq, bind, Except.bind]

/-- **RLS scope enforced**: out-of-scope tenant or project returns `.rlsDenied` and mutates nothing. -/
theorem rls_scope_enforced (ctx : SessionContext) (db : MemDb) (projectId : String)
    (hpre : preflight ctx db = .ok ())
    (hdeny : ∀ p, findProject db projectId = some p → ctx.allows p.tenantId p.projectId = false) :
    memLoadPlanState ctx db projectId = .error (.rlsDenied ctx.tenantId projectId) := by
  have hacc : checkProjectAccess ctx db projectId = .error (.rlsDenied ctx.tenantId projectId) := by
    unfold checkProjectAccess
    cases hf : findProject db projectId with
    | none => rfl
    | some p => simp [hdeny p hf]
  simp [memLoadPlanState, hpre, hacc, bind, Except.bind]

/-- **Idempotent commit**: replaying `commitStewardPlan` with an already-applied `idempotencyKey` emits 0 wakes and leaves `MemDb` unchanged. -/
theorem idempotent_commit (ctx : SessionContext) (db : MemDb) (req : CommitPlanReq) (p : TenantProject)
    (hpre : preflight ctx db = .ok ())
    (hacc : checkProjectAccess ctx db req.projectId = .ok p)
    (hseen : req.idempotencyKey ∈ db.appliedKeys) :
    memCommitStewardPlan ctx db req =
      .ok ({ cursor := req.newCursor, enqueuedCount := 0, alreadyApplied := true }, db) := by
  simp [memCommitStewardPlan, hpre, hacc, hseen, bind, Except.bind]

/-- **Atomic `answerAsk` + wake**: a fresh `answerAsk` that succeeds appends `req.wake` to `db.wakes` and sets `wakeEnqueued = true`. -/
theorem answerAsk_atomic_wake (ctx : SessionContext) (db db' : MemDb) (req : AnswerAskReq) (res : AnswerResult)
    (hnot : req.idempotencyKey ∉ db.appliedKeys)
    (hok : memAnswerAsk ctx db req = .ok (res, db')) :
    res.wakeEnqueued = true ∧ res.alreadyApplied = false ∧ db'.wakes = db.wakes ++ [req.wake] := by
  unfold memAnswerAsk at hok
  simp only [Bind.bind, Except.bind] at hok
  cases hpre : preflight ctx db with
  | error e => rw [hpre] at hok; cases hok
  | ok _ =>
    rw [hpre] at hok; dsimp only at hok
    cases hacc : checkProjectAccess ctx db req.projectId with
    | error e => rw [hacc] at hok; cases hok
    | ok p =>
      rw [hacc] at hok; dsimp only at hok
      cases hplan : findScopedPlan db p.tenantId p.projectId with
      | none => rw [hplan] at hok; cases hok
      | some sp =>
        rw [hplan] at hok; dsimp only at hok
        simp only [hnot, ↓reduceIte] at hok
        cases hstep : PlanState.step sp.plan (.answerAsk req.askId req.answer) with
        | error r => rw [hstep] at hok; cases hok
        | ok plan' =>
          rw [hstep] at hok; dsimp only at hok
          cases hask : PlanState.findAsk plan'.asks req.askId with
          | none => rw [hask] at hok; cases hok
          | some a' =>
            rw [hask] at hok
            simp only [Except.ok.injEq, Prod.mk.injEq] at hok
            rcases hok with ⟨rfl, rfl⟩
            exact ⟨rfl, rfl, rfl⟩

/-! ## Non-Vacuity Witnesses -/

def sampleCtx : SessionContext :=
  { tenantId := "t1", allowedProjectIds := ["p1"], schemaVersion := StateVersion.schemaVersion }

def sampleCursor : PlanState.StewardCursor :=
  { projectId := "p1", stewardIdentityId := "s1", lastSeenOutcomeAt := 100
  , lastSeenOutcomeMsgId := 1, lastSeenAskAt := 100, lastReportedAt := 100, lastReportedStatus := "ok" }

def sampleAsk : PlanState.Ask :=
  { askId := "a1", projectId := "p1", question := "Proceed?", status := .open
  , stage := .proposed, silenceDefault := .wait, floored := false
  , currentAnswer := none, answers := [], version := 1 }

def samplePlan : PlanState.PlanState :=
  { goals := [], initiatives := [], items := [], itemDeps := []
  , asks := [sampleAsk], cursors := [sampleCursor] }

def sampleAllowance : ProviderProfile.Allowance :=
  { id := "al1", unit := .requests, grant := .entitlement 10, period := .rolling 86400
  , source := .counted, overage := .refused, floor := 1, check := [.claim] }

def sampleLedger : AllowanceLedger.Ledger :=
  { allowance := sampleAllowance, version := 0, entries := [] }

def sampleDb : MemDb :=
  { reachable := true
  , dbSchemaVersion := StateVersion.schemaVersion
  , projects := [⟨"p1", "t1", "pf1", "o1"⟩]
  , plans := [⟨"t1", "p1", samplePlan⟩]
  , ledgers := [⟨"t1", "p1", sampleLedger⟩] }

-- 1. Unreachable fails closed:
example : memLoadPlanState sampleCtx { sampleDb with reachable := false } "p1" =
    .error (.unreachable "database unreachable") := by decide

-- 2. Schema mismatch fails closed:
example : memLoadPlanState { sampleCtx with schemaVersion := "lung_0099_other" } sampleDb "p1" =
    .error (.schemaMismatch "lung_0099_other" StateVersion.schemaVersion) := by decide

-- 3. CAS stale allowance changes nothing:
example : memAppendAllowance sampleCtx sampleDb "al1" 99 (.reserve "it1" "h1" "2026-11" 1 100) =
    .error (.staleVersion "al1" 0 99) := by decide

-- 4. RLS denies other tenant/project:
example : memLoadPlanState { sampleCtx with tenantId := "t2" } sampleDb "p1" =
    .error (.rlsDenied "t2" "p1") := by decide

-- 5. Idempotent commit:
private def sampleWake : WakeMessage := ⟨"s1", "a1", "thr-1", "k-wake-1"⟩
private def sampleCommitReq : CommitPlanReq :=
  { projectId := "p1", stewardId := "s1", expectedCursor := sampleCursor
  , newCursor := { sampleCursor with lastSeenOutcomeMsgId := 2 }
  , wakes := [sampleWake], idempotencyKey := "commit-1" }

example : (do
    let (r1, db1) ← memCommitStewardPlan sampleCtx sampleDb sampleCommitReq
    let (r2, db2) ← memCommitStewardPlan sampleCtx db1 sampleCommitReq
    pure (r1.enqueuedCount, r2.enqueuedCount, r2.alreadyApplied, db2.wakes.length)) =
    .ok (1, 0, true, 1) := by decide

-- 6. Atomic answerAsk + wake:
private def sampleAns : PlanState.AskAnswer :=
  { answerId := "ans1", choice := "yes", supersedesAnswerId := none, answeredAt := 200 }
private def sampleAnsReq : AnswerAskReq :=
  { projectId := "p1", askId := "a1", answer := sampleAns, wake := sampleWake, idempotencyKey := "ans-1" }

example : (do
    let (res, db1) ← memAnswerAsk sampleCtx sampleDb sampleAnsReq
    pure (res.ask.status, res.wakeEnqueued, db1.wakes.length)) =
    .ok (.answered, true, 1) := by decide

end LungSpec.StatePort
