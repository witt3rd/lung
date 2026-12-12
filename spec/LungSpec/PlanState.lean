module

/-! # LungSpec.PlanState: the plan layer's typed state machine (decision 0080, `docs/studies/state-db/schema.md` §1 & §3), **unwired**

Pure specification of the plan layer: `Goal`, `Initiative`, `Item`, `ItemDep`, `Ask`, `StewardCursor`, and `PlanState`;
legal transitions of initiatives, asks, and item dependencies as a total `step` function with typed `Refusal`s;
and proved invariants with non-vacuity witnesses. Nothing imports it; no `impl/` binds it; no SQL here.
Generic: no project, host, person, or vendor is named. -/
@[expose] public section

namespace LungSpec.PlanState

/-! ## Records (schema.md §1 & §3) -/

/-- Owner-set objective with priority and optional numeric target. -/
structure Goal where
  goalId : String
  projectId : String
  slug : String
  title : String
  metric : String
  target : Option Nat
  priority : Nat
  horizon : String
  deriving DecidableEq, Repr

/-- Closed lifecycle of an initiative. -/
inductive InitiativeStatus where
  | proposed | active | waitingDecision | blocked | paused | completed | abandoned
  deriving DecidableEq, Repr

def InitiativeStatus.isTerminal : InitiativeStatus → Bool
  | .completed | .abandoned => true
  | _ => false

/-- Typed next action of an initiative. -/
inductive NextStep where
  | planItems | dispatchReady | waitForAsk | waitForUpstream | verifyOutcome | close | none
  deriving DecidableEq, Repr

/-- Typed blocker kind for an initiative. -/
inductive WaitingOnKind where
  | none | ask | upstreamProject | itemBlock | capacity | hold
  deriving DecidableEq, Repr

/-- Kind of independent progress evidence. -/
inductive EvidenceKind where
  | commit | outcome | metric | release
  deriving DecidableEq, Repr

/-- Verified pointer to independent progress evidence. -/
structure Evidence where
  kind : EvidenceKind
  ref : String
  «at» : Nat
  summary : String
  deriving DecidableEq, Repr

/-- Coherent thread of work pursuing a goal. -/
structure Initiative where
  initiativeId : String
  projectId : String
  goalId : String
  slug : String
  title : String
  status : InitiativeStatus
  nextStep : NextStep
  waitingOnKind : WaitingOnKind
  waitingOnRef : String
  waitingAskId : Option String
  evidence : List Evidence
  priority : Nat
  version : Nat
  deriving DecidableEq, Repr

/-- Closed lifecycle of a work item. -/
inductive ItemStatus where
  | draft | ready | queued | claimed | landed | blocked | cancelled
  deriving DecidableEq, Repr

def ItemStatus.isTerminal : ItemStatus → Bool
  | .landed | .cancelled => true
  | _ => false

/-- Single-outcome unit of work factored from an initiative. -/
structure Item where
  itemId : String
  projectId : String
  initiativeId : Option String
  slug : String
  title : String
  status : ItemStatus
  files : List String
  priority : Nat
  version : Nat
  deriving DecidableEq, Repr

/-- Directed dependency edge: `itemId` depends on `dependsOnItemId`. -/
structure ItemDep where
  itemId : String
  dependsOnItemId : String
  deriving DecidableEq, Repr

/-- Lifecycle status of an ask. -/
inductive AskStatus where
  | open | answered | changed | withdrawn
  deriving DecidableEq, Repr

/-- Execution stage of an action-gating ask. -/
inductive AskStage where
  | proposed | authorized | executed | verified
  deriving DecidableEq, Repr

/-- Default on silence: never approval. -/
inductive SilenceDefault where
  | wait | declineAndPark
  deriving DecidableEq, Repr

/-- Recorded answer to an ask. -/
structure AskAnswer where
  answerId : String
  choice : String
  supersedesAnswerId : Option String
  answeredAt : Nat
  deriving DecidableEq, Repr

/-- Human-in-the-loop ask record. -/
structure Ask where
  askId : String
  projectId : String
  question : String
  status : AskStatus
  stage : AskStage
  silenceDefault : SilenceDefault
  floored : Bool
  currentAnswer : Option AskAnswer
  answers : List AskAnswer
  version : Nat
  deriving DecidableEq, Repr

/-- Steward's persisted read/report cursor per project and identity. -/
structure StewardCursor where
  projectId : String
  stewardIdentityId : String
  lastSeenOutcomeAt : Nat
  lastSeenOutcomeMsgId : Nat
  lastSeenAskAt : Nat
  lastReportedAt : Nat
  lastReportedStatus : String
  deriving DecidableEq, Repr

/-- Whole plan-layer state. -/
structure PlanState where
  goals : List Goal
  initiatives : List Initiative
  items : List Item
  itemDeps : List ItemDep
  asks : List Ask
  cursors : List StewardCursor
  deriving DecidableEq, Repr

/-! ## Dependency reachability and acyclicity -/

/-- Non-empty directed path in `deps` from `a` to `b`. -/
inductive Path (deps : List ItemDep) : String → String → Prop where
  | single {d : ItemDep} (hd : d ∈ deps) : Path deps d.itemId d.dependsOnItemId
  | step {d : ItemDep} {c : String} (hd : d ∈ deps) (rest : Path deps d.dependsOnItemId c) : Path deps d.itemId c

def Acyclic (deps : List ItemDep) : Prop := ∀ x, ¬ Path deps x x

def frontier (deps : List ItemDep) (r : List String) : List ItemDep :=
  deps.filter fun d => decide (d.itemId ∈ r) && !decide (d.dependsOnItemId ∈ r)

def stepReach (deps : List ItemDep) (r : List String) : List String :=
  r ++ (frontier deps r).map (·.dependsOnItemId)

def reachLoop : Nat → List ItemDep → List String → List String
  | 0, _, r => r
  | k + 1, deps, r => reachLoop k deps (stepReach deps r)

def canReach (deps : List ItemDep) (a b : String) : Bool :=
  let init := (deps.filter fun d => d.itemId == a).map (·.dependsOnItemId)
  decide (b ∈ reachLoop deps.length deps init)

/-! ## Commands, typed refusals, and total `step` -/

/-- Typed refusals for illegal plan transitions. -/
inductive Refusal where
  | initiativeNotFound (id : String)
  | askNotFound (id : String)
  | itemNotFound (id : String)
  | goalNotFound (id projectId : String)
  | invalidStatus (id : String)
  | emptyNextStep
  | emptyBlockerKind
  | emptyEvidence
  | openChildItems (id : String)
  | openWaitingAsk (id askId : String)
  | missingWaitingAsk (id : String)
  | askNotOpen (id : String)
  | askStillOpen (id : String)
  | invalidAnswerChain (id : String)
  | silenceNeverApproves (id : String)
  | selfDependency (id : String)
  | duplicateDep (dep : ItemDep)
  | depNotFound (dep : ItemDep)
  | projectMismatch (a b : String)
  | depCycle (dep : ItemDep)
  deriving DecidableEq, Repr

/-- Legal commands on the plan layer. -/
inductive PlanCmd where
  | activateInitiative (initiativeId : String) (nextStep : NextStep)
  | waitForAsk (initiativeId askId : String)
  | resumeFromAsk (initiativeId : String)
  | blockInitiative (initiativeId : String) (kind : WaitingOnKind) (ref : String)
  | unblockInitiative (initiativeId : String) (nextStep : NextStep)
  | pauseInitiative (initiativeId : String)
  | unpauseInitiative (initiativeId : String) (nextStep : NextStep)
  | completeInitiative (initiativeId : String) (ev : List Evidence)
  | abandonInitiative (initiativeId : String)
  | answerAsk (askId : String) (ans : AskAnswer)
  | changeAnswer (askId : String) (ans : AskAnswer)
  | withdrawAsk (askId : String)
  | silenceTick (askId : String)
  | addDep (dep : ItemDep)
  | removeDep (dep : ItemDep)
  deriving DecidableEq, Repr

def findGoal (gs : List Goal) (gid pid : String) : Option Goal :=
  gs.find? fun g => g.goalId == gid && g.projectId == pid

def findInit (is : List Initiative) (iid : String) : Option Initiative :=
  is.find? fun i => i.initiativeId == iid

def findAsk (asks : List Ask) (aid : String) : Option Ask :=
  asks.find? fun a => a.askId == aid

def findItem (its : List Item) (itid : String) : Option Item :=
  its.find? fun it => it.itemId == itid

def replaceInit (is : List Initiative) (iid : String) (f : Initiative → Initiative) : List Initiative :=
  match is with
  | [] => []
  | i :: rest => if i.initiativeId == iid then f i :: rest else i :: replaceInit rest iid f

def replaceAsk (asks : List Ask) (aid : String) (f : Ask → Ask) : List Ask :=
  match asks with
  | [] => []
  | a :: rest => if a.askId == aid then f a :: rest else a :: replaceAsk rest aid f

def initiativeAskOk (asks : List Ask) (i : Initiative) : Bool :=
  match i.waitingAskId with
  | none => true
  | some aid => match findAsk asks aid with
    | some a => a.status != .open
    | none => false

/-- Pure total state transition function with typed refusals. -/
def step (s : PlanState) : PlanCmd → Except Refusal PlanState
  | .activateInitiative iid ns =>
    match findInit s.initiatives iid with
    | none => .error (.initiativeNotFound iid)
    | some i =>
      if i.status != .proposed then .error (.invalidStatus iid)
      else if ns == .none then .error .emptyNextStep
      else match findGoal s.goals i.goalId i.projectId with
        | none => .error (.goalNotFound i.goalId i.projectId)
        | some _ => .ok { s with initiatives := replaceInit s.initiatives iid fun x =>
            { x with status := .active, nextStep := ns, waitingOnKind := .none, waitingOnRef := "", waitingAskId := none, version := x.version + 1 } }
  | .waitForAsk iid aid =>
    match findInit s.initiatives iid with
    | none => .error (.initiativeNotFound iid)
    | some i =>
      if i.status != .active then .error (.invalidStatus iid)
      else match findAsk s.asks aid with
        | none => .error (.askNotFound aid)
        | some a =>
          if a.projectId != i.projectId then .error (.projectMismatch i.projectId a.projectId)
          else if a.status != .open then .error (.askNotOpen aid)
          else .ok { s with initiatives := replaceInit s.initiatives iid fun x =>
            { x with status := .waitingDecision, nextStep := .waitForAsk, waitingOnKind := .ask, waitingOnRef := aid, waitingAskId := some aid, version := x.version + 1 } }
  | .resumeFromAsk iid =>
    match findInit s.initiatives iid with
    | none => .error (.initiativeNotFound iid)
    | some i =>
      if i.status != .waitingDecision then .error (.invalidStatus iid)
      else match i.waitingAskId with
        | none => .error (.missingWaitingAsk iid)
        | some aid => match findAsk s.asks aid with
          | none => .error (.askNotFound aid)
          | some a =>
            if a.status == .open then .error (.askStillOpen aid)
            else .ok { s with initiatives := replaceInit s.initiatives iid fun x =>
              { x with status := .active, nextStep := .dispatchReady, waitingOnKind := .none, waitingOnRef := "", waitingAskId := none, version := x.version + 1 } }
  | .blockInitiative iid kind ref =>
    match findInit s.initiatives iid with
    | none => .error (.initiativeNotFound iid)
    | some i =>
      if i.status != .active then .error (.invalidStatus iid)
      else if kind == .none then .error .emptyBlockerKind
      else .ok { s with initiatives := replaceInit s.initiatives iid fun x =>
        { x with status := .blocked, waitingOnKind := kind, waitingOnRef := ref, version := x.version + 1 } }
  | .unblockInitiative iid ns =>
    match findInit s.initiatives iid with
    | none => .error (.initiativeNotFound iid)
    | some i =>
      if i.status != .blocked then .error (.invalidStatus iid)
      else if ns == .none then .error .emptyNextStep
      else .ok { s with initiatives := replaceInit s.initiatives iid fun x =>
        { x with status := .active, nextStep := ns, waitingOnKind := .none, waitingOnRef := "", version := x.version + 1 } }
  | .pauseInitiative iid =>
    match findInit s.initiatives iid with
    | none => .error (.initiativeNotFound iid)
    | some i =>
      if i.status != .active && i.status != .blocked then .error (.invalidStatus iid)
      else .ok { s with initiatives := replaceInit s.initiatives iid fun x =>
        { x with status := .paused, version := x.version + 1 } }
  | .unpauseInitiative iid ns =>
    match findInit s.initiatives iid with
    | none => .error (.initiativeNotFound iid)
    | some i =>
      if i.status != .paused then .error (.invalidStatus iid)
      else if ns == .none then .error .emptyNextStep
      else .ok { s with initiatives := replaceInit s.initiatives iid fun x =>
        { x with status := .active, nextStep := ns, version := x.version + 1 } }
  | .completeInitiative iid ev =>
    match findInit s.initiatives iid with
    | none => .error (.initiativeNotFound iid)
    | some i =>
      if i.status != .active then .error (.invalidStatus iid)
      else if ev.isEmpty then .error .emptyEvidence
      else if !(s.items.all fun it => it.initiativeId != some iid || it.status.isTerminal) then .error (.openChildItems iid)
      else
        if !initiativeAskOk s.asks i then .error (.openWaitingAsk iid (i.waitingAskId.getD ""))
        else .ok { s with initiatives := replaceInit s.initiatives iid fun x =>
          { x with status := .completed, nextStep := .none, waitingOnKind := .none, waitingOnRef := "", waitingAskId := none,
                   evidence := x.evidence ++ ev, version := x.version + 1 } }
  | .abandonInitiative iid =>
    match findInit s.initiatives iid with
    | none => .error (.initiativeNotFound iid)
    | some i =>
      if i.status.isTerminal then .error (.invalidStatus iid)
      else .ok { s with initiatives := replaceInit s.initiatives iid fun x =>
        { x with status := .abandoned, nextStep := .none, waitingOnKind := .none, waitingOnRef := "", waitingAskId := none, version := x.version + 1 } }
  | .answerAsk aid ans =>
    match findAsk s.asks aid with
    | none => .error (.askNotFound aid)
    | some a =>
      if a.status != .open then .error (.askNotOpen aid)
      else if ans.supersedesAnswerId.isSome then .error (.invalidAnswerChain aid)
      else .ok { s with asks := replaceAsk s.asks aid fun x =>
        { x with status := .answered, currentAnswer := some ans, answers := x.answers ++ [ans], version := x.version + 1 } }
  | .changeAnswer aid ans =>
    match findAsk s.asks aid with
    | none => .error (.askNotFound aid)
    | some a =>
      if a.status != .answered && a.status != .changed then .error (.invalidStatus aid)
      else match a.currentAnswer with
        | none => .error (.invalidAnswerChain aid)
        | some prev =>
          if ans.supersedesAnswerId != some prev.answerId then .error (.invalidAnswerChain aid)
          else .ok { s with asks := replaceAsk s.asks aid fun x =>
            { x with status := .changed, currentAnswer := some ans, answers := x.answers ++ [ans], version := x.version + 1 } }
  | .withdrawAsk aid =>
    match findAsk s.asks aid with
    | none => .error (.askNotFound aid)
    | some a =>
      if a.status == .withdrawn then .error (.invalidStatus aid)
      else .ok { s with asks := replaceAsk s.asks aid fun x =>
        { x with status := .withdrawn, version := x.version + 1 } }
  | .silenceTick aid => .error (.silenceNeverApproves aid)
  | .addDep dep =>
    if dep.itemId == dep.dependsOnItemId then .error (.selfDependency dep.itemId)
    else if decide (dep ∈ s.itemDeps) then .error (.duplicateDep dep)
    else match findItem s.items dep.itemId, findItem s.items dep.dependsOnItemId with
      | none, _ => .error (.itemNotFound dep.itemId)
      | _, none => .error (.itemNotFound dep.dependsOnItemId)
      | some it1, some it2 =>
        if it1.projectId != it2.projectId then .error (.projectMismatch it1.projectId it2.projectId)
        else if canReach s.itemDeps dep.dependsOnItemId dep.itemId then .error (.depCycle dep)
        else .ok { s with itemDeps := dep :: s.itemDeps }
  | .removeDep dep =>
    if decide (dep ∈ s.itemDeps) then .ok { s with itemDeps := s.itemDeps.erase dep }
    else .error (.depNotFound dep)

/-- Apply a command, leaving state unchanged on refusal. -/
def apply (s : PlanState) (cmd : PlanCmd) : PlanState :=
  match step s cmd with
  | .ok s' => s'
  | .error _ => s

/-! ## Theorems -/

/-- **Illegal transitions change nothing.** -/
theorem illegal_transition_changes_nothing (s : PlanState) (cmd : PlanCmd) (r : Refusal)
    (h : step s cmd = .error r) : apply s cmd = s := by
  simp [apply, h]

/-- **Silence never approves**: a silence/timeout tick is always refused and leaves the state unchanged. -/
theorem silence_never_approves (s : PlanState) (aid : String) :
    step s (.silenceTick aid) = .error (.silenceNeverApproves aid) ∧ apply s (.silenceTick aid) = s :=
  ⟨rfl, by simp [apply, step]⟩

/-- **An initiative cannot close while an item it owns is open or while it waits on an unanswered ask.** -/
theorem initiative_close_requires_closed_items_and_ask (s : PlanState) (iid : String) (ev : List Evidence) (s' : PlanState)
    (h : step s (.completeInitiative iid ev) = .ok s') :
    ev ≠ [] ∧
    (∀ it ∈ s.items, it.initiativeId = some iid → it.status.isTerminal = true) ∧
    (∀ i, findInit s.initiatives iid = some i → ∀ aid, i.waitingAskId = some aid →
      ∃ a, findAsk s.asks aid = some a ∧ a.status ≠ .open) := by
  unfold step at h
  cases hf : findInit s.initiatives iid with
  | none => simp [hf] at h
  | some i =>
    simp only [hf] at h
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · split at h
          · cases h
          · cases h
            rename_i _ hev hitems hcomp
            refine ⟨by intro hnil; simp [hnil] at hev, ?_, ?_⟩
            · intro it hit hown
              exact (by simpa using hitems : ∀ x ∈ s.items, x.initiativeId = some iid → x.status.isTerminal = true) it hit hown
            · intro i' hi' aid haid
              cases hi'
              have hok : initiativeAskOk s.asks i = true := by simpa using hcomp
              unfold initiativeAskOk at hok
              rw [haid] at hok
              cases ha : findAsk s.asks aid with
              | none => simp [ha] at hok
              | some a =>
                simp only [ha, bne_iff_ne, ne_eq] at hok
                exact ⟨a, rfl, hok⟩

private theorem findAsk_replaceAsk_ne {asks : List Ask} {aid target : String} {f : Ask → Ask}
    (hf : ∀ x, (f x).askId = x.askId) (hne : target ≠ aid) :
    findAsk (replaceAsk asks target f) aid = findAsk asks aid := by
  induction asks with
  | nil => rfl
  | cons a rest ih =>
    unfold replaceAsk
    by_cases ht : (a.askId == target) = true
    · have ha : (a.askId == aid) = false :=
        beq_false_of_ne (fun h => hne ((beq_iff_eq.1 ht).symm.trans h))
      have hfa : ((f a).askId == aid) = false := by
        have ha' : a.askId ≠ aid := by intro h; simp [h] at ha
        simp [hf, ha']
      simp [ht, findAsk, List.find?, hfa, ha]
    · have ht' : (a.askId == target) = false := Bool.eq_false_iff.2 ht
      simp only [ht', Bool.false_eq_true, ite_false]
      unfold findAsk List.find?
      cases ha : (a.askId == aid)
      · exact ih
      · rfl

private theorem findAsk_replaceAsk_eq {asks : List Ask} {aid : String} {f : Ask → Ask} {a : Ask}
    (hf : ∀ x, (f x).askId = x.askId) (hfind : findAsk asks aid = some a) :
    findAsk (replaceAsk asks aid f) aid = some (f a) := by
  induction asks with
  | nil => simp [findAsk, List.find?] at hfind
  | cons x rest ih =>
    unfold findAsk List.find? at hfind
    unfold replaceAsk
    by_cases hx : (x.askId == aid) = true
    · simp only [hx] at hfind
      cases hfind
      simp [findAsk, hf, beq_iff_eq.1 hx]
    · have hx' : (x.askId == aid) = false := Bool.eq_false_iff.2 hx
      simp only [hx'] at hfind
      simp only [hx', Bool.false_eq_true, ite_false, findAsk, List.find?]
      exact ih hfind

private theorem step_non_ask_asks {s : PlanState} {cmd : PlanCmd} {s' : PlanState}
    (h1 : ∀ aid ans, cmd ≠ .answerAsk aid ans)
    (h2 : ∀ aid ans, cmd ≠ .changeAnswer aid ans)
    (h3 : ∀ aid, cmd ≠ .withdrawAsk aid)
    (hstep : step s cmd = .ok s') : s'.asks = s.asks := by
  cases cmd with
  | activateInitiative iid ns =>
    simp only [step] at hstep
    cases hf : findInit s.initiatives iid <;> simp only [hf] at hstep
    · cases hstep
    · split at hstep
      · cases hstep
      · split at hstep
        · cases hstep
        · split at hstep
          · cases hstep
          · cases hstep; rfl
  | waitForAsk iid aid =>
    simp only [step] at hstep
    cases hf : findInit s.initiatives iid <;> simp only [hf] at hstep
    · cases hstep
    · split at hstep
      · cases hstep
      · cases ha : findAsk s.asks aid <;> simp only [ha] at hstep
        · cases hstep
        · split at hstep
          · cases hstep
          · split at hstep
            · cases hstep
            · cases hstep; rfl
  | resumeFromAsk iid =>
    simp only [step] at hstep
    cases hf : findInit s.initiatives iid <;> simp only [hf] at hstep
    · cases hstep
    · split at hstep
      · cases hstep
      · split at hstep
        · cases hstep
        · split at hstep
          · cases hstep
          · split at hstep
            · cases hstep
            · cases hstep; rfl
  | blockInitiative iid kind ref =>
    simp only [step] at hstep
    cases hf : findInit s.initiatives iid <;> simp only [hf] at hstep
    · cases hstep
    · split at hstep
      · cases hstep
      · split at hstep
        · cases hstep
        · cases hstep; rfl
  | unblockInitiative iid ns =>
    simp only [step] at hstep
    cases hf : findInit s.initiatives iid <;> simp only [hf] at hstep
    · cases hstep
    · split at hstep
      · cases hstep
      · split at hstep
        · cases hstep
        · cases hstep; rfl
  | pauseInitiative iid =>
    simp only [step] at hstep
    cases hf : findInit s.initiatives iid <;> simp only [hf] at hstep
    · cases hstep
    · split at hstep
      · cases hstep
      · cases hstep; rfl
  | unpauseInitiative iid ns =>
    simp only [step] at hstep
    cases hf : findInit s.initiatives iid <;> simp only [hf] at hstep
    · cases hstep
    · split at hstep
      · cases hstep
      · split at hstep
        · cases hstep
        · cases hstep; rfl
  | completeInitiative iid ev =>
    simp only [step] at hstep
    cases hf : findInit s.initiatives iid <;> simp only [hf] at hstep
    · cases hstep
    · split at hstep
      · cases hstep
      · split at hstep
        · cases hstep
        · split at hstep
          · cases hstep
          · split at hstep
            · cases hstep
            · cases hstep; rfl
  | abandonInitiative iid =>
    simp only [step] at hstep
    cases hf : findInit s.initiatives iid <;> simp only [hf] at hstep
    · cases hstep
    · split at hstep
      · cases hstep
      · cases hstep; rfl
  | answerAsk aid ans => exact absurd rfl (h1 aid ans)
  | changeAnswer aid ans => exact absurd rfl (h2 aid ans)
  | withdrawAsk aid => exact absurd rfl (h3 aid)
  | silenceTick aid => simp [step] at hstep
  | addDep dep =>
    simp only [step] at hstep
    split at hstep
    · cases hstep
    · split at hstep
      · cases hstep
      · cases h1 : findItem s.items dep.itemId <;> simp only [h1] at hstep
        · cases hstep
        · cases h2 : findItem s.items dep.dependsOnItemId <;> simp only [h2] at hstep
          · cases hstep
          · split at hstep
            · cases hstep
            · split at hstep
              · cases hstep
              · cases hstep; rfl
  | removeDep dep =>
    simp only [step] at hstep
    split at hstep
    · cases hstep; rfl
    · cases hstep

/-- **An ask answered once is not answered differently without a recorded change.** -/
theorem ask_answered_no_silent_change (s : PlanState) (cmd : PlanCmd) (s' : PlanState)
    (aid : String) (a a' : Ask) (prev : AskAnswer)
    (hfind : findAsk s.asks aid = some a)
    (hstat : a.status = .answered ∨ a.status = .changed)
    (hcur : a.currentAnswer = some prev)
    (hstep : step s cmd = .ok s') (hfind' : findAsk s'.asks aid = some a')
    (hdiff : a'.currentAnswer ≠ some prev) :
    ∃ ans, cmd = .changeAnswer aid ans ∧ a'.status = .changed ∧ ans.supersedesAnswerId = some prev.answerId := by
  cases cmd with
  | answerAsk target ans =>
    simp only [step] at hstep
    cases hft : findAsk s.asks target <;> simp only [hft] at hstep
    · cases hstep
    · split at hstep
      · cases hstep
      · split at hstep
        · cases hstep
        · cases hstep
          by_cases hteq : target = aid
          · subst hteq; rw [hfind] at hft; cases hft
            rcases hstat with hs | hs <;> simp_all
          · have h1 := findAsk_replaceAsk_ne (asks := s.asks) (aid := aid) (target := target)
              (f := fun x => { x with status := .answered, currentAnswer := some ans, answers := x.answers ++ [ans], version := x.version + 1 })
              (fun _ => rfl) hteq
            rw [h1, hfind] at hfind'; cases hfind'; exact absurd hcur hdiff
  | changeAnswer target ans =>
    simp only [step] at hstep
    cases hft : findAsk s.asks target <;> simp only [hft] at hstep
    · cases hstep
    · split at hstep
      · cases hstep
      · split at hstep
        · cases hstep
        · split at hstep
          · cases hstep
          · cases hstep
            by_cases hteq : target = aid
            · subst hteq; rw [hfind] at hft; cases hft
              rename_i hsup _ hca
              rw [hcur] at hca; cases hca
              have h1 := findAsk_replaceAsk_eq (asks := s.asks) (aid := target)
                (f := fun x => { x with status := .changed, currentAnswer := some ans, answers := x.answers ++ [ans], version := x.version + 1 })
                (fun _ => rfl) hfind
              rw [h1] at hfind'; cases hfind'
              exact ⟨ans, rfl, rfl, by simpa using hsup⟩
            · have h1 := findAsk_replaceAsk_ne (asks := s.asks) (aid := aid) (target := target)
                (f := fun x => { x with status := .changed, currentAnswer := some ans, answers := x.answers ++ [ans], version := x.version + 1 })
                (fun _ => rfl) hteq
              rw [h1, hfind] at hfind'; cases hfind'; exact absurd hcur hdiff
  | withdrawAsk target =>
    simp only [step] at hstep
    cases hft : findAsk s.asks target <;> simp only [hft] at hstep
    · cases hstep
    · split at hstep
      · cases hstep
      · cases hstep
        by_cases hteq : target = aid
        · subst hteq; rw [hfind] at hft; cases hft
          have h1 := findAsk_replaceAsk_eq (asks := s.asks) (aid := target)
            (f := fun x => { x with status := .withdrawn, version := x.version + 1 })
            (fun _ => rfl) hfind
          rw [h1] at hfind'; cases hfind'; exact absurd hcur hdiff
        · have h1 := findAsk_replaceAsk_ne (asks := s.asks) (aid := aid) (target := target)
            (f := fun x => { x with status := .withdrawn, version := x.version + 1 })
            (fun _ => rfl) hteq
          rw [h1, hfind] at hfind'; cases hfind'; exact absurd hcur hdiff
  | _ =>
    have hasks := step_non_ask_asks (by intro _ _ h; cases h) (by intro _ _ h; cases h) (by intro _ h; cases h) hstep
    rw [hasks, hfind] at hfind'; cases hfind'; exact absurd hcur hdiff

/-! ## Cycle-freedom of `itemDeps` -/

private def unreached (deps : List ItemDep) (r : List String) : List ItemDep :=
  deps.filter fun d => !decide (d.dependsOnItemId ∈ r)

private theorem reachLoop_mono (deps : List ItemDep) : ∀ k r x, x ∈ r → x ∈ reachLoop k deps r := by
  intro k
  induction k with
  | zero => intro r x hx; exact hx
  | succ k ih =>
    intro r x hx
    exact ih (stepReach deps r) x (List.mem_append_left _ hx)

private theorem reachLoop_fixed (deps : List ItemDep) {r : List String} (h : frontier deps r = []) :
    ∀ k, reachLoop k deps r = r := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih => simp [reachLoop, stepReach, h, ih]

private theorem unreached_step_lt (deps : List ItemDep) (r : List String) (h : frontier deps r ≠ []) :
    (unreached deps (stepReach deps r)).length < (unreached deps r).length := by
  have hsub : ∀ x, x ∈ r → x ∈ stepReach deps r := fun x hx => List.mem_append_left _ hx
  have heq : unreached deps (stepReach deps r) =
      (unreached deps r).filter (fun d => !decide (d.dependsOnItemId ∈ stepReach deps r)) := by
    unfold unreached
    rw [List.filter_filter]
    apply List.filter_congr
    intro d _
    by_cases h1 : d.dependsOnItemId ∈ r
    · simp [h1, hsub _ h1]
    · simp [h1]
  rw [heq]
  obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil _ h
  simp only [frontier, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not] at hd
  apply List.length_filter_lt_length_iff_exists.2
  refine ⟨d, List.mem_filter.2 ⟨hd.1, by simp [hd.2.2]⟩, ?_⟩
  have hmem : d.dependsOnItemId ∈ stepReach deps r :=
    List.mem_append_right _ (List.mem_map.2 ⟨d, List.mem_filter.2 ⟨hd.1, by simp [hd.2]⟩, rfl⟩)
  simp [hmem]

private theorem reach_fuel_enough (deps : List ItemDep) : ∀ k r,
    (unreached deps r).length ≤ k → frontier deps (reachLoop k deps r) = [] := by
  intro k
  induction k with
  | zero =>
    intro r h
    have h0 : unreached deps r = [] := List.length_eq_zero_iff.1 (Nat.le_zero.1 h)
    apply List.eq_nil_iff_forall_not_mem.2
    intro d hd
    simp only [frontier, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true', reachLoop] at hd
    have : d ∈ unreached deps r := by
      simp only [unreached, List.mem_filter, Bool.not_eq_true']
      exact ⟨hd.1, hd.2.2⟩
    rw [h0] at this; simp at this
  | succ k ih =>
    intro r h
    by_cases hf : frontier deps r = []
    · rw [reachLoop_fixed deps hf]; exact hf
    · have := unreached_step_lt deps r hf
      exact ih (stepReach deps r) (by omega)

private theorem reachLoop_closed (deps : List ItemDep) (R : List String)
    (hfix : frontier deps R = []) {x y : String} (hx : x ∈ R) (hp : Path deps x y) : y ∈ R := by
  induction hp with
  | @single d hd =>
    by_cases hy : d.dependsOnItemId ∈ R
    · exact hy
    · exfalso
      have hm : d ∈ frontier deps R := List.mem_filter.2 ⟨hd, by simp [hx, hy]⟩
      rw [hfix] at hm; simp at hm
  | @step d c hd _ ih =>
    apply ih
    by_cases hy : d.dependsOnItemId ∈ R
    · exact hy
    · exfalso
      have hm : d ∈ frontier deps R := List.mem_filter.2 ⟨hd, by simp [hx, hy]⟩
      rw [hfix] at hm; simp at hm

theorem canReach_of_path (deps : List ItemDep) {a b : String} (hp : Path deps a b) :
    canReach deps a b = true := by
  unfold canReach
  simp only [decide_eq_true_eq]
  let init := (deps.filter fun d => d.itemId == a).map (·.dependsOnItemId)
  have hle : (unreached deps init).length ≤ deps.length := List.length_filter_le _ _
  have hfix := reach_fuel_enough deps deps.length init hle
  cases hp with
  | single hd =>
    apply reachLoop_mono
    exact List.mem_map.2 ⟨_, List.mem_filter.2 ⟨hd, by simp⟩, rfl⟩
  | step hd rest =>
    have h1 : _ ∈ reachLoop deps.length deps init :=
      reachLoop_mono deps deps.length init _ (List.mem_map.2 ⟨_, List.mem_filter.2 ⟨hd, by simp⟩, rfl⟩)
    exact reachLoop_closed deps _ hfix h1 rest

private theorem path_trans {deps : List ItemDep} {a b c : String}
    (h1 : Path deps a b) (h2 : Path deps b c) : Path deps a c := by
  induction h1 with
  | single hd => exact Path.step hd h2
  | step hd _ ih => exact Path.step hd (ih h2)

private theorem path_cons {deps : List ItemDep} {e : ItemDep} {x y : String}
    (hp : Path (e :: deps) x y) :
    Path deps x y ∨ ((x = e.itemId ∨ Path deps x e.itemId) ∧ (y = e.dependsOnItemId ∨ Path deps e.dependsOnItemId y)) := by
  induction hp with
  | single hd =>
    rcases List.mem_cons.1 hd with rfl | hd
    · exact Or.inr ⟨Or.inl rfl, Or.inl rfl⟩
    · exact Or.inl (Path.single hd)
  | @step d c hd _ ih =>
    rcases List.mem_cons.1 hd with rfl | hd
    · rcases ih with hrest | ⟨_, hc⟩
      · exact Or.inr ⟨Or.inl rfl, Or.inr hrest⟩
      · exact Or.inr ⟨Or.inl rfl, hc⟩
    · rcases ih with hrest | ⟨hm, hc⟩
      · exact Or.inl (Path.step hd hrest)
      · refine Or.inr ⟨Or.inr ?_, hc⟩
        rcases hm with hm | hm
        · rw [← hm]; exact Path.single hd
        · exact Path.step hd hm

theorem acyclic_cons {deps : List ItemDep} {e : ItemDep}
    (ha : Acyclic deps) (hne : e.itemId ≠ e.dependsOnItemId) (hnr : ¬ Path deps e.dependsOnItemId e.itemId) :
    Acyclic (e :: deps) := by
  intro x hpx
  rcases path_cons hpx with h | ⟨hx1, hx2⟩
  · exact ha x h
  · rcases hx1 with rfl | hx1 <;> rcases hx2 with hx2 | hx2
    · exact hne hx2
    · exact hnr hx2
    · rw [hx2] at hx1; exact hnr hx1
    · exact hnr (path_trans hx2 hx1)

private theorem path_erase {deps : List ItemDep} {e : ItemDep} {x y : String}
    (hp : Path (deps.erase e) x y) : Path deps x y := by
  induction hp with
  | single hd => exact Path.single (List.mem_of_mem_erase hd)
  | step hd _ ih => exact Path.step (List.mem_of_mem_erase hd) ih

private theorem step_non_dep_itemDeps {s : PlanState} {cmd : PlanCmd} {s' : PlanState}
    (h1 : ∀ dep, cmd ≠ .addDep dep) (h2 : ∀ dep, cmd ≠ .removeDep dep)
    (hstep : step s cmd = .ok s') : s'.itemDeps = s.itemDeps := by
  cases cmd with
  | activateInitiative iid ns =>
    simp only [step] at hstep
    cases hf : findInit s.initiatives iid <;> simp only [hf] at hstep
    · cases hstep
    · split at hstep
      · cases hstep
      · split at hstep
        · cases hstep
        · split at hstep
          · cases hstep
          · cases hstep; rfl
  | waitForAsk iid aid =>
    simp only [step] at hstep
    cases hf : findInit s.initiatives iid <;> simp only [hf] at hstep
    · cases hstep
    · split at hstep
      · cases hstep
      · cases ha : findAsk s.asks aid <;> simp only [ha] at hstep
        · cases hstep
        · split at hstep
          · cases hstep
          · split at hstep
            · cases hstep
            · cases hstep; rfl
  | resumeFromAsk iid =>
    simp only [step] at hstep
    cases hf : findInit s.initiatives iid <;> simp only [hf] at hstep
    · cases hstep
    · split at hstep
      · cases hstep
      · split at hstep
        · cases hstep
        · split at hstep
          · cases hstep
          · split at hstep
            · cases hstep
            · cases hstep; rfl
  | blockInitiative iid kind ref =>
    simp only [step] at hstep
    cases hf : findInit s.initiatives iid <;> simp only [hf] at hstep
    · cases hstep
    · split at hstep
      · cases hstep
      · split at hstep
        · cases hstep
        · cases hstep; rfl
  | unblockInitiative iid ns =>
    simp only [step] at hstep
    cases hf : findInit s.initiatives iid <;> simp only [hf] at hstep
    · cases hstep
    · split at hstep
      · cases hstep
      · split at hstep
        · cases hstep
        · cases hstep; rfl
  | pauseInitiative iid =>
    simp only [step] at hstep
    cases hf : findInit s.initiatives iid <;> simp only [hf] at hstep
    · cases hstep
    · split at hstep
      · cases hstep
      · cases hstep; rfl
  | unpauseInitiative iid ns =>
    simp only [step] at hstep
    cases hf : findInit s.initiatives iid <;> simp only [hf] at hstep
    · cases hstep
    · split at hstep
      · cases hstep
      · split at hstep
        · cases hstep
        · cases hstep; rfl
  | completeInitiative iid ev =>
    simp only [step] at hstep
    cases hf : findInit s.initiatives iid <;> simp only [hf] at hstep
    · cases hstep
    · split at hstep
      · cases hstep
      · split at hstep
        · cases hstep
        · split at hstep
          · cases hstep
          · split at hstep
            · cases hstep
            · cases hstep; rfl
  | abandonInitiative iid =>
    simp only [step] at hstep
    cases hf : findInit s.initiatives iid <;> simp only [hf] at hstep
    · cases hstep
    · split at hstep
      · cases hstep
      · cases hstep; rfl
  | answerAsk aid ans =>
    simp only [step] at hstep
    cases ha : findAsk s.asks aid <;> simp only [ha] at hstep
    · cases hstep
    · split at hstep
      · cases hstep
      · split at hstep
        · cases hstep
        · cases hstep; rfl
  | changeAnswer aid ans =>
    simp only [step] at hstep
    cases ha : findAsk s.asks aid <;> simp only [ha] at hstep
    · cases hstep
    · split at hstep
      · cases hstep
      · split at hstep
        · cases hstep
        · split at hstep
          · cases hstep
          · cases hstep; rfl
  | withdrawAsk aid =>
    simp only [step] at hstep
    cases ha : findAsk s.asks aid <;> simp only [ha] at hstep
    · cases hstep
    · split at hstep
      · cases hstep
      · cases hstep; rfl
  | silenceTick aid => simp [step] at hstep
  | addDep dep => exact absurd rfl (h1 dep)
  | removeDep dep => exact absurd rfl (h2 dep)

/-- **The dependency relation has no cycle after any legal edit.** -/
theorem acyclic_preserved (s : PlanState) (cmd : PlanCmd) (s' : PlanState)
    (ha : Acyclic s.itemDeps) (hstep : step s cmd = .ok s') : Acyclic s'.itemDeps := by
  cases cmd with
  | addDep dep =>
    simp only [step] at hstep
    split at hstep
    · cases hstep
    · split at hstep
      · cases hstep
      · cases h1 : findItem s.items dep.itemId <;> simp only [h1] at hstep
        · cases hstep
        · cases h2 : findItem s.items dep.dependsOnItemId <;> simp only [h2] at hstep
          · cases hstep
          · split at hstep
            · cases hstep
            · split at hstep
              · cases hstep
              · cases hstep
                rename_i hcr
                apply acyclic_cons ha (by simpa using ‹¬(dep.itemId == dep.dependsOnItemId) = true›)
                intro hp
                have hcr' := canReach_of_path s.itemDeps hp
                simp [hcr'] at hcr
  | removeDep dep =>
    simp only [step] at hstep
    split at hstep
    · cases hstep; intro x hp; exact ha x (path_erase hp)
    · cases hstep
  | _ =>
    have hdeps := step_non_dep_itemDeps (by intro _ h; cases h) (by intro _ h; cases h) hstep
    rw [hdeps]; exact ha

/-- Any sequence of legal `step`s preserves acyclicity. -/
theorem fold_acyclic : ∀ (cmds : List PlanCmd) (s s' : PlanState),
    Acyclic s.itemDeps → cmds.foldlM step s = .ok s' → Acyclic s'.itemDeps
  | [], s, s', ha, h => by simp at h; cases h; exact ha
  | c :: cs, s, s', ha, h => by
    simp only [List.foldlM_cons] at h
    cases hs : step s c with
    | error r => simp [hs, Bind.bind, Except.bind] at h
    | ok s1 =>
      simp only [hs, Bind.bind, Except.bind] at h
      exact fold_acyclic cs s1 s' (acyclic_preserved s c s1 ha hs) h

/-! ## Non-vacuity witnesses -/

def wGoal : Goal := ⟨"g1", "p1", "plan-layer", "Plan layer", "coverage", some 100, 1, "q1"⟩
def wInit : Initiative := ⟨"i1", "p1", "g1", "init-1", "Init 1", .proposed, .planItems, .none, "", none, [], 1, 1⟩
def wItem1 : Item := ⟨"it1", "p1", some "i1", "item-1", "Item 1", .landed, ["a.lean"], 1, 1⟩
def wItem2 : Item := ⟨"it2", "p1", some "i1", "item-2", "Item 2", .ready, ["b.lean"], 2, 1⟩
def wAsk : Ask := ⟨"ask1", "p1", "Approve?", .open, .proposed, .wait, false, none, [], 1⟩
def wAns1 : AskAnswer := ⟨"ans1", "yes", none, 10⟩
def wAns2 : AskAnswer := ⟨"ans2", "no", some "ans1", 20⟩
def wEv : Evidence := ⟨.commit, "abc123", 30, "landed"⟩
def wCursor : StewardCursor := ⟨"p1", "steward-1", 0, 0, 0, 0, "healthy"⟩

def wState : PlanState := ⟨[wGoal], [wInit], [wItem1, wItem2], [⟨"it2", "it1"⟩], [wAsk], [wCursor]⟩

/-- Witness for `illegal_transition_changes_nothing` and `silence_never_approves`. -/
theorem witness_illegal_and_silence :
    step wState (.silenceTick "ask1") = .error (.silenceNeverApproves "ask1") ∧
    apply wState (.silenceTick "ask1") = wState ∧
    step wState (.completeInitiative "i1" [wEv]) = .error (.invalidStatus "i1") ∧
    apply wState (.completeInitiative "i1" [wEv]) = wState :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Witness for `initiative_close_requires_closed_items_and_ask`: refused while `it2` is open, succeeds once `it2` is landed and ask is answered. -/
theorem witness_initiative_close :
    (step { wState with initiatives := [{ wInit with status := .active, waitingAskId := some "ask1" }] }
      (.completeInitiative "i1" [wEv]) = .error (.openChildItems "i1")) ∧
    (∃ s', step { wState with
        initiatives := [{ wInit with status := .active, waitingAskId := some "ask1" }],
        items := [wItem1, { wItem2 with status := .landed }],
        asks := [{ wAsk with status := .answered, currentAnswer := some wAns1, answers := [wAns1] }] }
      (.completeInitiative "i1" [wEv]) = .ok s') :=
  ⟨rfl, ⟨_, rfl⟩⟩

/-- Witness for `ask_answered_no_silent_change`: answering once prevents a second `answerAsk`, while `changeAnswer` with `supersedesAnswerId` succeeds. -/
theorem witness_ask_answered_no_silent_change :
    let s1 := apply wState (.answerAsk "ask1" wAns1)
    step s1 (.answerAsk "ask1" { wAns1 with answerId := "ansX" }) = .error (.askNotOpen "ask1") ∧
    (∃ s2, step s1 (.changeAnswer "ask1" wAns2) = .ok s2 ∧
      (findAsk s2.asks "ask1").map (·.status) = some .changed) :=
  ⟨rfl, ⟨_, rfl, rfl⟩⟩

private theorem path_nil {x y : String} (hp : Path [] x y) : False := by
  cases hp with
  | single hd => exact List.not_mem_nil hd
  | step hd _ => exact List.not_mem_nil hd

/-- Witness for `acyclic_preserved`: adding a cycle-forming edge `it1 -> it2` is refused, while removing `it2 -> it1` succeeds and stays acyclic. -/
theorem witness_acyclic :
    step wState (.addDep ⟨"it1", "it2"⟩) = .error (.depCycle ⟨"it1", "it2"⟩) ∧
    (∃ s', step wState (.removeDep ⟨"it2", "it1"⟩) = .ok s' ∧ s'.itemDeps = []) ∧
    Acyclic ([] : List ItemDep) := by
  refine ⟨rfl, ⟨_, rfl, rfl⟩, ?_⟩
  intro x hp
  exact path_nil hp

end LungSpec.PlanState

end
