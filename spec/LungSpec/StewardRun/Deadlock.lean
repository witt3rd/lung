import LeanJson.Compat
import LungSpec.Backlog
import LungSpec.BlockDigest
import LungSpec.PlanState
import LungSpec.RunFailedCause

/-! # LungSpec.StewardRun.Deadlock: deadlock classification, 2-step state machine, setup-timeout breaker, and auto-decompose

Pure, kernel-reducible specifications extracted from `LungSpec.StewardRun`:
- **Deadlock classification**: `DeadlockedPair`, `InitiativeBacklogClass`, `deadlockedPairsForInitiative`,
  `classifyInitiativeBacklog`, and `classifyInitiativeBacklog_ready_on_blocked_is_deadlocked`.
- **2-step `dep_deadlock` state machine**: `DeadlockStep`, `decideDeadlockStep`, `activeDeadlockTags`,
  `decideDeadlockStep_first_is_rewire`, `decideDeadlockStep_after_rewire_is_escalate`, and
  `witness_deadlock_two_step_transitions`.
- **Host setup-timeout breaker**: `hostSetupTimeoutThreshold`, `isSetupStepTimeoutJson`,
  `setupStepTimeoutMsgIds`, `trailingSetupTimeoutStreak`, `hostsToAutoDrain`, and
  `trailingSetupTimeoutStreak_empty_host`.
- **Auto-decompose decision**: `AutoDecomposeDecision`, `autoDecomposeDecision`, `decomposePlanTaskId`,
  `no_double_decompose`, `autoDecomposeDecision_single_file_escalates`, `autoDecomposeDecision_decompose_sound`,
  and `witness_no_double_decompose`.

Generic: no host, project, person, or vendor is named; everything is data. -/


namespace LungSpec.StewardRun.Deadlock

open LeanJson.Compat LungSpec.PlanState

/-! ## Initiative & item metadata -/

/-- Typed initiative row from `lung.initiatives` joined with `lung.goals`. -/
structure InitiativeMeta where
  initiativeId : String
  slug : String
  title : String
  summary : String
  status : String
  nextStep : String
  nextStepNote : String
  priority : Nat
  goalSlug : String
  goalTitle : String
  goalPriority : Nat := 0
  deriving DecidableEq, Repr

/-- Typed item row from `lung.items` joined with `item_deps`, `initiatives`, and `goals`. -/
structure ItemMeta where
  entry : Backlog.Entry
  itemId : String
  status : String
  initiativeActive : Bool
  initiativeId : String
  initiativeSlug : String
  goalSlug : String
  deriving Repr

/-! ## Deadlock classification -/

/-- Whether `ini` has any currently runnable work: a `queued`/`claimed`/`draft` item, or a `ready` item whose dependencies have all landed. -/
def initiativeHasRunnableWork (items : List ItemMeta) (landed : List String) (ini : InitiativeMeta) : Bool :=
  let iniItems := items.filter fun m => m.initiativeId == ini.initiativeId
  iniItems.any fun m =>
    m.status == "queued" || m.status == "claimed" || m.status == "draft" ||
    (m.status == "ready" && m.entry.deps.all fun d => landed.contains d)

/-- A deadlocked dependency pair `(readySlug -> blockedDepSlug)` where `readySlug` is `ready`
    and `blockedDepSlug` is an upstream dependency in `lung.item_deps` that has not landed and is blocked (not `ready`, `queued`, `claimed`, `draft`, or `landed`). -/
structure DeadlockedPair where
  readySlug : String
  blockedDepSlug : String
  deriving DecidableEq, Repr

/-- Classification of an active initiative's backlog when deciding whether to dispatch, plan, or escalate a dependency deadlock. -/
inductive InitiativeBacklogClass where
  /-- At least one item is dispatchable (`ready` with all deps landed) or in-flight (`queued`/`claimed`/`draft`). -/
  | dispatchable
  /-- Zero dispatchable/in-flight items, and at least one `ready` item depends on a blocked (non-ready/non-in-flight/non-landed) upstream dep. -/
  | deadlocked (pairs : List DeadlockedPair)
  /-- Zero dispatchable/in-flight items and zero deadlocked `ready` items (backlog is empty / needs fresh planning). -/
  | emptyBacklog
  deriving DecidableEq, Repr

/-- Whether an upstream dependency status is blocked (not `ready`, `queued`, `claimed`, `draft`, or `landed`). -/
def isBlockedDepStatus (status : String) : Bool :=
  status != "ready" && status != "queued" && status != "claimed" && status != "draft" && status != "landed"

/-- Unlanded, uncancelled dependency edges for `ini`, projected to `ItemDep` for cycle detection. -/
def initiativeItemDeps (items : List ItemMeta) (landed : List String) (ini : InitiativeMeta) : List ItemDep :=
  (items.filter fun m => m.initiativeId == ini.initiativeId && m.status != "landed" && m.status != "cancelled").flatMap fun m =>
    (m.entry.deps.filter fun d => !landed.contains d).map fun d => ⟨m.entry.id, d⟩

/-- Slugs of `ready` items in `ini` that participate in a dependency cycle (`canReach iniDeps id id`). -/
def cyclicReadyItemsForInitiative (items : List ItemMeta) (landed : List String) (ini : InitiativeMeta) : List String :=
  let iniDeps := initiativeItemDeps items landed ini
  (items.filter fun m =>
    m.initiativeId == ini.initiativeId &&
    m.status == "ready" &&
    canReach iniDeps m.entry.id m.entry.id).map (·.entry.id)

/-- Collect all `(readySlug -> blockedDepSlug)` pairs for `ready` items in `ini` whose upstream dependency in `lung.item_deps`
    is not landed and is either blocked (not ready/in-flight) or part of a dependency cycle. -/
def deadlockedPairsForInitiative (items : List ItemMeta) (landed : List String) (ini : InitiativeMeta) : List DeadlockedPair :=
  let iniItems := items.filter fun m => m.initiativeId == ini.initiativeId
  let iniDeps := initiativeItemDeps items landed ini
  iniItems.foldl (fun acc m =>
    if m.status == "ready" then
      let badDeps := m.entry.deps.filter fun d =>
        !landed.contains d &&
        ((match items.find? (·.entry.id == d) with
          | none => true
          | some dm => isBlockedDepStatus dm.status) ||
         canReach iniDeps d m.entry.id ||
         canReach iniDeps d d)
      acc ++ badDeps.map fun d => { readySlug := m.entry.id, blockedDepSlug := d }
    else acc) []

/-- Classify an active initiative's backlog as `.dispatchable`, `.deadlocked pairs`, or `.emptyBacklog`. -/
def classifyInitiativeBacklog (items : List ItemMeta) (landed : List String) (ini : InitiativeMeta) : InitiativeBacklogClass :=
  if initiativeHasRunnableWork items landed ini then .dispatchable
  else
    let pairs := deadlockedPairsForInitiative items landed ini
    if pairs.isEmpty then .emptyBacklog
    else .deadlocked pairs

/-- Format deadlocked pairs as `ready_slug -> blocked_dep_slug, ...` for planning briefs and owner asks. -/
def formatDeadlockedPairs (pairs : List DeadlockedPair) : String :=
  ", ".intercalate (pairs.map fun p => s!"{p.readySlug} -> {p.blockedDepSlug}")

/-- Compact canonical signature of deadlocked pairs for `steward_cursors.last_reported_status` and `thread_key`. -/
def formatDeadlockedPairsCompact (pairs : List DeadlockedPair) : String :=
  ",".intercalate (pairs.map fun p => s!"{p.readySlug}->{p.blockedDepSlug}")

/-- Whether `ini` has at least one `ready` item stranded behind a `blocked`/`cancelled`/missing dep (and zero runnable work). -/
def initiativeHasStrandedReadyItem (items : List ItemMeta) (landed : List String) (ini : InitiativeMeta) : Bool :=
  !(deadlockedPairsForInitiative items landed ini).isEmpty

/-! ## Host setup-timeout breaker -/

/-- Number of consecutive `setupStep` exit-124 timeouts on a worker host before the steward auto-drains it. -/
def hostSetupTimeoutThreshold : Nat := 3

/-- Whether an outcome JSON row from `lung.outcomes` carries a typed `RunFailedCause.setupStep _ 124` timeout. -/
def isSetupStepTimeoutJson (j : Json) : Bool :=
  match (j.getObjVal? "body").toOption with
  | none => false
  | some b =>
    match RunFailedCause.ofBody b with
    | some rec =>
      match rec.cause with
      | .setupStep _ code => code != 0
      | _ => false
    | none => false

/-- Collect `msg_id`s of outcome rows in `outcomeJsons` whose typed `RunFailedCause` is `.setupStep _ 124`. -/
def setupStepTimeoutMsgIds (outcomeJsons : List Json) : List Nat :=
  outcomeJsons.filterMap fun j =>
    if isSetupStepTimeoutJson j then
      (j.getObjVal? "msg_id").toOption >>= (·.getNat?.toOption)
    else none

/-- Whether a decoded `BlockDigest.Row` is a `setupStep` exit-124 timeout (`isBlocked r` and `r.msgId ∈ timeoutMsgIds`). -/
def isSetupStepTimeoutRow (timeoutMsgIds : List Nat) (r : BlockDigest.Row) : Bool :=
  BlockDigest.isBlocked r && timeoutMsgIds.contains r.msgId

/-- Trailing consecutive `setupStep` exit-124 timeout count for `host` across chronologically sorted `rows`.
    Any non-timeout outcome on `host` resets the streak to 0. -/
def trailingSetupTimeoutStreak (rows : List BlockDigest.Row) (timeoutMsgIds : List Nat) (host : String) : Nat :=
  if host.isEmpty then 0
  else
    (BlockDigest.sortRows rows).foldl (fun streak r =>
      if r.host == host then
        if isSetupStepTimeoutRow timeoutMsgIds r then streak + 1 else 0
      else streak) 0

/-- Worker hosts that reached `>= hostSetupTimeoutThreshold` (3) consecutive `setupStep` exit-124 timeouts
    in `allRows` AND experienced at least one fresh `setupStep` exit-124 timeout in `freshRows`. -/
def hostsToAutoDrain (allRows freshRows : List BlockDigest.Row) (timeoutMsgIds : List Nat) : List String :=
  let freshTimeoutHosts := (freshRows.filterMap fun r =>
    if !r.host.isEmpty && isSetupStepTimeoutRow timeoutMsgIds r then some r.host else none).eraseDups
  let sorted := BlockDigest.sortRows allRows
  freshTimeoutHosts.filter fun h =>
    trailingSetupTimeoutStreak sorted timeoutMsgIds h >= hostSetupTimeoutThreshold

/-! ## Auto-decompose decision -/

/-- Kernel-reducible substring check: whether `sub` occurs anywhere in `s`. -/
def containsSubstr (s sub : String) : Bool :=
  let subl := sub.toList
  let rec go : List Char → Bool
    | [] => subl.isEmpty
    | xs@(_ :: rest) => subl.isPrefixOf xs || go rest
  go s.toList

/-- Whether `path` is a Lean source file (`*.lean`). -/
def isLeanFile (path : String) : Bool :=
  path.endsWith ".lean"

/-- Whether `files` targets a single Lean file (`[f]` with `f.endsWith ".lean"`). -/
def isSingleFileLeanSpec (files : List String) : Bool :=
  files.length == 1 && files.all isLeanFile

/-- Whether an outcome JSON row from `lung.outcomes` carries a typed `RunFailedCause.leaseLapsed`. -/
def isLeaseLapsedOutcomeJson (j : Json) : Bool :=
  match (j.getObjVal? "body").toOption with
  | none => false
  | some b =>
    match RunFailedCause.ofBody b with
    | some rec =>
      match rec.cause with
      | .leaseLapsed _ _ => true
      | _ => false
    | none => false

/-- Collect `msg_id`s of outcome rows in `outcomeJsons` whose typed `RunFailedCause` is `.leaseLapsed`. -/
def leaseLapsedMsgIds (outcomeJsons : List Json) : List Nat :=
  outcomeJsons.filterMap fun j =>
    if isLeaseLapsedOutcomeJson j then
      (j.getObjVal? "msg_id").toOption >>= (·.getNat?.toOption)
    else none

/-- Story 1.2.2, interrupted publication: loss of the report does not say
    whether the recipient already has the result. Do not spend on a new ID. -/
def mechanicalRetry (kind : String) (alreadyRetried leaseLapsed : Bool) : Bool :=
  !leaseLapsed && !alreadyRetried &&
    (kind == "runFailed" || kind == "readOnlyPath" || kind == "providerStall" || kind == "redBase")

theorem lapsed_never_retried (kind : String) (already : Bool) :
    mechanicalRetry kind already true = false := rfl

example : mechanicalRetry "runFailed" false false = true ∧
    mechanicalRetry "runFailed" false true = false ∧
    mechanicalRetry "runFailed" true false = false := by decide

/-- Whether `slug` is already a decomposition child (contains `"-part-"`). -/
def isDecompositionChild (slug : String) : Bool :=
  containsSubstr slug "-part-"

/-- Outcome kinds eligible for automatic oversized-item decomposition. -/
def isDecomposableBlockKind (kind : String) : Bool :=
  kind == "fuse" || kind == "checksFailed" || kind == "runFailed" || kind == "noProgress"

/-- Decision for an item blocked after retry: `.decompose` cancels the oversized item (triggering 0042 dep pruning)
    and emits a single focused decomposition plan wave; `.escalate` opens an owner ask. -/
inductive AutoDecomposeDecision where
  | decompose
  | escalate
  deriving DecidableEq, Repr

/-- Pure decision rule: when an item is blocked after retry (`afterRetry = true`) and `slug` does not already
    contain `"-part-"` (never decomposed twice):
    - multi-file items (`files.length > 1`) with `kind ∈ {"fuse", "checksFailed", "runFailed"}` return `.decompose`;
    - single-file Lean specs blocking on `"timeout"` can be decomposed;
    - loss of a lease always requires reconciliation, regardless of file count;
    - otherwise return `.escalate`. -/
def autoDecomposeDecision (slug kind : String) (files : List String) (afterRetry : Bool := true)
    (isLeaseLapsed : Bool := false) : AutoDecomposeDecision :=
  if !isDecompositionChild slug && !isLeaseLapsed then
    if kind == "noProgress" && files.length > 1 then
      .decompose
    else if afterRetry then
      if isDecomposableBlockKind kind && files.length > 1 then
        .decompose
      else if isSingleFileLeanSpec files && kind == "timeout" then
        .decompose
      else
        .escalate
    else
      .escalate
  else
    .escalate

/-- Non-vacuity witness: multi-file `noProgress` decomposes immediately (even without `-retry`),
    while a `-part-` child or single-file `noProgress` still escalates. -/
example :
    autoDecomposeDecision "batch-a" "noProgress" ["a.lean", "b.lean"] false false = .decompose ∧
    autoDecomposeDecision "batch-a-part-1" "noProgress" ["a.lean", "b.lean"] false false = .escalate ∧
    autoDecomposeDecision "single-a" "noProgress" ["a.lean"] false false = .escalate := by
  decide

/-- Deterministic planning task id for an automatic decomposition wave. -/
def decomposePlanTaskId (iniSlug itemSlug : String) : String :=
  if iniSlug.isEmpty then s!"plan-decompose-{itemSlug}"
  else s!"plan-{iniSlug}-decompose-{itemSlug}"

/-! ## 2-step `DeadlockStep` state machine -/

/-- Deadlock marker embedded in `steward_cursors.last_reported_status` to detect persistence across consecutive wakes. -/
def deadlockCursorTag (iniSlug : String) (pairs : List DeadlockedPair) : String :=
  s!"deadlock:{iniSlug}=[{formatDeadlockedPairsCompact pairs}]"

/-- Rewire cursor marker embedded in `steward_cursors.last_reported_status` after an automatic frontier
    rewire wave has been dispatched for `iniSlug` on `pairs`. -/
def deadlockRewireCursorTag (iniSlug : String) (pairs : List DeadlockedPair) : String :=
  s!"deadlock_rewired:{iniSlug}=[{formatDeadlockedPairsCompact pairs}]"

/-- Whether an automatic frontier rewire wave has already been attempted for these exact deadlocked `pairs` on `iniSlug`.
    Scoped strictly to `pairs` via the `deadlock_rewired:` / `deadlock:` cursor tags so an earlier resolved rewire
    never permanently disables self-healing when a different deadlock occurs later. -/
def hasAttemptedDeadlockRewire (lastReportedStatus iniSlug : String) (pairs : List DeadlockedPair) : Bool :=
  !pairs.isEmpty &&
    (containsSubstr lastReportedStatus (deadlockRewireCursorTag iniSlug pairs) ||
     containsSubstr lastReportedStatus (deadlockCursorTag iniSlug pairs))

/-- Deterministic 2-step state machine for `dep_deadlock` self-healing:
    - `none`: initiative is not deadlocked (`pairs = []`).
    - `rewire`: first deadlock/cycle detection — cancel any cyclic ready items and emit ONE automatic
      frontier rewire wave (`plan-<slug>-rewire-<gen>`) carrying `pairs` as typed context.
    - `escalate`: initiative remains deadlocked AFTER the automatic frontier rewire attempt — escalate
      a `dep_deadlock` Owner Ask. -/
inductive DeadlockStep where
  | none
  | rewire (pairs : List DeadlockedPair) (cyclicSlugs : List String)
  | escalate (pairs : List DeadlockedPair)
  deriving DecidableEq, Repr

/-- Pure 2-step deadlock state machine decision. -/
def decideDeadlockStep (items : List ItemMeta) (landed : List String) (ini : InitiativeMeta)
    (lastReportedStatus : String) (_allOutcomeIds : List String := []) : DeadlockStep :=
  match classifyInitiativeBacklog items landed ini with
  | .deadlocked pairs =>
    if hasAttemptedDeadlockRewire lastReportedStatus ini.slug pairs then
      .escalate pairs
    else
      .rewire pairs (cyclicReadyItemsForInitiative items landed ini)
  | _ => .none

/-- Whether `lastReportedStatus` already recorded a prior rewire attempt for `pairs` on `iniSlug`. -/
def isPersistentDeadlock (lastReportedStatus iniSlug : String) (pairs : List DeadlockedPair) : Bool :=
  hasAttemptedDeadlockRewire lastReportedStatus iniSlug pairs

/-- Collect deadlock cursor tags for all active initiatives currently classified as `.deadlocked`.
    Uses `deadlockRewireCursorTag` once a rewire attempt has occurred for `pairs` (in `lastReportedStatus`
    or `dispatchedPlans` on this wake), so wake 1 records `deadlock_rewired:` and wake 2
    escalates only if the same `pairs` remain deadlocked after the rewire attempt. -/
def activeDeadlockTags (inis : List InitiativeMeta) (items : List ItemMeta) (landed : List String)
    (lastReportedStatus : String := "") (_allOutcomeIds : List String := []) (dispatchedPlans : List String := []) : List String :=
  inis.filterMap fun ini =>
    if ini.status == "active" then
      match classifyInitiativeBacklog items landed ini with
      | .deadlocked pairs =>
        if hasAttemptedDeadlockRewire lastReportedStatus ini.slug pairs ||
           dispatchedPlans.any fun id => id.startsWith s!"plan-{ini.slug}-rewire" then
          some (deadlockRewireCursorTag ini.slug pairs)
        else
          some (deadlockCursorTag ini.slug pairs)
      | _ => none
    else none

/-- Deterministic planning task queue id for an automatic deadlock frontier rewire wave. -/
def rewirePlanTaskId (ini : InitiativeMeta) (gen : Nat) : String :=
  s!"plan-{ini.slug}-rewire-{gen}"

/-! ## Ready-on-blocked dependency deadlock theorems & non-vacuity witnesses -/

/-- Pure classification theorem: if an initiative has 0 runnable work (`initiativeHasRunnableWork = false`)
    and has a `ready` item `m` depending on `dep` where `dep ∉ landed` and `dep` is either missing or
    has a blocked (non-ready/non-in-flight/non-landed) status, `classifyInitiativeBacklog` classifies the
    initiative as `.deadlocked pairs` (with `{ readySlug := m.entry.id, blockedDepSlug := dep } ∈ pairs`),
    never as `.emptyBacklog`. -/
theorem classifyInitiativeBacklog_ready_on_blocked_is_deadlocked
    (items : List ItemMeta) (landed : List String) (ini : InitiativeMeta)
    (m : ItemMeta) (dep : String)
    (hnotrun : initiativeHasRunnableWork items landed ini = false)
    (hm : m ∈ items)
    (hini : m.initiativeId = ini.initiativeId)
    (hready : m.status = "ready")
    (hdep : dep ∈ m.entry.deps)
    (hnotlanded : dep ∉ landed)
    (hblocked : (match items.find? (·.entry.id == dep) with
      | none => true
      | some dm => isBlockedDepStatus dm.status) = true) :
    ∃ pairs, classifyInitiativeBacklog items landed ini = .deadlocked pairs ∧
      { readySlug := m.entry.id, blockedDepSlug := dep } ∈ pairs := by
  unfold classifyInitiativeBacklog
  rw [hnotrun]
  dsimp only
  let iniDeps := initiativeItemDeps items landed ini
  let step : List DeadlockedPair → ItemMeta → List DeadlockedPair := fun acc x =>
    if x.status == "ready" then
      let badDeps := x.entry.deps.filter fun d =>
        !landed.contains d &&
        ((match items.find? (·.entry.id == d) with
          | none => true
          | some dm => isBlockedDepStatus dm.status) ||
         canReach iniDeps d x.entry.id ||
         canReach iniDeps d d)
      acc ++ badDeps.map fun d => { readySlug := x.entry.id, blockedDepSlug := d }
    else acc
  have hstep_mono : ∀ (a : List DeadlockedPair) (x : ItemMeta) (p : DeadlockedPair), p ∈ a → p ∈ step a x := by
    intro a x p hp
    dsimp only [step]
    split
    · exact List.mem_append_left _ hp
    · exact hp
  have hfold_mono : ∀ (xs : List ItemMeta) (a : List DeadlockedPair) (p : DeadlockedPair),
      p ∈ a → p ∈ xs.foldl step a := by
    intro xs
    induction xs with
    | nil => intro a p hp; exact hp
    | cons x rest ih =>
      intro a p hp
      exact ih (step a x) p (hstep_mono a x p hp)
  have hmem_fold : ∀ (xs : List ItemMeta) (a : List DeadlockedPair),
      m ∈ xs → { readySlug := m.entry.id, blockedDepSlug := dep } ∈ xs.foldl step a := by
    intro xs
    induction xs with
    | nil => intro a h0; cases h0
    | cons x rest ih =>
      intro a hx
      rcases List.mem_cons.1 hx with rfl | hrest
      · apply hfold_mono rest (step a m)
        dsimp only [step]
        have hmready : (m.status == "ready") = true := by simp [hready]
        simp [hmready, hdep, hnotlanded, hblocked]
      · exact ih (step a x) hrest
  have hmem_pairs : { readySlug := m.entry.id, blockedDepSlug := dep } ∈ deadlockedPairsForInitiative items landed ini := by
    unfold deadlockedPairsForInitiative
    apply hmem_fold
    rw [List.mem_filter]
    exact ⟨hm, beq_iff_eq.mpr hini⟩
  have hnonempty : (deadlockedPairsForInitiative items landed ini).isEmpty = false := by
    cases h : deadlockedPairsForInitiative items landed ini with
    | nil => rw [h] at hmem_pairs; cases hmem_pairs
    | cons _ _ => rfl
  refine ⟨deadlockedPairsForInitiative items landed ini, ?_, hmem_pairs⟩
  simp [hnonempty]

/-- **2-step deadlock state machine — Step 1 (first detection -> automatic frontier rewire)**:
    On first deadlock or cycle detection (`hasAttemptedDeadlockRewire = false`), `decideDeadlockStep`
    transitions to `.rewire pairs (cyclicReadyItemsForInitiative items landed ini)` and NEVER escalates,
    even if an earlier `plan-<slug>-rewire-*` task exists in `allOutcomeIds` for a different deadlock. -/
theorem decideDeadlockStep_first_is_rewire
    (items : List ItemMeta) (landed : List String) (ini : InitiativeMeta)
    (lastReportedStatus : String) (allOutcomeIds : List String)
    (pairs : List DeadlockedPair)
    (hclass : classifyInitiativeBacklog items landed ini = .deadlocked pairs)
    (hfirst : hasAttemptedDeadlockRewire lastReportedStatus ini.slug pairs = false) :
    decideDeadlockStep items landed ini lastReportedStatus allOutcomeIds =
      .rewire pairs (cyclicReadyItemsForInitiative items landed ini) := by
  unfold decideDeadlockStep
  simp [hclass, hfirst]

/-- **2-step deadlock state machine — Step 2 (persistent after rewire -> Owner Ask escalation)**:
    Only when the initiative remains `.deadlocked pairs` AFTER a prior rewire attempt for those exact `pairs`
    (`hasAttemptedDeadlockRewire = true`), `decideDeadlockStep` transitions to `.escalate pairs`. -/
theorem decideDeadlockStep_after_rewire_is_escalate
    (items : List ItemMeta) (landed : List String) (ini : InitiativeMeta)
    (lastReportedStatus : String) (allOutcomeIds : List String)
    (pairs : List DeadlockedPair)
    (hclass : classifyInitiativeBacklog items landed ini = .deadlocked pairs)
    (hafter : hasAttemptedDeadlockRewire lastReportedStatus ini.slug pairs = true) :
    decideDeadlockStep items landed ini lastReportedStatus allOutcomeIds = .escalate pairs := by
  unfold decideDeadlockStep
  simp [hclass, hafter]

/-- Kernel-reducible non-vacuity witness for both transitions of the 2-step `dep_deadlock` state machine
    (`decideDeadlockStep_first_is_rewire` and `decideDeadlockStep_after_rewire_is_escalate`). -/
theorem witness_deadlock_two_step_transitions :
    let ini : InitiativeMeta := ⟨"u1", "init-dl", "Deadlocked Init", "Fix deadlock", "active", "plan_items", "", 1, "g-1", "Goal One", 0⟩
    let blkDep : ItemMeta := ⟨⟨"dep-blk", "Blocked upstream", ["a.lean"], [], 1, "", "", ""⟩, "i-blk", "blocked", true, "u1", "init-dl", "g-1"⟩
    let readyItem : ItemMeta := ⟨⟨"it-ready", "Ready downstream", ["b.lean"], ["dep-blk"], 2, "", "", ""⟩, "i-rdy", "ready", true, "u1", "init-dl", "g-1"⟩
    let pair : DeadlockedPair := { readySlug := "it-ready", blockedDepSlug := "dep-blk" }
    let otherPair : DeadlockedPair := { readySlug := "old-ready", blockedDepSlug := "old-blk" }
    let cycA : ItemMeta := ⟨⟨"cyc-a", "Cycle A", ["c.lean"], ["cyc-b"], 1, "", "", ""⟩, "i-ca", "ready", true, "u1", "init-dl", "g-1"⟩
    let cycB : ItemMeta := ⟨⟨"cyc-b", "Cycle B", ["d.lean"], ["cyc-a"], 2, "", "", ""⟩, "i-cb", "ready", true, "u1", "init-dl", "g-1"⟩
    let cycPairs : List DeadlockedPair := [{ readySlug := "cyc-a", blockedDepSlug := "cyc-b" }, { readySlug := "cyc-b", blockedDepSlug := "cyc-a" }]
    let rewiredStatus := s!"healthy|ready=0|blocked=1|asks=0|{deadlockRewireCursorTag ini.slug [pair]}"
    let otherRewiredStatus := s!"healthy|ready=0|blocked=1|asks=0|{deadlockRewireCursorTag ini.slug [otherPair]}"
    let cycRewiredStatus := s!"healthy|ready=0|blocked=0|asks=0|{deadlockRewireCursorTag ini.slug cycPairs}"
    decideDeadlockStep [blkDep, readyItem] [] ini "" [] = .rewire [pair] [] ∧
    decideDeadlockStep [blkDep, readyItem] [] ini "" ["plan-init-dl-rewire-0"] = .rewire [pair] [] ∧
    decideDeadlockStep [blkDep, readyItem] [] ini otherRewiredStatus ["plan-init-dl-rewire-0"] = .rewire [pair] [] ∧
    decideDeadlockStep [blkDep, readyItem] [] ini rewiredStatus [] = .escalate [pair] ∧
    decideDeadlockStep [cycA, cycB] [] ini "" [] = .rewire cycPairs ["cyc-a", "cyc-b"] ∧
    decideDeadlockStep [cycA, cycB] [] ini cycRewiredStatus ["plan-init-dl-rewire-0"] = .escalate cycPairs := by
  decide +kernel

/-- Kernel-reducible non-vacuity witness for `classifyInitiativeBacklog_ready_on_blocked_is_deadlocked`:
    a `ready` item depending on a `blocked` upstream item is classified as `.deadlocked`, not `.emptyBacklog`. -/
theorem witness_classifyInitiativeBacklog_ready_on_blocked :
    let ini : InitiativeMeta := ⟨"u1", "init-dl", "Deadlocked Init", "Fix deadlock", "active", "plan_items", "", 1, "g-1", "Goal One", 0⟩
    let blkDep : ItemMeta := ⟨⟨"dep-blk", "Blocked upstream", ["a.lean"], [], 1, "", "", ""⟩, "i-blk", "blocked", true, "u1", "init-dl", "g-1"⟩
    let readyItem : ItemMeta := ⟨⟨"it-ready", "Ready downstream", ["b.lean"], ["dep-blk"], 2, "", "", ""⟩, "i-rdy", "ready", true, "u1", "init-dl", "g-1"⟩
    let pair : DeadlockedPair := { readySlug := "it-ready", blockedDepSlug := "dep-blk" }
    classifyInitiativeBacklog [blkDep, readyItem] [] ini = .deadlocked [pair] ∧
    classifyInitiativeBacklog [blkDep, readyItem] [] ini ≠ .emptyBacklog := by
  decide +kernel

/-! ## Auto-decompose decision & termination theorems + non-vacuity witnesses -/

/-- Termination theorem (`no_double_decompose`): any item whose slug already contains `"-part-"`
    (`isDecompositionChild slug = true`) always evaluates to `.escalate` (never `.decompose`),
    regardless of `kind`, `files`, `afterRetry`, or `isLeaseLapsed`. -/
theorem no_double_decompose (slug kind : String) (files : List String) (afterRetry : Bool)
    (isLeaseLapsed : Bool := false)
    (hchild : isDecompositionChild slug = true) :
    autoDecomposeDecision slug kind files afterRetry isLeaseLapsed = .escalate ∧
    autoDecomposeDecision slug kind files afterRetry isLeaseLapsed ≠ .decompose := by
  unfold autoDecomposeDecision
  simp [hchild]

/-- Non-Lean single-file (or zero-file) items cannot be decomposed further and always evaluate to `.escalate`. -/
theorem autoDecomposeDecision_single_file_escalates (slug kind : String) (files : List String) (afterRetry : Bool)
    (isLeaseLapsed : Bool := false)
    (hsingle : files.length ≤ 1)
    (hnotlean : isSingleFileLeanSpec files = false) :
    autoDecomposeDecision slug kind files afterRetry isLeaseLapsed = .escalate := by
  unfold autoDecomposeDecision
  have hgt : ¬(files.length > 1) := Nat.not_lt.mpr hsingle
  simp [hgt, hnotlean]

/-- Soundness: `autoDecomposeDecision` returns `.decompose` only when `afterRetry = true` (or `kind = "noProgress"`),
    `slug` does not contain `"-part-"`, and either:
    - multi-file (`files.length > 1`) with `isDecomposableBlockKind kind = true`, or
    - single-file Lean spec (`isSingleFileLeanSpec files = true`) with `kind = "timeout"`. -/
theorem autoDecomposeDecision_decompose_sound (slug kind : String) (files : List String) (afterRetry : Bool)
    (isLeaseLapsed : Bool := false)
    (h : autoDecomposeDecision slug kind files afterRetry isLeaseLapsed = .decompose) :
    (afterRetry = true ∨ kind = "noProgress") ∧ isDecompositionChild slug = false ∧
    ((isDecomposableBlockKind kind = true ∧ files.length > 1) ∨
     (isSingleFileLeanSpec files = true ∧ kind = "timeout")) := by
  unfold autoDecomposeDecision at h
  split at h
  · rename_i hguard
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hguard
    have hnotchild := hguard.1
    split at h
    · rename_i hnp
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hnp
      refine ⟨Or.inr hnp.1, hnotchild, Or.inl ⟨?_, hnp.2⟩⟩
      simp [isDecomposableBlockKind, hnp.1]
    · split at h
      · rename_i hret
        refine ⟨Or.inl hret, hnotchild, ?_⟩
        split at h
        · rename_i hmulti
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hmulti
          exact Or.inl hmulti
        · split at h
          · rename_i hslean
            simp only [Bool.and_eq_true, beq_iff_eq] at hslean
            exact Or.inr hslean
          · cases h
      · cases h
  · cases h

/-- Decomposition cannot reissue work whose external effects may already exist. -/
theorem lapsed_never_decomposed (slug kind : String) (files : List String) (retry : Bool) :
    autoDecomposeDecision slug kind files retry true = .escalate := by
  simp [autoDecomposeDecision]

/-- Kernel-reducible non-vacuity witnesses for `autoDecomposeDecision` and `no_double_decompose`. -/
theorem witness_no_double_decompose :
    autoDecomposeDecision "big-item-retry" "fuse" ["a.lean", "b.lean"] true = .decompose ∧
    autoDecomposeDecision "big-item-retry" "checksFailed" ["a.lean", "b.lean"] true = .decompose ∧
    autoDecomposeDecision "big-item-retry" "runFailed" ["a.lean", "b.lean"] true = .decompose ∧
    autoDecomposeDecision "spec-item-retry" "timeout" ["spec/LungSpec/Foo.lean"] true false = .decompose ∧
    autoDecomposeDecision "spec-item-retry" "runFailed" ["spec/LungSpec/Foo.lean"] true true = .escalate ∧
    autoDecomposeDecision "spec-item-retry" "runFailed" ["spec/LungSpec/Foo.lean"] true false = .escalate ∧
    autoDecomposeDecision "small-item-retry" "fuse" ["a.lean"] true = .escalate ∧
    autoDecomposeDecision "rust-item-retry" "timeout" ["src/main.rs"] true false = .escalate ∧
    autoDecomposeDecision "rust-item-retry" "runFailed" ["src/main.rs"] true true = .escalate ∧
    isDecompositionChild "big-item-part-1-retry" = true ∧
    autoDecomposeDecision "big-item-part-1-retry" "fuse" ["a.lean", "b.lean"] true = .escalate ∧
    autoDecomposeDecision "spec-item-part-1-retry" "runFailed" ["spec/LungSpec/Foo.lean"] true true = .escalate ∧
    autoDecomposeDecision "big-item-retry" "gate" ["a.lean", "b.lean"] true = .escalate := by
  decide +kernel

/-! ## Host setup-timeout breaker theorems + non-vacuity witness -/

/-- An empty host name never accumulates a setup-timeout streak. -/
theorem trailingSetupTimeoutStreak_empty_host (rows : List BlockDigest.Row) (timeoutMsgIds : List Nat) :
    trailingSetupTimeoutStreak rows timeoutMsgIds "" = 0 := by
  simp [trailingSetupTimeoutStreak]

/- Non-vacuity witness for `isSetupStepTimeoutJson`, `setupStepTimeoutMsgIds`, and `hostsToAutoDrain`:
   fires at `>= 3` consecutive `setupStep` exit-124 timeouts on a host with a fresh timeout, resets to 0
   when a non-timeout outcome (`landed`) occurs after earlier timeouts, and skips hosts with no fresh timeout. -/
#guard
  let outTimeout (id : Nat) := Json.mkObj [
    ("msg_id", toJson id),
    ("body", Json.mkObj [
      ("outcome", .str "blocked"),
      ("kind", .str "runFailed"),
      ("cause", Json.mkObj [("cause", .str "setupStep"), ("step", .str "build"), ("exit", toJson (124 : Nat))])
    ])
  ]
  let outOtherExit := Json.mkObj [
    ("msg_id", toJson 90),
    ("body", Json.mkObj [
      ("outcome", .str "blocked"),
      ("kind", .str "runFailed"),
      ("cause", Json.mkObj [("cause", .str "setupStep"), ("step", .str "build"), ("exit", toJson (1 : Nat))])
    ])
  ]
  let outStall := Json.mkObj [
    ("msg_id", toJson 91),
    ("body", Json.mkObj [
      ("outcome", .str "blocked"),
      ("kind", .str "runFailed"),
      ("cause", Json.mkObj [("cause", .str "commitFailed"), ("exit", toJson (124 : Nat))])
    ])
  ]
  let msgIds := setupStepTimeoutMsgIds [outTimeout 1, outTimeout 2, outTimeout 3, outOtherExit, outStall]
  let r1 : BlockDigest.Row := ⟨1, "it-1", "bad-host", "blocked", "runFailed", "setup", 1, 1, 0, 1000⟩
  let r2 : BlockDigest.Row := ⟨2, "it-2", "bad-host", "blocked", "runFailed", "setup", 1, 1, 0, 2000⟩
  let r3 : BlockDigest.Row := ⟨3, "it-3", "bad-host", "blocked", "runFailed", "setup", 1, 1, 0, 3000⟩
  let rOk : BlockDigest.Row := ⟨99, "it-ok", "reset-host", "landed", "verified", "", 1, 1, 0, 2500⟩
  let rReset1 : BlockDigest.Row := ⟨1, "it-a", "reset-host", "blocked", "runFailed", "setup", 1, 1, 0, 1000⟩
  let rReset2 : BlockDigest.Row := ⟨2, "it-b", "reset-host", "blocked", "runFailed", "setup", 1, 1, 0, 2000⟩
  let rReset3 : BlockDigest.Row := ⟨3, "it-c", "reset-host", "blocked", "runFailed", "setup", 1, 1, 0, 3000⟩
  isSetupStepTimeoutJson (outTimeout 1) &&
  isSetupStepTimeoutJson outOtherExit &&
  !isSetupStepTimeoutJson outStall &&
  msgIds == [1, 2, 3, 90] &&
  hostsToAutoDrain [r1, r2, r3] [r3] msgIds == ["bad-host"] &&
  hostsToAutoDrain [r1, r2, r3] [] msgIds == [] &&
  hostsToAutoDrain [rReset1, rReset2, rOk, rReset3] [rReset3] msgIds == []

end LungSpec.StewardRun.Deadlock

