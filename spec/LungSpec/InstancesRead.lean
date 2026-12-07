import LeanJson.Compat
import LungSpec.AgentProgress
import LungSpec.Instances
import LungSpec.Heartbeat
import LungSpec.HeartbeatProgress
import LungSpec.JudgeRead
import LungSpec.JudgeSteps
import LungSpec.Off
import LungSpec.Provenance
import LungSpec.RoleGuard
/-! # Reading the instance index and orchestrating instance operations (glue F1c: `Lung.Instances`)

`Instances.entries` chose which files of the index directory are entries (by their name), parsed each and kept the ones that say what an entry says; `Instances.stop` matched the
spec's verdict and acted on each arm; `register`, `list`, `lsRows`, `retire`, and `stopAll` orchestrated filesystem, lock, heartbeat, and inbox ports around the spec's pure decisions.
Here both the pure projections and the monadic orchestration (`homeM`, `offActiveM`, `envMsM`, `boundsM`, `readBeatM`, `emitBeatM`, `beatLoopStepM`, `beatLoopM`, `startBeatM`, `entriesM`, `registerM`, `listM`, `progressVerdictM`, `lsRowsM`, `retireM`, `stopM`, `stopAllM`) live in `LungSpec.InstancesRead`:

* **Only the index's files are read** (`indexFiles_sub`, `mem_indexFiles`): a file whose name is not an entry's (a `.retired` mark, a lock, anything else) is never opened.
* **An entry is what a file says, or nothing** (`mem_readEntries`, `readEntries_nonjson`): a file that is not JSON, or does not say what an entry says, is skipped, never read as a
  half-entry; none is invented, and the order is the order of the files.
* **A stop is a refusal with its words, or the inbox it goes to** (`stopPlan_ok_iff`, `stopPlan_error_iff`): the same two outcomes as `stopVerdict`, as data the handler needs no spec constructor to read.
* **Monadic orchestration**:
  - `entriesM`: returns `#[]` when the index directory is absent (`entriesM_missing`), else reads only `indexFiles` and parses via `readEntries` (`entriesM_present`).
  - `registerM`: resolves the journal's directory, reads held entries, picks an id via `pickId` (throwing via `throwErr` when full: `registerM_full`), and writes `indexFile i.id` (`registerM_ok`).
  - `listM`: probes `live` for every entry and sorts via `sortRows` (`listM_nil`, `listM_eq`).
  - `progressVerdictM`: skips the judge and returns `.wait` when there is no beat, not live, or no open work (`progressVerdictM_no_beat`, `progressVerdictM_not_live`, `progressVerdictM_no_openWork`), and otherwise asks `AgentProgress` via `JudgeSteps.callOf` / `sendJudge` and returns `HeartbeatProgress.verdictOf` (`progressVerdictM_no_deadline`).
  - `lsRowsM`: collects `HeartbeatProgress.View`s (with `verdict` from `judgeVerdict`), runs `HeartbeatProgress.report`, prints every row, and returns the exit code (`lsRowsM_nil`).
  - `retireM`: checks `known` and writes `retiredFile id` iff known (`retireM_unknown`, `retireM_known`).
  - `stopM`: consults `stopPlan`; refuses without sending (`stopM_refuse`) or sends the owner-stamped stop item (`stopM_send`).
  - `stopAllM`: collects retired ids, selects `Off.stopTargets`, and sends `stopM` to each (`stopAllM_nil`).
  - `homeM`, `offActiveM`: resolve `$LUNG_HOME/instances` (`homeM_eq`, `homeM_lungHome_set`) and `$LUNG_HOME/queue.off` (`offActiveM_eq`).
  - `envMsM`, `boundsM`, `readBeatM`: read millisecond bounds (`envMsM_none`, `boundsM_default`) and `<journal>.beat` (`readBeatM_none`, `readBeatM_some`).
  - `emitBeatM`, `beatLoopStepM`, `beatLoopM`, `startBeatM`: atomic `<journal>.beat.tmp` -> `<journal>.beat` emission (`emitBeatM_eq`), sidecar sleep/emit step (`beatLoopStepM_wait`, `beatLoopStepM_emit`), and clean-exit finalizer (`startBeatM_eq`).
  - `InstanceHooks`, `mkInstanceHooks`, and `*H` wrappers (`homeH`, `offActiveH`, `entriesH`, `registerH`, `listH`, `boundsH`, `progressVerdictH`, `readBeatH`, `startBeatH`, `lsRowsH`, `retireH`, `stopH`, `stopAllH`): hook-bundle wrappers with equational theorems (`*H_eq`, `mkInstanceHooks_getEnv`, `mkInstanceHooks_fail`) and non-vacuity witnesses (`sampleInstanceHooks`).
  - `ioInstanceHooks`, `io*` wrappers (`ioHome`, `ioOffActive`, `ioEntries`, `ioRegister`, `ioList`, `ioBounds`, `ioProgressVerdict`, `ioReadBeat`, `ioStartBeat`, `ioStartBeatFrom`, `ioLsRows`, `ioRetire`, `ioStop`, `ioStopAll`): `IO` hook-bundle assembly and wrappers with equational theorems (`ioInstanceHooks_fields`, `io*_eq`, `ioStartBeatFrom_eq`) and non-vacuity witnesses.

What is **not** proved: that `Lung.Instances` binds real OS filesystem, lock, clock, and inbox ports faithfully (`Lung.InstancesCheck` tests the binary/FS boundary). -/
namespace LungSpec.InstancesRead
open LeanJson.Compat LungSpec.Instances

/-- The files of the index directory that are entries, by name, in the order listed. -/
def indexFiles (names : List String) : List String := names.filter isIndexFile

theorem indexFiles_sub (names : List String) : ∀ n ∈ indexFiles names, n ∈ names ∧ isIndexFile n = true := by
  intro n h; simpa [indexFiles] using h

theorem mem_indexFiles (names : List String) (n : String) : n ∈ indexFiles names ↔ n ∈ names ∧ isIndexFile n = true := by
  simp [indexFiles]

/-- The entries the files say, in the order of the files: a file that is not JSON, or does not say what an entry says, is skipped. -/
def readEntries (texts : List String) : List Instance :=
  texts.filterMap fun t => ((Json.parse t).toOption).bind Instance.ofJson

theorem mem_readEntries (texts : List String) (i : Instance) :
    i ∈ readEntries texts ↔ ∃ t ∈ texts, ∃ j, Json.parse t = .ok j ∧ Instance.ofJson j = some i := by
  simp only [readEntries, List.mem_filterMap]
  constructor
  · rintro ⟨t, ht, h⟩
    cases hp : Json.parse t with
    | error e => simp [hp, Except.toOption] at h
    | ok j => exact ⟨t, ht, j, hp, by simpa [hp, Except.toOption] using h⟩
  · rintro ⟨t, ht, j, hp, h⟩
    exact ⟨t, ht, by simp [hp, h, Except.toOption]⟩

theorem readEntries_nonjson (t : String) (e : String) (h : Json.parse t = .error e) : readEntries [t] = [] := by
  simp [readEntries, h, Except.toOption]

/-- What `stop` does with an id: the refusal's words, or the inbox to write the request into. -/
def stopPlan (rows : Rows) (id : String) : Except String String :=
  match stopVerdict rows id with
  | .refuse msg => .error msg
  | .send inbox => .ok inbox

theorem stopPlan_ok_iff (rows : Rows) (id ib : String) : stopPlan rows id = .ok ib ↔ stopVerdict rows id = .send ib := by
  unfold stopPlan; cases stopVerdict rows id <;> simp

theorem stopPlan_error_iff (rows : Rows) (id msg : String) : stopPlan rows id = .error msg ↔ stopVerdict rows id = .refuse msg := by
  unfold stopPlan; cases stopVerdict rows id <;> simp

/-- The request reaches an instance exactly when it is listed and running (`stopVerdict_send_iff`), through the plan. -/
theorem stopPlan_ok_running (rows : Rows) (id ib : String) :
    stopPlan rows id = .ok ib ↔ ∃ i, rows.find? (·.1.id == id) = some (i, true) ∧ i.inbox = ib := by
  rw [stopPlan_ok_iff]; exact stopVerdict_send_iff rows id ib

/-! ## Monadic orchestration (`Lung.Instances`) -/

/-- Resolve `$LUNG_HOME/instances` via `RoleGuard.lungHomeOf`. -/
def homeM {m : Type → Type} [Monad m]
    (getEnv : String → m (Option String)) : m System.FilePath := do
  let lh ← getEnv "LUNG_HOME"
  let h ← getEnv "HOME"
  pure (System.FilePath.mk (LungSpec.RoleGuard.lungHomeOf lh h) / "instances")

/-- Check whether `$LUNG_HOME/queue.off` is active via `RoleGuard.lungHomeOf` and `Off.isOff`. -/
def offActiveM {m : Type → Type} [Monad m]
    (getEnv : String → m (Option String))
    (pathExists : System.FilePath → m Bool) : m Bool := do
  let lh ← getEnv "LUNG_HOME"
  let h ← getEnv "HOME"
  let home := LungSpec.RoleGuard.lungHomeOf lh h
  pure (LungSpec.Off.isOff (← pathExists (System.FilePath.mk home / "queue.off")))

/-- Read a millisecond environment variable with fallback `d` via `RoleGuard.parseNat`. -/
def envMsM {m : Type → Type} [Monad m]
    (getEnv : String → m (Option String))
    (k : String) (d : Nat) : m Nat := do
  pure (LungSpec.RoleGuard.parseNat (← getEnv k) d)

/-- Read observer liveness bounds (`LUNG_DEAD_MS`, default `30000`). -/
def boundsM {m : Type → Type} [Monad m]
    (getEnv : String → m (Option String)) : m LungSpec.HeartbeatProgress.Bounds := do
  pure { deadAfter := ← envMsM getEnv "LUNG_DEAD_MS" 30000 }

/-- Read and parse `<journal>.beat`; `none` when absent or unreadable. -/
def readBeatM {m : Type → Type} [Monad m]
    (readFileOpt : System.FilePath → m (Option String))
    (journal : String) : m (Option LungSpec.Heartbeat.Beat) := do
  match ← readFileOpt (journal ++ ".beat") with
  | none => pure none
  | some s => pure (LungSpec.Heartbeat.Beat.parse s)

/-- Emit one heartbeat atomically to `<journal>.beat.tmp` then rename to `<journal>.beat`. -/
def emitBeatM {m : Type → Type} [Monad m]
    (getProg : m (Nat × Nat))
    (setProg : Nat → Nat → m Unit)
    (nextSeq : m Nat)
    (wallMs : m Nat)
    (jrCount : m Nat)
    (jrHead : m String)
    (writeFile : System.FilePath → String → m Unit)
    (renameFile : System.FilePath → System.FilePath → m Unit)
    (journal : String) (ended : Bool) : m Unit := do
  let (c, t) ← getProg
  let seq ← nextSeq
  let now ← wallMs
  let count ← jrCount
  let head ← jrHead
  let x := LungSpec.Heartbeat.mkBeat seq now count c t ended head
  setProg x.count x.progressAt
  writeFile (journal ++ ".beat.tmp") (x.render ++ "\n")
  renameFile (journal ++ ".beat.tmp") (journal ++ ".beat")

/-- One 100 ms step of the sidecar heartbeat loop: returns the updated `waited` counter. -/
def beatLoopStepM {m : Type → Type} [Monad m]
    (sleep100 : m Unit)
    (tryEmit : m Unit)
    (period waited : Nat) : m Nat := do
  sleep100
  let waited' := waited + 100
  if waited' ≥ period then
    tryEmit
    pure 0
  else
    pure waited'

/-- Sidecar heartbeat loop: polls `isLeaving` every 100 ms and emits every `period` ms. -/
partial def beatLoopM {m : Type → Type} [Monad m]
    (isLeaving : m Bool)
    (sleep100 : m Unit)
    (tryEmit : m Unit)
    (period waited : Nat) : m Unit := do
  if !(← isLeaving) then
    let waited' ← beatLoopStepM sleep100 tryEmit period waited
    beatLoopM isLeaving sleep100 tryEmit period waited'

/-- Start the heartbeat sidecar: reads `LUNG_BEAT_MS` (default `10000`), initializes progress state,
emits the initial beat, spawns the sidecar loop via `spawnLoop`, and returns the clean-exit finalizer. -/
def startBeatM {m : Type → Type} [Monad m] {T : Type}
    (getEnv : String → m (Option String))
    (jrCount : m Nat)
    (wallMs : m Nat)
    (initRefs : Nat → Nat → m (m (Nat × Nat) × (Nat → Nat → m Unit) × m Nat))
    (jrHead : m String)
    (writeFile : System.FilePath → String → m Unit)
    (renameFile : System.FilePath → System.FilePath → m Unit)
    (spawnLoop : Nat → (m Unit) → m T)
    (setLeaving : m Unit)
    (waitTask : T → m Unit)
    (tryEmit : (Bool → m Unit) → m Unit)
    (journal : String) : m (m Unit) := do
  let period ← envMsM getEnv "LUNG_BEAT_MS" 10000
  let c0 ← jrCount
  let t0 ← wallMs
  let (getProg, setProg, nextSeq) ← initRefs c0 t0
  let emit := emitBeatM getProg setProg nextSeq wallMs jrCount jrHead writeFile renameFile journal
  emit false
  let task ← spawnLoop (period) (tryEmit (fun ended => emit ended))
  pure do
    setLeaving
    waitTask task
    emit true

/-- Read every readable entry of the index directory (no liveness). -/
def entriesM {m : Type → Type} [Monad m]
    (pathExists : System.FilePath → m Bool)
    (sortedNames : System.FilePath → m (List String))
    (readFile : System.FilePath → m String)
    (dir : System.FilePath) : m (Array Instance) := do
  if !(← pathExists dir) then
    return #[]
  let names := indexFiles (← sortedNames dir)
  let texts ← names.mapM fun (n : String) => readFile (dir / n)
  pure (readEntries texts).toArray

/-- Register an instance in `dir`, keeping one entry per canonical journal path (`pickId`). -/
def registerM {m : Type → Type} [Monad m]
    (createDirAll : System.FilePath → m Unit)
    (realPathOrDot : System.FilePath → m System.FilePath)
    (readEntriesDir : System.FilePath → m (Array Instance))
    (monoMsNow : m Nat)
    (writeFile : System.FilePath → String → m Unit)
    (throwErr : {α : Type} → String → m α)
    (dir : System.FilePath) (role journal inbox : String) : m Instance := do
  createDirAll dir
  let abs ← realPathOrDot ((System.FilePath.mk journal).parent.getD ".")
  let full := (abs / (System.FilePath.mk journal).fileName.getD journal).toString
  let held ← readEntriesDir dir
  match pickId role full (fun id => (held.find? (·.id == id)).map (·.journal)) with
  | none => throwErr s!"the instance index of {role} is full"
  | some id =>
    let i : Instance := { id, role, journal := full, inbox, started := (← monoMsNow) }
    writeFile (dir / indexFile i.id) i.toJson.compress
    pure i

/-- List all instances in `dir` with their liveness state, sorted by id (`sortRows`). -/
def listM {m : Type → Type} [Monad m]
    (readEntriesDir : System.FilePath → m (Array Instance))
    (live : String → m Bool)
    (dir : System.FilePath) : m (Array (Instance × Bool)) := do
  let entries ← readEntriesDir dir
  let pairs ← entries.toList.mapM fun i => do
    let l ← live i.journal
    pure (i, l)
  pure (sortRows pairs.toArray)

/-- Ask `AgentProgress` for the progress verdict of a running member with open work, failing closed to `.wait`. -/
def progressVerdictM {m : Type → Type} [Monad m]
    (getConfig : m LungSpec.JudgeRead.Config)
    (sendJudge : String → String → UInt32 → Option String → m (Option Json))
    (thresholds : LungSpec.Judge.Thresholds)
    (i : Instance) (live : Bool) (beat : Option LungSpec.Heartbeat.Beat) (now : Nat) :
    m LungSpec.ProcProgress.Verdict := do
  match beat with
  | none => pure .wait
  | some x =>
    if !live || !x.openWork then
      pure .wait
    else
      let cfg ← getConfig
      let obs : LungSpec.AgentProgress.Obs := {
        elapsedMs := now - i.started
        journalLastMs := some x.progressAt
        beatMs := some x.time
        alive := some live
      }
      let st := LungSpec.AgentProgress.stateOf obs []
      let reply ← match cfg.deadline.bind fun b =>
          LungSpec.JudgeSteps.callOf b cfg.model cfg.key st LungSpec.AgentProgress.questions with
        | none => pure none
        | some (b', body) => sendJudge cfg.url cfg.key b' body
      let js := LungSpec.JudgeSteps.judgmentsOfReply reply LungSpec.AgentProgress.questions
      pure (LungSpec.HeartbeatProgress.verdictOf thresholds js)

/-- Build `ls` rows from `listM`, `readBeat`, `retiredFile`, `wallMs`, `bounds`, and `judgeVerdict`, print each row, and return the exit code. -/
def lsRowsM {m : Type → Type} [Monad m]
    (wallMs : m Nat)
    (listDir : System.FilePath → m (Array (Instance × Bool)))
    (readBeat : String → m (Option LungSpec.Heartbeat.Beat))
    (pathExists : System.FilePath → m Bool)
    (getBounds : m LungSpec.HeartbeatProgress.Bounds)
    (judgeVerdict : Instance → Bool → Option LungSpec.Heartbeat.Beat → Nat → m LungSpec.ProcProgress.Verdict)
    (println : String → m Unit)
    (dir : System.FilePath) : m UInt32 := do
  let now ← wallMs
  let rows ← listDir dir
  let items ← rows.toList.mapM fun (i, live) => do
    let beat ← readBeat i.journal
    let owner ← pathExists (dir / retiredFile i.id)
    let verdict ← judgeVerdict i live beat now
    pure (i.id, i.journal, ({ beat, lockHeld := live, now, owner, verdict } : LungSpec.HeartbeatProgress.View))
  let (outRows, code) := LungSpec.HeartbeatProgress.report (← getBounds) items
  outRows.forM println
  pure code.toUInt32

/-- Retire a known member by writing its `.retired` mark; returns whether `id` was known. -/
def retireM {m : Type → Type} [Monad m]
    (listDir : System.FilePath → m (Array (Instance × Bool)))
    (writeFile : System.FilePath → String → m Unit)
    (dir : System.FilePath) (id : String) : m Bool := do
  let isKnown := known (← listDir dir).toList id
  if isKnown then
    writeFile (dir / retiredFile id) ""
  pure isKnown

/-- Request an instance to stop if it is listed and running (`stopPlan`), else return the refusal message. -/
def stopM {m : Type → Type} [Monad m]
    (listDir : System.FilePath → (String → m Bool) → m (Array (Instance × Bool)))
    (monoNanosNow : m Nat)
    (sendInbox : String → String → String → m Bool)
    (dir : System.FilePath) (id reason : String) (live : String → m Bool) : m (Except String Unit) := do
  match stopPlan (← listDir dir live).toList id with
  | .error msg => pure (.error msg)
  | .ok inbox =>
    let n ← monoNanosNow
    let _ ← sendInbox inbox (LungSpec.Provenance.stopItemId n) (LungSpec.Provenance.stopText n reason)
    pure (.ok ())

/-- Request every unretired running member whose journal is below `below` to stop (`Off.stopTargets`). -/
def stopAllM {m : Type → Type} [Monad m]
    (listDir : System.FilePath → (String → m Bool) → m (Array (Instance × Bool)))
    (realPathOrSelf : String → m System.FilePath)
    (pathExists : System.FilePath → m Bool)
    (stopOne : System.FilePath → String → String → (String → m Bool) → m (Except String Unit))
    (dir : System.FilePath) (below : String) (live : String → m Bool) : m (List String) := do
  let rows := (← listDir dir live).toList
  let belowPath ← realPathOrSelf below
  let retired ← rows.filterMapM fun (i, _) => do
    if ← pathExists (dir / retiredFile i.id) then pure (some i.id) else pure none
  let ids := (LungSpec.Off.stopTargets belowPath.toString (fun id => retired.contains id) rows).map (·.id)
  for id in ids do
    let _ ← stopOne dir id "stop-all" live
  pure ids

/-! ## Theorems for monadic orchestration -/

/-- When the index directory does not exist, `entriesM` returns `#[]`. -/
theorem entriesM_missing {m : Type → Type} [Monad m] [LawfulMonad m]
    (sortedNames : System.FilePath → m (List String))
    (readFile : System.FilePath → m String)
    (dir : System.FilePath) :
    entriesM (fun _ => pure false) sortedNames readFile dir = pure #[] := by
  simp [entriesM]

/-- When the index directory exists, `entriesM` reads only `indexFiles` and parses them with `readEntries`. -/
theorem entriesM_present {m : Type → Type} [Monad m] [LawfulMonad m]
    (sortedNames : System.FilePath → m (List String))
    (readFile : System.FilePath → m String)
    (dir : System.FilePath) :
    entriesM (fun _ => pure true) sortedNames readFile dir = (do
      let names := indexFiles (← sortedNames dir)
      let texts ← names.mapM fun (n : String) => readFile (dir / n)
      pure (readEntries texts).toArray) := by
  simp [entriesM]

/-- When all buckets are held by other journals (`pickId = none`), `registerM` throws the full-index error. -/
theorem registerM_full {m : Type → Type} [Monad m] [LawfulMonad m]
    (createDirAll : System.FilePath → m Unit)
    (realPathOrDot : System.FilePath → m System.FilePath)
    (readEntriesDir : System.FilePath → m (Array Instance))
    (monoMsNow : m Nat)
    (writeFile : System.FilePath → String → m Unit)
    (throwErr : {α : Type} → String → m α)
    (dir : System.FilePath) (role journal inbox : String)
    (abs : System.FilePath) (held : Array Instance)
    (habs : realPathOrDot ((System.FilePath.mk journal).parent.getD ".") = pure abs)
    (hheld : readEntriesDir dir = pure held)
    (hnone : pickId role ((abs / (System.FilePath.mk journal).fileName.getD journal).toString)
        (fun id => (held.find? (·.id == id)).map (·.journal)) = none) :
    registerM createDirAll realPathOrDot readEntriesDir monoMsNow writeFile throwErr dir role journal inbox =
      (do
        createDirAll dir
        throwErr s!"the instance index of {role} is full") := by
  simp [registerM, habs, hheld, hnone]

/-- When `pickId` returns `some id`, `registerM` writes `indexFile id` with `i.toJson.compress` and returns `i`. -/
theorem registerM_ok {m : Type → Type} [Monad m] [LawfulMonad m]
    (createDirAll : System.FilePath → m Unit)
    (realPathOrDot : System.FilePath → m System.FilePath)
    (readEntriesDir : System.FilePath → m (Array Instance))
    (monoMsNow : m Nat)
    (writeFile : System.FilePath → String → m Unit)
    (throwErr : {α : Type} → String → m α)
    (dir : System.FilePath) (role journal inbox : String)
    (abs : System.FilePath) (held : Array Instance) (id : String)
    (habs : realPathOrDot ((System.FilePath.mk journal).parent.getD ".") = pure abs)
    (hheld : readEntriesDir dir = pure held)
    (hsome : pickId role ((abs / (System.FilePath.mk journal).fileName.getD journal).toString)
        (fun id => (held.find? (·.id == id)).map (·.journal)) = some id) :
    registerM createDirAll realPathOrDot readEntriesDir monoMsNow writeFile throwErr dir role journal inbox =
      (do
        createDirAll dir
        let full := (abs / (System.FilePath.mk journal).fileName.getD journal).toString
        let t ← monoMsNow
        let i : Instance := { id, role, journal := full, inbox, started := t }
        writeFile (dir / indexFile i.id) i.toJson.compress
        pure i) := by
  simp [registerM, habs, hheld, hsome]

/-- `listM` on an empty index returns `#[]`. -/
theorem listM_nil {m : Type → Type} [Monad m] [LawfulMonad m]
    (live : String → m Bool) (dir : System.FilePath) :
    listM (fun _ => pure #[]) live dir = pure #[] := by
  have hs : sortRows #[] = #[] := rfl
  simp [listM, hs]

/-- `listM` sorts the `(entry, live)` pairs using `sortRows`. -/
theorem listM_eq {m : Type → Type} [Monad m] [LawfulMonad m]
    (entries : Array Instance) (live : String → m Bool) (dir : System.FilePath) :
    listM (fun _ => pure entries) live dir = (do
      let pairs ← entries.toList.mapM fun i => do
        let l ← live i.journal
        pure (i, l)
      pure (sortRows pairs.toArray)) := by
  simp [listM]

/-- Without a beat, `progressVerdictM` returns `.wait` without reading config or calling the judge. -/
theorem progressVerdictM_no_beat {m : Type → Type} [Monad m]
    (getConfig : m LungSpec.JudgeRead.Config)
    (sendJudge : String → String → UInt32 → Option String → m (Option Json))
    (thresholds : LungSpec.Judge.Thresholds)
    (i : Instance) (live : Bool) (now : Nat) :
    progressVerdictM getConfig sendJudge thresholds i live none now = pure .wait := rfl

/-- When the instance is not live, `progressVerdictM` returns `.wait` without reading config or calling the judge. -/
theorem progressVerdictM_not_live {m : Type → Type} [Monad m]
    (getConfig : m LungSpec.JudgeRead.Config)
    (sendJudge : String → String → UInt32 → Option String → m (Option Json))
    (thresholds : LungSpec.Judge.Thresholds)
    (i : Instance) (x : LungSpec.Heartbeat.Beat) (now : Nat) :
    progressVerdictM getConfig sendJudge thresholds i false (some x) now = pure .wait := rfl

/-- When the beat reports no open work, `progressVerdictM` returns `.wait` without reading config or calling the judge. -/
theorem progressVerdictM_no_openWork {m : Type → Type} [Monad m]
    (getConfig : m LungSpec.JudgeRead.Config)
    (sendJudge : String → String → UInt32 → Option String → m (Option Json))
    (thresholds : LungSpec.Judge.Thresholds)
    (i : Instance) (live : Bool) (x : LungSpec.Heartbeat.Beat) (now : Nat)
    (ho : x.openWork = false) :
    progressVerdictM getConfig sendJudge thresholds i live (some x) now = pure .wait := by
  simp [progressVerdictM, ho]

private theorem verdictOf_no_reply (thresholds : LungSpec.Judge.Thresholds) :
    LungSpec.HeartbeatProgress.verdictOf thresholds
      (LungSpec.JudgeSteps.judgmentsOfReply none LungSpec.AgentProgress.questions) = .wait := by
  unfold LungSpec.HeartbeatProgress.verdictOf
  apply LungSpec.AgentProgress.choose_failed
  decide +kernel

/-- When `cfg.deadline = none` or `cfg.key = ""`, `progressVerdictM` makes no judge call and fails closed to `.wait`. -/
theorem progressVerdictM_no_call {m : Type → Type} [Monad m] [LawfulMonad m]
    (cfg : LungSpec.JudgeRead.Config)
    (sendJudge : String → String → UInt32 → Option String → m (Option Json))
    (thresholds : LungSpec.Judge.Thresholds)
    (i : Instance) (x : LungSpec.Heartbeat.Beat) (now : Nat)
    (ho : x.openWork = true)
    (hno : cfg.deadline = none ∨ cfg.key = "") :
    progressVerdictM (pure cfg) sendJudge thresholds i true (some x) now = pure .wait := by
  have hcall : (cfg.deadline.bind fun b =>
      LungSpec.JudgeSteps.callOf b cfg.model cfg.key
        (LungSpec.AgentProgress.stateOf
          { elapsedMs := now - i.started, journalLastMs := some x.progressAt, beatMs := some x.time, alive := some true } [])
        LungSpec.AgentProgress.questions) = none := by
    rcases hno with hd | hk
    · simp [hd]
    · cases hd : cfg.deadline with
      | none => simp
      | some b => simp [hk, LungSpec.JudgeSteps.callOf, LungSpec.JudgeSteps.callBound, LungSpec.JudgeRead.requestFor]
  simp [progressVerdictM, ho, hcall, verdictOf_no_reply]

/-- When `sendJudge` returns `none`, `progressVerdictM` fails closed to `.wait`. -/
theorem progressVerdictM_send_none {m : Type → Type} [Monad m] [LawfulMonad m]
    (getConfig : m LungSpec.JudgeRead.Config)
    (thresholds : LungSpec.Judge.Thresholds)
    (i : Instance) (live : Bool) (x : LungSpec.Heartbeat.Beat) (now : Nat) :
    progressVerdictM getConfig (fun _ _ _ _ => pure none) thresholds i live (some x) now =
      (do
        if !live || !x.openWork then pure .wait
        else
          let _ ← getConfig
          pure .wait) := by
  by_cases hl : live = true
  · by_cases ho : x.openWork = true
    · simp only [progressVerdictM, hl, ho, Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
      congr 1
      ext cfg
      cases hcall : (cfg.deadline.bind fun b =>
          LungSpec.JudgeSteps.callOf b cfg.model cfg.key
            (LungSpec.AgentProgress.stateOf
              { elapsedMs := now - i.started, journalLastMs := some x.progressAt, beatMs := some x.time, alive := some true } [])
            LungSpec.AgentProgress.questions) <;>
        simp [verdictOf_no_reply]
    · simp [progressVerdictM, hl, ho]
  · simp [progressVerdictM, hl]

/-- `lsRowsM` on an empty index prints nothing and returns exit code `0`. -/
theorem lsRowsM_nil {m : Type → Type} [Monad m] [LawfulMonad m]
    (wallMs : m Nat) (readBeat : String → m (Option LungSpec.Heartbeat.Beat))
    (pathExists : System.FilePath → m Bool) (getBounds : m LungSpec.HeartbeatProgress.Bounds)
    (judgeVerdict : Instance → Bool → Option LungSpec.Heartbeat.Beat → Nat → m LungSpec.ProcProgress.Verdict)
    (println : String → m Unit) (dir : System.FilePath) :
    lsRowsM wallMs (fun _ => pure #[]) readBeat pathExists getBounds judgeVerdict println dir = (do
      let _ ← wallMs
      let _ ← getBounds
      pure (0 : UInt32)) := by
  simp [lsRowsM, LungSpec.HeartbeatProgress.report, LungSpec.Heartbeat.lsExit]

/-- `retireM` does not write a `.retired` file and returns `false` when `id` is unknown. -/
theorem retireM_unknown {m : Type → Type} [Monad m] [LawfulMonad m]
    (rows : Array (Instance × Bool)) (writeFile : System.FilePath → String → m Unit)
    (dir : System.FilePath) (id : String) (h : known rows.toList id = false) :
    retireM (fun _ => pure rows) writeFile dir id = pure false := by
  simp [retireM, h]

/-- `retireM` writes `retiredFile id` and returns `true` when `id` is known. -/
theorem retireM_known {m : Type → Type} [Monad m] [LawfulMonad m]
    (rows : Array (Instance × Bool)) (writeFile : System.FilePath → String → m Unit)
    (dir : System.FilePath) (id : String) (h : known rows.toList id = true) :
    retireM (fun _ => pure rows) writeFile dir id = (do
      writeFile (dir / retiredFile id) ""
      pure true) := by
  simp [retireM, h]

/-- When `stopPlan` refuses `id`, `stopM` does not read the clock or send an inbox item. -/
theorem stopM_refuse {m : Type → Type} [Monad m] [LawfulMonad m]
    (rows : Array (Instance × Bool))
    (monoNanosNow : m Nat) (sendInbox : String → String → String → m Bool)
    (dir : System.FilePath) (id reason msg : String) (live : String → m Bool)
    (h : stopPlan rows.toList id = .error msg) :
    stopM (fun _ _ => pure rows) monoNanosNow sendInbox dir id reason live = pure (.error msg) := by
  simp [stopM, h]

/-- When `stopPlan` returns `some inbox`, `stopM` stamps the stop item and sends it to `inbox`. -/
theorem stopM_send {m : Type → Type} [Monad m] [LawfulMonad m]
    (rows : Array (Instance × Bool))
    (monoNanosNow : m Nat) (sendInbox : String → String → String → m Bool)
    (dir : System.FilePath) (id reason inbox : String) (live : String → m Bool)
    (h : stopPlan rows.toList id = .ok inbox) :
    stopM (fun _ _ => pure rows) monoNanosNow sendInbox dir id reason live = (do
      let n ← monoNanosNow
      let _ ← sendInbox inbox (LungSpec.Provenance.stopItemId n) (LungSpec.Provenance.stopText n reason)
      pure (.ok ())) := by
  simp [stopM, h]

/-- `stopAllM` on an empty index stops nothing and returns `[]`. -/
theorem stopAllM_nil {m : Type → Type} [Monad m] [LawfulMonad m]
    (realPathOrSelf : String → m System.FilePath)
    (pathExists : System.FilePath → m Bool)
    (stopOne : System.FilePath → String → String → (String → m Bool) → m (Except String Unit))
    (dir : System.FilePath) (below : String) (live : String → m Bool) :
    stopAllM (fun _ _ => pure #[]) realPathOrSelf pathExists stopOne dir below live = (do
      let _ ← realPathOrSelf below
      pure []) := by
  simp [stopAllM, LungSpec.Off.stopTargets]

/-- `homeM` resolves `RoleGuard.lungHomeOf` with `/ "instances"`. -/
theorem homeM_eq {m : Type → Type} [Monad m] [LawfulMonad m]
    (lh h : Option String) :
    homeM (m := m) (fun k => pure (if k == "LUNG_HOME" then lh else if k == "HOME" then h else none)) =
      pure (System.FilePath.mk (LungSpec.RoleGuard.lungHomeOf lh h) / "instances") := by
  simp [homeM]

/-- When `LUNG_HOME` is set, `homeM` returns `lh / "instances"` regardless of `HOME`. -/
theorem homeM_lungHome_set {m : Type → Type} [Monad m] [LawfulMonad m]
    (lh : String) (h : Option String) :
    homeM (m := m) (fun k => pure (if k == "LUNG_HOME" then some lh else if k == "HOME" then h else none)) =
      pure (System.FilePath.mk lh / "instances") := by
  simp [homeM, LungSpec.RoleGuard.lungHomeOf_set]

/-- `offActiveM` checks `queue.off` under `RoleGuard.lungHomeOf` and returns `Off.isOff`. -/
theorem offActiveM_eq {m : Type → Type} [Monad m] [LawfulMonad m]
    (lh h : Option String) (pathExists : System.FilePath → m Bool) :
    offActiveM (fun k => pure (if k == "LUNG_HOME" then lh else if k == "HOME" then h else none)) pathExists =
      (do
        let b ← pathExists (System.FilePath.mk (LungSpec.RoleGuard.lungHomeOf lh h) / "queue.off")
        pure (LungSpec.Off.isOff b)) := by
  simp [offActiveM]

/-- When `getEnv k` returns `none`, `envMsM` returns the fallback `d`. -/
theorem envMsM_none {m : Type → Type} [Monad m] [LawfulMonad m] (k : String) (d : Nat) :
    envMsM (m := m) (fun _ => pure none) k d = pure d := by
  simp [envMsM, LungSpec.RoleGuard.parseNat_none]

/-- When `LUNG_DEAD_MS` is unset, `boundsM` returns `{ deadAfter := 30000 }`. -/
theorem boundsM_default {m : Type → Type} [Monad m] [LawfulMonad m] :
    boundsM (m := m) (fun _ => pure none) = pure { deadAfter := 30000 } := by
  simp [boundsM, envMsM, LungSpec.RoleGuard.parseNat_none]

/-- When `<journal>.beat` is absent, `readBeatM` returns `none`. -/
theorem readBeatM_none {m : Type → Type} [Monad m] [LawfulMonad m] (journal : String) :
    readBeatM (m := m) (fun _ => pure none) journal = pure none := by
  simp [readBeatM]

/-- When `<journal>.beat` is present with content `s`, `readBeatM` parses it with `Beat.parse`. -/
theorem readBeatM_some {m : Type → Type} [Monad m] [LawfulMonad m] (journal s : String) :
    readBeatM (m := m) (fun _ => pure (some s)) journal = pure (LungSpec.Heartbeat.Beat.parse s) := by
  simp [readBeatM]

/-- `emitBeatM` constructs `mkBeat`, updates progress, writes `.beat.tmp`, and renames to `.beat`. -/
theorem emitBeatM_eq {m : Type → Type} [Monad m] [LawfulMonad m]
    (c t seq now count : Nat) (head : String)
    (setProg : Nat → Nat → m Unit)
    (writeFile : System.FilePath → String → m Unit)
    (renameFile : System.FilePath → System.FilePath → m Unit)
    (journal : String) (ended : Bool) :
    emitBeatM (pure (c, t)) setProg (pure seq) (pure now) (pure count) (pure head) writeFile renameFile journal ended =
      (do
        let x := LungSpec.Heartbeat.mkBeat seq now count c t ended head
        setProg x.count x.progressAt
        writeFile (journal ++ ".beat.tmp") (x.render ++ "\n")
        renameFile (journal ++ ".beat.tmp") (journal ++ ".beat")) := by
  simp [emitBeatM]

/-- When `waited + 100 < period`, `beatLoopStepM` sleeps without emitting and returns `waited + 100`. -/
theorem beatLoopStepM_wait {m : Type → Type} [Monad m] [LawfulMonad m]
    (sleep100 : m Unit) (tryEmit : m Unit) (period waited : Nat)
    (h : waited + 100 < period) :
    beatLoopStepM sleep100 tryEmit period waited = (do sleep100; pure (waited + 100)) := by
  have hge : ¬ (waited + 100 ≥ period) := by omega
  simp [beatLoopStepM, hge]

/-- When `waited + 100 ≥ period`, `beatLoopStepM` sleeps, emits, and resets `waited` to `0`. -/
theorem beatLoopStepM_emit {m : Type → Type} [Monad m] [LawfulMonad m]
    (sleep100 : m Unit) (tryEmit : m Unit) (period waited : Nat)
    (h : waited + 100 ≥ period) :
    beatLoopStepM sleep100 tryEmit period waited = (do sleep100; tryEmit; pure 0) := by
  simp [beatLoopStepM, h]

/-- `startBeatM` emits the initial `ended = false` beat, spawns the sidecar loop, and returns the clean-exit finalizer. -/
theorem startBeatM_eq {m : Type → Type} [Monad m] [LawfulMonad m] {T : Type}
    (getEnv : String → m (Option String))
    (jrCount : m Nat)
    (wallMs : m Nat)
    (initRefs : Nat → Nat → m (m (Nat × Nat) × (Nat → Nat → m Unit) × m Nat))
    (jrHead : m String)
    (writeFile : System.FilePath → String → m Unit)
    (renameFile : System.FilePath → System.FilePath → m Unit)
    (spawnLoop : Nat → (m Unit) → m T)
    (setLeaving : m Unit)
    (waitTask : T → m Unit)
    (tryEmit : (Bool → m Unit) → m Unit)
    (journal : String) :
    startBeatM getEnv jrCount wallMs initRefs jrHead writeFile renameFile spawnLoop setLeaving waitTask tryEmit journal =
      (do
        let period ← envMsM getEnv "LUNG_BEAT_MS" 10000
        let c0 ← jrCount
        let t0 ← wallMs
        let (getProg, setProg, nextSeq) ← initRefs c0 t0
        let emit := emitBeatM getProg setProg nextSeq wallMs jrCount jrHead writeFile renameFile journal
        emit false
        let task ← spawnLoop period (tryEmit (fun ended => emit ended))
        pure (do setLeaving; waitTask task; emit true)) := rfl

/-- Non-vacuity witnesses on `Id`. -/
example : entriesM (m := Id) (fun _ => false) (fun _ => ["a.json"]) (fun _ => "") "." = #[] := rfl

example :
    (let i : Instance := { id := "solo-0", role := "solo", journal := "/j", inbox := "/j.inbox", started := 1 }
     stopM (m := Id) (fun _ _ => #[(i, false)]) 10 (fun _ _ _ => true) "." "solo-0" "why" (fun _ => false)) =
      .error "solo-0 is not running" := rfl

example :
    (let i : Instance := { id := "solo-0", role := "solo", journal := "/j", inbox := "/j.inbox", started := 1 }
     stopM (m := Id) (fun _ _ => #[(i, true)]) 10 (fun _ _ _ => true) "." "solo-0" "why" (fun _ => true)) =
      .ok () := rfl

example :
    (let i : Instance := { id := "solo-0", role := "solo", journal := "/j", inbox := "/j.inbox", started := 1 }
     retireM (m := Id) (fun _ => #[(i, false)]) (fun _ _ => ()) "." "solo-0") = true := rfl

example :
    (let i : Instance := { id := "solo-0", role := "solo", journal := "/j", inbox := "/j.inbox", started := 1 }
     progressVerdictM (m := Id) (pure ⟨"m", "u", "", 100⟩) (fun _ _ _ _ => none) LungSpec.Judge.Thresholds.default i true none 10) = .wait := rfl

example :
    (let i : Instance := { id := "solo-0", role := "solo", journal := "/j", inbox := "/j.inbox", started := 1 }
     let b := LungSpec.Heartbeat.mkBeat 1 50 1 1 50 false "h"
     progressVerdictM (m := Id) (pure ⟨"m", "u", "", 100⟩) (fun _ _ _ _ => none) LungSpec.Judge.Thresholds.default i true (some b) 100) = .wait :=
  progressVerdictM_no_call (m := Id) ⟨"m", "u", "", 100⟩ (fun _ _ _ _ => none) LungSpec.Judge.Thresholds.default
    { id := "solo-0", role := "solo", journal := "/j", inbox := "/j.inbox", started := 1 }
    (LungSpec.Heartbeat.mkBeat 1 50 1 1 50 false "h") 100 rfl (Or.inr rfl)

example :
    stopAllM (m := Id) (fun _ _ => #[]) (fun s => System.FilePath.mk s) (fun _ => false)
      (fun _ _ _ _ => .ok ()) "." "/below" (fun _ => false) = [] := rfl

example :
    homeM (m := Id) (fun k => if k == "LUNG_HOME" then some "/l" else none) =
      System.FilePath.mk "/l" / "instances" := rfl

example :
    offActiveM (m := Id) (fun _ => none) (fun _ => true) = true := rfl

example :
    boundsM (m := Id) (fun _ => none) = { deadAfter := 30000 } := rfl

example :
    readBeatM (m := Id) (fun _ => none) "/j" = none := rfl

example :
    beatLoopStepM (m := Id) () () 1000 0 = 100 := rfl

example :
    beatLoopStepM (m := Id) () () 1000 900 = 0 := rfl

#guard
  (Id.run (StateT.run
    (emitBeatM (pure (1, 50)) (fun c t => modify (· ++ [s!"prog:{c}:{t}"])) (pure 0) (pure 100) (pure 2) (pure "h")
      (fun p _ => modify (· ++ [s!"write:{p}"]))
      (fun a b => modify (· ++ [s!"rename:{a}->{b}"]))
      "/j" false) [])) ==
    ((), ["prog:2:100", "write:/j.beat.tmp", "rename:/j.beat.tmp->/j.beat"])

#guard
  (Id.run (StateT.run
    (do
      let fin ← startBeatM (T := Unit) (fun _ => pure none) (pure 2) (pure 100)
        (fun c0 t0 => pure (pure (c0, t0), fun c t => modify (· ++ [s!"prog:{c}:{t}"]), pure 0))
        (pure "h")
        (fun p _ => modify (· ++ [s!"write:{p}"]))
        (fun a b => modify (· ++ [s!"rename:{a}->{b}"]))
        (fun _ body => do body; pure ())
        (modify (· ++ ["leaving"]))
        (fun _ => modify (· ++ ["wait"]))
        (fun emit => emit false)
        "/j"
      fin) [])) ==
    ((), [
      "prog:2:100", "write:/j.beat.tmp", "rename:/j.beat.tmp->/j.beat",
      "prog:2:100", "write:/j.beat.tmp", "rename:/j.beat.tmp->/j.beat",
      "leaving", "wait",
      "prog:2:100", "write:/j.beat.tmp", "rename:/j.beat.tmp->/j.beat"
    ])


/-! ### Hook-bundle wrappers (`InstanceHooks`) -/

/-- Port bundle for `Lung.Instances`, decoupling `impl/` from building wrapper lambdas around
`homeM`, `offActiveM`, `boundsM`, `readBeatM`, `entriesM`, `registerM`, `listM`, `progressVerdictM`,
`lsRowsM`, `retireM`, `stopM`, `stopAllM`, and `startBeatM`. -/
structure InstanceHooks (m : Type → Type) (Tsk : Type) where
  getEnv          : String → m (Option String)
  pathExists      : System.FilePath → m Bool
  sortedNames     : System.FilePath → m (List String)
  readFile        : System.FilePath → m String
  readFileOpt     : System.FilePath → m (Option String)
  createDirAll    : System.FilePath → m Unit
  realPathOrDot   : System.FilePath → m System.FilePath
  realPathOrSelf  : String → m System.FilePath
  monoMsNow       : m Nat
  writeFile       : System.FilePath → String → m Unit
  renameFile      : System.FilePath → System.FilePath → m Unit
  monoNanosNow    : m Nat
  wallMs          : m Nat
  judgeConfig     : m LungSpec.JudgeRead.Config
  sendJudge       : String → String → UInt32 → Option String → m (Option Json)
  println         : String → m Unit
  sendInbox       : System.FilePath → String → String → m Bool
  defaultLive     : String → m Bool
  initRefs        : Nat → Nat → m (m (Nat × Nat) × (Nat → Nat → m Unit) × m Nat)
  isLeaving       : m Bool
  setLeaving      : m Unit
  sleep100        : m Unit
  spawnDedicated  : m Unit → m Tsk
  waitTask        : Tsk → m Unit
  tryEmit         : (Bool → m Unit) → m Unit
  fail            : {α : Type} → String → m α

/-- Build an `InstanceHooks m Tsk` from raw `BaseIO`/`IO`-style primitives without wrapper lambdas in `impl/`. -/
def mkInstanceHooks {m base : Type → Type} {ε Tsk R : Type} {Ref : Type → Type}
    [Monad m] [MonadExcept ε m] [MonadLiftT base m]
    (getEnv : String → base (Option String))
    (pathExists : System.FilePath → base Bool)
    (sortedEntries : System.FilePath → m (Array IO.FS.DirEntry))
    (readFile : System.FilePath → m String)
    (createDirAll : System.FilePath → m Unit)
    (realPath : System.FilePath → m System.FilePath)
    (monoMsNow : base Nat)
    (writeFile : System.FilePath → String → m Unit)
    (renameFile : System.FilePath → System.FilePath → m Unit)
    (monoNanosNow : base Nat)
    (wallMs : m Nat)
    (judgeConfig : m LungSpec.JudgeRead.Config)
    (sendJudge : String → String → UInt32 → Option String → m (Option Json))
    (println : String → m Unit)
    (sendInbox : System.FilePath → String → String → m Bool)
    (defaultLive : String → m Bool)
    (mkRef : {α : Type} → α → base (Ref α))
    (getRef : {α : Type} → Ref α → base α)
    (setRef : {α : Type} → Ref α → α → base Unit)
    (modifyGetRef : {α β : Type} → Ref α → (α → β × α) → base β)
    (getLeaving : base Bool)
    (setLeaving : Bool → base Unit)
    (sleep : UInt32 → base Unit)
    (spawnDedicated : m Unit → base Tsk)
    (waitTask : Tsk → base R)
    (mkErr : String → ε) : InstanceHooks m Tsk where
  getEnv := fun k => liftM (getEnv k)
  pathExists := fun p => liftM (pathExists p)
  sortedNames := fun d => (fun arr => arr.toList.map (·.fileName)) <$> sortedEntries d
  readFile := readFile
  readFileOpt := fun p => tryCatch (some <$> readFile p) (fun _ => pure none)
  createDirAll := createDirAll
  realPathOrDot := fun p => tryCatch (realPath p) (fun _ => pure ".")
  realPathOrSelf := fun s => tryCatch (realPath (System.FilePath.mk s)) (fun _ => pure (System.FilePath.mk s))
  monoMsNow := liftM monoMsNow
  writeFile := writeFile
  renameFile := renameFile
  monoNanosNow := liftM monoNanosNow
  wallMs := wallMs
  judgeConfig := judgeConfig
  sendJudge := sendJudge
  println := println
  sendInbox := sendInbox
  defaultLive := defaultLive
  initRefs := fun c0 t0 => do
    let prog ← liftM (mkRef (c0, t0))
    let seq ← liftM (mkRef (0 : Nat))
    pure (liftM (getRef prog), fun c t => liftM (setRef prog (c, t)), liftM (modifyGetRef seq fun q => (q, q + 1)))
  isLeaving := liftM getLeaving
  setLeaving := liftM (setLeaving true)
  sleep100 := liftM (sleep 100)
  spawnDedicated := fun act => liftM (spawnDedicated act)
  waitTask := fun t => do let _ ← liftM (waitTask t); pure ()
  tryEmit := fun emit => tryCatch (emit false) (fun _ => pure ())
  fail := fun msg => throw (mkErr msg)

/-- Hook-bundled `homeM`. -/
def homeH {m : Type → Type} [Monad m] {Tsk : Type} (h : InstanceHooks m Tsk) : m System.FilePath :=
  homeM h.getEnv

/-- Hook-bundled `offActiveM`. -/
def offActiveH {m : Type → Type} [Monad m] {Tsk : Type} (h : InstanceHooks m Tsk) : m Bool :=
  offActiveM h.getEnv h.pathExists

/-- Hook-bundled `entriesM`. -/
def entriesH {m : Type → Type} [Monad m] {Tsk : Type} (h : InstanceHooks m Tsk)
    (dir : System.FilePath) : m (Array Instance) :=
  entriesM h.pathExists h.sortedNames h.readFile dir

/-- Hook-bundled `registerM`. -/
def registerH {m : Type → Type} [Monad m] {Tsk : Type} (h : InstanceHooks m Tsk)
    (dir : System.FilePath) (role journal inbox : String) : m Instance :=
  registerM h.createDirAll h.realPathOrDot (entriesH h) h.monoMsNow h.writeFile h.fail dir role journal inbox

/-- Hook-bundled `listM`. -/
def listH {m : Type → Type} [Monad m] {Tsk : Type} (h : InstanceHooks m Tsk)
    (dir : System.FilePath) (live : String → m Bool := h.defaultLive) : m (Array (Instance × Bool)) :=
  listM (entriesH h) live dir

/-- Hook-bundled `boundsM`. -/
def boundsH {m : Type → Type} [Monad m] {Tsk : Type} (h : InstanceHooks m Tsk) :
    m LungSpec.HeartbeatProgress.Bounds :=
  boundsM h.getEnv

/-- Hook-bundled `progressVerdictM`. -/
def progressVerdictH {m : Type → Type} [Monad m] {Tsk : Type} (h : InstanceHooks m Tsk)
    (i : Instance) (live : Bool) (beat : Option LungSpec.Heartbeat.Beat) (now : Nat) :
    m LungSpec.ProcProgress.Verdict :=
  progressVerdictM h.judgeConfig h.sendJudge LungSpec.Judge.Thresholds.default i live beat now

/-- Hook-bundled `readBeatM`. -/
def readBeatH {m : Type → Type} [Monad m] {Tsk : Type} (h : InstanceHooks m Tsk)
    (journal : String) : m (Option LungSpec.Heartbeat.Beat) :=
  readBeatM h.readFileOpt journal

/-- Hook-bundled `startBeatM` with `beatLoopM` sidecar loop. -/
def startBeatH {m : Type → Type} [Monad m] {Tsk : Type} (h : InstanceHooks m Tsk)
    (jrCount : m Nat) (jrHead : m String) (journal : String) : m (m Unit) :=
  startBeatM h.getEnv jrCount h.wallMs h.initRefs jrHead h.writeFile h.renameFile
    (fun period step => h.spawnDedicated (beatLoopM h.isLeaving h.sleep100 step period 0))
    h.setLeaving h.waitTask h.tryEmit journal

/-- Hook-bundled `lsRowsM`. -/
def lsRowsH {m : Type → Type} [Monad m] {Tsk : Type} (h : InstanceHooks m Tsk)
    (dir : System.FilePath) : m UInt32 :=
  lsRowsM h.wallMs (fun d => listH h d) (readBeatH h) h.pathExists (boundsH h) (progressVerdictH h) h.println dir

/-- Hook-bundled `retireM`. -/
def retireH {m : Type → Type} [Monad m] {Tsk : Type} (h : InstanceHooks m Tsk)
    (dir : System.FilePath) (id : String) : m Bool :=
  retireM (fun d => listH h d) h.writeFile dir id

/-- Hook-bundled `stopM`. -/
def stopH {m : Type → Type} [Monad m] {Tsk : Type} (h : InstanceHooks m Tsk)
    (dir : System.FilePath) (id reason : String) (live : String → m Bool := h.defaultLive) :
    m (Except String Unit) :=
  stopM (fun d l => listH h d l) h.monoNanosNow
    (fun ib itemId text => h.sendInbox (System.FilePath.mk ib) itemId text)
    dir id reason live

/-- Hook-bundled `stopAllM`. -/
def stopAllH {m : Type → Type} [Monad m] {Tsk : Type} (h : InstanceHooks m Tsk)
    (dir : System.FilePath) (below : String) (live : String → m Bool := h.defaultLive) :
    m (List String) :=
  stopAllM (fun d l => listH h d l) h.realPathOrSelf h.pathExists (fun d i r l => stopH h d i r l) dir below live

/-! ### Hook-bundle theorems and non-vacuity witnesses (`InstanceHooks`) -/

theorem homeH_eq {m : Type → Type} [Monad m] {Tsk : Type} (h : InstanceHooks m Tsk) :
    homeH h = homeM h.getEnv := rfl

theorem offActiveH_eq {m : Type → Type} [Monad m] {Tsk : Type} (h : InstanceHooks m Tsk) :
    offActiveH h = offActiveM h.getEnv h.pathExists := rfl

theorem entriesH_eq {m : Type → Type} [Monad m] {Tsk : Type} (h : InstanceHooks m Tsk)
    (dir : System.FilePath) :
    entriesH h dir = entriesM h.pathExists h.sortedNames h.readFile dir := rfl

theorem registerH_eq {m : Type → Type} [Monad m] {Tsk : Type} (h : InstanceHooks m Tsk)
    (dir : System.FilePath) (role journal inbox : String) :
    registerH h dir role journal inbox =
      registerM h.createDirAll h.realPathOrDot (entriesH h) h.monoMsNow h.writeFile h.fail dir role journal inbox := rfl

theorem listH_eq {m : Type → Type} [Monad m] {Tsk : Type} (h : InstanceHooks m Tsk)
    (dir : System.FilePath) (live : String → m Bool) :
    listH h dir live = listM (entriesH h) live dir := rfl

theorem boundsH_eq {m : Type → Type} [Monad m] {Tsk : Type} (h : InstanceHooks m Tsk) :
    boundsH h = boundsM h.getEnv := rfl

theorem progressVerdictH_eq {m : Type → Type} [Monad m] {Tsk : Type} (h : InstanceHooks m Tsk)
    (i : Instance) (live : Bool) (beat : Option LungSpec.Heartbeat.Beat) (now : Nat) :
    progressVerdictH h i live beat now =
      progressVerdictM h.judgeConfig h.sendJudge LungSpec.Judge.Thresholds.default i live beat now := rfl

theorem readBeatH_eq {m : Type → Type} [Monad m] {Tsk : Type} (h : InstanceHooks m Tsk)
    (journal : String) :
    readBeatH h journal = readBeatM h.readFileOpt journal := rfl

theorem startBeatH_eq {m : Type → Type} [Monad m] {Tsk : Type} (h : InstanceHooks m Tsk)
    (jrCount : m Nat) (jrHead : m String) (journal : String) :
    startBeatH h jrCount jrHead journal =
      startBeatM h.getEnv jrCount h.wallMs h.initRefs jrHead h.writeFile h.renameFile
        (fun period step => h.spawnDedicated (beatLoopM h.isLeaving h.sleep100 step period 0))
        h.setLeaving h.waitTask h.tryEmit journal := rfl

theorem lsRowsH_eq {m : Type → Type} [Monad m] {Tsk : Type} (h : InstanceHooks m Tsk)
    (dir : System.FilePath) :
    lsRowsH h dir =
      lsRowsM h.wallMs (fun d => listH h d) (readBeatH h) h.pathExists (boundsH h) (progressVerdictH h) h.println dir := rfl

theorem retireH_eq {m : Type → Type} [Monad m] {Tsk : Type} (h : InstanceHooks m Tsk)
    (dir : System.FilePath) (id : String) :
    retireH h dir id = retireM (fun d => listH h d) h.writeFile dir id := rfl

theorem stopH_eq {m : Type → Type} [Monad m] {Tsk : Type} (h : InstanceHooks m Tsk)
    (dir : System.FilePath) (id reason : String) (live : String → m Bool) :
    stopH h dir id reason live =
      stopM (fun d l => listH h d l) h.monoNanosNow
        (fun ib itemId text => h.sendInbox (System.FilePath.mk ib) itemId text)
        dir id reason live := rfl

theorem stopAllH_eq {m : Type → Type} [Monad m] {Tsk : Type} (h : InstanceHooks m Tsk)
    (dir : System.FilePath) (below : String) (live : String → m Bool) :
    stopAllH h dir below live =
      stopAllM (fun d l => listH h d l) h.realPathOrSelf h.pathExists (fun d i r l => stopH h d i r l) dir below live := rfl

theorem mkInstanceHooks_getEnv {m base : Type → Type} {ε Tsk R : Type} {Ref : Type → Type}
    [Monad m] [MonadExcept ε m] [MonadLiftT base m]
    (getEnv : String → base (Option String))
    (pathExists : System.FilePath → base Bool)
    (sortedEntries : System.FilePath → m (Array IO.FS.DirEntry))
    (readFile : System.FilePath → m String)
    (createDirAll : System.FilePath → m Unit)
    (realPath : System.FilePath → m System.FilePath)
    (monoMsNow : base Nat)
    (writeFile : System.FilePath → String → m Unit)
    (renameFile : System.FilePath → System.FilePath → m Unit)
    (monoNanosNow : base Nat)
    (wallMs : m Nat)
    (judgeConfig : m LungSpec.JudgeRead.Config)
    (sendJudge : String → String → UInt32 → Option String → m (Option Json))
    (println : String → m Unit)
    (sendInbox : System.FilePath → String → String → m Bool)
    (defaultLive : String → m Bool)
    (mkRef : {α : Type} → α → base (Ref α))
    (getRef : {α : Type} → Ref α → base α)
    (setRef : {α : Type} → Ref α → α → base Unit)
    (modifyGetRef : {α β : Type} → Ref α → (α → β × α) → base β)
    (getLeaving : base Bool)
    (setLeaving : Bool → base Unit)
    (sleep : UInt32 → base Unit)
    (spawnDedicated : m Unit → base Tsk)
    (waitTask : Tsk → base R)
    (mkErr : String → ε) (k : String) :
    (mkInstanceHooks getEnv pathExists sortedEntries readFile createDirAll realPath monoMsNow
      writeFile renameFile monoNanosNow wallMs judgeConfig sendJudge println sendInbox defaultLive
      mkRef getRef setRef modifyGetRef getLeaving setLeaving sleep spawnDedicated waitTask mkErr).getEnv k =
      liftM (getEnv k) := rfl

theorem mkInstanceHooks_fail {m base : Type → Type} {ε Tsk R : Type} {Ref : Type → Type}
    [Monad m] [MonadExcept ε m] [MonadLiftT base m]
    (getEnv : String → base (Option String))
    (pathExists : System.FilePath → base Bool)
    (sortedEntries : System.FilePath → m (Array IO.FS.DirEntry))
    (readFile : System.FilePath → m String)
    (createDirAll : System.FilePath → m Unit)
    (realPath : System.FilePath → m System.FilePath)
    (monoMsNow : base Nat)
    (writeFile : System.FilePath → String → m Unit)
    (renameFile : System.FilePath → System.FilePath → m Unit)
    (monoNanosNow : base Nat)
    (wallMs : m Nat)
    (judgeConfig : m LungSpec.JudgeRead.Config)
    (sendJudge : String → String → UInt32 → Option String → m (Option Json))
    (println : String → m Unit)
    (sendInbox : System.FilePath → String → String → m Bool)
    (defaultLive : String → m Bool)
    (mkRef : {α : Type} → α → base (Ref α))
    (getRef : {α : Type} → Ref α → base α)
    (setRef : {α : Type} → Ref α → α → base Unit)
    (modifyGetRef : {α β : Type} → Ref α → (α → β × α) → base β)
    (getLeaving : base Bool)
    (setLeaving : Bool → base Unit)
    (sleep : UInt32 → base Unit)
    (spawnDedicated : m Unit → base Tsk)
    (waitTask : Tsk → base R)
    (mkErr : String → ε) {α : Type} (msg : String) :
    (mkInstanceHooks getEnv pathExists sortedEntries readFile createDirAll realPath monoMsNow
      writeFile renameFile monoNanosNow wallMs judgeConfig sendJudge println sendInbox defaultLive
      mkRef getRef setRef modifyGetRef getLeaving setLeaving sleep spawnDedicated waitTask mkErr).fail (α := α) msg =
      throw (mkErr msg) := rfl

private def sampleInstanceHooks (lh : Option String) (existsVal : Bool) (entryJson : Option String) :
    InstanceHooks (Except String) Unit :=
  mkInstanceHooks (m := Except String) (base := Id) (Ref := fun α => α)
    (fun k => if k == "LUNG_HOME" then lh else none)
    (fun _ => existsVal)
    (fun _ => pure (match entryJson with | some _ => #[{ root := ".", fileName := "solo-0.json" }] | none => #[]))
    (fun _ => match entryJson with | some s => pure s | none => .error "missing")
    (fun _ => pure ())
    (fun p => pure p)
    100
    (fun _ _ => pure ())
    (fun _ _ => pure ())
    200
    (pure 300)
    (pure ⟨"m", "u", "", 100⟩)
    (fun _ _ _ _ => pure none)
    (fun _ => pure ())
    (fun _ _ _ => pure true)
    (fun _ => pure false)
    (fun a => a)
    (fun r => r)
    (fun _ _ => ())
    (fun r f => (f r).1)
    true
    (fun _ => ())
    (fun _ => ())
    (fun _ => ())
    (fun _ => ())
    id

example :
    (match homeH (sampleInstanceHooks (some "/lh") false none) with
      | .ok p => p.toString == "/lh/instances"
      | .error _ => false) = true := by
  native_decide

example :
    (match offActiveH (sampleInstanceHooks (some "/lh") true none) with
      | .ok b => b
      | .error _ => false) = true := by
  native_decide

example :
    (match boundsH (sampleInstanceHooks none false none) with
      | .ok b => b.deadAfter == 30000
      | .error _ => false) = true := by
  native_decide

example :
    (match readBeatH (sampleInstanceHooks none false none) "/j" with
      | .ok none => true
      | _ => false) = true := by
  native_decide

example :
    (match entriesH (sampleInstanceHooks none false none) "." with
      | .ok arr => arr.isEmpty
      | .error _ => false) = true := by
  native_decide

example :
    (match registerH (sampleInstanceHooks none false none) "." "solo" "/j" "/j.inbox" with
      | .ok i => i.role == "solo" && i.inbox == "/j.inbox"
      | .error _ => false) = true := by
  native_decide

example :
    (match lsRowsH (sampleInstanceHooks none false none) "." with
      | .ok code => code == 0
      | .error _ => false) = true := by
  native_decide

example :
    (match retireH (sampleInstanceHooks none false none) "." "solo-0" with
      | .ok b => !b
      | .error _ => false) = true := by
  native_decide

example :
    (match stopH (sampleInstanceHooks none false none) "." "solo-0" "why" with
      | .ok (.error msg) => !msg.isEmpty
      | _ => false) = true := by
  native_decide

example :
    (match stopAllH (sampleInstanceHooks none false none) "." "/below" with
      | .ok ids => ids.isEmpty
      | .error _ => false) = true := by
  native_decide

example :
    (match startBeatH (sampleInstanceHooks none false none) (pure 2) (pure "h") "/j" with
      | .ok fin => match fin with | .ok () => true | .error _ => false
      | .error _ => false) = true := by
  native_decide

/-! ### `IO` hook-bundle assembly and wrappers (`ioInstanceHooks`, `io*`) -/

/-- Assemble `InstanceHooks IO (_root_.Task (Except IO.Error Unit))` from domain callbacks, keeping
`IO.getEnv`, `System.FilePath.pathExists`, `IO.FS.*`, `IO.monoMsNow`, `IO.monoNanosNow`,
`IO.println`, `IO.mkRef`/`ST.Ref.*`, `IO.sleep`, `IO.asTask`, `IO.wait`, and `IO.userError`
inside `LungSpec.InstancesRead`. -/
def ioInstanceHooks
    (sortedEntries : System.FilePath → IO (Array IO.FS.DirEntry))
    (wallMs : IO Nat)
    (judgeConfig : IO LungSpec.JudgeRead.Config)
    (sendJudge : String → String → UInt32 → Option String → IO (Option Json))
    (sendInbox : System.FilePath → String → String → IO Bool)
    (defaultLive : String → IO Bool)
    (leavingRef : IO.Ref Bool) : InstanceHooks IO (_root_.Task (Except IO.Error Unit)) :=
  mkInstanceHooks
    IO.getEnv System.FilePath.pathExists sortedEntries IO.FS.readFile
    IO.FS.createDirAll IO.FS.realPath IO.monoMsNow IO.FS.writeFile IO.FS.rename
    IO.monoNanosNow wallMs judgeConfig sendJudge
    IO.println sendInbox defaultLive
    IO.mkRef ST.Ref.get ST.Ref.set ST.Ref.modifyGet
    leavingRef.get leavingRef.set IO.sleep (IO.asTask (prio := .dedicated)) IO.wait
    IO.userError

theorem ioInstanceHooks_fields
    (sortedEntries : System.FilePath → IO (Array IO.FS.DirEntry))
    (wallMs : IO Nat)
    (judgeConfig : IO LungSpec.JudgeRead.Config)
    (sendJudge : String → String → UInt32 → Option String → IO (Option Json))
    (sendInbox : System.FilePath → String → String → IO Bool)
    (defaultLive : String → IO Bool)
    (leavingRef : IO.Ref Bool) :
    let h := ioInstanceHooks sortedEntries wallMs judgeConfig sendJudge sendInbox defaultLive leavingRef
    h.wallMs = wallMs ∧ h.judgeConfig = judgeConfig ∧ h.sendJudge = sendJudge ∧
      h.sendInbox = sendInbox ∧ h.defaultLive = defaultLive :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- `IO` wrapper for `homeH`. -/
def ioHome (h : InstanceHooks IO (_root_.Task (Except IO.Error Unit))) : IO System.FilePath :=
  homeH h

theorem ioHome_eq (h : InstanceHooks IO (_root_.Task (Except IO.Error Unit))) :
    ioHome h = homeH h := rfl

/-- `IO` wrapper for `offActiveH`. -/
def ioOffActive (h : InstanceHooks IO (_root_.Task (Except IO.Error Unit))) : IO Bool :=
  offActiveH h

theorem ioOffActive_eq (h : InstanceHooks IO (_root_.Task (Except IO.Error Unit))) :
    ioOffActive h = offActiveH h := rfl

/-- `IO` wrapper for `entriesH`. -/
def ioEntries (h : InstanceHooks IO (_root_.Task (Except IO.Error Unit))) (dir : System.FilePath) : IO (Array Instance) :=
  entriesH h dir

theorem ioEntries_eq (h : InstanceHooks IO (_root_.Task (Except IO.Error Unit))) (dir : System.FilePath) :
    ioEntries h dir = entriesH h dir := rfl

/-- `IO` wrapper for `registerH`. -/
def ioRegister (h : InstanceHooks IO (_root_.Task (Except IO.Error Unit)))
    (dir : System.FilePath) (role journal inbox : String) : IO Instance :=
  registerH h dir role journal inbox

theorem ioRegister_eq (h : InstanceHooks IO (_root_.Task (Except IO.Error Unit)))
    (dir : System.FilePath) (role journal inbox : String) :
    ioRegister h dir role journal inbox = registerH h dir role journal inbox := rfl

/-- `IO` wrapper for `listH`. -/
def ioList (h : InstanceHooks IO (_root_.Task (Except IO.Error Unit)))
    (dir : System.FilePath) (live : String → IO Bool := h.defaultLive) : IO (Array (Instance × Bool)) :=
  listH h dir live

theorem ioList_eq (h : InstanceHooks IO (_root_.Task (Except IO.Error Unit)))
    (dir : System.FilePath) (live : String → IO Bool) :
    ioList h dir live = listH h dir live := rfl

/-- `IO` wrapper for `boundsH`. -/
def ioBounds (h : InstanceHooks IO (_root_.Task (Except IO.Error Unit))) : IO LungSpec.HeartbeatProgress.Bounds :=
  boundsH h

theorem ioBounds_eq (h : InstanceHooks IO (_root_.Task (Except IO.Error Unit))) :
    ioBounds h = boundsH h := rfl

/-- `IO` wrapper for `progressVerdictH`. -/
def ioProgressVerdict (h : InstanceHooks IO (_root_.Task (Except IO.Error Unit)))
    (i : Instance) (live : Bool) (beat : Option LungSpec.Heartbeat.Beat) (now : Nat) :
    IO LungSpec.ProcProgress.Verdict :=
  progressVerdictH h i live beat now

theorem ioProgressVerdict_eq (h : InstanceHooks IO (_root_.Task (Except IO.Error Unit)))
    (i : Instance) (live : Bool) (beat : Option LungSpec.Heartbeat.Beat) (now : Nat) :
    ioProgressVerdict h i live beat now = progressVerdictH h i live beat now := rfl

/-- `IO` wrapper for `readBeatH`. -/
def ioReadBeat (h : InstanceHooks IO (_root_.Task (Except IO.Error Unit)))
    (journal : String) : IO (Option LungSpec.Heartbeat.Beat) :=
  readBeatH h journal

theorem ioReadBeat_eq (h : InstanceHooks IO (_root_.Task (Except IO.Error Unit))) (journal : String) :
    ioReadBeat h journal = readBeatH h journal := rfl

/-- `IO` wrapper for `startBeatH`. -/
def ioStartBeat (h : InstanceHooks IO (_root_.Task (Except IO.Error Unit)))
    (jrCount : IO Nat) (jrHead : IO String) (journal : String) : IO (IO Unit) :=
  startBeatH h jrCount jrHead journal

theorem ioStartBeat_eq (h : InstanceHooks IO (_root_.Task (Except IO.Error Unit)))
    (jrCount : IO Nat) (jrHead : IO String) (journal : String) :
    ioStartBeat h jrCount jrHead journal = startBeatH h jrCount jrHead journal := rfl

/-- `IO` wrapper for `lsRowsH`. -/
def ioLsRows (h : InstanceHooks IO (_root_.Task (Except IO.Error Unit))) (dir : System.FilePath) : IO UInt32 :=
  lsRowsH h dir

theorem ioLsRows_eq (h : InstanceHooks IO (_root_.Task (Except IO.Error Unit))) (dir : System.FilePath) :
    ioLsRows h dir = lsRowsH h dir := rfl

/-- `IO` wrapper for `retireH`. -/
def ioRetire (h : InstanceHooks IO (_root_.Task (Except IO.Error Unit)))
    (dir : System.FilePath) (id : String) : IO Bool :=
  retireH h dir id

theorem ioRetire_eq (h : InstanceHooks IO (_root_.Task (Except IO.Error Unit)))
    (dir : System.FilePath) (id : String) :
    ioRetire h dir id = retireH h dir id := rfl

/-- `IO` wrapper for `stopH`. -/
def ioStop (h : InstanceHooks IO (_root_.Task (Except IO.Error Unit)))
    (dir : System.FilePath) (id reason : String) (live : String → IO Bool := h.defaultLive) :
    IO (Except String Unit) :=
  stopH h dir id reason live

theorem ioStop_eq (h : InstanceHooks IO (_root_.Task (Except IO.Error Unit)))
    (dir : System.FilePath) (id reason : String) (live : String → IO Bool) :
    ioStop h dir id reason live = stopH h dir id reason live := rfl

/-- `IO` wrapper for `stopAllH`. -/
def ioStopAll (h : InstanceHooks IO (_root_.Task (Except IO.Error Unit)))
    (dir : System.FilePath) (below : String) (live : String → IO Bool := h.defaultLive) :
    IO (List String) :=
  stopAllH h dir below live

theorem ioStopAll_eq (h : InstanceHooks IO (_root_.Task (Except IO.Error Unit)))
    (dir : System.FilePath) (below : String) (live : String → IO Bool) :
    ioStopAll h dir below live = stopAllH h dir below live := rfl

/-- Non-vacuity witnesses for `ioHome_eq`, `ioOffActive_eq`, `ioEntries_eq`, `ioRegister_eq`,
`ioList_eq`, `ioBounds_eq`, `ioProgressVerdict_eq`, `ioReadBeat_eq`, `ioStartBeat_eq`,
`ioLsRows_eq`, `ioRetire_eq`, `ioStop_eq`, and `ioStopAll_eq`. -/
example (h : InstanceHooks IO (_root_.Task (Except IO.Error Unit))) :
    ioHome h = homeH h ∧
      ioOffActive h = offActiveH h ∧
      ioEntries h "." = entriesH h "." ∧
      ioRegister h "." "solo" "/j" "/j.inbox" = registerH h "." "solo" "/j" "/j.inbox" ∧
      ioList h "." h.defaultLive = listH h "." h.defaultLive ∧
      ioBounds h = boundsH h ∧
      ioProgressVerdict h { id := "solo-0", role := "solo", journal := "/j", inbox := "/j.inbox", started := 1 } false none 0 =
        progressVerdictH h { id := "solo-0", role := "solo", journal := "/j", inbox := "/j.inbox", started := 1 } false none 0 ∧
      ioReadBeat h "/j" = readBeatH h "/j" ∧
      ioStartBeat h (pure 0) (pure "") "/j" = startBeatH h (pure 0) (pure "") "/j" ∧
      ioLsRows h "." = lsRowsH h "." ∧
      ioRetire h "." "solo-0" = retireH h "." "solo-0" ∧
      ioStop h "." "solo-0" "why" h.defaultLive = stopH h "." "solo-0" "why" h.defaultLive ∧
      ioStopAll h "." "/below" h.defaultLive = stopAllH h "." "/below" h.defaultLive :=
  ⟨ioHome_eq h, ioOffActive_eq h, ioEntries_eq h ".", ioRegister_eq h "." "solo" "/j" "/j.inbox",
    ioList_eq h "." h.defaultLive, ioBounds_eq h,
    ioProgressVerdict_eq h { id := "solo-0", role := "solo", journal := "/j", inbox := "/j.inbox", started := 1 } false none 0,
    ioReadBeat_eq h "/j", ioStartBeat_eq h (pure 0) (pure "") "/j", ioLsRows_eq h ".",
    ioRetire_eq h "." "solo-0", ioStop_eq h "." "solo-0" "why" h.defaultLive,
    ioStopAll_eq h "." "/below" h.defaultLive⟩

/-! ### Projection-based `IO` wrapper (`ioStartBeatFrom`) -/

/-- `IO` wrapper for `ioStartBeat` taking `countOf` and `headOf` projections so `Lung.Instances.startBeat` is an eta-free `abbrev`. -/
def ioStartBeatFrom {Jr : Type}
    (h : InstanceHooks IO (_root_.Task (Except IO.Error Unit)))
    (countOf : Jr → IO Nat) (headOf : Jr → IO String)
    (jr : Jr) (journal : String) : IO (IO Unit) :=
  ioStartBeat h (countOf jr) (headOf jr) journal

theorem ioStartBeatFrom_eq {Jr : Type}
    (h : InstanceHooks IO (_root_.Task (Except IO.Error Unit)))
    (countOf : Jr → IO Nat) (headOf : Jr → IO String)
    (jr : Jr) (journal : String) :
    ioStartBeatFrom h countOf headOf jr journal =
      ioStartBeat h (countOf jr) (headOf jr) journal := rfl

/-- Non-vacuity witness for `ioStartBeatFrom_eq`. -/
example (h : InstanceHooks IO (_root_.Task (Except IO.Error Unit))) :
    ioStartBeatFrom h (fun _ : Unit => pure 0) (fun _ => pure "") () "/j" =
      ioStartBeat h (pure 0) (pure "") "/j" :=
  ioStartBeatFrom_eq h (fun _ : Unit => pure 0) (fun _ => pure "") () "/j"

end LungSpec.InstancesRead
