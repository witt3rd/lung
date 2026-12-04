import LeanJson.Compat
import LungSpec.AgentProgress
import LungSpec.Instances
import LungSpec.Heartbeat
import LungSpec.HeartbeatProgress
import LungSpec.JudgeRead
import LungSpec.JudgeSteps
import LungSpec.Off
import LungSpec.Provenance
/-! # Reading the instance index and orchestrating instance operations (glue F1c: `Lung.Instances`)

`Instances.entries` chose which files of the index directory are entries (by their name), parsed each and kept the ones that say what an entry says; `Instances.stop` matched the
spec's verdict and acted on each arm; `register`, `list`, `lsRows`, `retire`, and `stopAll` orchestrated filesystem, lock, heartbeat, and inbox ports around the spec's pure decisions.
Here both the pure projections and the monadic orchestration (`entriesM`, `registerM`, `listM`, `lsRowsM`, `retireM`, `stopM`, `stopAllM`) live in `LungSpec.InstancesRead`:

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
  - `stopAllM`: collects retired ids, selects `Off.stopTargets`, and sends `stopM` to each (`stopAllM_nil`, `stopAllM_eq`).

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

end LungSpec.InstancesRead
