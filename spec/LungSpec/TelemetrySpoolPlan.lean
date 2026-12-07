import Std.Time
import LungSpec.TelemetryLifecycle
/-! # `LungSpec.TelemetrySpoolPlan`: pure path, command, rights, and record formatting for `Lung.TelemetrySpool`

`impl/Lung/TelemetrySpool.lean` is a pure I/O boundary: it runs the clock, pid, environment,
git command, filesystem locking, and `IO.Ref`. Every pure construction—access rights,
git `SpawnArgs`, initial account, `SpoolPlan`/`Who`/path assembly, `Except` path guard,
batch text formatting, journal read wrapping, and error messages—lives here as total
functions with theorems and non-vacuity witnesses.

incubating: none (specific to lung's telemetry spool). -/

namespace LungSpec.TelemetrySpoolPlan
open LeanJson.Compat LungSpec.TelemetryLifecycle

/-- Owner-only `rwx` rights for a newly created telemetry spool directory. -/
def dirRights : IO.FileRight := { user := { read := true, write := true, execution := true } }

/-- Owner-only `rw` rights for a telemetry spool `.jsonl` file. -/
def fileRights : IO.FileRight := { user := { read := true, write := true } }

/-- Error raised when a run id is not a single path component (`Cfg.file id = none`). -/
def invalidRunPathErr : IO.Error := IO.userError "the run's name is not one path component"

/-- Initial empty spool account (`lost = 0, data = 0, sunk = 0`). -/
def initAcct : Acct := ⟨0, 0, 0⟩

/-- `git rev-parse HEAD` spawn arguments for reading a checkout's commit. -/
def gitSpawnArgs (dir : String) : IO.Process.SpawnArgs :=
  { cmd := "git", args := commitArgs dir }

/-- Construct `Who` from the host profile, run id, role, pid, env readings, and optional git commit. -/
def mkWho (cfg : Cfg) (prof : Json) (id role : String) (pid : Nat)
    (image commit : Option String) (gitCommit : Option String) : Who :=
  Who.of cfg id (WorkSteps.meOf prof) role pid (pick [image]) (pick [commit, gitCommit])

/-- Format the JSON-lines text to append for a batch, continuing `seq` from the file's existing line count. -/
def formatBatchText (w : Who) (existingContents : String) (xs : List (Nat × TelemetryEvent.Kind)) : String :=
  Batch.text w (lineCount existingContents + 1) xs

/-- Convert a `Std.Time.Timestamp` to milliseconds since the Unix epoch (`Nat`). -/
def timestampToMs (t : Std.Time.Timestamp) : Nat :=
  t.toMillisecondsSinceUnixEpoch.val.toNat

/-- Format the `Who` and optional file path for `open?` given the environment and git readings. -/
def openPlan (cfg : Cfg) (prof : Json) (id role : String) (pid : Nat)
    (image commit gitCommit : Option String) : Who × Option String :=
  (mkWho cfg prof id role pid image commit gitCommit, cfg.file id)

/-- Combine a git process's exit code and stdout into an optional commit string. -/
def gitCommitOf (exitCode : UInt32) (stdout : String) : Option String :=
  commitOf exitCode.toNat stdout

/-- Extract the optional commit string from a nested optional git process output. -/
def gitCommitFromOutput (o : Option (Option IO.Process.Output)) : Option String :=
  match o with
  | some (some out) => gitCommitOf out.exitCode out.stdout
  | _ => none

/-- Pure plan assembled by `open?`: the validated config, envelope `Who`, and optional run file path. -/
structure SpoolPlan where
  cfg : Cfg
  who : Who
  path : Option String

/-- Assemble a `SpoolPlan` from the profile, run/role identity, OS `pid`, env readings, and optional git output. -/
def mkSpoolPlan (cfg : Cfg) (prof : Json) (id role : String) (pid : UInt32)
    (image commit : Option String) (gitOut : Option (Option IO.Process.Output)) : SpoolPlan :=
  let (who, path) := openPlan cfg prof id role pid.toNat image commit (gitCommitFromOutput gitOut)
  { cfg, who, path }

/-- Validate the spool's run file path, returning `invalidRunPathErr` when the run id was invalid. -/
def pathOrErr (p : Option String) : Except IO.Error String :=
  match p with
  | some s => .ok s
  | none => .error invalidRunPathErr

/-- Journal file state when the file does not exist. -/
def journalMissing : Option (Option ByteArray) := none

/-- Journal file state when the file exists but could not be read. -/
def journalReadErr : Option (Option ByteArray) := some none

/-- Journal file state when the file was read into bytes. -/
def journalReadOk (bs : ByteArray) : Option (Option ByteArray) := some (some bs)

/-- Select the journal payload `Mark` given whether the path exists and the result of reading it. -/
def journalMark (model : String) (start : Nat) (file : Option (Option ByteArray)) : Mark :=
  mJournal model start file

/-! ## Theorems and non-vacuity witnesses -/

theorem dirRights_owner_only :
    dirRights.user.read = true ∧ dirRights.user.write = true ∧ dirRights.user.execution = true ∧
    dirRights.group = { read := false, write := false, execution := false } ∧
    dirRights.other = { read := false, write := false, execution := false } :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem fileRights_owner_only :
    fileRights.user.read = true ∧ fileRights.user.write = true ∧ fileRights.user.execution = false ∧
    fileRights.group = { read := false, write := false, execution := false } ∧
    fileRights.other = { read := false, write := false, execution := false } :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem initAcct_zero : initAcct.lost = 0 ∧ initAcct.data = 0 ∧ initAcct.sunk = 0 ∧ initAcct.offered = 0 := by
  decide

theorem gitSpawnArgs_cmd (d : String) :
    (gitSpawnArgs d).cmd = "git" ∧ (gitSpawnArgs d).args = commitArgs d := ⟨rfl, rfl⟩

example : (gitSpawnArgs "/repo").args = #["-C", "/repo", "rev-parse", "HEAD"] := rfl

theorem mkWho_fields (cfg : Cfg) (prof : Json) (id role : String) (pid : Nat)
    (image commit gitCommit : Option String) :
    (mkWho cfg prof id role pid image commit gitCommit).tenant = cfg.tenant ∧
    (mkWho cfg prof id role pid image commit gitCommit).run = id ∧
    (mkWho cfg prof id role pid image commit gitCommit).item = id ∧
    (mkWho cfg prof id role pid image commit gitCommit).«instance» = instanceName (WorkSteps.meOf prof) role pid :=
  ⟨rfl, rfl, rfl, rfl⟩

example :
    let w := mkWho ⟨"/s", "t0"⟩ (Json.mkObj [("id", Json.str "h0")]) "r1" "worker" 7 (some "img1") none (some "c1")
    w.tenant = "t0" ∧ w.run = "r1" ∧ w.item = "r1" ∧ w.«instance» = "h0-worker-7" ∧
    w.image = "img1" ∧ w.commit = "c1" := by
  decide +kernel

theorem formatBatchText_empty_contents (w : Who) (xs : List (Nat × TelemetryEvent.Kind)) :
    formatBatchText w "" xs = Batch.text w 1 xs := by
  simp [formatBatchText, lineCount]

theorem formatBatchText_empty_batch (w : Who) (s : String) :
    formatBatchText w s [] = "" := by
  simp [formatBatchText, Batch.text, stamp]

example : formatBatchText ⟨"t0", "r0", "i0", "w0", "d0", "c0"⟩ "a\nb\n" [] = "" := rfl

theorem openPlan_path (cfg : Cfg) (prof : Json) (id role : String) (pid : Nat)
    (image commit gitCommit : Option String) :
    (openPlan cfg prof id role pid image commit gitCommit).2 = cfg.file id := rfl

example : (openPlan ⟨"/s", "t0"⟩ (Json.mkObj []) "run1" "worker" 1 none none none).2 = some "/s/run1.jsonl" := by
  simp [openPlan, Cfg.file]

example : (openPlan ⟨"/s", "t0"⟩ (Json.mkObj []) "a/b" "worker" 1 none none none).2 = none := by
  simp [openPlan, Cfg.file]

theorem gitCommitOf_zero (out : String) :
    gitCommitOf 0 out = some out.trimAscii.toString := rfl

theorem gitCommitOf_nonzero (c : UInt32) (out : String) (h : c.toNat ≠ 0) :
    gitCommitOf c out = none :=
  commitOf_fail c.toNat out h

example : gitCommitOf 1 "err" = none := gitCommitOf_nonzero 1 "err" (by decide)

theorem gitCommitFromOutput_none : gitCommitFromOutput none = none := rfl

theorem gitCommitFromOutput_some_none : gitCommitFromOutput (some none) = none := rfl

theorem gitCommitFromOutput_zero (out err : String) :
    gitCommitFromOutput (some (some ⟨0, out, err⟩)) = some out.trimAscii.toString := rfl

theorem gitCommitFromOutput_nonzero (c : UInt32) (out err : String) (h : c.toNat ≠ 0) :
    gitCommitFromOutput (some (some ⟨c, out, err⟩)) = none :=
  gitCommitOf_nonzero c out h

example : gitCommitFromOutput (some (some ⟨0, "abc", ""⟩)) = some ("abc".trimAscii.toString) := rfl

theorem mkSpoolPlan_fields (cfg : Cfg) (prof : Json) (id role : String) (pid : UInt32)
    (image commit : Option String) (gitOut : Option (Option IO.Process.Output)) :
    (mkSpoolPlan cfg prof id role pid image commit gitOut).cfg = cfg ∧
    (mkSpoolPlan cfg prof id role pid image commit gitOut).path = cfg.file id ∧
    (mkSpoolPlan cfg prof id role pid image commit gitOut).who =
      mkWho cfg prof id role pid.toNat image commit (gitCommitFromOutput gitOut) :=
  ⟨rfl, rfl, rfl⟩

example :
    let p := mkSpoolPlan ⟨"/s", "t0"⟩ (Json.mkObj [("id", Json.str "h0")]) "r1" "worker" 7 (some "img1") (some "c1") none
    p.path = some "/s/r1.jsonl" ∧ p.who.commit = "c1" ∧ p.who.«instance» = "h0-worker-7" := by
  simp [mkSpoolPlan, openPlan, Cfg.file, mkWho, Who.of, WorkSteps.meOf, WorkSteps.strKey, instanceName, pick, gitCommitFromOutput]
  decide +kernel

theorem pathOrErr_some (s : String) : pathOrErr (some s) = .ok s := rfl

theorem pathOrErr_none : pathOrErr none = .error invalidRunPathErr := rfl

example : pathOrErr (some "/s/r1.jsonl") = .ok "/s/r1.jsonl" := rfl

theorem journalMissing_eq : journalMissing = none := rfl
theorem journalReadErr_eq : journalReadErr = some none := rfl
theorem journalReadOk_eq (bs : ByteArray) : journalReadOk bs = some (some bs) := rfl

theorem journalMark_eq (model : String) (start : Nat) (file : Option (Option ByteArray)) :
    journalMark model start file = .journal model start file := rfl

/-! ## Monadic orchestration (`open?`, `write`, `emitMark`, `appendLocked`, `emitJournal`) -/

/-- Monadic orchestration for `open?`: returns `none` when telemetry is off, otherwise reads git/env/pid and builds `SpoolPlan`. -/
def openPlanM {m : Type → Type} [Monad m]
    (runGit : IO.Process.SpawnArgs → m (Option IO.Process.Output))
    (getEnv : String → m (Option String))
    (getPid : m UInt32)
    (prof : Json) (id role : String) : m (Option SpoolPlan) := do
  let some cfg := Cfg.ofProfile prof | pure none
  let git ← (commitDir prof).mapM fun d => runGit (gitSpawnArgs d)
  let image ← getEnv imageVar
  let commit ← getEnv commitVar
  let pid ← getPid
  pure (some (mkSpoolPlan cfg prof id role pid image commit git))

/-- Monadic orchestration for `open?`: builds the spool handle when `openPlanM` produces a `SpoolPlan`, otherwise `none`. -/
def openM {m : Type → Type} [Monad m] {S : Type}
    (runGit : IO.Process.SpawnArgs → m (Option IO.Process.Output))
    (getEnv : String → m (Option String))
    (getPid : m UInt32)
    (mkSpool : SpoolPlan → m S)
    (prof : Json) (id role : String) : m (Option S) := do
  match ← openPlanM runGit getEnv getPid prof id role with
  | some plan => some <$> mkSpool plan
  | none => pure none

/-- Monadic orchestration for `write`: validates path, ensures spool directory exists with `dirRights` when newly created, and appends formatted batch under `fileRights`. -/
def writeM {m : Type → Type} [Monad m]
    (ofExceptPath : Except IO.Error String → m String)
    (pathExists : String → m Bool)
    (createDirAll : String → m Unit)
    (setRights : String → IO.FileRight → m Unit)
    (appendLocked : String → IO.FileRight → (String → String) → m Unit)
    (plan : SpoolPlan) (xs : List (Nat × TelemetryEvent.Kind)) : m Unit := do
  let path ← ofExceptPath (pathOrErr plan.path)
  let existed ← pathExists plan.cfg.dir
  createDirAll plan.cfg.dir
  unless existed do setRights plan.cfg.dir dirRights
  appendLocked path fileRights (fun existing => formatBatchText plan.who existing xs)

/-- Monadic orchestration for `emitMark`: stamps `Mark.items`, plans pending loss + batch, attempts write, and settles `Acct`. -/
def emitMarkM {m : Type → Type} [Monad m]
    (nowMs : m Nat)
    (getAcct : m Acct)
    (setAcct : Acct → m Unit)
    (tryWriteBatch : List (Nat × TelemetryEvent.Kind) → m Bool)
    (who : Who) (mk : Mark) : m Unit := do
  let t ← nowMs
  let xs := mk.items who t
  let a ← getAcct
  let ok ← match a.plan xs with
    | some ys => tryWriteBatch ys
    | none => pure true
  setAcct (a.settle xs ok)

/-- Monadic orchestration for `appendLocked`: opens for append, sets `rights`, locks handle, reads existing contents, writes formatted text, flushes, and unlocks in `tryFinally`. -/
def appendLockedM {m : Type → Type} [Monad m] {H : Type}
    (openAppend : String → m H)
    (setRights : String → IO.FileRight → m Unit)
    (lockHandle : H → m Unit)
    (readFile : String → m String)
    (putStr : H → String → m Unit)
    (flush : H → m Unit)
    (unlockHandle : H → m Unit)
    (tryFinally : m Unit → m Unit → m Unit)
    (path : String) (rights : IO.FileRight) (format : String → String) : m Unit := do
  let h ← openAppend path
  setRights path rights
  lockHandle h
  tryFinally
    (do
      let existing ← readFile path
      putStr h (format existing)
      flush h)
    (unlockHandle h)

/-- Monadic orchestration for `emitJournal`: checks path existence, reads journal bytes if present, classifies missing/err/ok, and emits the journal `Mark` when `sp` is `some`. -/
def emitJournalM {m : Type → Type} [Monad m] {S : Type}
    (pathExists : String → m Bool)
    (tryReadBinFile : String → m (Option ByteArray))
    (emitMark : S → Mark → m Unit)
    (sp : Option S) (model : String) (start : Nat) (path : String) : m Unit := do
  let file ← if ← pathExists path
    then do
      match ← tryReadBinFile path with
      | some bs => pure (journalReadOk bs)
      | none => pure journalReadErr
    else pure journalMissing
  sp.forM (emitMark · (journalMark model start file))

theorem openPlanM_off {m : Type → Type} [Monad m]
    (runGit : IO.Process.SpawnArgs → m (Option IO.Process.Output))
    (getEnv : String → m (Option String))
    (getPid : m UInt32)
    (prof : Json) (id role : String) (h : Cfg.ofProfile prof = none) :
    openPlanM runGit getEnv getPid prof id role = pure none := by
  simp [openPlanM, h]

theorem openM_off {m : Type → Type} [Monad m] [LawfulMonad m] {S : Type}
    (runGit : IO.Process.SpawnArgs → m (Option IO.Process.Output))
    (getEnv : String → m (Option String))
    (getPid : m UInt32)
    (mkSpool : SpoolPlan → m S)
    (prof : Json) (id role : String) (h : Cfg.ofProfile prof = none) :
    openM runGit getEnv getPid mkSpool prof id role = pure none := by
  simp [openM, openPlanM_off, h]

theorem openPlanM_on_no_commitDir {m : Type → Type} [Monad m] [LawfulMonad m]
    (runGit : IO.Process.SpawnArgs → m (Option IO.Process.Output))
    (prof : Json) (id role : String) (cfg : Cfg) (pid : UInt32) (img cmt : Option String)
    (hcfg : Cfg.ofProfile prof = some cfg) (hdir : commitDir prof = none) :
    openPlanM runGit (fun k => pure (if k = imageVar then img else cmt)) (pure pid) prof id role =
      pure (some (mkSpoolPlan cfg prof id role pid img cmt none)) := by
  have hne : commitVar ≠ imageVar := by decide
  simp [openPlanM, hcfg, hdir, hne]

example :
    openM (m := Id) (fun _ => none) (fun _ => none) (7 : UInt32) (fun p => p) (Json.mkObj []) "r1" "worker" = none := rfl

example :
    let prof := Json.mkObj [("telemetry", Json.mkObj [("spool_dir", Json.str "/s"), ("tenant", Json.str "t0")])]
    let out := openM (m := Id) (fun _ => none)
      (fun k => if k = imageVar then some "img1" else some "c1")
      (7 : UInt32) (fun p => p) prof "r1" "worker"
    out.map (·.path) = some (some "/s/r1.jsonl") := by
  simp [openM, openPlanM, Cfg.ofProfile, Json.getObjVal?, Json.mkObj, SMap.ofList, SMap.insert, SMap.insertEntry, SMap.empty, SMap.get?, SMap.lookup, commitDir, WorkSteps.repoPath, WorkSteps.strKey, mkSpoolPlan, openPlan, Cfg.file, pure, Except.pure]
  decide +kernel

theorem writeM_existed {m : Type → Type} [Monad m] [LawfulMonad m]
    (ofExceptPath : Except IO.Error String → m String)
    (pathExists : String → m Bool)
    (createDirAll : String → m Unit)
    (setRights : String → IO.FileRight → m Unit)
    (appendLocked : String → IO.FileRight → (String → String) → m Unit)
    (plan : SpoolPlan) (xs : List (Nat × TelemetryEvent.Kind)) (p : String)
    (hp : plan.path = some p) (ho : ofExceptPath (.ok p) = pure p)
    (he : pathExists plan.cfg.dir = pure true) :
    writeM ofExceptPath pathExists createDirAll setRights appendLocked plan xs =
      (do
        createDirAll plan.cfg.dir
        appendLocked p fileRights (fun existing => formatBatchText plan.who existing xs)) := by
  simp [writeM, pathOrErr, hp, ho, he]

theorem writeM_new_dir {m : Type → Type} [Monad m] [LawfulMonad m]
    (ofExceptPath : Except IO.Error String → m String)
    (pathExists : String → m Bool)
    (createDirAll : String → m Unit)
    (setRights : String → IO.FileRight → m Unit)
    (appendLocked : String → IO.FileRight → (String → String) → m Unit)
    (plan : SpoolPlan) (xs : List (Nat × TelemetryEvent.Kind)) (p : String)
    (hp : plan.path = some p) (ho : ofExceptPath (.ok p) = pure p)
    (he : pathExists plan.cfg.dir = pure false) :
    writeM ofExceptPath pathExists createDirAll setRights appendLocked plan xs =
      (do
        createDirAll plan.cfg.dir
        setRights plan.cfg.dir dirRights
        appendLocked p fileRights (fun existing => formatBatchText plan.who existing xs)) := by
  simp [writeM, pathOrErr, hp, ho, he]

example :
    let plan : SpoolPlan := ⟨⟨"/s", "t0"⟩, ⟨"t0", "r1", "r1", "h0-worker-7", "img", "c1"⟩, some "/s/r1.jsonl"⟩
    let trace : List String := (writeM (m := StateM (List String))
      (fun | .ok s => pure s | .error _ => pure "")
      (fun _ => pure false)
      (fun d => modify (· ++ [s!"mkdir:{d}"]))
      (fun d _ => modify (· ++ [s!"chmod:{d}"]))
      (fun p _ _ => modify (· ++ [s!"append:{p}"]))
      plan []).run [] |>.2
    trace = ["mkdir:/s", "chmod:/s", "append:/s/r1.jsonl"] := by
  decide +kernel

example :
    let plan : SpoolPlan := ⟨⟨"/s", "t0"⟩, ⟨"t0", "r1", "r1", "h0-worker-7", "img", "c1"⟩, some "/s/r1.jsonl"⟩
    let trace : List String := (writeM (m := StateM (List String))
      (fun | .ok s => pure s | .error _ => pure "")
      (fun _ => pure true)
      (fun d => modify (· ++ [s!"mkdir:{d}"]))
      (fun d _ => modify (· ++ [s!"chmod:{d}"]))
      (fun p _ _ => modify (· ++ [s!"append:{p}"]))
      plan []).run [] |>.2
    trace = ["mkdir:/s", "append:/s/r1.jsonl"] := by
  decide +kernel

theorem emitMarkM_empty {m : Type → Type} [Monad m] [LawfulMonad m]
    (nowMs : m Nat) (getAcct : m Acct) (setAcct : Acct → m Unit)
    (tryWriteBatch : List (Nat × TelemetryEvent.Kind) → m Bool)
    (who : Who) (mk : Mark) (t : Nat) (a : Acct)
    (ht : nowMs = pure t) (ha : getAcct = pure a) (he : mk.items who t = []) :
    emitMarkM nowMs getAcct setAcct tryWriteBatch who mk = setAcct a := by
  simp [emitMarkM, ht, ha, he, Acct.plan, Acct.settle]

theorem emitMarkM_nonempty {m : Type → Type} [Monad m] [LawfulMonad m]
    (nowMs : m Nat) (getAcct : m Acct) (setAcct : Acct → m Unit)
    (tryWriteBatch : List (Nat × TelemetryEvent.Kind) → m Bool)
    (who : Who) (mk : Mark) (t : Nat) (a : Acct) (ok : Bool)
    (ht : nowMs = pure t) (ha : getAcct = pure a) (hne : mk.items who t ≠ [])
    (hw : tryWriteBatch (a.items (mk.items who t)) = pure ok) :
    emitMarkM nowMs getAcct setAcct tryWriteBatch who mk = setAcct (a.settle (mk.items who t) ok) := by
  have hplan : a.plan (mk.items who t) = some (a.items (mk.items who t)) := by
    unfold Acct.plan
    cases h : mk.items who t with
    | nil => exact absurd h hne
    | cons _ _ => rfl
  simp [emitMarkM, ht, ha, hplan, hw]

example :
    let w : Who := ⟨"t0", "r1", "r1", "h0-worker-7", "img", "c1"⟩
    let res := (emitMarkM (m := StateM Acct) (pure 100) get set (fun _ => pure true) w (.supervisor .beat)).run ⟨2, 5, 0⟩
    res.2 = ⟨2, 5, 0⟩ := by
  decide +kernel

example :
    let w : Who := ⟨"t0", "r1", "r1", "h0-worker-7", "img", "c1"⟩
    let res := (emitMarkM (m := StateM Acct) (pure 100) get set (fun _ => pure false) w (.supervisor .renewed)).run ⟨2, 5, 0⟩
    res.2.lost = 3 := by
  decide +kernel

example :
    let w : Who := ⟨"t0", "r1", "r1", "h0-worker-7", "img", "c1"⟩
    let res := (emitMarkM (m := StateM Acct) (pure 100) get set (fun _ => pure true) w (.supervisor .renewed)).run ⟨2, 5, 0⟩
    res.2 = ⟨0, 6, 2⟩ := by
  decide +kernel

theorem appendLockedM_seq {m : Type → Type} [Monad m] [LawfulMonad m] {H : Type}
    (openAppend : String → m H)
    (setRights : String → IO.FileRight → m Unit)
    (lockHandle : H → m Unit)
    (readFile : String → m String)
    (putStr : H → String → m Unit)
    (flush : H → m Unit)
    (unlockHandle : H → m Unit)
    (tryFinally : m Unit → m Unit → m Unit)
    (hfin : ∀ a f, tryFinally a f = (do a; f))
    (path : String) (rights : IO.FileRight) (format : String → String) :
    appendLockedM openAppend setRights lockHandle readFile putStr flush unlockHandle tryFinally path rights format =
      (do
        let h ← openAppend path
        setRights path rights
        lockHandle h
        let existing ← readFile path
        putStr h (format existing)
        flush h
        unlockHandle h) := by
  simp [appendLockedM, hfin]

example :
    let trace : List String := (appendLockedM (m := StateM (List String)) (H := Unit)
      (fun p => modify (· ++ [s!"open:{p}"]))
      (fun p _ => modify (· ++ [s!"chmod:{p}"]))
      (fun _ => modify (· ++ ["lock"]))
      (fun p => do modify (· ++ [s!"read:{p}"]); pure "line1\n")
      (fun _ s => modify (· ++ [s!"put:{s}"]))
      (fun _ => modify (· ++ ["flush"]))
      (fun _ => modify (· ++ ["unlock"]))
      (fun a f => do a; f)
      "/s/r1.jsonl" fileRights (fun s => s ++ "new")).run [] |>.2
    trace = ["open:/s/r1.jsonl", "chmod:/s/r1.jsonl", "lock", "read:/s/r1.jsonl", "put:line1\nnew", "flush", "unlock"] := by
  decide +kernel

theorem emitJournalM_missing {m : Type → Type} [Monad m] [LawfulMonad m] {S : Type}
    (pathExists : String → m Bool)
    (tryReadBinFile : String → m (Option ByteArray))
    (emitMark : S → Mark → m Unit)
    (sp : Option S) (model : String) (start : Nat) (path : String)
    (he : pathExists path = pure false) :
    emitJournalM pathExists tryReadBinFile emitMark sp model start path =
      sp.forM (emitMark · (journalMark model start journalMissing)) := by
  simp [emitJournalM, he]

theorem emitJournalM_read_ok {m : Type → Type} [Monad m] [LawfulMonad m] {S : Type}
    (pathExists : String → m Bool)
    (tryReadBinFile : String → m (Option ByteArray))
    (emitMark : S → Mark → m Unit)
    (sp : Option S) (model : String) (start : Nat) (path : String) (bs : ByteArray)
    (he : pathExists path = pure true) (hr : tryReadBinFile path = pure (some bs)) :
    emitJournalM pathExists tryReadBinFile emitMark sp model start path =
      sp.forM (emitMark · (journalMark model start (journalReadOk bs))) := by
  simp [emitJournalM, he, hr]

theorem emitJournalM_read_err {m : Type → Type} [Monad m] [LawfulMonad m] {S : Type}
    (pathExists : String → m Bool)
    (tryReadBinFile : String → m (Option ByteArray))
    (emitMark : S → Mark → m Unit)
    (sp : Option S) (model : String) (start : Nat) (path : String)
    (he : pathExists path = pure true) (hr : tryReadBinFile path = pure none) :
    emitJournalM pathExists tryReadBinFile emitMark sp model start path =
      sp.forM (emitMark · (journalMark model start journalReadErr)) := by
  simp [emitJournalM, he, hr]

theorem emitJournalM_off {m : Type → Type} [Monad m] [LawfulMonad m] {S : Type}
    (pathExists : String → m Bool)
    (tryReadBinFile : String → m (Option ByteArray))
    (emitMark : S → Mark → m Unit)
    (model : String) (start : Nat) (path : String)
    (he : pathExists path = pure false) :
    emitJournalM pathExists tryReadBinFile emitMark (none : Option S) model start path = pure () := by
  simp [emitJournalM, he, Option.forM]

example :
    let emitted : Option Mark := (emitJournalM (m := StateM (Option Mark)) (S := Unit)
      (fun _ => pure false)
      (fun _ => pure none)
      (fun _ mk => set (some mk))
      (some ()) "m0" 42 "/tmp/j").run none |>.2
    emitted = some (journalMark "m0" 42 journalMissing) := rfl

example :
    let bs : ByteArray := ⟨#[1, 2, 3]⟩
    let emitted : Option Mark := (emitJournalM (m := StateM (Option Mark)) (S := Unit)
      (fun _ => pure true)
      (fun _ => pure (some bs))
      (fun _ mk => set (some mk))
      (some ()) "m0" 42 "/tmp/j").run none |>.2
    emitted = some (journalMark "m0" 42 (journalReadOk bs)) := rfl

example :
    let emitted : Option Mark := (emitJournalM (m := StateM (Option Mark)) (S := Unit)
      (fun _ => pure true)
      (fun _ => pure none)
      (fun _ mk => set (some mk))
      (some ()) "m0" 42 "/tmp/j").run none |>.2
    emitted = some (journalMark "m0" 42 journalReadErr) := rfl

/-! ## Catch and `tryFinally` wrappers (`tryOptM`, `tryBoolM`, `openCatchM`, `appendLockedFinallyM`, `emitMarkCatchM`, `emitJournalCatchM`) -/

/-- Run an action in `m`, returning `some` on success and `none` if it throws. -/
def tryOptM {m : Type → Type} {ε α : Type} [Monad m] [MonadExcept ε m] (act : m α) : m (Option α) :=
  tryCatch (some <$> act) (fun _ => pure none)

/-- Run a `Unit` action in `m`, returning `true` on success and `false` if it throws. -/
def tryBoolM {m : Type → Type} {ε : Type} [Monad m] [MonadExcept ε m] (act : m Unit) : m Bool :=
  tryCatch (do act; pure true) (fun _ => pure false)

/-- `openM` with `tryOptM` wrapping `runGit` so a git failure yields `none` instead of throwing. -/
def openCatchM {m : Type → Type} {ε : Type} [Monad m] [MonadExcept ε m] {S : Type}
    (runGit : IO.Process.SpawnArgs → m IO.Process.Output)
    (getEnv : String → m (Option String))
    (getPid : m UInt32)
    (mkSpool : SpoolPlan → m S)
    (prof : Json) (id role : String) : m (Option S) :=
  openM (fun args => tryOptM (runGit args)) getEnv getPid mkSpool prof id role

/-- `appendLockedM` with `MonadFinally.tryFinally` wrapping the locked write and unlock. -/
def appendLockedFinallyM {m : Type → Type} [Monad m] [MonadFinally m] {H : Type}
    (openAppend : String → m H)
    (setRights : String → IO.FileRight → m Unit)
    (lockHandle : H → m Unit)
    (readFile : String → m String)
    (putStr : H → String → m Unit)
    (flush : H → m Unit)
    (unlockHandle : H → m Unit)
    (path : String) (rights : IO.FileRight) (format : String → String) : m Unit :=
  appendLockedM openAppend setRights lockHandle readFile putStr flush unlockHandle
    (fun a f => tryFinally a f)
    path rights format

/-- `emitMarkM` with `tryBoolM` wrapping `writeBatch` so any write exception is counted as `false`. -/
def emitMarkCatchM {m : Type → Type} {ε : Type} [Monad m] [MonadExcept ε m]
    (nowMs : m Nat)
    (getAcct : m Acct)
    (setAcct : Acct → m Unit)
    (writeBatch : List (Nat × TelemetryEvent.Kind) → m Unit)
    (who : Who) (mk : Mark) : m Unit :=
  emitMarkM nowMs getAcct setAcct (fun ys => tryBoolM (writeBatch ys)) who mk

/-- `emitJournalM` with `tryOptM` wrapping `readBinFile` so a read exception yields `journalReadErr`. -/
def emitJournalCatchM {m : Type → Type} {ε : Type} [Monad m] [MonadExcept ε m] {S : Type}
    (pathExists : String → m Bool)
    (readBinFile : String → m ByteArray)
    (emitMark : S → Mark → m Unit)
    (sp : Option S) (model : String) (start : Nat) (path : String) : m Unit :=
  emitJournalM pathExists (fun p => tryOptM (readBinFile p)) emitMark sp model start path

theorem tryOptM_ok {m : Type → Type} {ε α : Type} [Monad m] [MonadExcept ε m]
    (act : m α) (a : α) (htry : ∀ h, tryCatch (some <$> act) h = pure (some a)) :
    tryOptM act = pure (some a) :=
  htry _

theorem tryOptM_err {ε α : Type} (e : ε) :
    tryOptM (m := Except ε) (α := α) (throw e) = pure none := rfl

example : tryOptM (m := Except String) (pure 42) = .ok (some 42) := rfl
example : tryOptM (m := Except String) (α := Nat) (throw "boom") = .ok none := rfl

theorem tryBoolM_ok {m : Type → Type} {ε : Type} [Monad m] [MonadExcept ε m]
    (act : m Unit) (htry : ∀ h, tryCatch (do act; pure true) h = pure true) :
    tryBoolM act = pure true :=
  htry _

theorem tryBoolM_err {ε : Type} (e : ε) :
    tryBoolM (m := Except ε) (throw e) = pure false := by
  simp [tryBoolM, tryCatch, MonadExcept.tryCatch, tryCatchThe, MonadExceptOf.tryCatch,
    Except.tryCatch, throw, throwThe, MonadExceptOf.throw, Functor.map, Except.map]

example : tryBoolM (m := Except String) (pure ()) = .ok true := rfl
example : tryBoolM (m := Except String) (throw "boom") = .ok false := rfl

theorem openCatchM_off {m : Type → Type} {ε : Type} [Monad m] [LawfulMonad m] [MonadExcept ε m] {S : Type}
    (runGit : IO.Process.SpawnArgs → m IO.Process.Output)
    (getEnv : String → m (Option String))
    (getPid : m UInt32)
    (mkSpool : SpoolPlan → m S)
    (prof : Json) (id role : String) (h : Cfg.ofProfile prof = none) :
    openCatchM runGit getEnv getPid mkSpool prof id role = pure none :=
  openM_off (fun args => tryOptM (runGit args)) getEnv getPid mkSpool prof id role h

example :
    openCatchM (m := Except String) (fun _ => throw "no git") (fun _ => pure none) (pure 7)
      (fun p => pure p) (Json.mkObj []) "r1" "worker" = .ok none := rfl

theorem appendLockedFinallyM_seq {m : Type → Type} [Monad m] [LawfulMonad m] [MonadFinally m] {H : Type}
    (openAppend : String → m H)
    (setRights : String → IO.FileRight → m Unit)
    (lockHandle : H → m Unit)
    (readFile : String → m String)
    (putStr : H → String → m Unit)
    (flush : H → m Unit)
    (unlockHandle : H → m Unit)
    (hfin : ∀ (a f : m Unit), tryFinally a f = (do a; f))
    (path : String) (rights : IO.FileRight) (format : String → String) :
    appendLockedFinallyM openAppend setRights lockHandle readFile putStr flush unlockHandle path rights format =
      (do
        let h ← openAppend path
        setRights path rights
        lockHandle h
        let existing ← readFile path
        putStr h (format existing)
        flush h
        unlockHandle h) :=
  appendLockedM_seq openAppend setRights lockHandle readFile putStr flush unlockHandle
    (fun a f => tryFinally a f) hfin path rights format

example :
    let trace : List String := (appendLockedFinallyM (m := StateM (List String)) (H := Unit)
      (fun p => modify (· ++ [s!"open:{p}"]))
      (fun p _ => modify (· ++ [s!"chmod:{p}"]))
      (fun _ => modify (· ++ ["lock"]))
      (fun p => do modify (· ++ [s!"read:{p}"]); pure "line1\n")
      (fun _ s => modify (· ++ [s!"put:{s}"]))
      (fun _ => modify (· ++ ["flush"]))
      (fun _ => modify (· ++ ["unlock"]))
      "/s/r1.jsonl" fileRights (fun s => s ++ "new")).run [] |>.2
    trace = ["open:/s/r1.jsonl", "chmod:/s/r1.jsonl", "lock", "read:/s/r1.jsonl", "put:line1\nnew", "flush", "unlock"] := by
  decide +kernel

theorem emitMarkCatchM_empty {m : Type → Type} {ε : Type} [Monad m] [LawfulMonad m] [MonadExcept ε m]
    (nowMs : m Nat) (getAcct : m Acct) (setAcct : Acct → m Unit)
    (writeBatch : List (Nat × TelemetryEvent.Kind) → m Unit)
    (who : Who) (mk : Mark) (t : Nat) (a : Acct)
    (ht : nowMs = pure t) (ha : getAcct = pure a) (he : mk.items who t = []) :
    emitMarkCatchM nowMs getAcct setAcct writeBatch who mk = setAcct a :=
  emitMarkM_empty nowMs getAcct setAcct (fun ys => tryBoolM (writeBatch ys)) who mk t a ht ha he

theorem emitMarkCatchM_write_err {ε : Type} (e : ε)
    (nowMs : Except ε Nat) (getAcct : Except ε Acct) (setAcct : Acct → Except ε Unit)
    (who : Who) (mk : Mark) (t : Nat) (a : Acct)
    (ht : nowMs = pure t) (ha : getAcct = pure a) (hne : mk.items who t ≠ []) :
    emitMarkCatchM nowMs getAcct setAcct (fun _ => throw e) who mk = setAcct (a.settle (mk.items who t) false) := by
  refine emitMarkM_nonempty nowMs getAcct setAcct (fun _ => tryBoolM (throw e)) who mk t a false ht ha hne ?_
  exact tryBoolM_err e

example :
    let w : Who := ⟨"t0", "r1", "r1", "h0-worker-7", "img", "c1"⟩
    let res := (emitMarkCatchM (m := StateT Acct (Except String))
      (pure 100) get set (fun _ => throw "disk full") w (.supervisor .renewed)).run ⟨2, 5, 0⟩
    res.map (·.2.lost) = .ok 3 := by
  decide +kernel

theorem emitJournalCatchM_read_err {ε : Type} (e : ε) {S : Type}
    (emitMark : S → Mark → Except ε Unit)
    (sp : Option S) (model : String) (start : Nat) (path : String) :
    emitJournalCatchM (fun _ => pure true) (fun _ => throw e) emitMark sp model start path =
      sp.forM (emitMark · (journalMark model start journalReadErr)) := by
  refine emitJournalM_read_err (fun _ => pure true) (fun p => tryOptM (throw e)) emitMark sp model start path rfl ?_
  exact tryOptM_err e

example :
    let emitted : Except String (Option Mark) := (emitJournalCatchM (m := StateT (Option Mark) (Except String)) (S := Unit)
      (fun _ => pure true)
      (fun _ => throw "eperm")
      (fun _ mk => set (some mk))
      (some ()) "m0" 42 "/tmp/j").run none |>.map (·.2)
    emitted = .ok (some (journalMark "m0" 42 journalReadErr)) := rfl


/-! ## Hook-bundle wiring (`Spool`, `TelemetrySpoolHooks`, `mkTelemetrySpoolHooks`, `*H`) -/

/-- A live telemetry spool handle: the validated `SpoolPlan` and a mutable reference to its loss/data/sunk `Acct`. -/
structure Spool (Ref : Type → Type) where
  plan : SpoolPlan
  acct : Ref Acct

/-- Complete effect-port bundle for `Lung.TelemetrySpool` (eliminating hook-wiring boilerplate in `impl/`). -/
structure TelemetrySpoolHooks (m : Type → Type) (Ref : Type → Type) (Handle Timestamp : Type) where
  now          : m Timestamp
  toMs         : Timestamp → Nat
  runGit       : IO.Process.SpawnArgs → m IO.Process.Output
  getEnv       : String → m (Option String)
  getPid       : m UInt32
  mkAcctRef    : Acct → m (Ref Acct)
  getAcct      : Ref Acct → m Acct
  setAcct      : Ref Acct → Acct → m Unit
  openAppend   : System.FilePath → m Handle
  setRights    : System.FilePath → IO.FileRight → m Unit
  lockHandle   : Handle → m Unit
  readFile     : System.FilePath → m String
  putStr       : Handle → String → m Unit
  flush        : Handle → m Unit
  unlockHandle : Handle → m Unit
  ofExceptPath : Except IO.Error String → m String
  pathExists   : System.FilePath → m Bool
  createDirAll : System.FilePath → m Unit
  readBinFile  : System.FilePath → m ByteArray

/-- Assemble `TelemetrySpoolHooks` from raw OS/IO primitives, lifting `base` actions (such as `BaseIO`) into `m`. -/
def mkTelemetrySpoolHooks {m base : Type → Type} {Ref : Type → Type} {Handle Timestamp : Type}
    [Monad m] [MonadLiftT base m]
    (now          : m Timestamp)
    (toMs         : Timestamp → Nat)
    (runGit       : IO.Process.SpawnArgs → m IO.Process.Output)
    (getEnv       : String → base (Option String))
    (getPid       : base UInt32)
    (mkAcctRef    : Acct → base (Ref Acct))
    (getAcct      : Ref Acct → m Acct)
    (setAcct      : Ref Acct → Acct → m Unit)
    (openHandle   : System.FilePath → IO.FS.Mode → m Handle)
    (setRights    : System.FilePath → IO.FileRight → m Unit)
    (lockHandle   : Handle → m Unit)
    (readFile     : System.FilePath → m String)
    (putStr       : Handle → String → m Unit)
    (flush        : Handle → m Unit)
    (unlockHandle : Handle → m Unit)
    (ofExceptPath : Except IO.Error String → m String)
    (pathExists   : System.FilePath → base Bool)
    (createDirAll : System.FilePath → m Unit)
    (readBinFile  : System.FilePath → m ByteArray) :
    TelemetrySpoolHooks m Ref Handle Timestamp where
  now          := now
  toMs         := toMs
  runGit       := runGit
  getEnv       := fun k => liftM (getEnv k)
  getPid       := liftM getPid
  mkAcctRef    := fun a => liftM (mkAcctRef a)
  getAcct      := getAcct
  setAcct      := setAcct
  openAppend   := fun p => openHandle p .append
  setRights    := setRights
  lockHandle   := lockHandle
  readFile     := readFile
  putStr       := putStr
  flush        := flush
  unlockHandle := unlockHandle
  ofExceptPath := ofExceptPath
  pathExists   := fun p => liftM (pathExists p)
  createDirAll := createDirAll
  readBinFile  := readBinFile

/-- Read the current timestamp in milliseconds using `hk.now` and `hk.toMs`. -/
def nowMsH {m : Type → Type} {Ref : Type → Type} {Handle Timestamp : Type} [Functor m]
    (hk : TelemetrySpoolHooks m Ref Handle Timestamp) : m Nat :=
  hk.toMs <$> hk.now

/-- Open a spool for `(prof, id, role)` via `openCatchM` and `hk`, returning `none` when telemetry is off. -/
def openH {m : Type → Type} {ε : Type} {Ref : Type → Type} {Handle Timestamp : Type}
    [Monad m] [MonadExcept ε m]
    (hk : TelemetrySpoolHooks m Ref Handle Timestamp)
    (prof : Json) (id role : String) : m (Option (Spool Ref)) :=
  openCatchM hk.runGit hk.getEnv hk.getPid
    (fun plan => do pure ({ plan, acct := ← hk.mkAcctRef initAcct } : Spool Ref))
    prof id role

/-- Append formatted text under `rights` and an exclusive handle lock via `appendLockedFinallyM`. -/
def appendLockedH {m : Type → Type} {Ref : Type → Type} {Handle Timestamp : Type}
    [Monad m] [MonadFinally m]
    (hk : TelemetrySpoolHooks m Ref Handle Timestamp)
    (path : String) (rights : IO.FileRight) (format : String → String) : m Unit :=
  appendLockedFinallyM
    (fun p => hk.openAppend ⟨p⟩)
    (fun p r => hk.setRights ⟨p⟩ r)
    hk.lockHandle
    (fun p => hk.readFile ⟨p⟩)
    hk.putStr
    hk.flush
    hk.unlockHandle
    path rights format

/-- Write one batch whole under the spool file's lock via `writeM`. -/
def writeH {m : Type → Type} {Ref : Type → Type} {Handle Timestamp : Type}
    [Monad m] [MonadFinally m]
    (hk : TelemetrySpoolHooks m Ref Handle Timestamp)
    (sp : Spool Ref) (xs : List (Nat × TelemetryEvent.Kind)) : m Unit :=
  writeM
    hk.ofExceptPath
    (fun p => hk.pathExists ⟨p⟩)
    (fun d => hk.createDirAll ⟨d⟩)
    (fun p r => hk.setRights ⟨p⟩ r)
    (appendLockedH hk)
    sp.plan xs

/-- Emit a transition `Mark` to a live `Spool` via `emitMarkCatchM` (total: write errors are counted in `Acct`). -/
def emitMarkH {m : Type → Type} {ε : Type} {Ref : Type → Type} {Handle Timestamp : Type}
    [Monad m] [MonadExcept ε m] [MonadFinally m]
    (hk : TelemetrySpoolHooks m Ref Handle Timestamp)
    (sp : Spool Ref) (mk : Mark) : m Unit :=
  emitMarkCatchM
    (nowMsH hk)
    (hk.getAcct sp.acct)
    (hk.setAcct sp.acct)
    (writeH hk sp)
    sp.plan.who mk

/-- Emit a transition `Mark` for an optional `Spool` (no-op when `none`). -/
def emitH {m : Type → Type} {ε : Type} {Ref : Type → Type} {Handle Timestamp : Type}
    [Monad m] [MonadExcept ε m] [MonadFinally m]
    (hk : TelemetrySpoolHooks m Ref Handle Timestamp)
    (sp : Option (Spool Ref)) (mk : Mark) : m Unit :=
  sp.forM (emitMarkH hk · mk)

/-- Emit a supervisor `VbmDispatcher.RunEvent` for an optional `Spool`. -/
def emitRunH {m : Type → Type} {ε : Type} {Ref : Type → Type} {Handle Timestamp : Type}
    [Monad m] [MonadExcept ε m] [MonadFinally m]
    (hk : TelemetrySpoolHooks m Ref Handle Timestamp)
    (sp : Option (Spool Ref)) (e : VbmDispatcher.RunEvent) : m Unit :=
  emitH hk sp (mRun e)

/-- Emit a run's journal bytes as a `Mark.journal` via `emitJournalCatchM`. -/
def emitJournalH {m : Type → Type} {ε : Type} {Ref : Type → Type} {Handle Timestamp : Type}
    [Monad m] [MonadExcept ε m] [MonadFinally m]
    (hk : TelemetrySpoolHooks m Ref Handle Timestamp)
    (sp : Option (Spool Ref)) (model : String) (start : Nat) (path : String) : m Unit :=
  emitJournalCatchM
    (fun p => hk.pathExists ⟨p⟩)
    (fun p => hk.readBinFile ⟨p⟩)
    (emitMarkH hk)
    sp model start path

/-! ### Theorems and non-vacuity witnesses for `TelemetrySpoolHooks` and `*H` -/

theorem mkTelemetrySpoolHooks_now {m base : Type → Type} {Ref : Type → Type} {Handle Timestamp : Type}
    [Monad m] [MonadLiftT base m]
    (now : m Timestamp) (toMs : Timestamp → Nat)
    (runGit : IO.Process.SpawnArgs → m IO.Process.Output)
    (getEnv : String → base (Option String)) (getPid : base UInt32)
    (mkAcctRef : Acct → base (Ref Acct)) (getAcct : Ref Acct → m Acct) (setAcct : Ref Acct → Acct → m Unit)
    (openHandle : System.FilePath → IO.FS.Mode → m Handle) (setRights : System.FilePath → IO.FileRight → m Unit)
    (lockHandle : Handle → m Unit) (readFile : System.FilePath → m String)
    (putStr : Handle → String → m Unit) (flush : Handle → m Unit) (unlockHandle : Handle → m Unit)
    (ofExceptPath : Except IO.Error String → m String) (pathExists : System.FilePath → base Bool)
    (createDirAll : System.FilePath → m Unit) (readBinFile : System.FilePath → m ByteArray) :
    (mkTelemetrySpoolHooks now toMs runGit getEnv getPid mkAcctRef getAcct setAcct
      openHandle setRights lockHandle readFile putStr flush unlockHandle
      ofExceptPath pathExists createDirAll readBinFile).now = now := rfl

theorem nowMsH_pure {m : Type → Type} [Monad m] [LawfulMonad m]
    {Ref : Type → Type} {Handle Timestamp : Type}
    (hk : TelemetrySpoolHooks m Ref Handle Timestamp) (ts : Timestamp)
    (h : hk.now = pure ts) :
    nowMsH hk = pure (hk.toMs ts) := by
  simp [nowMsH, h]

theorem openH_off {m : Type → Type} {ε : Type} [Monad m] [LawfulMonad m] [MonadExcept ε m]
    {Ref : Type → Type} {Handle Timestamp : Type}
    (hk : TelemetrySpoolHooks m Ref Handle Timestamp)
    (prof : Json) (id role : String) (h : Cfg.ofProfile prof = none) :
    openH hk prof id role = pure none :=
  openCatchM_off hk.runGit hk.getEnv hk.getPid
    (fun plan => do pure ({ plan, acct := ← hk.mkAcctRef initAcct } : Spool Ref)) prof id role h

theorem appendLockedH_seq {m : Type → Type} [Monad m] [LawfulMonad m] [MonadFinally m]
    {Ref : Type → Type} {Handle Timestamp : Type}
    (hk : TelemetrySpoolHooks m Ref Handle Timestamp)
    (hfin : ∀ (a f : m Unit), tryFinally a f = (do a; f))
    (path : String) (rights : IO.FileRight) (format : String → String) :
    appendLockedH hk path rights format =
      (do
        let h ← hk.openAppend ⟨path⟩
        hk.setRights ⟨path⟩ rights
        hk.lockHandle h
        let existing ← hk.readFile ⟨path⟩
        hk.putStr h (format existing)
        hk.flush h
        hk.unlockHandle h) :=
  appendLockedFinallyM_seq
    (fun p => hk.openAppend ⟨p⟩)
    (fun p r => hk.setRights ⟨p⟩ r)
    hk.lockHandle
    (fun p => hk.readFile ⟨p⟩)
    hk.putStr
    hk.flush
    hk.unlockHandle
    hfin path rights format

theorem writeH_existed {m : Type → Type} [Monad m] [LawfulMonad m] [MonadFinally m]
    {Ref : Type → Type} {Handle Timestamp : Type}
    (hk : TelemetrySpoolHooks m Ref Handle Timestamp)
    (sp : Spool Ref) (xs : List (Nat × TelemetryEvent.Kind)) (p : String)
    (hp : sp.plan.path = some p) (ho : hk.ofExceptPath (.ok p) = pure p)
    (he : hk.pathExists ⟨sp.plan.cfg.dir⟩ = pure true) :
    writeH hk sp xs =
      (do
        hk.createDirAll ⟨sp.plan.cfg.dir⟩
        appendLockedH hk p fileRights (fun existing => formatBatchText sp.plan.who existing xs)) :=
  writeM_existed
    hk.ofExceptPath
    (fun p => hk.pathExists ⟨p⟩)
    (fun d => hk.createDirAll ⟨d⟩)
    (fun p r => hk.setRights ⟨p⟩ r)
    (appendLockedH hk)
    sp.plan xs p hp ho he

theorem writeH_new_dir {m : Type → Type} [Monad m] [LawfulMonad m] [MonadFinally m]
    {Ref : Type → Type} {Handle Timestamp : Type}
    (hk : TelemetrySpoolHooks m Ref Handle Timestamp)
    (sp : Spool Ref) (xs : List (Nat × TelemetryEvent.Kind)) (p : String)
    (hp : sp.plan.path = some p) (ho : hk.ofExceptPath (.ok p) = pure p)
    (he : hk.pathExists ⟨sp.plan.cfg.dir⟩ = pure false) :
    writeH hk sp xs =
      (do
        hk.createDirAll ⟨sp.plan.cfg.dir⟩
        hk.setRights ⟨sp.plan.cfg.dir⟩ dirRights
        appendLockedH hk p fileRights (fun existing => formatBatchText sp.plan.who existing xs)) :=
  writeM_new_dir
    hk.ofExceptPath
    (fun p => hk.pathExists ⟨p⟩)
    (fun d => hk.createDirAll ⟨d⟩)
    (fun p r => hk.setRights ⟨p⟩ r)
    (appendLockedH hk)
    sp.plan xs p hp ho he

theorem emitMarkH_empty {m : Type → Type} {ε : Type} [Monad m] [LawfulMonad m] [MonadExcept ε m] [MonadFinally m]
    {Ref : Type → Type} {Handle Timestamp : Type}
    (hk : TelemetrySpoolHooks m Ref Handle Timestamp)
    (sp : Spool Ref) (mk : Mark) (ts : Timestamp) (a : Acct)
    (ht : hk.now = pure ts) (ha : hk.getAcct sp.acct = pure a)
    (he : mk.items sp.plan.who (hk.toMs ts) = []) :
    emitMarkH hk sp mk = hk.setAcct sp.acct a := by
  have hnow : nowMsH hk = pure (hk.toMs ts) := nowMsH_pure hk ts ht
  exact emitMarkCatchM_empty (nowMsH hk) (hk.getAcct sp.acct) (hk.setAcct sp.acct)
    (writeH hk sp) sp.plan.who mk (hk.toMs ts) a hnow ha he

theorem emitH_none {m : Type → Type} {ε : Type} [Monad m] [MonadExcept ε m] [MonadFinally m]
    {Ref : Type → Type} {Handle Timestamp : Type}
    (hk : TelemetrySpoolHooks m Ref Handle Timestamp) (mk : Mark) :
    emitH hk none mk = pure () := rfl

theorem emitH_some {m : Type → Type} {ε : Type} [Monad m] [MonadExcept ε m] [MonadFinally m]
    {Ref : Type → Type} {Handle Timestamp : Type}
    (hk : TelemetrySpoolHooks m Ref Handle Timestamp) (sp : Spool Ref) (mk : Mark) :
    emitH hk (some sp) mk = emitMarkH hk sp mk := rfl

theorem emitRunH_none {m : Type → Type} {ε : Type} [Monad m] [MonadExcept ε m] [MonadFinally m]
    {Ref : Type → Type} {Handle Timestamp : Type}
    (hk : TelemetrySpoolHooks m Ref Handle Timestamp) (e : VbmDispatcher.RunEvent) :
    emitRunH hk none e = pure () := rfl

theorem emitRunH_some {m : Type → Type} {ε : Type} [Monad m] [MonadExcept ε m] [MonadFinally m]
    {Ref : Type → Type} {Handle Timestamp : Type}
    (hk : TelemetrySpoolHooks m Ref Handle Timestamp) (sp : Spool Ref) (e : VbmDispatcher.RunEvent) :
    emitRunH hk (some sp) e = emitMarkH hk sp (mRun e) := rfl

theorem emitJournalH_missing {m : Type → Type} {ε : Type} [Monad m] [LawfulMonad m] [MonadExcept ε m] [MonadFinally m]
    {Ref : Type → Type} {Handle Timestamp : Type}
    (hk : TelemetrySpoolHooks m Ref Handle Timestamp)
    (sp : Option (Spool Ref)) (model : String) (start : Nat) (path : String)
    (he : hk.pathExists ⟨path⟩ = pure false) :
    emitJournalH hk sp model start path =
      sp.forM (emitMarkH hk · (journalMark model start journalMissing)) :=
  emitJournalM_missing
    (fun p => hk.pathExists ⟨p⟩)
    (fun p => tryOptM (hk.readBinFile ⟨p⟩))
    (emitMarkH hk)
    sp model start path he

theorem emitJournalH_none {m : Type → Type} {ε : Type} [Monad m] [LawfulMonad m] [MonadExcept ε m] [MonadFinally m]
    {Ref : Type → Type} {Handle Timestamp : Type}
    (hk : TelemetrySpoolHooks m Ref Handle Timestamp)
    (model : String) (start : Nat) (path : String)
    (he : hk.pathExists ⟨path⟩ = pure false) :
    emitJournalH hk none model start path = pure () := by
  simp [emitJournalH_missing hk none model start path he, Option.forM]

private def sampleSpoolHooks (failWrite : Bool := false) :
    TelemetrySpoolHooks (ExceptT String Id) (fun α => α) Unit Nat :=
  mkTelemetrySpoolHooks (m := ExceptT String Id) (base := ExceptT String Id)
    (pure 100)
    id
    (fun _ => throw "no git")
    (fun _ => pure none)
    (pure 7)
    (fun a => pure a)
    (fun a => pure a)
    (fun _ _ => pure ())
    (fun _ _ => if failWrite then throw "disk full" else pure ())
    (fun _ _ => pure ())
    (fun _ => pure ())
    (fun _ => pure "")
    (fun _ _ => pure ())
    (fun _ => pure ())
    (fun _ => pure ())
    (fun | .ok s => pure s | .error _ => throw "bad path")
    (fun _ => pure false)
    (fun _ => pure ())
    (fun _ => throw "eperm")

example :
    let hk := sampleSpoolHooks
    let sp : Spool (fun α => α) :=
      ⟨⟨⟨"/s", "t0"⟩, ⟨"t0", "r1", "r1", "h0-worker-7", "img", "c1"⟩, some "/s/r1.jsonl"⟩, ⟨2, 5, 0⟩⟩
    (nowMsH hk).run = .ok 100 ∧
    (openH hk (Json.mkObj []) "r1" "worker").run = .ok none ∧
    (emitH hk none (.supervisor .beat)).run = .ok () ∧
    (emitRunH hk none .beat).run = .ok () ∧
    (emitJournalH hk none "m0" 42 "/tmp/j").run = .ok () ∧
    (emitMarkH hk sp (.supervisor .beat)).run = .ok () := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Concrete `IO` `TelemetrySpoolHooks` assembly and wrappers (`ioSpoolHooks`, `io*`) -/

/-- Concrete `IO` binding of `TelemetrySpoolHooks` over `Std.Time.Timestamp.now`, `IO.Process`, `IO.getEnv`, `IO.mkRef`, `ST.Ref`, `IO.FS`, `IO.setAccessRights`, and `System.FilePath`. -/
def ioSpoolHooks :
    TelemetrySpoolHooks IO IO.Ref IO.FS.Handle Std.Time.Timestamp :=
  mkTelemetrySpoolHooks
    Std.Time.Timestamp.now
    timestampToMs
    (fun args => IO.Process.output args)
    IO.getEnv
    IO.Process.getPID
    IO.mkRef
    ST.Ref.get
    ST.Ref.set
    IO.FS.Handle.mk
    IO.setAccessRights
    (fun h => h.lock)
    IO.FS.readFile
    IO.FS.Handle.putStr
    IO.FS.Handle.flush
    IO.FS.Handle.unlock
    IO.ofExcept
    System.FilePath.pathExists
    IO.FS.createDirAll
    IO.FS.readBinFile

/-- Concrete `IO` timestamp in milliseconds via `ioSpoolHooks`. -/
def ioNowMs : IO Nat := nowMsH ioSpoolHooks

/-- Concrete `IO` spool opener via `ioSpoolHooks` (`none` when telemetry is off). -/
def ioOpen? : Json → String → String → IO (Option (Spool IO.Ref)) := openH ioSpoolHooks

/-- Concrete `IO` transition emitter via `ioSpoolHooks` (total: write errors are counted). -/
def ioEmitMark : Spool IO.Ref → Mark → IO Unit := emitMarkH ioSpoolHooks

/-- Concrete `IO` optional-spool transition emitter via `ioSpoolHooks`. -/
def ioEmit : Option (Spool IO.Ref) → Mark → IO Unit := emitH ioSpoolHooks

/-- Concrete `IO` supervisor `VbmDispatcher.RunEvent` emitter via `ioSpoolHooks`. -/
def ioEmitRun : Option (Spool IO.Ref) → VbmDispatcher.RunEvent → IO Unit := emitRunH ioSpoolHooks

/-- Concrete `IO` journal-bytes emitter via `ioSpoolHooks`. -/
def ioEmitJournal : Option (Spool IO.Ref) → String → Nat → String → IO Unit := emitJournalH ioSpoolHooks

/-! ### Theorems and non-vacuity witnesses for `ioSpoolHooks` and `io*` -/

theorem ioSpoolHooks_now : ioSpoolHooks.now = Std.Time.Timestamp.now := rfl

theorem ioSpoolHooks_toMs : ioSpoolHooks.toMs = timestampToMs := rfl

theorem ioSpoolHooks_getEnv : ioSpoolHooks.getEnv = (fun k => liftM (IO.getEnv k)) := rfl

theorem ioSpoolHooks_getPid : ioSpoolHooks.getPid = liftM IO.Process.getPID := rfl

theorem ioNowMs_eq : ioNowMs = nowMsH ioSpoolHooks := rfl

theorem ioOpen?_eq : ioOpen? = openH ioSpoolHooks := rfl

theorem ioEmitMark_eq : ioEmitMark = emitMarkH ioSpoolHooks := rfl

theorem ioEmit_eq : ioEmit = emitH ioSpoolHooks := rfl

theorem ioEmit_none (mk : Mark) : ioEmit none mk = pure () := rfl

theorem ioEmit_some (sp : Spool IO.Ref) (mk : Mark) :
    ioEmit (some sp) mk = ioEmitMark sp mk := rfl

theorem ioEmitRun_eq : ioEmitRun = emitRunH ioSpoolHooks := rfl

theorem ioEmitRun_none (e : VbmDispatcher.RunEvent) : ioEmitRun none e = pure () := rfl

theorem ioEmitRun_some (sp : Spool IO.Ref) (e : VbmDispatcher.RunEvent) :
    ioEmitRun (some sp) e = ioEmitMark sp (mRun e) := rfl

theorem ioEmitJournal_eq : ioEmitJournal = emitJournalH ioSpoolHooks := rfl

/-- Non-vacuity witness: `ioSpoolHooks` exposes the concrete `IO` clock/rights/no-op laws. -/
example :
    ioSpoolHooks.now = Std.Time.Timestamp.now ∧
    ioSpoolHooks.toMs = timestampToMs ∧
    ioEmit none (.supervisor .beat) = pure () ∧
    ioEmitRun none .beat = pure () :=
  ⟨rfl, rfl, rfl, rfl⟩

end LungSpec.TelemetrySpoolPlan
