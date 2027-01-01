import LungSpec.DispatchTickPlan
import LungSpec.DispatchHostRead
import LungSpec.PoolRowsRead
/-! # DispatchTickRead: what `lung-dispatch tick` still read and chose in its interpreter, as proved functions (decision 0043, second pass)

`Lung.DispatchTick` was left with two functions that decided: `cli` matched the typed command (`DispatchTickPlan.Command`) and `sliceOf` read the process's cgroup file by splitting its text. Both are stated here, total and pure:

* **the command's parts** (`commandParts`, `readTick`): the command line read by `DispatchTickPlan.parseArgs`, handed to the interpreter as a plain triple (profile path, queue, lease) or as the words the person is told (`Usage.text`); the interpreter matches no spec constructor;
* **the pool's slice** (`cgroupLine`, `pathParts`, `sliceOfParts`, `sliceOfText`): the line `0::PATH` of `/proc/self/cgroup`, the directory of PATH, and the slice under the cgroup mount when that directory's last component is `lung-pool.slice`; any other file is no slice.

Proved (each with a witness): `runArgs_run` and `runArgs_tick` (a line that starts with `run` is a supervised run's, any other is a tick's), `readTick_ok` (a command that parses hands over exactly its three parts), `readTick_err` (a refused command line hands over the words of its refusal), `readTick_witness` (the three shapes), `sliceOfText_none` (a file with no `0::` line is no slice), `sliceOfText_line` (the line found is the one read), `sliceOfParts_some` (a directory ending in the pool's slice gives the mount followed by that directory), `sliceOfParts_other` (a directory ending in anything else is no slice), `poolSlice_witness` (the shapes, by `decide`).

Not proved here: that the interpreter reads the file named (it reads it and passes its text; an unreadable file is read as empty text). -/
namespace LungSpec.DispatchTickRead
open LungSpec.DispatchTickPlan

/-- The arguments after the word `run` when the command line starts with it (`lung-dispatch run SPEC.json`), else `none` (the line is a tick's). -/
def runArgs : List String → Option (List String)
  | w :: rest => if w = "run" then some rest else none
  | [] => none

theorem runArgs_run (rest : List String) : runArgs ("run" :: rest) = some rest := by simp [runArgs]

theorem runArgs_tick (p q l : String) : runArgs [p, q, l] = none ∨ p = "run" := by
  by_cases h : p = "run" <;> simp [runArgs, h]

example : runArgs ["run", "spec.json"] = some ["spec.json"] ∧ runArgs ["p.json", "pool", "120"] = none ∧ runArgs [] = none := by decide

/-- A command as its three parts: the profile's path, the queue's name, the lease. -/
def commandParts : Command → String × String × Nat
  | .tick p q l => (p, q, l)

/-- The command line, read: the three parts, or the words the person is told. -/
def readTick (args : List String) : Except String (String × String × Nat) :=
  match parseArgs args with
  | .ok c => .ok (commandParts c)
  | .error u => .error u.text

/-- **A command line that parses hands over exactly its three parts.** -/
theorem readTick_ok (args : List String) (c : Command) (h : parseArgs args = .ok c) :
    readTick args = .ok (commandParts c) := by
  simp [readTick, h]

/-- **A refused command line hands over the words of its refusal.** -/
theorem readTick_err (args : List String) (u : Usage) (h : parseArgs args = .error u) :
    readTick args = .error u.text := by
  simp [readTick, h]

/-- The witnesses: a good command line gives its parts, a lease that is no number and any other shape give the words. -/
theorem readTick_witness :
    readTick ["tick", "p.json", "pool", "120"] = .ok ("p.json", "pool", 120) ∧
    readTick ["tick", "p.json", "pool", "soon"] = .error "dispatch: soon is not a number" ∧
    readTick ["bogus"] = .error "usage: lung-dispatch tick PROFILE.json QUEUE LEASE_S" := by
  have h1 := readTick_ok _ _ (parseArgs_tick "p.json" "pool" "120" 120 (Nat.toNat?_repr 120))
  have h2 := readTick_err _ _ (parseArgs_lease "p.json" "pool" "soon" soon_none)
  exact ⟨h1, h2, rfl⟩

/-- The pool's slice, by its name. -/
def poolSlice : String := "lung-pool.slice"

/-- The line `0::PATH` of a cgroup file, if it has one. -/
def cgroupLine (text : String) : Option String :=
  (text.splitOn "\n").find? (·.startsWith "0::")

/-- The components of the path on that line (after the `0::`). -/
def pathParts (line : String) : List String :=
  (line.drop 3).toString.splitOn "/"

/-- **The slice from the path's components**: the directory is the path without its last component, joined under the mount; it is the pool's slice when the directory's own last component is `lung-pool.slice`; otherwise none. -/
def sliceOfParts (mount : String) (parts : List String) : Option String :=
  if (parts.dropLast.getLast?).getD "" == poolSlice then some (mount ++ "/".intercalate parts.dropLast) else none

/-- **The slice this process runs in, when it is the pool's**, from the cgroup file's text: the `0::` line's path read by `sliceOfParts`; no such line is no slice. -/
def sliceOfText (text mount : String) : Option String :=
  match cgroupLine text with
  | none => none
  | some l => sliceOfParts mount (pathParts l)

/-- **A file with no `0::` line is no slice.** -/
theorem sliceOfText_none (text mount : String) (h : cgroupLine text = none) : sliceOfText text mount = none := by
  simp [sliceOfText, h]

/-- **The line found is the one read**: the slice is `sliceOfParts` of that line's components. -/
theorem sliceOfText_line (text mount l : String) (h : cgroupLine text = some l) :
    sliceOfText text mount = sliceOfParts mount (pathParts l) := by
  simp [sliceOfText, h]

/-- **A directory ending in the pool's slice gives the mount followed by the directory.** -/
theorem sliceOfParts_some (mount : String) (parts : List String) (h : (parts.dropLast.getLast?).getD "" = poolSlice) :
    sliceOfParts mount parts = some (mount ++ "/".intercalate parts.dropLast) := by
  simp [sliceOfParts, h]

/-- **A directory ending in anything else is no slice.** -/
theorem sliceOfParts_other (mount : String) (parts : List String) (h : (parts.dropLast.getLast?).getD "" ≠ poolSlice) :
    sliceOfParts mount parts = none := by
  simp [sliceOfParts, h]

/-- The witnesses: the pool's slice is found (`/user.slice/lung-pool.slice/run.scope`), another slice is not, a path with no directory is not, and a file with no line is not. -/
theorem poolSlice_witness :
    sliceOfParts "/sys/fs/cgroup" ["", "user.slice", "lung-pool.slice", "run.scope"] = some "/sys/fs/cgroup/user.slice/lung-pool.slice" ∧
    sliceOfParts "/sys/fs/cgroup" ["", "user.slice", "other.slice", "run.scope"] = none ∧
    sliceOfParts "/sys/fs/cgroup" [""] = none ∧
    sliceOfText "" "/sys/fs/cgroup" = none := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  apply sliceOfText_none
  have e : "".splitOn "\n" = [""] := by
    unfold String.splitOn; rw [String.splitOnAux]; rfl
  simp [cgroupLine, e]

/-! ## Tick environment & queue-row reading helpers -/

/-- Build `PoolRowsRead.Labels` from a host profile using `DispatchTickPlan.hostIdOf`. -/
def labelsOf (p : Profile) : LungSpec.PoolRowsRead.Labels :=
  { hostId := fun n => some (hostIdOf n), all := p.labels }

theorem labelsOf_hostId (p : Profile) (n : String) :
    (labelsOf p).hostId n = some (hostIdOf n) := rfl

theorem labelsOf_all (p : Profile) :
    (labelsOf p).all = p.labels := rfl

/-- Specialize `DispatchHostRead.Paths` for one tick reading with its clock timestamp and claim reserve. -/
def localPathsForTick (paths : LungSpec.DispatchHostRead.Paths) (now : Nat) (p : Profile) :
    LungSpec.DispatchHostRead.Paths :=
  { paths with now := now, reserveGb := some p.claimReserveGb }

theorem localPathsForTick_now (paths : LungSpec.DispatchHostRead.Paths) (now : Nat) (p : Profile) :
    (localPathsForTick paths now p).now = now := rfl

theorem localPathsForTick_reserveGb (paths : LungSpec.DispatchHostRead.Paths) (now : Nat) (p : Profile) :
    (localPathsForTick paths now p).reserveGb = some p.claimReserveGb := rfl

/-- Extract `(enq, dbNow)` from `Rows.live` for a claimed message id. -/
def claimTimes (r : LungSpec.PoolRowsRead.Rows) (msg : Nat) : Option Nat × Option Nat :=
  let snap := (r.live.find? (·.1 == msg)).map (·.2)
  (snap.map (·.enq), snap.map (·.now))

theorem claimTimes_empty (msg : Nat) :
    claimTimes { queue := VbmDispatcher.Pool.Queue.empty, names := [], live := [], out := [], ambiguous := [] } msg = (none, none) := rfl

/-- Resolve `$LUNG_HOME` from `LUNG_HOME` and `HOME` environment variables. -/
def homeDirOf (lungHome? home? : Option String) : String :=
  lungHome?.getD s!"{home?.getD ""}/.lung"

theorem homeDirOf_some (h : String) (home? : Option String) :
    homeDirOf (some h) home? = h := rfl

theorem homeDirOf_none (home? : Option String) :
    homeDirOf none home? = s!"{home?.getD ""}/.lung" := rfl

/-- Build `DispatchHostRead.Paths` from the resolved home directory and cgroup slice. -/
def hostPathsOf (home : String) (cgroupSlice : Option String) : LungSpec.DispatchHostRead.Paths :=
  { cgroupSlice, offSwitch := s!"{home}/pool.off", diskDir := home, now := 0 }

theorem hostPathsOf_offSwitch (home : String) (cgroupSlice : Option String) :
    (hostPathsOf home cgroupSlice).offSwitch = s!"{home}/pool.off" := rfl

/-- Format a dispatch error/refusal line with the standard `dispatch: ` prefix. -/
def dispatchErrorLine (why : String) : String :=
  s!"dispatch: {why}"

/-- Format the store-rows decode error line. -/
def rowsErrorLine (why : String) : String :=
  s!"dispatch: the store's rows cannot be read: {why}"

example : homeDirOf (some "/custom") (some "/home/u") = "/custom" := rfl
example : homeDirOf none (some "/home/u") = "/home/u/.lung" := rfl
example : (hostPathsOf "/h" (some "/cg")).offSwitch = "/h/pool.off" := rfl
example : dispatchErrorLine "bad" = "dispatch: bad" := rfl

/-! ## Main CLI dispatch orchestration -/

/-- Exit code returned when `lung-dispatch run` cannot connect to the queue host. -/
def exitRefused : UInt32 := 2

/-- **Orchestrate `lung-dispatch` CLI entrypoint over effect ports.**
Routes `"run" :: rest` through `connFromHost` to `runCli` (printing `dispatchErrorLine` and returning `exitRefused` on connection failure), and any other arguments to `tick`. -/
def dispatchMainM {m : Type → Type} {Conn : Type} [Monad m]
    (args : List String)
    (connFromHost : m (Except String Conn))
    (runCli : Conn → List String → m UInt32)
    (tick : List String → m UInt32)
    (eprintln : String → m Unit) : m UInt32 := do
  match runArgs args with
  | some rest =>
    match ← connFromHost with
    | .ok c => runCli c rest
    | .error why =>
      eprintln (dispatchErrorLine why)
      pure exitRefused
  | none => tick args

/-- When `runArgs args = none`, `dispatchMainM` dispatches directly to `tick args` without connecting. -/
theorem dispatchMainM_tick {m : Type → Type} {Conn : Type} [Monad m]
    (args : List String) (h : runArgs args = none)
    (connFromHost : m (Except String Conn))
    (runCli : Conn → List String → m UInt32)
    (tick : List String → m UInt32)
    (eprintln : String → m Unit) :
    dispatchMainM args connFromHost runCli tick eprintln = tick args := by
  simp [dispatchMainM, h]

/-- When `runArgs args = some rest`, `dispatchMainM` connects via `connFromHost` and dispatches to `runCli` or reports `dispatchErrorLine` with `exitRefused`. -/
theorem dispatchMainM_run {m : Type → Type} {Conn : Type} [Monad m]
    (args rest : List String) (h : runArgs args = some rest)
    (connFromHost : m (Except String Conn))
    (runCli : Conn → List String → m UInt32)
    (tick : List String → m UInt32)
    (eprintln : String → m Unit) :
    dispatchMainM args connFromHost runCli tick eprintln = (do
      match ← connFromHost with
      | .ok c => runCli c rest
      | .error why =>
        eprintln (dispatchErrorLine why)
        pure exitRefused) := by
  simp [dispatchMainM, h]

/-- When `args = "run" :: rest` and `connFromHost` succeeds with `c`, `dispatchMainM` calls `runCli c rest`. -/
theorem dispatchMainM_run_ok {m : Type → Type} {Conn : Type} [Monad m] [LawfulMonad m]
    (rest : List String) (c : Conn)
    (runCli : Conn → List String → m UInt32)
    (tick : List String → m UInt32)
    (eprintln : String → m Unit) :
    dispatchMainM ("run" :: rest) (pure (.ok c)) runCli tick eprintln = runCli c rest := by
  simp [dispatchMainM, runArgs]

/-- When `args = "run" :: rest` and `connFromHost` fails with `why`, `dispatchMainM` prints `dispatchErrorLine why` and returns `exitRefused`. -/
theorem dispatchMainM_run_err {m : Type → Type} {Conn : Type} [Monad m] [LawfulMonad m]
    (rest : List String) (why : String)
    (runCli : Conn → List String → m UInt32)
    (tick : List String → m UInt32)
    (eprintln : String → m Unit) :
    dispatchMainM ("run" :: rest) (pure (.error why) : m (Except String Conn)) runCli tick eprintln =
      (do eprintln (dispatchErrorLine why); pure exitRefused) := by
  simp [dispatchMainM, runArgs]

/-! ### Non-vacuity witnesses for `dispatchMainM` -/

example :
    (Id.run (StateT.run
      (dispatchMainM (Conn := Nat) ["p.json", "pool", "120"]
        (pure (.error "unreachable"))
        (fun _ _ => pure 9)
        (fun a => do modify (· ++ a); pure 0)
        (fun msg => modify (· ++ [msg]))) []) == (0, ["p.json", "pool", "120"])) = true := by decide +kernel

example :
    (Id.run (StateT.run
      (dispatchMainM (Conn := Nat) ["run", "spec.json"]
        (pure (.ok 7))
        (fun c rest => do modify (· ++ (s!"conn:{c}" :: rest)); pure 0)
        (fun _ => pure 9)
        (fun msg => modify (· ++ [msg]))) []) == (0, ["conn:7", "spec.json"])) = true := by decide +kernel

example :
    (Id.run (StateT.run
      (dispatchMainM (Conn := Nat) ["run", "spec.json"]
        (pure (.error "no db"))
        (fun _ _ => pure 0)
        (fun _ => pure 9)
        (fun msg => modify (· ++ [msg]))) []) == (exitRefused, ["dispatch: no db"])) = true := by decide +kernel

/-- **IO wrapper for `Lung.DispatchMain.main`**: binds `dispatchMainM` to `IO.eprintln`. -/
def ioDispatchMain {Conn : Type}
    (args : List String)
    (connFromHost : IO (Except String Conn))
    (runCli : Conn → List String → IO UInt32)
    (tick : List String → IO UInt32) : IO UInt32 :=
  dispatchMainM args connFromHost runCli tick IO.eprintln

theorem ioDispatchMain_eq {Conn : Type}
    (args : List String)
    (connFromHost : IO (Except String Conn))
    (runCli : Conn → List String → IO UInt32)
    (tick : List String → IO UInt32) :
    ioDispatchMain args connFromHost runCli tick =
      dispatchMainM args connFromHost runCli tick IO.eprintln := rfl

theorem ioDispatchMain_tick {Conn : Type}
    (args : List String) (h : runArgs args = none)
    (connFromHost : IO (Except String Conn))
    (runCli : Conn → List String → IO UInt32)
    (tick : List String → IO UInt32) :
    ioDispatchMain args connFromHost runCli tick = tick args :=
  dispatchMainM_tick args h connFromHost runCli tick IO.eprintln

theorem ioDispatchMain_run {Conn : Type}
    (args rest : List String) (h : runArgs args = some rest)
    (connFromHost : IO (Except String Conn))
    (runCli : Conn → List String → IO UInt32)
    (tick : List String → IO UInt32) :
    ioDispatchMain args connFromHost runCli tick = (do
      match ← connFromHost with
      | .ok c => runCli c rest
      | .error why =>
        IO.eprintln (dispatchErrorLine why)
        pure exitRefused) :=
  dispatchMainM_run args rest h connFromHost runCli tick IO.eprintln

theorem ioDispatchMain_run_ok {Conn : Type}
    (rest : List String) (c : Conn)
    (runCli : Conn → List String → IO UInt32)
    (tick : List String → IO UInt32) :
    ioDispatchMain ("run" :: rest) (pure (.ok c)) runCli tick = runCli c rest :=
  rfl

theorem ioDispatchMain_run_err {Conn : Type}
    (rest : List String) (why : String)
    (runCli : Conn → List String → IO UInt32)
    (tick : List String → IO UInt32) :
    ioDispatchMain ("run" :: rest) (pure (.error why) : IO (Except String Conn)) runCli tick =
      (do IO.eprintln (dispatchErrorLine why); pure exitRefused) :=
  rfl

/-! ### Non-vacuity witnesses for `ioDispatchMain` -/

example :
    ioDispatchMain (Conn := Nat) ["p.json", "pool", "120"]
      (pure (.error "unreachable"))
      (fun _ _ => pure 9)
      (fun _ => pure 0) = pure 0 :=
  ioDispatchMain_tick ["p.json", "pool", "120"] rfl _ _ _

example :
    ioDispatchMain (Conn := Nat) ["run", "spec.json"]
      (pure (.ok 7))
      (fun c _ => pure c.toUInt32)
      (fun _ => pure 9) = pure 7 :=
  ioDispatchMain_run_ok ["spec.json"] 7 _ _

example :
    ioDispatchMain (Conn := Nat) ["run", "spec.json"]
      (pure (.error "no db"))
      (fun _ _ => pure 0)
      (fun _ => pure 9) = (do IO.eprintln (dispatchErrorLine "no db"); pure exitRefused) :=
  ioDispatchMain_run_err ["spec.json"] "no db" _ _

/-! ## Post-queue-I/O drain decision (`USER_STORIES.md` 2.4.2) -/

/-- **Pure decision after reading the queue during a tick** (`USER_STORIES.md` 2.4.2):
re-checks whether `offFile` is present in the sampled directory listing after queue I/O
(scopes only the sampled instant, not cross-process atomicity).
- `none`: `.storeDown`
- `some entries` containing `offFile`: `.queue VbmDispatcher.Pool.Queue.empty`
- otherwise: `.queue q` -/
def afterQueueRead (offFile : String) (names : Option (List String)) (q : VbmDispatcher.Pool.Queue) :
    VbmDispatcher.TickEvent :=
  match names with
  | none => .storeDown
  | some entries =>
    if LungSpec.DispatchHostRead.hasEntry entries offFile then
      .queue VbmDispatcher.Pool.Queue.empty
    else
      .queue q

/-- An unreadable drain directory listing fails closed as `.storeDown`. -/
theorem afterQueueRead_none (offFile : String) (q : VbmDispatcher.Pool.Queue) :
    afterQueueRead offFile none q = .storeDown := rfl

/-- When `offFile` appears in the sampled directory listing, the queue snapshot is replaced with `Queue.empty`. -/
theorem afterQueueRead_drained (offFile : String) (entries : List String) (q : VbmDispatcher.Pool.Queue)
    (h : LungSpec.DispatchHostRead.hasEntry entries offFile = true) :
    afterQueueRead offFile (some entries) q = .queue VbmDispatcher.Pool.Queue.empty := by
  simp [afterQueueRead, h]

/-- When `offFile` is absent from the sampled directory listing, the read queue `q` is preserved. -/
theorem afterQueueRead_open (offFile : String) (entries : List String) (q : VbmDispatcher.Pool.Queue)
    (h : LungSpec.DispatchHostRead.hasEntry entries offFile = false) :
    afterQueueRead offFile (some entries) q = .queue q := by
  simp [afterQueueRead, h]

/-- **A drained queue-read result ends the tick `idle` with no claim** (`USER_STORIES.md` 2.4.2;
sampled instant only, not atomicity). -/
theorem tick_step_afterQueueRead_drained
    (cfg : VbmDispatcher.TickConfig) (lc : VbmDispatcher.Pool.Local)
    (offFile : String) (entries : List String) (q : VbmDispatcher.Pool.Queue)
    (h : LungSpec.DispatchHostRead.hasEntry entries offFile = true) :
    VbmDispatcher.Tick.step cfg (.listing lc) (afterQueueRead offFile (some entries) q) =
      (.ended .idle, [.endTick .idle]) ∧
    ∀ id, VbmDispatcher.TickAction.claim id ∉
      (VbmDispatcher.Tick.step cfg (.listing lc) (afterQueueRead offFile (some entries) q)).2 := by
  have hchoose :
      VbmDispatcher.Pool.choose cfg.params VbmDispatcher.Pool.Queue.empty cfg.me lc = none := by
    unfold VbmDispatcher.Pool.choose
    cases hready : VbmDispatcher.Pool.ready cfg.params cfg.me lc <;>
      simp [VbmDispatcher.Pool.Queue.empty, VbmDispatcher.Pool.best?]
  rw [afterQueueRead_drained offFile entries q h]
  simp [VbmDispatcher.Tick.step, hchoose]

/-! ### Joint non-vacuity witnesses for `afterQueueRead` (including a nonempty queue) -/

theorem afterQueueRead_witness :
    let cfg : VbmDispatcher.TickConfig := ⟨VbmDispatcher.Pool.pr₀, VbmDispatcher.Pool.hq 1⟩
    let lc : VbmDispatcher.Pool.Local := VbmDispatcher.Pool.lc₀ 0
    let q : VbmDispatcher.Pool.Queue := ⟨[⟨VbmDispatcher.Pool.item 7, .pending, 0, [], 0⟩]⟩
    afterQueueRead "pool.off" none q = .storeDown ∧
    LungSpec.DispatchHostRead.hasEntry ["a", "pool.off"] "pool.off" = true ∧
    afterQueueRead "pool.off" (some ["a", "pool.off"]) q = .queue VbmDispatcher.Pool.Queue.empty ∧
    (VbmDispatcher.Tick.step cfg (.listing lc) (afterQueueRead "pool.off" (some ["a", "pool.off"]) q) =
      (.ended .idle, [.endTick .idle]) ∧
     ∀ id, VbmDispatcher.TickAction.claim id ∉
       (VbmDispatcher.Tick.step cfg (.listing lc) (afterQueueRead "pool.off" (some ["a", "pool.off"]) q)).2) ∧
    LungSpec.DispatchHostRead.hasEntry ["a"] "pool.off" = false ∧
    afterQueueRead "pool.off" (some ["a"]) q = .queue q ∧
    VbmDispatcher.Tick.step cfg (.listing lc) (afterQueueRead "pool.off" (some ["a"]) q) =
      (.claiming 7 lc, [.claim 7]) := by
  refine ⟨rfl, by decide, by decide,
    tick_step_afterQueueRead_drained
      ⟨VbmDispatcher.Pool.pr₀, VbmDispatcher.Pool.hq 1⟩ (VbmDispatcher.Pool.lc₀ 0)
      "pool.off" ["a", "pool.off"] ⟨[⟨VbmDispatcher.Pool.item 7, .pending, 0, [], 0⟩]⟩ (by decide),
    by decide, by decide, by decide⟩

end LungSpec.DispatchTickRead
