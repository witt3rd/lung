import LungSpec.Jail
import LungSpec.PyStrike
import LungSpec.ProcProgress
import Lung.JailPort
import Lung.Judge
/-! The Python executor: the agent's general-purpose hand (the idea, and the guest protocol, are rung's).

The model writes Python; a stock CPython *guest* runs it inside a bubblewrap jail and returns stdout, the last
expression's value and any error. The namespace persists across strikes (pickled), so the agent can build up
state. One helper library (`read`, `read_many`, `recall`, `write`, `edit`, `grep`, `find`, `ls`, `sh`, `par`) covers files and
commands: `read` returns a whole file and `read_many` many of them in one call (no page limit of ours), and a long result is
bounded at admission like every other tool result, never cut by the helper.

Containment (unverified; docs/trust-boundary.md): the host is read-only, `$HOME` is hidden (no ssh keys, no
tokens, no lung/pi/rung credentials), the only writable trees are the workspace and the guest's state dir, the
environment is cleared, there is no network unless enabled, and a strike has a wall-clock timeout enforced here
(the guest is killed and respawned; its namespace survives), or—when `proc_progress` is enabled—is watched via
`LungSpec.ProcProgress` over typed `/proc` process-tree observations. -/

namespace Lung.Py

def guestSource : String := include_str "guest.py"

structure Config where
  store    : System.FilePath          -- the guest's state dir (rw)
  workdir  : System.FilePath          -- the workspace (rw), also the guest's cwd
  skills   : Array (String × System.FilePath) := #[]   -- (skill name, real directory): skill dirs, read-only, mounted at /tmp/skills/<name> when the name is safe (LungSpec.Jail.skillMount)
  agentsSeen : String := ""          -- AGENTS.md files already in the system text (the guest announces nested ones)
  workReadOnly : Bool := false        -- the workspace is mounted read-only (a validator cannot write)
  protect  : Array System.FilePath := #[]   -- paths inside workdir that must be read-only
  roExtra  : Array System.FilePath := #[]   -- extra read-only trees (e.g. the Lean toolchain)
  pathExtra : String := ""            -- extra PATH entries inside the jail
  network  : Bool := false
  oauthDir : String := ""            -- the host's login store (`LUNG_OAUTH_DIR`): covered by an empty tmpfs inside the jail (LungSpec.Jail.oauthOps)
  excerptBytes : Option Nat := none  -- window-derived excerpt budget (`LUNG_EXCERPT_BYTES`): passed in the guest environment when set
  timeoutMs : Nat := 120000
  jail     : Option LungSpec.JailPort.JailConfig := none
  procProgress : Bool := false       -- default-off `proc_progress` switch (`LungSpec.ProcProgress`)
  wallMs   : Option Nat := none      -- remaining item wall in ms (cadence fallback when no similar strike duration was seen)
  judgeThresholds : LungSpec.Judge.Thresholds := LungSpec.Judge.Thresholds.default
  judgeAsk : Option (LungSpec.ProcProgress.Obs → List LungSpec.ProcProgress.Sample → IO (List (String × LungSpec.Judge.Judgment))) := none

/-- What the model sees of a strike: the spec's (`LungSpec.PyStrike.Reply`: how the guest's answer is read and worded is its too). -/
abbrev Reply := LungSpec.PyStrike.Reply

abbrev Child := IO.Process.Child { stdin := .piped, stdout := .piped, stderr := .null }

structure Sandbox where
  cfg     : Config
  child   : IO.Ref (Option Child)
  n       : IO.Ref Nat
  samples : IO.Ref (List LungSpec.ProcProgress.Sample)

/-- The jail policy a config states (paths as strings): plumbing only. -/
def Config.policy (cfg : Config) : LungSpec.Jail.Policy :=
  { store := cfg.store.toString, workdir := cfg.workdir.toString, skills := (cfg.skills.map fun (m, d) => (m, d.toString)).toList,
    agentsSeen := cfg.agentsSeen, workReadOnly := cfg.workReadOnly, protect := (cfg.protect.map (·.toString)).toList,
    roExtra := (cfg.roExtra.map (·.toString)).toList, pathExtra := cfg.pathExtra, network := cfg.network, oauthDir := cfg.oauthDir }

/-- The argv of the jail. Every decision (what is mounted, in what order, the network, the environment) is `LungSpec.Jail.argv`
(glue row 14); this only converts. -/
def bwrapArgs (cfg : Config) (home : String) : Array String := (LungSpec.Jail.argv cfg.policy home).toArray

def Sandbox.new (cfg : Config) : IO Sandbox := do
  IO.FS.createDirAll cfg.store
  IO.FS.createDirAll cfg.workdir
  pure { cfg, child := ← IO.mkRef none, n := ← IO.mkRef 0, samples := ← IO.mkRef [] }

/-- The repository a linked worktree belongs to (none for a plain clone, whose `.git` is protected as it is; `LungSpec.PyStrike.commonDir`): its `.git` file says `gitdir: <repo>/.git/worktrees/<name>`.
Read-only inside the jail (after the workdir bind), so `git diff`, `git log` and `git status` work while nothing can be committed or changed from within. -/
def gitCommonDir (workdir : System.FilePath) : IO (Option System.FilePath) := do
  let g := workdir / ".git"
  let present ← g.pathExists
  let isDir ← if present then g.isDir else pure false
  let text ← if present && !isDir then IO.FS.readFile g else pure ""
  pure ((LungSpec.PyStrike.commonDir present isDir text).map System.FilePath.mk)

/-- The jail policy of a spawn: the protected paths (the configured ones, the workdir's `.git`, the repository a linked worktree points at) that exist.
Plumbing: which paths, and that they are read-only AFTER the workdir bind, is the spec's (`withGit`, `protect_after_workdir`). -/
def Sandbox.jailPolicy (cfg : Config) : IO LungSpec.Jail.Policy := do
  let p := LungSpec.Jail.withGit cfg.policy ((← gitCommonDir cfg.workdir).map (·.toString))
  pure { p with protect := ← p.protect.filterM fun q => (System.FilePath.mk q).pathExists }

/-- Start (or restart) the guest. The guest source is written into the state dir.
When `JailConfig` selects an ephemeral cloud microVM without nested `bwrap`, `Lung.JailPort`
validates the microVM invariants fail-closed and runs `guest.py` directly inside the microVM boundary. -/
def Sandbox.spawn (sb : Sandbox) : IO Child := do
  let script := sb.cfg.store / "guest.py"
  IO.FS.writeFile script guestSource
  let cfgOpt ← match sb.cfg.jail with
    | some j => pure (some j)
    | none => Lung.JailPort.cloudConfigFromEnv
  let direct ← match cfgOpt with
    | some j =>
      Lung.JailPort.prepareGuestSpawn j LungSpec.Jail.guestCmd [script.toString] sb.cfg.workdir.toString
    | none => pure false
  let excerptEnv : List (String × Option String) :=
    match sb.cfg.excerptBytes with
    | some n => [("LUNG_EXCERPT_BYTES", some (toString n))]
    | none => []
  let excerptArgs : List String :=
    match sb.cfg.excerptBytes with
    | some n => ["--setenv", "LUNG_EXCERPT_BYTES", toString n]
    | none => []
  let c ← if direct then
    IO.Process.spawn
      { cmd := LungSpec.Jail.guestCmd
      , args := #[script.toString]
      , cwd := some sb.cfg.workdir
      , env := Lung.JailPort.guestEnv sb.cfg.policy ++ excerptEnv.toArray
      , stdin := .piped
      , stdout := .piped
      , stderr := .null }
  else
    let home := (← IO.getEnv "HOME").getD ""
    let pol ← Sandbox.jailPolicy sb.cfg
    let args := (LungSpec.Jail.argv pol home ++ excerptArgs ++ ["--", LungSpec.Jail.guestCmd, script.toString]).toArray
    IO.Process.spawn { cmd := "bwrap", args, stdin := .piped, stdout := .piped, stderr := .null }
  sb.child.set (some c)
  pure c

def Sandbox.close (sb : Sandbox) : IO Unit := do
  if let some c := ← sb.child.get then
    try c.kill catch _ => pure ()
    try discard c.wait catch _ => pure ()
    sb.child.set none

/-- Do what a verdict says to the guest (forget it, or kill it) and hand back its reply (`LungSpec.PyStrike.Verdict`). -/
def Sandbox.settle (sb : Sandbox) (v : LungSpec.PyStrike.Verdict) : IO Reply := do
  if let some _ := v.kill then sb.close
  else if let some _ := v.forget then sb.child.set none
  pure v.reply

/-! ### `/proc` process-tree observation for `LungSpec.ProcProgress` (`LungSpec.PyStrike` parsers + thin `IO.FS` readers) -/

/-- Snapshot of a process tree's `/proc` counters (`LungSpec.PyStrike.ProcSnap`). -/
abbrev ProcSnap := LungSpec.PyStrike.ProcSnap

private def readOpt (p : System.FilePath) : IO (Option String) := do
  try pure (some (← IO.FS.readFile p)) catch _ => pure none

private def readDirOpt (p : System.FilePath) : IO (Option (Array IO.FS.DirEntry)) := do
  try pure (some (← p.readDir)) catch _ => pure none

/-- Total CPU ticks from `/proc/<pid>/stat` (`LungSpec.PyStrike.parseStatCpuTicks`). -/
abbrev parseStatCpuTicks := LungSpec.PyStrike.parseStatCpuTicks

/-- `wchar:` byte count from `/proc/<pid>/io` (`LungSpec.PyStrike.parseIoWchar`). -/
abbrev parseIoWchar := LungSpec.PyStrike.parseIoWchar

/-- `VmRSS:` in KiB from `/proc/<pid>/status` (`LungSpec.PyStrike.parseStatusRssKb`). -/
abbrev parseStatusRssKb := LungSpec.PyStrike.parseStatusRssKb

/-- Whitespace-separated child PIDs from `/proc/<pid>/task/<tid>/children` (`LungSpec.PyStrike.parseChildrenPids`). -/
abbrev parseChildrenPids := LungSpec.PyStrike.parseChildrenPids

/-- Collect the live process tree rooted at `rootPid` via `/proc/<pid>/task/*/children`. -/
private partial def collectProcTree (rootPid : Nat) : IO (List Nat) := do
  let rec loop (stack : List Nat) (seen : List Nat) : IO (List Nat) := do
    match stack with
    | [] => pure seen.reverse
    | pid :: rest =>
      if seen.contains pid then
        loop rest seen
      else
        let mut kids : List Nat := []
        if let some entries ← readDirOpt (System.FilePath.mk s!"/proc/{pid}/task") then
          for e in entries do
            if let some txt ← readOpt (System.FilePath.mk s!"/proc/{pid}/task/{e.fileName}/children") then
              kids := kids ++ parseChildrenPids txt
        loop (kids ++ rest) (pid :: seen)
  loop [rootPid] []

/-- Read a `ProcSnap` for the process tree rooted at `rootPid`; unreadable `/proc` fields stay `none`. -/
def readProcSnap (rootPid : Nat) : IO ProcSnap := do
  let rootStat ← readOpt (System.FilePath.mk s!"/proc/{rootPid}/stat")
  if rootStat.isNone then
    return {}
  let pids ← collectProcTree rootPid
  let mut ticks : List (Option Nat) := []
  let mut wchars : List (Option Nat) := []
  let mut rsses : List (Option Nat) := []
  for pid in pids do
    let st ← if pid == rootPid then pure rootStat else readOpt (System.FilePath.mk s!"/proc/{pid}/stat")
    ticks := ticks ++ [st.bind parseStatCpuTicks]
    let ioTxt ← readOpt (System.FilePath.mk s!"/proc/{pid}/io")
    wchars := wchars ++ [ioTxt.bind parseIoWchar]
    let statusTxt ← readOpt (System.FilePath.mk s!"/proc/{pid}/status")
    rsses := rsses ++ [statusTxt.bind parseStatusRssKb]
  pure
    { cpuMs := (LungSpec.PyStrike.sumOpts ticks).map (· * 10)
    , bytes := LungSpec.PyStrike.sumOpts wchars
    , descendants := some (pids.length - 1)
    , rssKb := LungSpec.PyStrike.sumOpts rsses }

/-- Build a `LungSpec.ProcProgress.Obs` from two consecutive `ProcSnap`s (`LungSpec.PyStrike.obsFromSnaps`). -/
abbrev obsFromSnaps := LungSpec.PyStrike.obsFromSnaps

/-- Ask the Judge port `LungSpec.ProcProgress.questions` and append the typed audit record (`LungSpec.PyStrike.askProcJudgeM`). -/
private def askProcJudge (t : LungSpec.Judge.Thresholds)
    (obs : LungSpec.ProcProgress.Obs) (hist : List LungSpec.ProcProgress.Sample)
    (w : LungSpec.ProcProgress.Watch) : IO (List (String × LungSpec.Judge.Judgment)) :=
  LungSpec.PyStrike.askProcJudgeM
    Lung.Judge.config
    (fun url key b body => Lung.Judge.send url key b (some body))
    Lung.Judge.trailPath
    Lung.Judge.appendRecord
    t obs hist w

/-- One strike (`LungSpec.PyStrike.strikeM`): binds the child process, stdio task, clock, `/proc` snapshot reader, judge port, and verdict settlement to `IO`. -/
def Sandbox.strike (sb : Sandbox) (code : String) : IO Reply :=
  LungSpec.PyStrike.strikeM
    (getOrSpawn := do
      match ← sb.child.get with
      | some c => pure c
      | none => sb.spawn)
    (childPid := fun c => c.pid.toNat)
    (nextId := sb.n.modifyGet fun n => (n, n + 1))
    (sendLine := fun c line => do
      try
        c.stdin.putStr line
        c.stdin.flush
        pure true
      catch _ => pure false)
    (startWait := fun c => IO.asTask (prio := .dedicated) c.stdout.getLine)
    (hasFinished := fun t => IO.hasFinished t)
    (waitTask := fun t => do
      match ← IO.wait t with
      | .error _ => pure none
      | .ok line => pure (some line))
    (monoMsNow := IO.monoMsNow)
    (readProcProgressEnv := IO.getEnv "LUNG_PROC_PROGRESS")
    (readSamples := sb.samples.get)
    (appendSample := fun s => sb.samples.modify (· ++ [s]))
    (readSnap := readProcSnap)
    (askJudge := fun obs hist watch =>
      match sb.cfg.judgeAsk with
      | some ask => ask obs hist
      | none => askProcJudge sb.cfg.judgeThresholds obs hist watch)
    (sleep10 := IO.sleep 10)
    (settle := sb.settle)
    sb.cfg.procProgress sb.cfg.wallMs sb.cfg.judgeThresholds sb.cfg.timeoutMs code

/-! ### Recognising Python in a model reply (rung's rule: the guest never sees bash waffle) -/

/-- The first fenced ```python block of a reply, if any (`LungSpec.PyStrike.extractPython`). -/
abbrev extractPython := LungSpec.PyStrike.extractPython

end Lung.Py
