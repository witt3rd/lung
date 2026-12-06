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

private abbrev hooks :
    LungSpec.PyStrike.PyHooks IO IO.Process.Child IO.FS.Handle IO.Ref (Task (Except IO.Error String)) :=
  LungSpec.PyStrike.mkPyHooks
    System.FilePath.pathExists
    System.FilePath.isDir
    IO.FS.readFile
    System.FilePath.readDir
    IO.FS.writeFile
    IO.getEnv
    Lung.JailPort.cloudConfigFromEnv
    Lung.JailPort.prepareGuestSpawn
    IO.Process.spawn
    IO.Process.Child.kill
    IO.Process.Child.wait
    IO.Process.Child.pid
    IO.Process.Child.stdin
    IO.Process.Child.stdout
    IO.FS.Handle.putStr
    IO.FS.Handle.flush
    IO.FS.Handle.getLine
    (@IO.asTask String)
    IO.hasFinished
    IO.wait
    ST.Ref.get
    ST.Ref.set
    ST.Ref.modify
    ST.Ref.modifyGet
    IO.monoMsNow
    IO.sleep
    Lung.Judge.config
    Lung.Judge.send
    Lung.Judge.trailPath
    Lung.Judge.appendRecord

/-- The repository a linked worktree belongs to (none for a plain clone, whose `.git` is protected as it is; `LungSpec.PyStrike.gitCommonDirH`). -/
abbrev gitCommonDir : System.FilePath → IO (Option System.FilePath) :=
  LungSpec.PyStrike.gitCommonDirH hooks

/-- The jail policy of a spawn (`LungSpec.PyStrike.jailPolicyH`). -/
abbrev Sandbox.jailPolicy (cfg : Config) : IO LungSpec.Jail.Policy :=
  LungSpec.PyStrike.jailPolicyH hooks cfg.policy

/-- Start (or restart) the guest (`LungSpec.PyStrike.spawnH`). -/
abbrev Sandbox.spawn (sb : Sandbox) : IO Child :=
  LungSpec.PyStrike.spawnH hooks guestSource sb.child sb.cfg.policy sb.cfg.jail sb.cfg.excerptBytes
    (sb.cfg.store / "guest.py").toString

/-- Close the current guest process if one is running (`LungSpec.PyStrike.closeH`). -/
abbrev Sandbox.close (sb : Sandbox) : IO Unit :=
  LungSpec.PyStrike.closeH hooks sb.child

/-- Do what a verdict says to the guest (`LungSpec.PyStrike.settleH`). -/
abbrev Sandbox.settle (sb : Sandbox) (v : LungSpec.PyStrike.Verdict) : IO Reply :=
  LungSpec.PyStrike.settleH hooks sb.child v

/-! ### `/proc` process-tree observation for `LungSpec.ProcProgress` (`LungSpec.PyStrike` parsers + `readProcSnapH`) -/

/-- Snapshot of a process tree's `/proc` counters (`LungSpec.PyStrike.ProcSnap`). -/
abbrev ProcSnap := LungSpec.PyStrike.ProcSnap

/-- Total CPU ticks from `/proc/<pid>/stat` (`LungSpec.PyStrike.parseStatCpuTicks`). -/
abbrev parseStatCpuTicks := LungSpec.PyStrike.parseStatCpuTicks

/-- `wchar:` byte count from `/proc/<pid>/io` (`LungSpec.PyStrike.parseIoWchar`). -/
abbrev parseIoWchar := LungSpec.PyStrike.parseIoWchar

/-- `VmRSS:` in KiB from `/proc/<pid>/status` (`LungSpec.PyStrike.parseStatusRssKb`). -/
abbrev parseStatusRssKb := LungSpec.PyStrike.parseStatusRssKb

/-- Whitespace-separated child PIDs from `/proc/<pid>/task/<tid>/children` (`LungSpec.PyStrike.parseChildrenPids`). -/
abbrev parseChildrenPids := LungSpec.PyStrike.parseChildrenPids

/-- Read a `ProcSnap` for the process tree rooted at `rootPid` (`LungSpec.PyStrike.readProcSnapH`); unreadable `/proc` fields stay `none`. -/
abbrev readProcSnap : Nat → IO ProcSnap :=
  LungSpec.PyStrike.readProcSnapH hooks

/-- Build a `LungSpec.ProcProgress.Obs` from two consecutive `ProcSnap`s (`LungSpec.PyStrike.obsFromSnaps`). -/
abbrev obsFromSnaps := LungSpec.PyStrike.obsFromSnaps

/-- One strike (`LungSpec.PyStrike.strikeH`): binds the child process, stdio task, clock, `/proc` snapshot reader, judge port, and verdict settlement to `IO`. -/
abbrev Sandbox.strike (sb : Sandbox) (code : String) : IO Reply :=
  LungSpec.PyStrike.strikeH hooks guestSource sb.child sb.n sb.samples sb.cfg.policy sb.cfg.jail
    sb.cfg.excerptBytes (sb.cfg.store / "guest.py").toString sb.cfg.procProgress sb.cfg.wallMs
    sb.cfg.judgeThresholds sb.cfg.judgeAsk sb.cfg.timeoutMs code

/-! ### Recognising Python in a model reply (rung's rule: the guest never sees bash waffle) -/

/-- The first fenced ```python block of a reply, if any (`LungSpec.PyStrike.extractPython`). -/
abbrev extractPython := LungSpec.PyStrike.extractPython

end Lung.Py
