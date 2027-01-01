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

abbrev Config := LungSpec.PyStrike.Config IO

/-- What the model sees of a strike: the spec's (`LungSpec.PyStrike.Reply`: how the guest's answer is read and worded is its too). -/
abbrev Reply := LungSpec.PyStrike.Reply

abbrev Child := IO.Process.Child LungSpec.PyStrike.pyStdio

abbrev Sandbox := LungSpec.PyStrike.Sandbox IO IO.Process.Child IO.Ref

/-- The jail policy a config states (`LungSpec.PyStrike.Config.policy`). -/
abbrev Config.policy : Config → LungSpec.Jail.Policy :=
  LungSpec.PyStrike.Config.policy

/-- The argv of the jail (`LungSpec.PyStrike.bwrapArgs`). -/
abbrev bwrapArgs : Config → String → Array String :=
  LungSpec.PyStrike.bwrapArgs

/-- Create a sandbox (`LungSpec.PyStrike.ioSandboxNew`). -/
abbrev Sandbox.new : Config → IO Sandbox :=
  LungSpec.PyStrike.ioSandboxNew
    Lung.JailPort.cloudConfigFromEnv
    Lung.JailPort.prepareGuestSpawn
    Lung.Judge.config
    Lung.Judge.send
    Lung.Judge.trailPath
    Lung.Judge.appendRecord

/-- The repository a linked worktree belongs to (none for a plain clone, whose `.git` is protected as it is; `LungSpec.PyStrike.ioGitCommonDir`). -/
abbrev gitCommonDir : System.FilePath → IO (Option System.FilePath) :=
  LungSpec.PyStrike.ioGitCommonDir
    Lung.JailPort.cloudConfigFromEnv
    Lung.JailPort.prepareGuestSpawn
    Lung.Judge.config
    Lung.Judge.send
    Lung.Judge.trailPath
    Lung.Judge.appendRecord

/-- The jail policy of a spawn (`LungSpec.PyStrike.ioConfigJailPolicy`). -/
abbrev Sandbox.jailPolicy : Config → IO LungSpec.Jail.Policy :=
  LungSpec.PyStrike.ioConfigJailPolicy
    Lung.JailPort.cloudConfigFromEnv
    Lung.JailPort.prepareGuestSpawn
    Lung.Judge.config
    Lung.Judge.send
    Lung.Judge.trailPath
    Lung.Judge.appendRecord

/-- Start (or restart) the guest (`LungSpec.PyStrike.ioSandboxSpawn`). -/
abbrev Sandbox.spawn : Sandbox → IO Child :=
  LungSpec.PyStrike.ioSandboxSpawn
    Lung.JailPort.cloudConfigFromEnv
    Lung.JailPort.prepareGuestSpawn
    Lung.Judge.config
    Lung.Judge.send
    Lung.Judge.trailPath
    Lung.Judge.appendRecord
    guestSource

/-- Close the current guest process if one is running (`LungSpec.PyStrike.ioSandboxClose`). -/
abbrev Sandbox.close : Sandbox → IO Unit :=
  LungSpec.PyStrike.ioSandboxClose
    Lung.JailPort.cloudConfigFromEnv
    Lung.JailPort.prepareGuestSpawn
    Lung.Judge.config
    Lung.Judge.send
    Lung.Judge.trailPath
    Lung.Judge.appendRecord

/-- Do what a verdict says to the guest (`LungSpec.PyStrike.ioSandboxSettle`). -/
abbrev Sandbox.settle : Sandbox → LungSpec.PyStrike.Verdict → IO Reply :=
  LungSpec.PyStrike.ioSandboxSettle
    Lung.JailPort.cloudConfigFromEnv
    Lung.JailPort.prepareGuestSpawn
    Lung.Judge.config
    Lung.Judge.send
    Lung.Judge.trailPath
    Lung.Judge.appendRecord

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

/-- Read a `ProcSnap` for the process tree rooted at `rootPid` (`LungSpec.PyStrike.ioReadProcSnap`); unreadable `/proc` fields stay `none`. -/
abbrev readProcSnap : Nat → IO ProcSnap :=
  LungSpec.PyStrike.ioReadProcSnap
    Lung.JailPort.cloudConfigFromEnv
    Lung.JailPort.prepareGuestSpawn
    Lung.Judge.config
    Lung.Judge.send
    Lung.Judge.trailPath
    Lung.Judge.appendRecord

/-- Build a `LungSpec.ProcProgress.Obs` from two consecutive `ProcSnap`s (`LungSpec.PyStrike.obsFromSnaps`). -/
abbrev obsFromSnaps := LungSpec.PyStrike.obsFromSnaps

/-- One strike (`LungSpec.PyStrike.ioSandboxStrike`): binds the child process, stdio task, clock, `/proc` snapshot reader, judge port, and verdict settlement to `IO`. -/
abbrev Sandbox.strike : Sandbox → String → IO Reply :=
  LungSpec.PyStrike.ioSandboxStrike
    Lung.JailPort.cloudConfigFromEnv
    Lung.JailPort.prepareGuestSpawn
    Lung.Judge.config
    Lung.Judge.send
    Lung.Judge.trailPath
    Lung.Judge.appendRecord
    guestSource

/-- Use the existing process watch cadence and child ownership. On an
interrupt the strike owner terminates and reaps its own guest before unwinding. -/
def Sandbox.strikeUntil (stopped : IO Bool) (sb : Sandbox) (code : String) : IO Reply := do
  let h := LungSpec.PyStrike.ioPyHooks Lung.JailPort.cloudConfigFromEnv Lung.JailPort.prepareGuestSpawn
    Lung.Judge.config Lung.Judge.send Lung.Judge.trailPath Lung.Judge.appendRecord
  let check : IO Unit := do
    if ← stopped then
      if let some c ← sb.child.get then
        c.kill
        discard c.wait
        sb.child.set none
  LungSpec.PyStrike.sandboxStrikeH (Handle := IO.FS.Handle) { h with
    sendLine := fun c line => do
      if ← stopped then check; return false
      h.sendLine c line
    sleep10 := do check; h.sleep10 } guestSource sb code

/-! ### Recognising Python in a model reply (rung's rule: the guest never sees bash waffle) -/

/-- The first fenced ```python block of a reply, if any (`LungSpec.PyStrike.extractPython`). -/
abbrev extractPython := LungSpec.PyStrike.extractPython

end Lung.Py
