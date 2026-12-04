import LungSpec.Jail
import LungSpec.PyStrike
import LungSpec.ProcProgress
import LungSpec.JudgeSteps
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

/-- Run `a` when `b` holds (the handler asks a flag, never a spec value: the spec decided it). -/
private def onlyIf (b : Bool) (a : IO Unit) : IO Unit := if b then a else pure ()

/-- Do what a verdict says to the guest (forget it, or kill it) and hand back its reply (`LungSpec.PyStrike.Verdict`). -/
def Sandbox.settle (sb : Sandbox) (v : LungSpec.PyStrike.Verdict) : IO Reply := do
  if let some _ := v.kill then sb.close
  else if let some _ := v.forget then sb.child.set none
  pure v.reply

/-! ### `/proc` process-tree observation for `LungSpec.ProcProgress` (pure parsers + thin `IO.FS` readers) -/

/-- Snapshot of a process tree's `/proc` counters; `none` for any counter that could not be read. -/
structure ProcSnap where
  cpuMs       : Option Nat := none
  bytes       : Option Nat := none
  descendants : Option Nat := none
  rssKb       : Option Nat := none
  deriving DecidableEq, Repr

private def readOpt (p : System.FilePath) : IO (Option String) := do
  try pure (some (← IO.FS.readFile p)) catch _ => pure none

private def readDirOpt (p : System.FilePath) : IO (Option (Array IO.FS.DirEntry)) := do
  try pure (some (← p.readDir)) catch _ => pure none

/-- Total CPU ticks (`utime + stime + cutime + cstime`) from `/proc/<pid>/stat`, or `none` if malformed. -/
def parseStatCpuTicks (s : String) : Option Nat :=
  match (s.splitOn ")").reverse with
  | after :: _ :: _ =>
    let fs := (after.splitOn " ").filter (· != "")
    match fs[11]?, fs[12]?, fs[13]?, fs[14]? with
    | some u, some st, some cu, some cs =>
      match u.toNat?, st.toNat?, cu.toNat?, cs.toNat? with
      | some u, some st, some cu, some cs => some (u + st + cu + cs)
      | _, _, _, _ => none
    | _, _, _, _ => none
  | _ => none

/-- `wchar:` byte count from `/proc/<pid>/io`, or `none` if absent or malformed. -/
def parseIoWchar (s : String) : Option Nat :=
  (s.splitOn "\n").findSome? fun line =>
    let fs := (line.splitOn " ").filter (· != "")
    match fs[0]?, fs[1]? with
    | some "wchar:", some v => v.trimAscii.toString.toNat?
    | _, _ => none

/-- `VmRSS:` in KiB from `/proc/<pid>/status`, or `none` if absent or malformed. -/
def parseStatusRssKb (s : String) : Option Nat :=
  (s.splitOn "\n").findSome? fun line =>
    let fs := (line.splitOn " ").flatMap (·.splitOn "\t") |>.filter (· != "")
    match fs[0]?, fs[1]? with
    | some "VmRSS:", some v => v.trimAscii.toString.toNat?
    | _, _ => none

/-- Parse whitespace-separated child PIDs from `/proc/<pid>/task/<tid>/children`. -/
def parseChildrenPids (s : String) : List Nat :=
  ((s.splitOn " ").flatMap fun tok => tok.splitOn "\n").filterMap fun tok =>
    let t := tok.trimAscii.toString
    if t.isEmpty then none else t.toNat?

private def sumOpts (xs : List (Option Nat)) : Option Nat :=
  let vals := xs.filterMap id
  if vals.isEmpty then none else some (vals.foldl (· + ·) 0)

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
    { cpuMs := (sumOpts ticks).map (· * 10)
    , bytes := sumOpts wchars
    , descendants := some (pids.length - 1)
    , rssKb := sumOpts rsses }

/-- Build a `LungSpec.ProcProgress.Obs` from two consecutive `ProcSnap`s and update `lastByteMs`. -/
def obsFromSnaps (prev cur : ProcSnap) (t0 now lastByteMs : Nat) :
    LungSpec.ProcProgress.Obs × Nat :=
  let cpuDelta := cur.cpuMs.bind fun c => prev.cpuMs.map fun p => c - p
  let bytesDelta := cur.bytes.bind fun c => prev.bytes.map fun p => c - p
  let nextLastByteMs :=
    match bytesDelta with
    | some d => if d > 0 then now else lastByteMs
    | none => lastByteMs
  let sinceByteMs :=
    match cur.bytes with
    | some _ => some (now - nextLastByteMs)
    | none => none
  let obs : LungSpec.ProcProgress.Obs :=
    { kind := .strike
    , elapsedMs := now - t0
    , cpuMsDelta := cpuDelta
    , bytesDelta := bytesDelta
    , sinceByteMs := sinceByteMs
    , descendants := cur.descendants
    , rssKb := cur.rssKb }
  (obs, nextLastByteMs)

/-- Ask the Judge port `LungSpec.ProcProgress.questions` and append the typed audit record. -/
private def askProcJudge (t : LungSpec.Judge.Thresholds)
    (obs : LungSpec.ProcProgress.Obs) (hist : List LungSpec.ProcProgress.Sample)
    (w : LungSpec.ProcProgress.Watch) : IO (List (String × LungSpec.Judge.Judgment)) := do
  let cfg ← Lung.Judge.config
  let st := LungSpec.ProcProgress.stateOf obs hist
  let reply ← match cfg.deadline.bind fun b =>
      LungSpec.JudgeSteps.callOf b cfg.model cfg.key st LungSpec.ProcProgress.questions with
    | none => pure none
    | some (b', body) => Lung.Judge.send cfg.url cfg.key b' (some body)
  let js := LungSpec.JudgeSteps.judgmentsOfReply reply LungSpec.ProcProgress.questions
  let entry := LungSpec.ProcProgress.recordOf t obs w js
  Lung.Judge.appendRecord (← Lung.Judge.trailPath) entry.toJson
  pure js

/-- One strike. The request, what each way it can end means (a guest not running, over the limit and killed, dead, exited, answered) and the reply are the spec's (`LungSpec.PyStrike`); this writes the line, waits
for the answer with the clock (or `LungSpec.ProcProgress` when `proc_progress` is enabled), and performs the verdict. A strike over the limit kills the guest (a fresh one starts next time; the namespace is on disk). -/
def Sandbox.strike (sb : Sandbox) (code : String) : IO Reply := do
  let c ← match ← sb.child.get with
    | some c => pure c
    | none => sb.spawn
  let id ← sb.n.modifyGet fun n => (n, n + 1)
  try
    c.stdin.putStr (LungSpec.PyStrike.request id code)
    c.stdin.flush
  catch _ => return ← sb.settle LungSpec.PyStrike.unsent
  let t ← IO.asTask (prio := .dedicated) c.stdout.getLine   -- blocks in read(2) up to the timeout: not on the shared pool
  let t0 ← IO.monoMsNow
  let useProcProgress := sb.cfg.procProgress || LungSpec.ProcProgress.enabledOf (← IO.getEnv "LUNG_PROC_PROGRESS")
  if useProcProgress then
    let hist ← sb.samples.get
    let mut prevSnap ← readProcSnap c.pid.toNat
    let mut lastByteMs := t0
    let mut watch : LungSpec.ProcProgress.Watch := {}
    let mut timedOut := false
    while !timedOut && !(← IO.hasFinished t) do
      let now ← IO.monoMsNow
      let elapsed := now - t0
      if LungSpec.ProcProgress.due hist .strike sb.cfg.wallMs watch.asked elapsed then
        let curSnap ← readProcSnap c.pid.toNat
        let (obs, nextLastByteMs) := obsFromSnaps prevSnap curSnap t0 now lastByteMs
        prevSnap := curSnap
        lastByteMs := nextLastByteMs
        let js ← match sb.cfg.judgeAsk with
          | some ask => ask obs hist
          | none => askProcJudge sb.cfg.judgeThresholds obs hist watch
        let ans := LungSpec.ProcProgress.answerOf sb.cfg.judgeThresholds js
        let (w', act) := LungSpec.ProcProgress.step watch ans
        watch := w'
        if act == .endTimedOut then
          timedOut := true
      onlyIf (!timedOut) (IO.sleep 10)
    if timedOut then
      let elapsed := (← IO.monoMsNow) - t0
      return ← sb.settle (LungSpec.PyStrike.late elapsed)
    match ← IO.wait t with
    | .error _ => sb.settle LungSpec.PyStrike.unread
    | .ok line =>
      let v := LungSpec.PyStrike.answer line
      if v.forget.isNone && v.kill.isNone then
        let elapsed := (← IO.monoMsNow) - t0
        sb.samples.modify (· ++ [⟨.strike, elapsed⟩])
      sb.settle v
  else
    let mut timedOut := false
    while !timedOut && !(← IO.hasFinished t) do
      timedOut := LungSpec.PyStrike.overdue t0 (← IO.monoMsNow) sb.cfg.timeoutMs
      onlyIf (!timedOut) (IO.sleep 10)
    if timedOut then return ← sb.settle (LungSpec.PyStrike.late sb.cfg.timeoutMs)
    match ← IO.wait t with
    | .error _ => sb.settle LungSpec.PyStrike.unread
    | .ok line => sb.settle (LungSpec.PyStrike.answer line)

/-! ### Recognising Python in a model reply (rung's rule: the guest never sees bash waffle) -/

/-- The first fenced ```python block of a reply, if any (`LungSpec.PyStrike.extractPython`). -/
abbrev extractPython := LungSpec.PyStrike.extractPython

end Lung.Py
