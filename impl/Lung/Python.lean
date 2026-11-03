import Lean.Data.Json
/-! The Python executor: the agent's general-purpose hand (the idea, and the guest protocol, are rung's).

The model writes Python; a stock CPython *guest* runs it inside a bubblewrap jail and returns stdout, the last
expression's value and any error. The namespace persists across strikes (pickled), so the agent can build up
state. One helper library (`read`, `write`, `edit`, `grep`, `find`, `ls`, `sh`) covers files and commands with
capped, tail-truncated output, so one strike cannot flood the context.

Containment (unverified; docs/trust-boundary.md): the host is read-only, `$HOME` is hidden (no ssh keys, no
tokens, no lung/pi/rung credentials), the only writable trees are the workspace and the guest's state dir, the
environment is cleared, there is no network unless enabled, and a strike has a wall-clock timeout enforced here
(the guest is killed and respawned; its namespace survives). -/
open Lean

namespace Lung.Py

def guestSource : String := include_str "guest.py"

structure Config where
  store    : System.FilePath          -- the guest's state dir (rw)
  workdir  : System.FilePath          -- the workspace (rw), also the guest's cwd
  skills   : Array (String × System.FilePath) := #[]   -- (mount point in the jail, real directory): skill dirs, read-only
  agentsSeen : String := ""          -- AGENTS.md files already in the system text (the guest announces nested ones)
  workReadOnly : Bool := false        -- the workspace is mounted read-only (a validator cannot write)
  protect  : Array System.FilePath := #[]   -- paths inside workdir that must be read-only
  roExtra  : Array System.FilePath := #[]   -- extra read-only trees (e.g. the Lean toolchain)
  pathExtra : String := ""            -- extra PATH entries inside the jail
  network  : Bool := false
  timeoutMs : Nat := 120000

structure Reply where
  ok     : Bool
  value  : Json
  stdout : String
  stderr : String
  error  : Option String

def Reply.ofJson (j : Json) : Reply :=
  let s (k : String) := ((j.getObjVal? k).toOption.bind fun v => v.getStr?.toOption).getD ""
  { ok := ((j.getObjVal? "ok").toOption.bind fun v => v.getBool?.toOption).getD false,
    value := (j.getObjVal? "value").toOption.getD Json.null,
    stdout := s "stdout", stderr := s "stderr",
    error := (j.getObjVal? "error").toOption.bind fun v => v.getStr?.toOption }

/-- What the model sees: stdout, the value of a final expression, stderr, and any error. -/
def Reply.render (r : Reply) : String :=
  let parts : List String := [
    (if r.stdout.trimAscii.isEmpty then [] else [r.stdout.trimAscii.toString]),
    (match r.value with | .null => [] | .str v => [v] | v => [v.compress]),
    (if r.stderr.trimAscii.isEmpty then [] else [s!"[stderr]\n{r.stderr.trimAscii}"]),
    (match r.error with | some e => [s!"[error]\n{e.trimAscii}"] | none => [])].flatten
  if parts.isEmpty then "(no output)" else "\n".intercalate parts

abbrev Child := IO.Process.Child { stdin := .piped, stdout := .piped, stderr := .null }

structure Sandbox where
  cfg   : Config
  child : IO.Ref (Option Child)
  n     : IO.Ref Nat

def bwrapArgs (cfg : Config) (home : String) : Array String := Id.run do
  let mut a : Array String := #["--die-with-parent", "--unshare-pid", "--unshare-ipc", "--unshare-uts",
    "--clearenv", "--ro-bind", "/", "/", "--dev", "/dev", "--proc", "/proc", "--tmpfs", "/tmp"]
  -- hide $HOME (credentials live there), then bring back only what the agent needs
  if !home.isEmpty && home != "/" then a := a ++ #["--tmpfs", home]
  for p in cfg.roExtra do a := a ++ #["--ro-bind", p.toString, p.toString]
  for (m, real) in cfg.skills do a := a ++ #["--ro-bind", real.toString, m]   -- /tmp/skills/<name> (the home dir is hidden)
  a := a ++ #["--bind", cfg.store.toString, cfg.store.toString]
  a := a ++ #[if cfg.workReadOnly then "--ro-bind" else "--bind", cfg.workdir.toString, cfg.workdir.toString, "--chdir", cfg.workdir.toString]
  for p in cfg.protect do a := a ++ #["--ro-bind", p.toString, p.toString]
  if !cfg.network then a := a ++ #["--unshare-net"]
  let path := "/usr/local/bin:/usr/bin:/bin" ++ (if cfg.pathExtra.isEmpty then "" else ":" ++ cfg.pathExtra)
  a := a ++ #["--setenv", "PATH", path, "--setenv", "HOME", "/tmp", "--setenv", "LANG", "C.UTF-8",
    "--setenv", "PYTHONUNBUFFERED", "1", "--setenv", "LUNG_PY_STORE", cfg.store.toString, "--setenv", "LUNG_AGENTS_SEEN", cfg.agentsSeen,
    "--setenv", "GIT_CONFIG_GLOBAL", "/dev/null", "--setenv", "GIT_OPTIONAL_LOCKS", "0", "--setenv", "GIT_TERMINAL_PROMPT", "0"]
  return a

def Sandbox.new (cfg : Config) : IO Sandbox := do
  IO.FS.createDirAll cfg.store
  IO.FS.createDirAll cfg.workdir
  pure { cfg, child := ← IO.mkRef none, n := ← IO.mkRef 0 }

/-- The repository a worktree belongs to: its `.git` file says `gitdir: <repo>/.git/worktrees/<name>`. Read-only inside the
jail, so `git diff`, `git log` and `git status` work while nothing can be committed or changed from within. -/
def gitCommonDir (workdir : System.FilePath) : IO (Option System.FilePath) := do
  let g := workdir / ".git"
  if (← g.isDir) then return some g
  if !(← g.pathExists) then return none
  let line := ((← IO.FS.readFile g).splitOn "\n").head!.trimAscii.toString
  if !line.startsWith "gitdir: " then return none
  let wtDir := System.FilePath.mk (line.drop 8).toString
  pure (wtDir.parent.bind (·.parent))     -- <repo>/.git/worktrees/<name> -> <repo>/.git

/-- Start (or restart) the guest. The guest source is written into the state dir. -/
def Sandbox.spawn (sb : Sandbox) : IO Child := do
  let script := sb.cfg.store / "guest.py"
  IO.FS.writeFile script guestSource
  let home := (← IO.getEnv "HOME").getD ""
  let protect ← sb.cfg.protect.toList.filterM (fun p => p.pathExists)
  let gitRo : Array System.FilePath := match ← gitCommonDir sb.cfg.workdir with | some d => #[d] | none => #[]
  let args := bwrapArgs { sb.cfg with protect := protect.toArray, roExtra := sb.cfg.roExtra ++ gitRo } home ++ #["--", "/usr/bin/python3", script.toString]
  let c ← IO.Process.spawn { cmd := "bwrap", args, stdin := .piped, stdout := .piped, stderr := .null }
  sb.child.set (some c)
  pure c

def Sandbox.close (sb : Sandbox) : IO Unit := do
  if let some c := ← sb.child.get then
    try c.kill catch _ => pure ()
    try discard c.wait catch _ => pure ()
    sb.child.set none

/-- One strike. A strike over the timeout kills the guest (a fresh one starts next time; the namespace is on disk). -/
def Sandbox.strike (sb : Sandbox) (code : String) : IO Reply := do
  let c ← match ← sb.child.get with
    | some c => pure c
    | none => sb.spawn
  let id ← sb.n.modifyGet fun n => (n, n + 1)
  let req := Json.mkObj [("id", toString id), ("op", "strike"), ("code", code)]
  try
    c.stdin.putStr (req.compress ++ "\n")
    c.stdin.flush
  catch _ =>
    sb.child.set none
    return { ok := false, value := .null, stdout := "", stderr := "", error := some "the guest was not running; try again" }
  let t ← IO.asTask (prio := .dedicated) c.stdout.getLine   -- blocks in read(2) up to the timeout: not on the shared pool
  let t0 ← IO.monoMsNow
  let mut timedOut := false
  while !(← IO.hasFinished t) do
    if (← IO.monoMsNow) - t0 > sb.cfg.timeoutMs then
      timedOut := true
      break
    IO.sleep 10
  if timedOut then
    sb.close
    return { ok := false, value := .null, stdout := "", stderr := "",
             error := some s!"the strike ran longer than {sb.cfg.timeoutMs / 1000}s and was killed; your variables are kept, start the work again in smaller steps" }
  match ← IO.wait t with
  | .error _ => sb.child.set none; pure { ok := false, value := .null, stdout := "", stderr := "", error := some "the guest died; try again" }
  | .ok line =>
    if line.isEmpty then
      sb.child.set none
      return { ok := false, value := .null, stdout := "", stderr := "", error := some "the guest exited; try again" }
    match Json.parse line with
    | .ok j => pure (Reply.ofJson j)
    | .error e => pure { ok := false, value := .null, stdout := "", stderr := "", error := some s!"bad guest reply: {e}" }

/-! ### Recognising Python in a model reply (rung's rule: the guest never sees bash waffle) -/

/-- The first fenced ```python block of a reply, if any. -/
def extractPython (text : String) : Option String :=
  let parts := text.splitOn "```"
  -- parts: [before, fence1, between, fence2, ...]; fenced bodies are the odd-indexed pieces
  let rec go (ps : List String) (i : Nat) : Option String :=
    match ps with
    | [] => none
    | p :: rest =>
      if i % 2 == 1 then
        let (lang, body) := match p.splitOn "\n" with
          | [] => ("", "")
          | l :: bs => (l.trimAscii.toString, "\n".intercalate bs)
        if (lang == "python" || lang == "py") then some body else go rest (i + 1)
      else go rest (i + 1)
  go parts 0

/-- Offline self-test of the executor and its jail (run by Tier 1): state persists across a kill, helpers work,
the home directory and the network are not reachable, the host is read-only, a runaway strike is killed. -/
def selfTest : IO UInt32 := do
  -- a jail needs unprivileged user namespaces; some hosts (and CI runners) forbid them: say so, do not fake a pass
  let probe ← IO.Process.output { cmd := "bwrap", args := #["--ro-bind", "/", "/", "true"] } |>.toBaseIO
  match probe with
  | .ok o => if o.exitCode != 0 then
      IO.println "python executor: SKIPPED (bubblewrap is not usable on this host)"; return 0
  | .error _ => IO.println "python executor: SKIPPED (bubblewrap is not installed)"; return 0
  let tmp := (← IO.currentDir) / ".lake" / "pytest"
  IO.FS.removeDirAll tmp |>.catchExceptions fun _ => pure ()
  let cfg : Config := { store := tmp / "store", workdir := tmp / "work", timeoutMs := 3000 }
  IO.FS.createDirAll (cfg.workdir / "prot")
  let cfg := { cfg with protect := #[cfg.workdir / "prot"] }
  let sb ← Sandbox.new cfg
  let mut bad := 0
  let check (name : String) (ok : Bool) : IO Nat := do
    unless ok do IO.eprintln s!"py selftest FAILED: {name}"
    pure (if ok then 0 else 1)
  let run (code : String) : IO String := do pure (← sb.strike code).render
  bad := bad + (← check "value" ((← run "x = 41\nx + 1") == "42"))
  sb.close
  bad := bad + (← check "state survives a respawn" ((← run "x") == "41"))
  let f := (cfg.workdir / "a.txt").toString
  discard <| run s!"write({repr f}, 'one\\ntwo\\nthree\\n')"
  discard <| run s!"edit({repr f}, 'two', '2')"
  bad := bad + (← check "write/edit/read" ((← run s!"read({repr f})").contains "2\tthree" || (← run s!"read({repr f})").contains "     2\t2"))
  bad := bad + (← check "ambiguous edit is refused" ((← run s!"write({repr f}, 'a a'); edit({repr f}, 'a', 'b')").contains "occurs 2 times"))
  let home := (← IO.getEnv "HOME").getD "/root"
  bad := bad + (← check "home is hidden" ((← run s!"import os; os.path.exists({repr (home ++ "/.lung")}) or os.path.exists({repr (home ++ "/.ssh")})") == "false"))
  bad := bad + (← check "host is read-only" ((← run "write('/usr/lung-test', 'x')").contains "[error]"))
  let protFile := (cfg.workdir / "prot" / "x.txt").toString
  let okFile := (cfg.workdir / "ok.txt").toString
  bad := bad + (← check "protected path is read-only" ((← run s!"write({repr protFile}, 'x')").contains "[error]" && (← run s!"write({repr okFile}, 'y')").contains "wrote"))
  -- a read-only workspace (the validator's): reading works, writing does not
  let sbRo ← Sandbox.new { cfg with store := tmp / "store-ro", workReadOnly := true }
  let roRead := (← sbRo.strike s!"len(read({repr okFile}))").render
  let roWrite := (← sbRo.strike s!"write({repr (cfg.workdir / "ro.txt").toString}, 'x')").render
  sbRo.close
  bad := bad + (← check "a read-only workspace can be read but not written" (roRead.length > 0 && !roRead.contains "[error]" && roWrite.contains "[error]"))
  -- skills are mounted read-only at /tmp/skills/<name> (the home dir is hidden, so symlinked skill dirs need their real path)
  let skillDir := tmp / "skill-src" / "alpha"
  IO.FS.createDirAll skillDir
  IO.FS.writeFile (skillDir / "SKILL.md") "---\nname: alpha\ndescription: test skill\n---\nALPHA BODY\n"
  let sbSk ← Sandbox.new { cfg with store := tmp / "store-sk", skills := #[("/tmp/skills/alpha", skillDir)] }
  let skRead := (← sbSk.strike "read('/tmp/skills/alpha/SKILL.md')").render
  let skWrite := (← sbSk.strike "write('/tmp/skills/alpha/x.txt', 'x')").render
  sbSk.close
  bad := bad + (← check "a skill is readable in the jail and read-only" (skRead.contains "ALPHA BODY" && skWrite.contains "[error]"))
  bad := bad + (← check "no network" ((← run "import socket; socket.create_connection(('1.1.1.1', 53), 2)").contains "[error]"))
  bad := bad + (← check "output is capped" ((← run "sh('seq 1 5000')").contains "truncated"))
  bad := bad + (← check "env is cleared" ((← run "import os; 'OPENROUTER_API_KEY' in os.environ or 'DOPPLER_TOKEN' in os.environ") == "false"))
  bad := bad + (← check "runaway strike is killed" ((← run "import time; time.sleep(30)").contains "killed"))
  bad := bad + (← check "state survives the kill" ((← run "x") == "41"))
  sb.close
  IO.println s!"python executor: {if bad == 0 then "all checks ok" else s!"{bad} FAILED"}"
  return if bad == 0 then 0 else 1

end Lung.Py
