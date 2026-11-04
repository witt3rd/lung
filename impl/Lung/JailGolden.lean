import Lung.Python
/-! Golden pin of the jail's argv (glue row 14). The argv is what the OS runs, so it is pinned byte for byte two ways:
three literal vectors, and `legacyArgs` (the pre-spec `bwrapArgs`, copied verbatim) compared over a grid of every option. The decisions now live
in `LungSpec.Jail`; this file is test code, run by `lung-check` and never reached from `lung-agent`. -/
namespace Lung.JailGolden
open Lung.Py

/-- The jail argv as it was before the decisions moved into the spec (verbatim; the oracle). -/
def legacyArgs (cfg : Config) (home : String) : Array String := Id.run do
  let mut a : Array String := #["--die-with-parent", "--unshare-pid", "--unshare-ipc", "--unshare-uts",
    "--clearenv", "--ro-bind", "/", "/", "--dev", "/dev", "--proc", "/proc", "--tmpfs", "/tmp"]
  if !home.isEmpty && home != "/" then a := a ++ #["--tmpfs", home]
  for p in cfg.roExtra do a := a ++ #["--ro-bind", p.toString, p.toString]
  for (m, real) in cfg.skills do a := a ++ #["--ro-bind", real.toString, m]
  a := a ++ #["--bind", cfg.store.toString, cfg.store.toString]
  a := a ++ #[if cfg.workReadOnly then "--ro-bind" else "--bind", cfg.workdir.toString, cfg.workdir.toString, "--chdir", cfg.workdir.toString]
  for p in cfg.protect do a := a ++ #["--ro-bind", p.toString, p.toString]
  if !cfg.network then a := a ++ #["--unshare-net"]
  let path := "/usr/local/bin:/usr/bin:/bin" ++ (if cfg.pathExtra.isEmpty then "" else ":" ++ cfg.pathExtra)
  a := a ++ #["--setenv", "PATH", path, "--setenv", "HOME", "/tmp", "--setenv", "LANG", "C.UTF-8",
    "--setenv", "PYTHONUNBUFFERED", "1", "--setenv", "LUNG_PY_STORE", cfg.store.toString, "--setenv", "LUNG_AGENTS_SEEN", cfg.agentsSeen,
    "--setenv", "GIT_CONFIG_GLOBAL", "/dev/null", "--setenv", "GIT_OPTIONAL_LOCKS", "0", "--setenv", "GIT_TERMINAL_PROMPT", "0"]
  return a

def literals : List (Config × String × List String) := [
  ({ store := "/s", workdir := "/w" }, "/home/u",
   ["--die-with-parent", "--unshare-pid", "--unshare-ipc", "--unshare-uts", "--clearenv", "--ro-bind", "/", "/", "--dev",
    "/dev", "--proc", "/proc", "--tmpfs", "/tmp", "--tmpfs", "/home/u", "--bind", "/s", "/s", "--bind", "/w", "/w",
    "--chdir", "/w", "--unshare-net", "--setenv", "PATH", "/usr/local/bin:/usr/bin:/bin", "--setenv", "HOME", "/tmp",
    "--setenv", "LANG", "C.UTF-8", "--setenv", "PYTHONUNBUFFERED", "1", "--setenv", "LUNG_PY_STORE", "/s", "--setenv",
    "LUNG_AGENTS_SEEN", "", "--setenv", "GIT_CONFIG_GLOBAL", "/dev/null", "--setenv", "GIT_OPTIONAL_LOCKS", "0",
    "--setenv", "GIT_TERMINAL_PROMPT", "0"]),
  ({ store := "/s", workdir := "/w", workReadOnly := true, network := true, pathExtra := "/x/bin", agentsSeen := "/w/AGENTS.md" }, "/",
   ["--die-with-parent", "--unshare-pid", "--unshare-ipc", "--unshare-uts", "--clearenv", "--ro-bind", "/", "/", "--dev",
    "/dev", "--proc", "/proc", "--tmpfs", "/tmp", "--bind", "/s", "/s", "--ro-bind", "/w", "/w", "--chdir", "/w",
    "--setenv", "PATH", "/usr/local/bin:/usr/bin:/bin:/x/bin", "--setenv", "HOME", "/tmp", "--setenv", "LANG", "C.UTF-8",
    "--setenv", "PYTHONUNBUFFERED", "1", "--setenv", "LUNG_PY_STORE", "/s", "--setenv", "LUNG_AGENTS_SEEN", "/w/AGENTS.md",
    "--setenv", "GIT_CONFIG_GLOBAL", "/dev/null", "--setenv", "GIT_OPTIONAL_LOCKS", "0", "--setenv", "GIT_TERMINAL_PROMPT",
    "0"]),
  ({ store := "/s", workdir := "/w", protect := #["/w/p", "/w/q"], roExtra := #["/opt/t"], skills := #[("/tmp/skills/a", "/h/a")] }, "",
   ["--die-with-parent", "--unshare-pid", "--unshare-ipc", "--unshare-uts", "--clearenv", "--ro-bind", "/", "/", "--dev",
    "/dev", "--proc", "/proc", "--tmpfs", "/tmp", "--ro-bind", "/opt/t", "/opt/t", "--ro-bind", "/h/a", "/tmp/skills/a",
    "--bind", "/s", "/s", "--bind", "/w", "/w", "--chdir", "/w", "--ro-bind", "/w/p", "/w/p", "--ro-bind", "/w/q", "/w/q",
    "--unshare-net", "--setenv", "PATH", "/usr/local/bin:/usr/bin:/bin", "--setenv", "HOME", "/tmp", "--setenv", "LANG",
    "C.UTF-8", "--setenv", "PYTHONUNBUFFERED", "1", "--setenv", "LUNG_PY_STORE", "/s", "--setenv", "LUNG_AGENTS_SEEN", "",
    "--setenv", "GIT_CONFIG_GLOBAL", "/dev/null", "--setenv", "GIT_OPTIONAL_LOCKS", "0", "--setenv", "GIT_TERMINAL_PROMPT",
    "0"])]

/-- The argv with a repository (glue slice 14b, the `.git` hole): a DELIBERATE behaviour change, pinned. The repository paths (the workdir's `.git`, then the
repository a linked worktree points at) are read-only binds AFTER `--bind /w /w` (and after the other protected paths); before the change they were
granted before the workdir bind, where the later writable bind shadowed a `.git` inside the workdir. Nothing else in the argv moved. -/
def gitLiteral : LungSpec.Jail.Policy × String × List String :=
  ({ store := "/s", workdir := "/w", protect := ["/w/p"] } |> (LungSpec.Jail.withGit · (some "/r/.git")), "",
   ["--die-with-parent", "--unshare-pid", "--unshare-ipc", "--unshare-uts", "--clearenv", "--ro-bind", "/", "/", "--dev",
    "/dev", "--proc", "/proc", "--tmpfs", "/tmp", "--bind", "/s", "/s", "--bind", "/w", "/w", "--chdir", "/w",
    "--ro-bind", "/w/p", "/w/p", "--ro-bind", "/w/.git", "/w/.git", "--ro-bind", "/r/.git", "/r/.git",
    "--unshare-net", "--setenv", "PATH", "/usr/local/bin:/usr/bin:/bin", "--setenv", "HOME", "/tmp", "--setenv", "LANG",
    "C.UTF-8", "--setenv", "PYTHONUNBUFFERED", "1", "--setenv", "LUNG_PY_STORE", "/s", "--setenv", "LUNG_AGENTS_SEEN", "",
    "--setenv", "GIT_CONFIG_GLOBAL", "/dev/null", "--setenv", "GIT_OPTIONAL_LOCKS", "0", "--setenv", "GIT_TERMINAL_PROMPT",
    "0"])

/-- Every combination of the options the jail reads (and a few awkward values: an empty store, a protect equal to the workdir, a path that
looks like a flag). 2 * 2 * 3 * 2 * 3 * 3 * 3 * 3 * 5 = 9720 configurations, each compared whole. -/
def grid : List (Config × String) := Id.run do
  let mut out : List (Config × String) := []
  for ro in [false, true] do
   for net in [false, true] do
    for pe in ["", "/x/bin", "a:b"] do
     for seen in ["", "/w/AGENTS.md:/w/a/AGENTS.md"] do
      for prot in [#[], #["/w/p"], #["/w/p", "/w/q", "/w"]] do
       for rx in [#[], #["/opt/t"], #["/opt/t", "--unshare-net"]] do
        for sk in [#[], #[("/tmp/skills/a", "/h/a")], #[("/tmp/skills/a", "/h/a"), ("/tmp/skills/b", "/home/u/b")]] do
         for (st, wd) in [("/s", "/w"), ("", "/w"), ("/w/s", "/w")] do
          for home in ["", "/", "/home/u", "/w", "relative"] do
           let c : Config := { store := st, workdir := wd, workReadOnly := ro, network := net, pathExtra := pe, agentsSeen := seen, protect := prot.map System.FilePath.mk, roExtra := rx.map System.FilePath.mk, skills := sk.map fun (m, d) => (m, System.FilePath.mk d) }
           out := (c, home) :: out
  return out

def selfTest : IO UInt32 := do
  let mut bad := 0
  for (c, h, want) in literals do
    if (bwrapArgs c h).toList != want then bad := bad + 1; IO.eprintln s!"jail golden FAILED: literal vector for home {repr h}"
  let (gp, gh, gwant) := gitLiteral
  if LungSpec.Jail.argv gp gh != gwant then bad := bad + 1; IO.eprintln "jail golden FAILED: the argv with a repository (read-only AFTER the workdir bind)"
  for (c, h) in grid do
    if bwrapArgs c h != legacyArgs c h then
      bad := bad + 1
      if bad < 4 then IO.eprintln s!"jail golden FAILED: argv differs from the pre-spec one (home {repr h}, net {c.network}, ro {c.workReadOnly})"
  IO.println s!"jail argv: {if bad == 0 then s!"golden ok ({literals.length} literals + the repository vector, {grid.length} configurations byte-identical)" else s!"{bad} FAILED"}"
  return if bad == 0 then 0 else 1

end Lung.JailGolden
