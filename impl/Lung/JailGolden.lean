import Lung.Python
/-! Golden pin of the jail's argv (glue row 14). The argv is what the OS runs, so it is pinned byte for byte
by three literal vectors and `gitLiteral`. The decisions now live in `LungSpec.Jail`; this file is test code,
run by `lung-check` and never reached from `lung-agent`. -/
namespace Lung.JailGolden
open Lung.Py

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
  ({ store := "/s", workdir := "/w", protect := #["/w/p", "/w/q"], roExtra := #["/opt/t"], skills := #[("a", "/h/a")] }, "",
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

def selfTest : IO UInt32 := do
  let mut bad := 0
  for (c, h, want) in literals do
    if (bwrapArgs c h).toList != want then bad := bad + 1; IO.eprintln s!"jail golden FAILED: literal vector for home {repr h}"
  let (gp, gh, gwant) := gitLiteral
  if LungSpec.Jail.argv gp gh != gwant then bad := bad + 1; IO.eprintln "jail golden FAILED: the argv with a repository (read-only AFTER the workdir bind)"
  IO.println s!"jail argv: {if bad == 0 then s!"golden ok ({literals.length} literals + the repository vector)" else s!"{bad} FAILED"}"
  return if bad == 0 then 0 else 1

end Lung.JailGolden
