import LungSpec.ReviewLaunch

/-! Reviewer launcher for decision 0030. A trusted supervisor starts this
subcommand with only the reviewer's provider environment and binding. Git
and the reviewer never execute in the checkout. The operator owns the
private session root and authenticates the binding, not the model. -/
namespace Lung.ReviewLaunch
open LeanJson.Compat LungSpec.ReviewLaunch

private def git (repo : String) (args : Array String) : IO String := do
  let out ← IO.Process.output {
    cmd := "/usr/bin/env", cwd := some "/",
    args := #["-i", "git", "--no-replace-objects", "-C", repo] ++ args }
  if out.exitCode != 0 then throw (IO.userError "cannot read validated Git objects")
  return out.stdout

private def entries (journal home : String) : IO (List LungSpec.Entry) := do
  return (← LungSpec.AgentEnd.ioOpenReadOnly journal (some home)).2.toList

/-- The selector and specialist read the same immutable objects, never HEAD. -/
def checkedDiff (repo base commit expectedTree : String) : IO String := do
  let gitRead := git repo
  let tree ← gitRead #["rev-parse", "--verify", commit ++ "^{tree}"]
  unless tree == expectedTree ++ "\n" do throw (IO.userError "candidate tree mismatch")
  discard <| gitRead #["merge-base", "--is-ancestor", base, commit]
  gitRead #["diff", "--no-ext-diff", "--no-textconv", "--no-color", "--no-renames",
    "--binary", "--full-index", base, commit, "--"]

private def run (j : Job) (repo : String) : IO UInt32 := do
  let diff ← checkedDiff repo j.base j.commit j.tree
  let skill ← git repo #["cat-file", "blob", j.base ++ ":" ++ j.skill]
  unless approvedSkill j skill do return 2
  let lock ← IO.FS.Handle.mk (j.root ++ "/launch.lock") .append
  unless ← lock.tryLock (exclusive := true) do return 2
  try
    let home := j.root ++ "/home"
    let work := j.root ++ "/empty"
    let journal := j.root ++ "/review.journal"
    let message := j.root ++ "/request"
    let existing ← System.FilePath.pathExists journal
    let prior ← if existing then entries journal home else pure []
    if existing && !sameSession j prior then return 2
    let before := meter prior
    let some left := remaining j.fuse before.spent before.known | return 2
    IO.FS.createDirAll home
    IO.FS.createDirAll work
    IO.FS.writeFile message (prompt j skill diff existing)
    let agent := (← IO.appDir) / "lung-agent"
    let out ← IO.Process.output (spawn j agent.toString home work journal message left existing)
    let after ← entries journal home
    unless sameSession j after do return 2
    let some result := receipt j before after out.exitCode | return 1
    IO.println result.compress
    return 0
  finally lock.unlock

/-- A missing binding, failed process or unreadable evidence never emits an approval. -/
def main (request repo : String) : IO UInt32 := do
  try
    let some raw ← IO.getEnv "LUNG_REVIEW_BINDING" | return 2
    let .ok binding := Json.parse raw | return 2
    let .ok req := Json.parse request | return 2
    let some j := job binding req | return 2
    run j repo
  catch _ => return 2
end Lung.ReviewLaunch
