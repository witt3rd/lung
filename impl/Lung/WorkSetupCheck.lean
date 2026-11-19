import LungSpec.WorkSetup
/-! # The worker's setup steps, against a bash reimplementation of the sequence of `pool/claim`

`LungSpec.WorkSetup.runTrace` is compared with `bashScript`, the SKELETON of the setup sequence of `pool/claim` between the heading "(6) run" and the agent launch, run as a process on FIXED vectors (a configuration
and the exit code of each of the eight steps). The skeleton keeps the claim's tests and order and replaces each command with a stub that returns the exit code of the vector: `[ "$project" != bad ]` (claim line 264, `badProject`),
`[ -x "$tool/scripts/task" ]` (266, foreign only, `noRepoForProject`), `repo=$("$HERE/repo-cache" "$project")` (267, foreign with no repository known, `repoUnreadable`), `[ -z "$repo" ]` (269, `noRepoForProject`),
the worktree creation (274 for lung, 278 for a foreign project, `worktreeFailed`), the repository's own hook (`.land/land.d/prepare` in the worktree, ANY project, no verdict: the sequence goes on whatever it exits), the prep command (`[ -n "$prep" ]`, 289, `prepFailed`) and the prebuild (`[ "$worker" = real ] && [ -n "$targets" ]`, 303, `buildFailed`).
Each step that runs prints `ran <step>`; the end prints `end <kind>` or `end ready`. The spec's steps are the ones `steps cfg` selects, paired with the codes of the vector, and its output is rendered the same way.

The suite shows it can fail: a spec that exchanges `prepFailed` and `buildFailed`, a spec that keeps running the steps after a failure, a spec that skips the hook for a foreign project and a spec that lets a failing hook end the item must each be caught. Test code: not part of what `lung-agent` executes. -/
namespace Lung.WorkSetupCheck
open LungSpec.WorkSetup

/-- The skeleton of the claim's setup sequence; arguments: foreign repoGiven hasPrep workerReal hasTargets hasHook, then the eight exit codes in `order`. -/
def bashScript : String :=
  "foreign=; [ \"$1\" = 0 ] || foreign=1; given=$2; prep=; [ \"$3\" = 0 ] || prep=1; worker=mock; [ \"$4\" = 0 ] || worker=real; targets=; [ \"$5\" = 0 ] || targets=1; hook=; [ \"$6\" = 0 ] || hook=1\n" ++
  "c_project=$7; c_tool=$8; c_cache=${9}; c_repo=${10}; c_worktree=${11}; c_hook=${12}; c_prep=${13}; c_build=${14}\n" ++
  "stub() { [ \"$1\" = 0 ]; }   # a command that exits with the vector's code\n" ++
  "fin() { echo \"end $1\"; exit 0; }\n" ++
  "repo=; [ \"$given\" = 0 ] || repo=x\n" ++
  "[ -z \"$foreign\" ] || targets=   # the claim: targets is empty for a foreign project\n" ++
  "echo ran project; stub \"$c_project\" || fin badProject                                  # claim 264\n" ++
  "if [ -n \"$foreign\" ]; then\n" ++
  "  echo ran tool; stub \"$c_tool\" || fin noRepoForProject                                 # claim 266\n" ++
  "  if [ -z \"$repo\" ]; then echo ran cache; stub \"$c_cache\" || fin repoUnreadable; repo=x; fi   # claim 267\n" ++
  "fi\n" ++
  "echo ran repo; stub \"$c_repo\" || fin noRepoForProject                                   # claim 269 (an empty repo is a non-zero test)\n" ++
  "echo ran worktree; stub \"$c_worktree\" || fin worktreeFailed                             # claim 274, 278\n" ++
  "if [ -n \"$hook\" ]; then echo ran hook; stub \"$c_hook\" || true; fi                    # the repository's own hook: any project, no verdict\n" ++
  "if [ -n \"$prep\" ]; then echo ran prep; stub \"$c_prep\" || fin prepFailed; fi            # claim 289\n" ++
  "if [ \"$worker\" = real ] && [ -n \"$targets\" ]; then echo ran build; stub \"$c_build\" || fin buildFailed; fi   # claim 303\n" ++
  "echo end ready\n"

def stepName : Step → String
  | .project => "project" | .tool => "tool" | .cache => "cache" | .repo => "repo"
  | .worktree => "worktree" | .hook => "hook" | .prep => "prep" | .build => "build"

def renderNext : Next → String
  | .ready => "ready"
  | .blocked k => k
  | .go _ => "go"

def render (r : List Step × Next) : String :=
  String.join (r.1.map fun s => "ran " ++ stepName s ++ "\n") ++ "end " ++ renderNext r.2 ++ "\n"

/-- A vector: the five conditions and the exit code of each step, in `order`. -/
structure Vec where
  foreign : Bool
  repoGiven : Bool
  hasPrep : Bool
  workerReal : Bool
  hasTargets : Bool
  hasHook : Bool
  codes : List Nat

/-- A vector of the seven steps of the claim before the hook: the worktree has no hook and the hook's exit code is 0. -/
def V (f r p w t : Bool) (codes : List Nat) : Vec := ⟨f, r, p, w, t, false, codes.take 5 ++ [0] ++ codes.drop 5⟩

def Vec.cfg (v : Vec) : Cfg := ⟨v.foreign, v.repoGiven, v.hasPrep, v.workerReal, v.hasTargets, v.hasHook⟩

def Vec.code (v : Vec) (s : Step) : Nat := (v.codes.getD (order.idxOf s) 0)

def b (x : Bool) : String := if x then "1" else "0"

def bashRun (v : Vec) : IO String := do
  let args := #[b v.foreign, b v.repoGiven, b v.hasPrep, b v.workerReal, b v.hasTargets, b v.hasHook] ++ (v.codes.map toString).toArray
  let o ← IO.Process.output { cmd := "bash", args := #["-c", bashScript, "bash"] ++ args }
  if o.exitCode != 0 then throw (IO.userError s!"bash failed: {o.stderr}")
  pure o.stdout

/-- The fixed vectors. -/
def vectors : List Vec :=
  [ V false false false false false [0,0,0,0,0,0,0]
  , V false true true true true [0,0,0,0,0,0,0]
  , V true false true true true [0,0,0,0,0,0,0]
  , V true true true true true [0,0,0,0,0,0,0]
  , V false true false true true [1,0,0,0,0,0,0]
  , V true false true true true [1,0,0,0,0,0,0]
  , V true false true true true [0,1,0,0,0,0,0]
  , V true true true true true [0,1,0,0,0,0,0]
  , V true false true true true [0,0,1,0,0,0,0]
  , V true true true true true [0,0,1,0,0,0,0]
  , V true false false false false [0,0,0,1,0,0,0]
  , V false false true true true [0,0,0,1,0,0,0]
  , V false true true true true [0,0,0,0,1,0,0]
  , V true true true true true [0,0,0,0,128,0,0]
  , V false true true true true [0,0,0,0,0,1,0]
  , V false true true true true [0,0,0,0,0,124,5]
  , V true true true true true [0,0,0,0,0,2,3]
  , V false true false true true [0,0,0,0,0,2,3]
  , V false true true true true [0,0,0,0,0,0,1]
  , V false true false true true [0,0,0,0,0,0,127]
  , V false true true false true [0,0,0,0,0,0,1]
  , V false true true true false [0,0,0,0,0,0,1]
  , V true true true true true [0,0,0,0,0,0,1]
  , V false false true true true [3,4,5,6,7,8,9]
  , V true false true true true [0,4,5,6,7,8,9]
  , V false true true true true [0,4,5,0,7,8,9]
  -- the repository's own hook (any project): it runs after the worktree and before the prep, and its exit is no verdict
  , ⟨true, true, false, false, false, true, [0,0,0,0,0,0,0,0]⟩
  , ⟨true, false, true, true, true, true, [0,0,0,0,0,0,0,0]⟩
  , ⟨true, true, true, true, true, true, [0,0,0,0,0,1,0,0]⟩
  , ⟨true, true, true, true, true, true, [0,0,0,0,0,7,2,0]⟩
  , ⟨true, true, false, true, true, true, [0,0,0,0,0,127,0,0]⟩
  , ⟨true, true, true, true, true, true, [0,0,0,0,1,0,0,0]⟩
  , ⟨false, true, true, true, true, true, [0,0,0,0,0,0,0,0]⟩
  , ⟨false, true, true, true, true, true, [0,0,0,0,0,9,0,1]⟩
  , ⟨false, true, false, true, true, true, [0,0,0,0,0,3,0,0]⟩ ]

/-- The steps and codes the spec is given for a vector: the steps that run under its conditions, each with its code. -/
def givenWith (sel : Cfg → List Step) (v : Vec) : List (Step × Nat) := (sel v.cfg).map fun s => (s, v.code s)

def given (v : Vec) : List (Step × Nat) := givenWith steps v

/-- A candidate: the steps run and the end, for the steps given. -/
abbrev Cand := List (Step × Nat) → List Step × Next

/-- The mutant that exchanges the kinds of `prepFailed` and `buildFailed`. -/
def swapKind (k : String) : String := if k = "prepFailed" then "buildFailed" else if k = "buildFailed" then "prepFailed" else k

def mutantSwapped (codes : List (Step × Nat)) : List Step × Next :=
  match runTrace codes with
  | (l, .blocked k) => (l, .blocked (swapKind k))
  | r => r

/-- A fold that runs every remaining step after a failure (and keeps the first failure as the end). -/
def mutRest : List (Step × Nat) → Option String → List Step × Next
  | [], none => ([], .ready)
  | [], some k => ([], .blocked k)
  | (s, c) :: rest, k =>
    let k' := match k with
      | some x => some x
      | none => if c = 0 then none else some (failKind s)
    let r := mutRest rest k'
    (s :: r.1, r.2)

def mutantContinues (codes : List (Step × Nat)) : List Step × Next := mutRest codes none

/-- The mutant that skips the hook for a foreign project (the hook as `if own`). -/
def stepsOwnHook (c : Cfg) : List Step := steps { c with hasHook := c.hasHook && !c.foreign }

/-- The mutant that lets the hook's failure end the item. -/
def mutantHookBlocks (codes : List (Step × Nat)) : List Step × Next :=
  match codes.find? (fun p => p.1 = .hook && p.2 ≠ 0) with
  | some _ => ((codes.takeWhile (fun p => p.1 ≠ .hook)).map Prod.fst ++ [.hook], .blocked "hookFailed")
  | none => runTrace codes

def disagreementsWith (sel : Cfg → List Step) (cand : Cand) : IO (List String) := do
  let mut bad : List String := []
  for v in vectors do
    let want ← bashRun v
    let got := render (cand (givenWith sel v))
    if got != want then bad := bad ++ [s!"codes {v.codes} foreign {v.foreign}: bash says {repr want}, lung says {repr got}"]
  pure bad

def disagreements (cand : Cand) : IO (List String) := disagreementsWith steps cand

def selfTest : IO UInt32 := do
  let mut bad := 0
  if vectors.length < 20 then IO.eprintln s!"[work-setup] {vectors.length} vectors: fewer than 20"; bad := bad + 1
  for d in (← disagreements runTrace) do IO.eprintln s!"[work-setup] {d}"; bad := bad + 1
  if (← disagreements mutantSwapped).isEmpty then IO.eprintln "[work-setup] a spec that exchanges prepFailed and buildFailed passes (the suite cannot fail)"; bad := bad + 1
  if (← disagreements mutantContinues).isEmpty then IO.eprintln "[work-setup] a spec that runs a step after a failure passes (the suite cannot fail)"; bad := bad + 1
  if (← disagreementsWith stepsOwnHook runTrace).isEmpty then IO.eprintln "[work-setup] a spec that skips the hook for a foreign project passes (the suite cannot fail)"; bad := bad + 1
  if (← disagreements mutantHookBlocks).isEmpty then IO.eprintln "[work-setup] a spec that ends the item on a failing hook passes (the suite cannot fail)"; bad := bad + 1
  IO.println s!"[work-setup] {vectors.length} vectors"
  pure (if bad == 0 then 0 else 1)

end Lung.WorkSetupCheck
