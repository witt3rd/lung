import LungSpec.WorkBranch
/-! # The branch a retried worker gets, against the loop in `pool/claim`

`LungSpec.WorkBranch.pick` is compared with the real loop of `pool/claim`, run as a process:

`n=1; br=$base; while printf '%s\n' "$taken" | grep -Fxq -- "$br"; do n=$((n + 1)); br=$base-$n; done; echo $br`

on a FIXED arithmetic corpus of 216 cases (no randomness): `taken` is the empty list, or `0..6` names drawn from `agent/a, agent/a-2 ... agent/a-7` in different orders and with different gaps, and
`base` is `agent/a`. The suite shows it can fail: two mutants, one numbering from `1` (`agent/a-1`) and one that ignores the gaps of the list, must each be caught by at least one case.
Test code: not part of what `lung-agent` executes. -/
namespace Lung.WorkBranchCheck
open LungSpec.WorkBranch

def pool : List String := ["agent/a", "agent/a-2", "agent/a-3", "agent/a-4", "agent/a-5", "agent/a-6", "agent/a-7"]

def base : String := "agent/a"

/-- The list read in the order the indices say, each index used once, keeping the whole pool. -/
def reorder (ks : List Nat) : List String :=
  (ks ++ (List.range pool.length).filter (fun i => !(ks.contains i))).filterMap (fun i => pool[i]?)

/-- A fixed list of index words, each with its own order and its own gaps. -/
def shapeWords : List (List Nat) :=
  [[], [0], [1], [2], [0, 1], [1, 0], [0, 2], [2, 0], [1, 2], [3], [0, 1, 2], [2, 1, 0], [3, 0], [0, 3], [1, 3], [3, 1],
   [0, 2, 4], [4, 2, 0], [1, 4, 6], [6, 4, 1], [5], [6], [0, 1, 2, 3], [3, 2, 1, 0], [0, 2, 4, 6], [6, 4, 2, 0], [0, 1, 3, 5], [5, 3, 1, 0],
   [0, 1, 2, 3, 4], [4, 3, 2, 1, 0], [0, 2, 3, 5, 6], [6, 5, 3, 2, 0], [0, 1, 2, 3, 4, 5], [5, 4, 3, 2, 1, 0], [0, 1, 2, 3, 4, 5, 6], [6, 5, 4, 3, 2, 1, 0]]

/-- Each word, kept whole or with its last index dropped (`taken` sets of `0..6` names). -/
def shapes : List (List Nat) :=
  shapeWords ++ shapeWords.map (fun ks => ks.take (ks.length - 1)) ++ shapeWords.filterMap (fun ks => if ks.isEmpty then none else some (ks.drop 1))
  ++ shapeWords.map (fun ks => ks.map (fun i => (i + 1) % 7))
  ++ shapeWords.map (fun ks => (ks.map (fun i => (i + 3) % 7)).reverse)
  ++ shapeWords.map (fun ks => (ks.map (fun i => (i + 5) % 7)).reverse) ++ shapeWords.map (fun ks => ks.map (fun i => (i * 2 + 1) % 7))

/-- What the loop of `pool/claim` answers for this list. -/
def bashSays (taken : List String) : IO String := do
  let script := "base=$1; taken=$2; n=1; br=$base; while printf '%s\\n' \"$taken\" | grep -Fxq -- \"$br\"; do n=$((n + 1)); br=$base-$n; done; echo $br"
  let o ← IO.Process.output { cmd := "bash", args := #["-c", script, "bash", base, String.join (taken.map (· ++ "\n"))] }
  if o.exitCode != 0 then throw (IO.userError s!"bash failed on {repr taken}: {o.stderr}")
  pure o.stdout.trimAscii.toString

/-- The cases where a pick disagrees with bash. -/
def disagreements (candidate : List String → String → String) : IO (List String) := do
  let mut bad : List String := []
  for ks in shapes do
    let taken := reorder ks
    let want ← bashSays taken
    let got := candidate taken base
    if got != want then bad := bad ++ [s!"taken {repr taken}: bash says {repr want}, lung says {repr got}"]
  pure bad

/-- Numbers the first name from `2` on: the mutant that starts at `1` (`agent/a-1`), which bash never answers. -/
def startOne (taken : List String) (b : String) : String :=
  let rec go : Nat → Nat → String
    | 0, n => b ++ "-" ++ toString n
    | fuel + 1, n => if (b ++ "-" ++ toString n) ∈ taken then go fuel (n + 1) else b ++ "-" ++ toString n
  go (taken.length + 1) 1

/-- The first name after the whole list, read as consecutive names (`agent/a`, `agent/a-2`, `agent/a-3` give `agent/a-4`): the mutant that ignores the gaps. -/
def afterList (taken : List String) (b : String) : String :=
  b ++ "-" ++ toString (taken.length + 2)

def selfTest : IO UInt32 := do
  let mut bad := 0
  let cases := shapes.map reorder
  if cases.length < 200 then IO.eprintln s!"[work-branch] fewer than 200 cases ({cases.length})"; bad := bad + 1
  let ds ← disagreements pick
  unless ds.isEmpty do
    for d in ds.take 10 do IO.eprintln s!"[work-branch] {d}"
    bad := bad + 1
  -- the suite can fail
  if (← disagreements startOne).isEmpty then IO.eprintln "[work-branch] a pick that numbers from 1 passes (the suite cannot fail)"; bad := bad + 1
  if (← disagreements afterList).isEmpty then IO.eprintln "[work-branch] a pick that ignores the gaps passes (the suite cannot fail)"; bad := bad + 1
  IO.println s!"[work-branch] {cases.length} cases"
  pure (if bad == 0 then 0 else 1)

end Lung.WorkBranchCheck
