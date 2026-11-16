import LungSpec.Train
/-! # The validation train, against a brute-force oracle

`LungSpec.Train.step` is driven by a scripted world over a FIXED finite corpus (no randomness): a set `bad` of entries that make ANY run containing them red (the verdict of a validated run is green iff no member is in
`bad`), and pushes that succeed. The corpus is every arrival order (every permutation) of the ids `1..n` for `n ≤ 5`, every subset of them as `bad`, and every way to interleave the later arrivals with the answers the
world gives to the machine (an arrival reaches the machine after `t` answers, for every non-decreasing choice of the times `t ∈ 0..4`; the first entry arrives at once and starts the first train).
The oracle says what must happen: every bad id is reported `failed` exactly once, every good id `landed` exactly once, nothing else is reported, the landed ids come in ARRIVAL order, each landed id was in a `push` before it was reported, and the run ends idle with nothing
waiting and no request outstanding. A second corpus (`n ≤ 4`) also moves the base: for a plan of three numbers in `{0,1,2}`, the j-th successful push is preceded by that many `pushed false` answers (up to twice per
train, the plan cycling): the final outcomes must be the same.
The suite shows it can fail: three MUTANTS of `step` (a red on a train of two or more reports every member failed; a green lands without the push round; the bisect validates the second half first) must each be
caught. Test code: not part of what `lung-agent` executes. -/
namespace Lung.TrainCheck
open LungSpec.Train

/-- The world around the machine: the machine state, the arrivals still to come with the number of answers after which each arrives, the request the machine is waiting on, the answers given, everything the machine
said, the successful pushes so far (`j`) and the `pushed false` answers given for the current push (`fl`). -/
structure World where
  s : State := {}
  arr : List (Id × Nat)
  pend : Option Action := none
  clock : Nat := 0
  trace : List Action := []
  j : Nat := 0
  fl : Nat := 0

/-- The last request (validate or push) in an action list. -/
def lastReq (l : List Action) : Option Action :=
  l.foldl (fun acc a => match a with | .report _ _ => acc | b => some b) none

/-- Deliver one event to the machine `stp`; an answer to the request consumes it. -/
def deliver (stp : State → Event → State × List Action) (w : World) (e : Event) (isAnswer : Bool) : World :=
  let r := stp w.s e
  { w with s := r.1, trace := w.trace ++ r.2,
           pend := match lastReq r.2 with | some a => some a | none => if isAnswer then none else w.pend }

/-- The world's answer to the outstanding request: a verdict (red iff a member is bad) or the push result the plan says. -/
def answer (stp : State → Event → State × List Action) (bad : List Id) (plan : List Nat) (w : World) : World :=
  match w.pend with
  | some (.validate m) =>
    let v := if m.any (fun x => bad.contains x) then Verdict.red else Verdict.green
    { deliver stp w (.validated v) true with clock := w.clock + 1 }
  | some (.push _) =>
    let want := plan.getD (w.j % plan.length) 0
    if w.fl < want then { deliver stp w (.pushed false) true with clock := w.clock + 1, fl := w.fl + 1 }
    else { deliver stp w (.pushed true) true with clock := w.clock + 1, j := w.j + 1, fl := 0 }
  | _ => w

/-- Run the world: an arrival is delivered when its time has come (or when nothing is outstanding), else the world answers; stops when neither is possible. Structural on the fuel. -/
def drive (stp : State → Event → State × List Action) (bad : List Id) (plan : List Nat) : Nat → World → World
  | 0, w => w
  | fuel + 1, w =>
    match w.arr with
    | (x, t) :: rest =>
      if t ≤ w.clock || w.pend.isNone then drive stp bad plan fuel (deliver stp { w with arr := rest } (.ready x) false)
      else drive stp bad plan fuel (answer stp bad plan w)
    | [] =>
      match w.pend with
      | none => w
      | some _ => drive stp bad plan fuel (answer stp bad plan w)

/-- The (id, outcome) pairs the machine reported, in order. -/
def reports (l : List Action) : List (Id × Outcome) :=
  l.filterMap (fun a => match a with | .report x o => some (x, o) | _ => none)

/-- Is there a `push` of a run containing `x` before the report of `x` as landed? -/
def pushedBefore (x : Id) (t : List Action) : Bool :=
  (t.takeWhile (fun a => a != .report x .landed)).any (fun a => match a with | .push m => m.contains x | _ => false)

/-- The oracle: does the finished world say what must have happened? -/
def oracle (order bad : List Id) (w : World) : Bool :=
  let rs := reports w.trace
  rs.length == order.length
  && order.all (fun x => rs.filter (fun p => p.1 == x) == [(x, if bad.contains x then Outcome.failed else Outcome.landed)])
  && (rs.filter (fun p => p.2 == Outcome.landed)).map (·.1) == order.filter (fun x => !bad.contains x)
  && order.all (fun x => (rs.filter (fun p => p.1 == x)).all (fun p => p.2 != Outcome.landed || pushedBefore x w.trace))
  && w.s == {} && w.pend.isNone && w.arr.isEmpty

/-- All the places to put `x` in a list. -/
def inserts (x : Nat) : List Nat → List (List Nat)
  | [] => [[x]]
  | y :: ys => (x :: y :: ys) :: (inserts x ys).map (y :: ·)

/-- Every permutation. -/
def perms : List Nat → List (List Nat)
  | [] => [[]]
  | x :: xs => (perms xs).flatMap (inserts x)

/-- Every subset. -/
def subsets : List Nat → List (List Nat)
  | [] => [[]]
  | x :: xs => (subsets xs).flatMap (fun l => [l, x :: l])

/-- Every non-decreasing list of `k` times, each in `lo..top`. Structural on `k`. -/
def times (top : Nat) : Nat → Nat → List (List Nat)
  | 0, _ => [[]]
  | k + 1, lo => (List.range' lo (top + 1 - lo)).flatMap (fun t => (times top k t).map (t :: ·))

/-- Every plan of three failure counts in `{0,1,2}`. -/
def plans : List (List Nat) :=
  [0, 1, 2].flatMap (fun a => [0, 1, 2].flatMap (fun b => [0, 1, 2].map (fun c => [a, b, c])))

/-- Run one case; true iff the oracle is satisfied. -/
def runCase (stp : State → Event → State × List Action) (order bad : List Id) (ts : List Nat) (plan : List Nat) : Bool :=
  let arr := match order with
    | [] => []
    | x :: xs => (x, 0) :: xs.zip ts
  oracle order bad (drive stp bad plan 400 { arr := arr })

/-- The corpus for ids `1..n`, `n ≤ maxN`, with the given plans: the number of cases and the number the oracle rejects. -/
def corpus (stp : State → Event → State × List Action) (maxN top : Nat) (ps : List (List Nat)) : Nat × Nat := Id.run do
  let mut cases := 0
  let mut failed := 0
  for n in List.range (maxN + 1) do
    let ids := (List.range n).map (· + 1)
    for order in perms ids do
      for ts in times top (n - 1) 0 do
        for bad in subsets ids do
          for plan in ps do
            cases := cases + 1
            unless runCase stp order bad ts plan do failed := failed + 1
  pure (cases, failed)

/-- Mutant 1: a red on a train of two or more reports every member failed instead of bisecting. -/
def mutantNoBisect (s : State) (e : Event) : State × List Action :=
  match s.phase, e with
  | .validating run, .validated .red =>
    if 2 ≤ run.length then let r := kick { s with phase := .idle }; (r.1, reports' run ++ r.2) else step s e
  | _, _ => step s e
where reports' (run : List Id) : List Action := run.map (fun x => .report x .failed)

/-- Mutant 2: a green lands without the push round. -/
def mutantNoPush (s : State) (e : Event) : State × List Action :=
  match s.phase, e with
  | .validating run, .validated .green => let r := kick { s with phase := .idle }; (r.1, LungSpec.Train.reports run .landed ++ r.2)
  | _, _ => step s e

/-- Mutant 3: the bisect validates the SECOND half first (the first half waits behind it), so order is lost. -/
def mutantSecondFirst (s : State) (e : Event) : State × List Action :=
  match s.phase, e with
  | .validating run, .validated .red =>
    if 2 ≤ run.length then let ab := halves run; ({ waiting := ab.1 ++ s.waiting, phase := .validating ab.2 }, [.validate ab.2]) else step s e
  | _, _ => step s e

def selfTest : IO UInt32 := do
  let mut bad := 0
  let (n1, f1) := corpus step 5 4 [[0]]
  if f1 != 0 then IO.eprintln s!"[train] {f1} of {n1} arrival cases disagree with the oracle"; bad := bad + 1
  if n1 < 100000 then IO.eprintln s!"[train] fewer than 100000 arrival cases ({n1})"; bad := bad + 1
  let (n2, f2) := corpus step 4 3 plans
  if f2 != 0 then IO.eprintln s!"[train] {f2} of {n2} moved-base cases disagree with the oracle"; bad := bad + 1
  -- the suite can fail
  let (_, m1) := corpus mutantNoBisect 4 3 [[0]]
  if m1 == 0 then IO.eprintln "[train] mutant 1 (a red fails the whole train) is not caught"; bad := bad + 1
  let (_, m2) := corpus mutantNoPush 4 3 [[0]]
  if m2 == 0 then IO.eprintln "[train] mutant 2 (a green lands without the push round) is not caught"; bad := bad + 1
  let (_, m3) := corpus mutantSecondFirst 4 3 [[0]]
  if m3 == 0 then IO.eprintln "[train] mutant 3 (the bisect puts the second half first) is not caught"; bad := bad + 1
  IO.println s!"[train] {n1} arrival cases, {n2} moved-base cases, mutants caught by {m1}/{m2}/{m3} cases"
  pure (if bad == 0 then 0 else 1)

end Lung.TrainCheck
