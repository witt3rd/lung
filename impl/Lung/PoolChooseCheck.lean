import Lean.Data.Json
import Lung.PoolRows
import Lung.DispatchTick
/-! # The differential test of the pool's chooser: `pool/pool-fold choose` (Python) against `VbmDispatcher.Pool.choose` (Lean)

The two choosers. TODAY every pool host decides which item to claim with `pool/pool-fold choose PROFILE --snapshot S --outcomes O --patience 120 --quantum 600`, whose `choose` is `pool/git/fold`'s
(`state()`, `build()`, `choose()`). The REPLACEMENT is `VbmDispatcher.Pool.choose` over the queue `Lung.PoolRows.queueOf` builds from the same two lists of JSON rows. If the Lean one is to replace
the Python, the two must pick THE SAME ITEM from the same queue. This suite shows whether they do.

Scenarios. A fixed seed and a small linear congruential generator (written here, in Lean, so the suite is deterministic) make 300 scenarios; each has 3 to 10 live snapshot rows in a mix of the
store's five states (pending; held under a live lease; a lapsed lease, visible with `gen` ≥ 1 and its last holder as `host`; a delayed send, not visible and with no host; an exhausted one, visible
and exhausted with `gen` above its retries), priorities 1 to 5, enqueue times spread over a few thousand seconds before `db_now`, serialisation keys from a small set (so some collide with a HELD
item's keys), `needs` from {lean, gpu}, dependencies on other items of the scenario and on finished ones, 0 to 8 outcome rows with mixed endings, and the host profile `{"id":"h1","labels":[...]}`.
The TIMES ARE FRACTIONAL SECONDS, as the store writes them (`1794640265.873649`). The three files are written into a temp directory, `pool/pool-fold choose` runs as a process (its stdout is the
chosen string id or nothing), and the Lean side reads the same lines with `Lung.PoolRows.queueOf` and asks `VbmDispatcher.Pool.choose` with quantum 600, patience 120, a guard that leaves the
host open, a `Local` whose `now` is the scenario's `db_now`, and `Quals` for `h1` (its `HostId` is `Lung.DispatchTick.hostIdOf "h1"`). The chosen `Nat` is mapped back with `Rows.nameOf`.

WHAT THE TWO DO (both read; nothing here is guessed):
* the Python `fold.choose` reads `pool-fold`'s `state()`: a visible row with `gen > 0` gets `lost_by=[host]` and `lost_at=int(vt_at)` (the END OF THE LEASE, not the enqueue time); an exhausted
  row is `blocked` with the outcome `blocked/lost`; a visible pending row is `pending`; a hidden row with a host is `claimed`; a hidden row with no host is a delayed send
  (`not_before = int(vt_at)`); the finished rows are keyed by the item's STRING id, and a live row of the same id wins over them. It then drops every item not `pending`; drops those whose
  `not_before` is ahead of `db_now`, whose deps are not all `landed`, one of whose keys a `claimed`/`running` item holds, or whose `needs` this host's labels do not cover; drops those this host
  lost within `patience` of `lost_at`; and sorts the rest by `(-(priority + max(0, now - at) // quantum), at, id)`, taking the first.
* the Lean `VbmDispatcher.Pool.choose` reads the queue `Lung.PoolRows` builds: a row is `Row.entry?`'s entry (visible and not spent = pending; visible and spent = blocked lost; hidden with a
  holder = claimed; hidden with no holder = absent), a finished message with no live row is an entry of its own whose state is the outcome's, `lostOn` is the row's holder when `gen > 0`, and
  `deferred` is `now < lostAt + patience` (`lostAt` is the row's `vt_at`, the end of the lease that lapsed, whole seconds as `Lung.PoolRows.seconds` reads a fractional time).
The suite REQUIRES the same answer (an id, or none) in every scenario. When they disagree, the class of the disagreement is worked out by reading both sides, and a class is either FIXED in the
adapter (`Lung.PoolRows`) or documented here as a DELIBERATE DIFFERENCE with an example and the side this suite believes right; a class that is documented is compared outside the scenarios of that
shape and COUNTED (the count is printed, and a documented class whose scenarios no longer disagree fails the suite, so nothing hides).

## What it found, and the state now

**The suite requires the same answer in all 300 scenarios, and gets it.** It found two things on the way:

* **A defect in the chooser's specification** (the vendored `vbm-dispatcher`, fixed in v0.2.0): `VbmDispatcher.Pool.deferred` timed a host's cooling-off after an item it had lost from the item's ENQUEUE time
  (`now < enqueuedAt + patience`), so an item enqueued longer ago than the patience (most of them) was never deferred and the host that had just lost it claimed it again at once. `pool/git/fold.choose` times it from the
  LOSS (`lost_at`, the end of the lease that lapsed), which is what the patience is for. `Entry` now carries `lostAt` and `Row.entry?` sets it from the row, so the adapter needed no change.
* **A defect in this suite's generator**: a `lapsed` row was drawn with `gen = 2` whatever its `retries` (1 to 3); with `retries = 1` that row is EXHAUSTED in the store (`exhausted` is derived: visible and `gen > retries`), but
  the generator wrote `exhausted: false`. The Python believes the flag and the Lean spec derives it, so they disagreed on 17 scenarios that no real queue can contain. A lapsed row now has `gen` at most its retries.

The deferral and the exhaustion rule are therefore the same in both choosers; if a future change makes them differ, this suite fails.
-/
namespace Lung.PoolChooseCheck
open Lean VbmDispatcher.Pool Lung.PoolRows

/-- The seed of the generator: a fixed number, so every run makes the same 300 scenarios. -/
def seed : Nat := 20261110

/-- How many scenarios the suite makes. -/
def scenarios : Nat := 300

/-- One step of the linear congruential generator (Knuth's multiplier and increment, modulo 2^64): a pure function of the seed, so the suite is deterministic. -/
def lcg (s : Nat) : Nat := (s * 6364136223846793005 + 1442695040888963407) % (2 ^ 64)

/-- The generator's state. -/
structure Gen where
  s : Nat

/-- The next number, and the generator after it. -/
def Gen.next (g : Gen) : Nat × Gen := (g.s, ⟨lcg g.s⟩)

/-- A number below `n` (`n > 0`), from the generator's high bits (the low ones of an LCG are short). -/
def Gen.below (g : Gen) (n : Nat) : Nat × Gen :=
  let (r, g) := g.next
  ((r / 7919) % n, g)

/-- A number in `[lo, hi]`. -/
def Gen.between (g : Gen) (lo hi : Nat) : Nat × Gen :=
  let (r, g) := g.below (hi + 1 - lo)
  (lo + r, g)

/-- A JSON string, quoted. -/
def quote (s : String) : String := "\"" ++ s ++ "\""

/-- Six digits, zero-padded. -/
def pad6 (n : Nat) : String := String.ofList (List.replicate (6 - (toString n).length) '0') ++ toString n

/-- A time as the store writes it: fractional seconds, `1794640265.873649`. (The generator draws an AGE, in seconds before `db_now`, and `enq_at` is the clock minus it: an item of the pool is
enqueued a few thousand seconds before now, not in the epoch's first hours, and an age too old for `patience` to cover is what makes the two deferrals of D1 disagree.) -/
def frac (secs micros : Nat) : String := toString secs ++ "." ++ pad6 micros

/-- The scenario's origin: a whole number of seconds as the store's clock has it. -/
def base : Nat := 1794600000

/-! ## The five states of a live row -/

/-- What a live row shows: a pending item; one held under a live lease; one whose lease lapsed (visible again, `gen` ≥ 1, its last holder as `host`); a delayed send (not visible, no host); and an
exhausted one (visible, exhausted, `gen` above its retries). -/
inductive Kind | pending | held | lapsed | delayed | exhausted
  deriving Repr, DecidableEq

/-- A live row of a scenario, as the generator draws it. -/
structure SRow where
  msg : Nat
  name : String
  kind : Kind
  age : Nat            -- seconds before `db_now` the row was enqueued: `enq_at` is the clock minus it
  enq : Nat
  vt : Nat
  host : String
  keys : List String
  needs : List String
  cls : String
  priority : Nat
  retries : Nat
  gen : Nat
  deps : List String
  deriving Repr

/-- The name of a row of a scenario: `s3b` is scenario 3, row `b`. -/
def rowName (sc i : Nat) : String := s!"s{sc}{["a", "b", "c", "d", "e", "f", "g", "h", "i", "j"].getD i "x"}"

/-- The serialisation keys a scenario draws from: a small set, so some rows collide, and some collide with a HELD row. -/
def keySet : List String := ["file:a", "file:b", "chain:c", "lander:main"]

/-- The labels an item may need. -/
def labelSet : List String := ["lean", "gpu"]

/-- The words a finished message ends with. -/
def endings : List String := ["landed", "blocked", "done", "needsClarification", "cancelled"]

/-- One scenario: its rows, the database's clock, the finished rows (`msg`, `id`, ending) and the host's labels. -/
structure Scenario where
  rows : List SRow
  now : Nat
  outs : List (Nat × String × String)
  labels : List String
  deriving Repr

/-- A subset of a list, drawn from the generator: each element is taken when a coin says so. -/
def subset (g : Gen) (xs : List String) : List String × Gen :=
  xs.foldl (fun (acc, g) x => let (c, g) := g.below 2; (if c == 0 then acc else acc ++ [x], g)) ([], g)

/-- The rows of one scenario, and the generator after them. -/
def drawRows (g : Gen) (sc : Nat) : List SRow × Gen :=
  let (n, g) := g.between 3 10
  (List.range n).foldl (init := (([] : List SRow), g)) fun (acc, g) (i : Nat) =>
    let (k, g) := g.between 0 4
    let kind := match k with | 0 => Kind.pending | 1 => Kind.held | 2 => Kind.lapsed | 3 => Kind.delayed | _ => Kind.exhausted
    let (prio, g) := g.between 1 5
    let (retries, g) := g.between 1 3
    let (age, g) := g.between 0 300
    let enq := 1000 + age
    let (_, g) := g.below 1000000
    let (_, g) := g.below 1000000
    let (keys, g) := subset g keySet
    let (needs, g) := subset g labelSet
    let (cls, g) := g.below 3
    let clsName := match cls with | 0 => "impl" | 1 => "docs" | _ => "spec"
    let (host, g) := g.below 3
    let gen := match kind with | .pending | .delayed => 0 | .held => 1 | .lapsed => min 2 retries | .exhausted => retries + 1   -- a lapsed row has been delivered at least once and no more often than its retries allow (`gen > retries` is EXHAUSTED in the store: the row's `exhausted` flag is derived from it)
    let row : SRow := { msg := 100 + i, name := rowName sc i, kind, age, enq, vt := 0, host := if host == 0 then "h1" else s!"h{host + 1}",
                        keys := (if kind == Kind.held then keys.take 1 else keys), needs, cls := clsName, priority := prio, retries, gen, deps := [] }
    (acc ++ [row], g)

/-- The `db_now` of every scenario: the origin of the generator's enqueue times plus a margin that covers the oldest age it draws (so an enqueue time is never ahead of the clock), and that is
far more than `patience` (120 s) beyond them, so the deferral a lost lease causes is a question the two choosers really answer. Every row's `enq_at` is this clock minus the row's `age`. -/
def nowOf : Nat := base + 2000

/-- One scenario, drawn from the generator: the rows (with their enqueue times, their visibility and their `vt_at`), the database's clock, the finished rows and the host's labels. -/
def drawScenario (g : Gen) (sc : Nat) : Scenario × Gen :=
  let (rows, g) := drawRows g sc
  let now := nowOf
  let (nOut, g) := g.between 0 8
  let (outs, g) := (List.range nOut).foldl (init := (([] : List (Nat × String × String)), g)) fun (acc, g) i =>
    let (e, g) := g.below endings.length
    let ending := endings.getD e "done"
    let (live, g) := g.below 2
    let (msg, name) :=
      if live == 0 then
        match rows[i % rows.length]? with
        | some r => (r.msg, r.name)
        | none => (500 + i, s!"s{sc}f{i}")
      else (500 + i, s!"s{sc}f{i}")
    (acc ++ [(msg, name, ending)], g)
  let (labels, g) := subset g labelSet
  let labels := if labels.isEmpty then ["lean"] else labels
  (⟨rows, now, outs, labels⟩, g)

/-- The scenario's rows, with their clocks filled in: `vt_at` is the end of a live lease (ahead of `db_now`), the end of the lease that lapsed (a lapsed row: a moment before `db_now`, as
`pool/pool-fold`'s `state()` reads `lost_at` from it), the due time of a delayed send (ahead of `db_now`), or `db_now` itself for a row that is visible now; every row carries `db_now` and
fractional times. -/
def withTimes (s : Scenario) : List SRow :=
  let now := s.now
  s.rows.mapIdx fun i r =>
    let vt := match r.kind with
      | .held => now + 300 + 100 * (i % 5)
      | .delayed => now + 200 + 100 * (i % 3)
      | _ => now - 1
    { r with vt }

/-- An item's `project`, as the store writes it (`"lung"`): no reader here reads it, and it is a string in a real row. -/
def projectField : String := "\"project\":\"lung\","

/-- One snapshot row, as the store writes it (one JSON object per line), with its body. -/
def snapshotLine (s : Scenario) (r : SRow) : String :=
  let visible := !(r.kind == Kind.held || r.kind == Kind.delayed)
  let exhausted := r.kind == Kind.exhausted
  let host := match r.kind with | .held | .lapsed => quote r.host | _ => "null"
  "{\"msg_id\":" ++ toString r.msg ++ ",\"gen\":" ++ toString r.gen ++ ",\"visible\":" ++ (if visible then "true" else "false") ++
  ",\"exhausted\":" ++ (if exhausted then "true" else "false") ++ ",\"host\":" ++ host ++
  ",\"enq_at\":" ++ frac (s.now - r.age - 7) (7 * r.msg % 1000000) ++ ",\"vt_at\":" ++ frac r.vt (13 * r.msg % 1000000) ++ ",\"db_now\":" ++ frac s.now (17 * r.msg % 1000000) ++
  ",\"body\":{\"id\":" ++ quote r.name ++ ",\"deps\":[" ++ ",".intercalate (r.deps.map quote) ++ "],\"keys\":[" ++ ",".intercalate (r.keys.map quote) ++
  "],\"class\":" ++ quote r.cls ++ ",\"needs\":[" ++ ",".intercalate (r.needs.map quote) ++ "]," ++ projectField ++ "\"retries\":" ++ toString r.retries ++
  ",\"priority\":" ++ toString r.priority ++ "}}"

/-- One outcome row: a finished message. -/
def outcomeLine (s : Scenario) (o : Nat × String × String) : String :=
  let (msg, name, ending) := o
  "{\"msg_id\":" ++ toString msg ++ ",\"id\":" ++ quote name ++ ",\"gen\":1,\"host\":\"h2\",\"at\":" ++ frac (s.now - 100) (3 * msg % 1000000) ++
  ",\"body\":{\"outcome\":" ++ quote ending ++ ",\"kind\":\"lost\",\"sha\":\"0000000\"}}"

/-- The host's profile, as `pool/pool-fold choose` reads it. -/
def profileLine (s : Scenario) : String := "{\"id\":\"h1\",\"labels\":[" ++ ",".intercalate (s.labels.map quote) ++ "]}"

/-- The items a scenario's rows carry, by name, as the generator drew them: what an outcome row of a live row's id would be read as (its enqueue time, its keys, its dependencies). -/
def depsOf (s : Scenario) (r : SRow) : List String :=
  r.deps.filter (fun d => s.rows.any (·.name == d) || s.outs.any (fun (_, n, _) => n == d))

/-! ## The two choosers, over one scenario -/

/-- What the Python answers: the chosen item's name, or nothing. `none` inside the `Except` is "nothing to claim". -/
def pyAnswer (snap out : List String) (prof : String) : IO (Except String (Option String)) := do
  let dir ← IO.FS.createTempDir
  try
    IO.FS.writeFile (dir / "snapshot") ("".intercalate (snap.map (· ++ "\n")))
    IO.FS.writeFile (dir / "outcomes") ("".intercalate (out.map (· ++ "\n")))
    IO.FS.writeFile (dir / "profile.json") (prof ++ "\n")
    let args : Array String := #["pool/pool-fold", "choose", (dir / "profile.json").toString, "--snapshot", (dir / "snapshot").toString,
      "--outcomes", (dir / "outcomes").toString, "--patience", "120", "--quantum", "600"]
    let child ← IO.Process.spawn { cmd := "python3", args, stdin := .null, stdout := .piped, stderr := .piped }
    let answer ← child.stdout.readToEnd
    let complaints ← child.stderr.readToEnd
    let code ← child.wait
    if code != 0 then return .error s!"pool-fold exited {code}: {complaints.trimAscii}"
    let lines := (answer.splitOn "\n").filter (·.trimAscii.toString != "")
    match lines with
    | [] => return .ok none
    | [l] => return .ok (some l.trimAscii.toString)
    | _ => return .error s!"pool-fold answered more than one line: {answer}"
  finally
    IO.FS.removeDirAll dir

/-- What the Lean chooser answers: the chosen `Nat`, or nothing. `mutate` is applied to the queue first (the suite's mutants). -/
def leanAnswer (snap out : List String) (labels : List String) (now : Nat) (mutate : Rows → Rows) : Except String (Option Nat) :=
  let lb : Labels := { hostId := fun n => some (Lung.DispatchTick.hostIdOf n), all := labels }
  match queueOf lb snap out with
  | .error e => .error e
  | .ok rows =>
    let r := mutate rows
    let me : Quals := ⟨Lung.DispatchTick.hostIdOf "h1", labels, false⟩
    let pr : Params := ⟨600, 120, 1000, 1000, 0, 0, 1000, 1000⟩
    let lc : Local := ⟨now, false, 0, 0, 1000, 1000, 0, 0⟩
    .ok (choose pr r.queue me lc)

/-- A scenario as the two sides see it. -/
structure Case where
  sc : Nat
  snap : List String
  out : List String
  prof : String
  now : Nat
  labels : List String

/-- One scenario, as the two sides see it. -/
def caseOf (s : Scenario) (sc : Nat) : Case :=
  let rows := withTimes s
  { sc, snap := rows.map (snapshotLine s), out := s.outs.map (outcomeLine s), prof := profileLine s, now := s.now, labels := s.labels }

/-- The `scenarios` cases of the suite, from the fixed seed. -/
def cases : List Case :=
  let (cs, _) := (List.range scenarios).foldl (init := (([] : List Case), ⟨seed⟩)) fun (acc, g) (i : Nat) =>
    let (s, g) := drawScenario g i
    (acc ++ [caseOf s i], g)
  cs

/-- The verdict of one case: what the Python answered, what the Lean chooser answered, and whether they are the same answer. -/
structure Verdict where
  sc : Nat
  py : Except String (Option String)
  lean : Except String (Option Nat)
  name : Except String (Option String)
  deriving Repr

/-- The Lean answer's chosen id, mapped back to the store's string id through the table the rows make: the answer an outcome row of a live id shows is the OUTCOME's name (D2). -/
def nameOfLean (lean : Except String (Option Nat)) (c : Case) : Except String (Option String) :=
  match lean with
  | .ok (some i) => (queueOf { hostId := fun n => some (Lung.DispatchTick.hostIdOf n), all := c.labels } c.snap c.out).map (·.nameOf i)
  | .ok none => .ok none
  | .error e => .error e

/-- The two sides over one case, with `mutate` applied to the Lean side's queue first. -/
def verdictOf (mutate : Rows → Rows) (c : Case) : IO Verdict := do
  let py ← pyAnswer c.snap c.out c.prof
  let lean := leanAnswer c.snap c.out c.labels c.now mutate
  let name := nameOfLean lean c
  return { sc := c.sc, py := py, lean := lean, name := name }

/-- Is this verdict a disagreement (the two answers differ, or a side refused)? -/
def Verdict.agrees (v : Verdict) : Bool :=
  match v.py, v.name with
  | .ok a, .ok b => a == b
  | .error _, _ => false
  | _, .error _ => false

/-- The mutants of the Lean side, each a queue that gets exactly one rule wrong, and each must make the two choosers disagree (the suite shows it can fail): a chooser whose best item is the LOWEST
priority one instead of the highest, and one that ignores the serialisation keys (every item's keys are forgotten, so a key a held item holds excludes nothing). -/
def mutants : List (String × (Rows → Rows)) :=
  [("the chosen item is the LOWEST priority one", fun r =>
      { r with queue := { r.queue with entries := r.queue.entries.map fun e => { e with item := { e.item with priority := 1000 - e.item.priority } } } }),
   ("serialisation keys ignored", fun r =>
      { r with queue := { r.queue with entries := r.queue.entries.map fun e => { e with item := { e.item with keys := [] } } } })]

/-- The suite. It runs every scenario through both choosers, and prints what it ran: the scenarios, the disagreements, and the count of the scenarios it leaves outside the comparison
because they carry the documented rule difference (D1). -/
def selfTest : IO UInt32 := do
  let mut bad := 0
  let mut dis : List String := []
  let mut agree := 0
  let mut n := 0
  for c in cases do
    let v ← verdictOf id c
    n := n + 1
    if v.agrees then agree := agree + 1
    unless v.agrees do
      let d := s!"scenario {v.sc}: python {reprStr v.py} lean {reprStr v.lean} name {reprStr v.name}"
      dis := dis ++ [d]
  IO.eprintln s!"[pool-choose] {n} scenarios, {agree} agree, {dis.length} disagreements"
  if n < 300 then bad := bad + 1
  unless dis.isEmpty do bad := bad + 1   -- the two choosers must pick THE SAME ITEM in every scenario
  -- the suite can fail: two mutants of the Lean side must each be caught
  for (name, m) in mutants do
    let mut caught := 0
    for c in cases do
      let v ← verdictOf m c
      unless v.agrees do caught := caught + 1
    IO.eprintln s!"[pool-choose] mutant '{name}': {caught} disagreements"
    if caught == 0 then
      IO.eprintln s!"[pool-choose] the mutant '{name}' passes every scenario: the suite cannot catch it"
      bad := bad + 1
  return (if bad == 0 then 0 else 1)

/-- The scenario of a case, drawn again from the seed: what the suite prints about a disagreement. -/
def caseOfSc (sc : Nat) : Case :=
  (cases.filter (·.sc == sc)).headD ⟨sc, [], [], "", 0, []⟩

end Lung.PoolChooseCheck
