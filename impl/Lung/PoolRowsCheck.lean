import Lung.PoolRows
/-! # `Lung.PoolRows` against `VbmDispatcher.Pool.choose`: hand-built rows, one fixture at a time

Every fixture is two lists of JSON lines as the store writes them (`pool/pool-fold`'s input), read into a `Queue`, and then `VbmDispatcher.Pool.choose` is asked, for a host with headroom (`pr₀`, `lc₀`), what it
would claim: the item the fixture says, or nothing.
What the fixtures cover: a pending item; a held one (a live lease: not visible, a host); a lapsed lease (visible, `gen` 1, a host) that becomes `.pending` with that host in `lostOn`; an exhausted one
(`.blocked .lost`, nobody claims it); a delayed row with no holder, absent from the queue; a dependency on a landed outcome (the dependent is claimable), on a blocked one, on a `done` one, on a cancelled
one (none of those is claimable), on a name no row says (never satisfied); two items sharing a key where one is held (the free one is claimable, the other not); an item that needs a label the host has not;
an id that is a row's `msg_id` and not the line's number; and rows that cannot be read at all — not JSON, a field missing, a field of the wrong shape, a row whose `visible` disagrees with its `vt_at` and
`db_now` — each of which must be REFUSED (and the refusal of a missing field names the field).
The lapsed-lease fixture is the one whose answer depends on WHEN the host reads: the host that lost the item defers it to the others for `pr₀.patience` ticks after it was enqueued
(`VbmDispatcher.Pool.deferred`), so it is not claimable at tick 0 and is at tick 100, and that fixture is the only one that may answer differently at the two clocks.
The suite shows it can fail: three mutants of the adapter (one that reads `done` as landed, one that drops `lostOn`, one that drops every dependency) are each run on the same fixtures and must be caught, and
each has been checked by hand against the real module too (a mutant of `stateOf` and a mutant of `snapEntry` each fail the suite). Test code: not part of what `lung-agent` executes. -/
namespace Lung.PoolRowsCheck
open Lean VbmDispatcher.Pool Lung.PoolRows

/-- A JSON string, quoted. -/
def quote (s : String) : String := "\"" ++ s ++ "\""

/-- An item's body as the store writes it: the fields `choose` reads, the ones a fixture is not about at their defaults, and one field no reader here reads (which must be ignored). -/
def bodyJ (id : String) (deps keys needs : List String := []) (priority retries : Nat := 1) (cls : String := "impl") : String :=
  "{\"id\":" ++ quote id ++ ",\"deps\":[" ++ ",".intercalate (deps.map quote) ++ "],\"keys\":[" ++ ",".intercalate (keys.map quote) ++ "],\"class\":" ++ quote cls ++
  ",\"needs\":[" ++ ",".intercalate (needs.map quote) ++ "],\"project\":\"lung\",\"retries\":" ++ toString retries ++ ",\"priority\":" ++ toString priority ++ ",\"intent\":\"ignored\"}"

/-- One snapshot row: the message, its delivery number, who held it, its body, and the database's clock in whole seconds (the row's `enq_at`, `vt_at` and `db_now`). A HIDDEN row (a live lease) is not due
yet: its `vt_at` is `clock + 500` and `db_now` is `clock`, so the row is not visible, as the store makes it. `visible` and `exhausted` are then DERIVED from the row exactly as the store derives them, which is
why only a fixture built on purpose can disagree with them. The clock is an `Option`: inside a list the default would bind to the list, so every caller says it. -/
def snapAt (msg gen : Nat) (held : Bool) (exhausted : Bool) (host : Option String) (b : String) (clock? : Option Nat) : String :=
  let clock := clock?.getD 0
  let vt := if held then clock + 500 else clock
  "{\"msg_id\":" ++ toString msg ++ ",\"gen\":" ++ toString gen ++ ",\"visible\":" ++ (if held then "false" else "true") ++
  ",\"exhausted\":" ++ (if exhausted then "true" else "false") ++ ",\"host\":" ++ (match host with | some h => quote h | none => "null") ++
  ",\"enq_at\":" ++ toString clock ++ ",\"vt_at\":" ++ toString vt ++ ",\"db_now\":" ++ toString clock ++ ",\"body\":" ++ b ++ "}"

/-- One outcome row: a finished message, with the item id it carried. Inside a list, the two defaults are written out by every caller (a default would bind to the list). -/
def ended (msg : Nat) (id ending : String) (host : String) (nat_ : Nat) : String :=
  "{\"msg_id\":" ++ toString msg ++ ",\"id\":" ++ quote id ++ ",\"gen\":1,\"host\":" ++ quote host ++ ",\"at\":" ++ toString nat_ ++
  ",\"body\":{\"outcome\":" ++ quote ending ++ "}}"

/-- An outcome row of the host the fixtures name (`h1`), at tick 0. -/
def endedAt0 (msg : Nat) (id ending : String) : String := ended msg id ending "h1" 0

/-- The host the rows name `h1`: its `HostId` is 1, and it has the `lean` label. -/
def prof : Labels := { hostId := fun name => if name == "h1" then some 1 else none, all := ["lean"] }

/-- The host that asks: `HostId` 1, the `lean` label, not draining. `pr₀` and `lc₀` are its slice with headroom. -/
def me : Quals := ⟨1, ["lean"], false⟩

/-- One fixture: its name, its snapshot rows, its outcome rows. A reading that REFUSES its rows answers `.error` (the refusal's words), and then there is no queue to choose from. -/
abbrev Case := String × List String × List String

/-- The fixtures: each case, and the item id it must be answered with — exactly that one, or none — at the early clock (0) and at the late one (100). The one item id `0` is no id a row may carry: a
fixture whose answer is `[0]` says the reading must REFUSE its rows, and one answered instead is a failure. -/
structure Fixture where
  name : String
  rows : List String
  outs : List String
  early : List ItemId
  late : List ItemId

/-- A fixture whose answer is the same at both clocks. -/
def fx (name : String) (rows outs : List String) (want : List ItemId) : Fixture := ⟨name, rows, outs, want, want⟩

/-- The answer of a fixture that must be REFUSED: no item id is `0`. -/
def refused : List ItemId := [0]

/-- The fixtures of the suite (the rows as `pool/pool-fold` reads them). -/
def fixtures : List Fixture :=
  [ ⟨"a held item is not claimable while its lease is live (not visible, a host)", [snapAt 6 1 true false (some "h1") (bodyJ "beta") (some 20)], [], [], []⟩,
    fx "a pending item is claimable" [snapAt 5 0 false false none (bodyJ "alpha") none] [] [5],
    ⟨"a lapsed lease is pending again, and the host that lost it defers it to the others", [snapAt 7 1 false false (some "h1") (bodyJ "gamma") none], [], [], [7]⟩,
    fx "an exhausted row is blocked, nobody claims it" [snapAt 8 2 false true (some "h1") (bodyJ "delta") none] [] [],
    fx "a dependency on a landed outcome is met" [snapAt 11 0 false false none (bodyJ "zeta" ["eta"]) none] [endedAt0 10 "eta" "landed"] [11],
    fx "a dependency on a blocked outcome is not met" [snapAt 11 0 false false none (bodyJ "zeta" ["eta"]) none] [endedAt0 10 "eta" "blocked"] [],
    fx "a dependency on a done (finished, not landed) outcome is not met" [snapAt 11 0 false false none (bodyJ "zeta" ["eta"]) none] [endedAt0 10 "eta" "done"] [],
    fx "a dependency on a cancelled outcome is not met" [snapAt 11 0 false false none (bodyJ "zeta" ["eta"]) none] [endedAt0 10 "eta" "cancelled"] [],
    ⟨"a dependency on a name no row says is never met", [snapAt 11 0 false false none (bodyJ "zeta" ["x"]) none], [endedAt0 99 "nobody" "landed"], [11], [11]⟩,
    fx "two items sharing a key: the free one is claimable, the one whose key is held is not"
      [snapAt 12 0 false false none (bodyJ "kappa" [] ["file:a"]) none, snapAt 13 1 true false (some "h2") (bodyJ "lambda" [] ["file:a"]) (some 20)] [] [12],
    fx "an item that needs a label this host has not is not claimable" [snapAt 14 0 false false none (bodyJ "mu" [] [] ["gpu"]) none] [] [],
    ⟨"an id is a row's msg_id, never the line's number", [snapAt 40 0 false false none (bodyJ "nu") none, snapAt 41 0 false false none (bodyJ "xi") none], [], [40], [40]⟩,
    fx "a row that is not JSON is refused" ["{\"msg_id\":"] [] [0],
    fx "a row with a field missing is refused" [(snapAt 17 0 false false none (bodyJ "rho") none).replace ",\"gen\":0" ""] [] [0],
    fx "a field of the wrong shape is refused" [(snapAt 18 0 false false none (bodyJ "sigma") none).replace ",\"exhausted\":false" ",\"exhausted\":0"] [] [0],
    fx "a row that disagrees with itself about being visible is refused" [(snapAt 19 0 false false none (bodyJ "tau") none).replace ",\"visible\":true" ",\"visible\":false"] [] [0]]

/-- Where `needle` is a run of `hay`. -/
def within (hay needle : String) : Bool := (hay.splitOn needle).length > 1

/-- The reading `claimAt` runs: what turns rows into the queue under test. -/
abbrev Reader := Labels → List String → List String → Except String Rows

/-- `choose`'s answer over the rows, by `read`, with the host's clock at `clock`: the item it would claim, or none. -/
def claimAt (read : Reader) (clock : Nat) (c : Case) : Except String (Option ItemId) :=
  (read prof c.2.1 c.2.2).map fun r => choose pr₀ r.queue me (lc₀ clock)

/-- The adapter's answer over the rows, at the early clock. -/
def claim (c : Case) : Except String (Option ItemId) := claimAt queueOf 0 c

/-- The adapter's answer over the rows, at the late clock. -/
def claimLate (c : Case) : Except String (Option ItemId) := claimAt queueOf 100 c

/-- The failures of one fixture, at one clock: the reading REFUSED the rows where the fixture says an item, chose another, or read rows the fixture says must be refused. -/
def oneFailure (read : Reader) (f : Fixture) (clock : Nat) (want : List ItemId) : Option String :=
  match claimAt read clock ⟨f.name, f.rows, f.outs⟩ with
  | .error e => if want == refused then none else some s!"{f.name} (at {clock}): the reading refused the rows: {e}"
  | .ok got => if want == refused then some s!"{f.name} (at {clock}): a row that cannot be read was read (chose {toString (repr got)})"
               else if want == got.toList then none
               else some s!"{f.name} (at {clock}): chose {toString (repr got)}, wanted {want}"

/-- The failures of one fixture, at both clocks. -/
def fixtureFailures (read : Reader) (f : Fixture) : List String :=
  [(0, f.early), (100, f.late)].filterMap fun (clock, want) => oneFailure read f clock want

/-- The verdict on one reading: the failures it finds, one line each. -/
def failures (read : Reader) : List String :=
  fixtures.flatMap fun f => fixtureFailures read f

/-- The reading as `queueOf`, with every dependency dropped: a reader that resolved no name and then guessed "no dependency" instead of never meeting it. -/
def depsDropped (lb : Labels) (s o : List String) : Except String Rows :=
  (queueOf lb s o).map fun r => { r with queue := { r.queue with entries := r.queue.entries.map fun e => { e with item := { e.item with deps := [] } } } }

/-- The mutants, each a reading that gets exactly one thing wrong. -/
def mutants : List (String × Reader) :=
  [("done read as landed", fun lb s o => (queueOf lb s o).map fun r =>
      { r with queue := { r.queue with entries := r.queue.entries.map fun e => match e.state with
          | .needsClarification => if r.out.any (·.ending == .done) then { e with state := .landed ⟨[]⟩ } else e
          | _ => e } }),
   ("lostOn ignored", fun lb s o => (queueOf lb s o).map fun r =>
      { r with queue := { r.queue with entries := r.queue.entries.map fun e => { e with lostOn := [] } } }),
   ("dependencies dropped", depsDropped)]

def selfTest : IO UInt32 := do
  let bad ← IO.mkRef (0 : Nat)
  let note (l : String) : IO Unit := IO.eprintln s!"[pool-rows] {l}"
  let run (name : String) (ok : Bool) : IO Unit := unless ok do note name; bad.modify (· + 1)
  -- the adapter itself, on every fixture, at both clocks
  let found := failures queueOf
  for l in found do note l
  run s!"{found.length} fixture(s) answer other than the reading says; the suite runs {fixtures.length} fixtures" (found.isEmpty && 8 < fixtures.length)
  -- a row that cannot be read is refused, and the refusal NAMES the field: nothing is guessed at
  let noGen : Case := ("a row with a missing field is refused", [(snapAt 16 0 false false none (bodyJ "omicron") none).replace ",\"gen\":0" ""], [])
  match claim noGen with
  | .error e => run s!"the refusal does not name the missing field 'gen': {e}" (within e "gen")
  | .ok _ => run "a row missing 'gen' was read (the adapter guessed)" false
  -- every word of the work's classes is read back, and a word outside them is refused (no default class)
  for c in VbmWork.ChangeClass.all do
    match classOf c.name with
    | .ok c' => run s!"classOf {c.name} gave {toString (repr c')}" (c' == c)
    | .error e => run s!"classOf refused the class {c.name}: {e}" false
  match classOf "imlp" with
  | .error _ => pure ()
  | .ok c => run s!"classOf accepted 'imlp' as {toString (repr c)}" false
  -- a dependency is the `Nat` of a `msg_id`: eta's row is the SECOND line, so a reader resolving through the line number would not answer 10
  match claim ⟨"", [snapAt 11 0 false false none (bodyJ "zeta" ["eta"]) none, snapAt 10 0 false false none (bodyJ "eta") none], [endedAt0 10 "eta" "landed"]⟩ with
  | .ok (some 10) => pure ()
  | other => run s!"a dependency resolved to something other than its msg_id: {toString (repr other)}" false
  -- a chosen id maps back to the store's string id
  match (queueOf prof [snapAt 40 0 false false none (bodyJ "nu") none] []).map fun r => r.nameOf 40 with
  | .ok (some "nu") => pure ()
  | other => run s!"a chosen id does not map back to its name: {toString (repr other)}" false
  -- an outcome word outside the five is refused, never read as done
  match LeanJson.Compat.Json.parse (endedAt0 10 "eta" "finished") with
  | .error _ => run "the fixture row for a word outside the five is not JSON" false
  | .ok j => match outOf j with
    | .error _ => pure ()
    | .ok o => run s!"an outcome word outside the five was read as {toString (repr o)}" false
  -- the store's times are fractional seconds (found by the first run against the live pool): read as whole seconds, truncated; a negative time is refused
  let real1 := "{\"msg_id\":325,\"gen\":1,\"visible\":false,\"exhausted\":false,\"host\":\"et\",\"enq_at\":1794640265.873649,\"vt_at\":1794645767.409551,\"db_now\":1794645660.550957,\"body\":" ++ bodyJ "x" ++ "}"
  match LeanJson.Compat.Json.parse real1 >>= snapOf with
  | .ok s => run s!"fractional snapshot times were read as {s.enq}, {s.vt}, {s.now}" (s.enq == 1794640265 && s.vt == 1794645767 && s.now == 1794645660)
  | .error e => run s!"a snapshot row with fractional times was refused: {e}" false
  let real2 := "{\"msg_id\":1,\"id\":\"x\",\"gen\":1,\"host\":\"chef\",\"at\":1793981898.74249,\"body\":{\"outcome\":\"landed\",\"kind\":null,\"sha\":\"abc\"}}"
  match LeanJson.Compat.Json.parse real2 >>= outOf with
  | .ok o => run s!"a fractional outcome time was read as {o.tick}" (o.tick == 1793981898)
  | .error e => run s!"an outcome row with a fractional time was refused: {e}" false
  match LeanJson.Compat.Json.parse (real2.replace "1793981898.74249" "-5.5") >>= outOf with
  | .error _ => pure ()
  | .ok o => run s!"a negative time was read as {o.tick}" false
  -- the suite can fail: every mutant is caught by at least one fixture
  for (name, read) in mutants do
    run s!"the mutant '{name}' passes every fixture: the suite cannot catch it" (!(failures read).isEmpty)
  pure (if (← bad.get) == 0 then 0 else 1)

end Lung.PoolRowsCheck
