import LeanJson.Compat
import LungSpec.HealthReport
import LungSpec.Money
import LungSpec.QueueCli
import LungSpec.FleetViewRun
/-! # LungSpec.HealthRun: `lung-queue health [--human] [DAYS]` as a program the interpreter only performs (it reads and prints)

The same pattern as `LungSpec.FleetViewRun`: the PROGRAM is this function of its ports; the boundary (`Lung.PoolQueue`, with `fleet-view`'s ports) reads the queue's outcome rows and the clock and prints what `run` hands it. Every branch, count and comparison is HERE. Nothing here names a host, a project, a person or a service.

* THE ROWS (`rowOf`, `readAll`): each outcome line is read by `FleetProject.finishedOf` (tick, host, project, fate, spend, wall) and the body's `rounds`, `calls`, `promptTokens`, `cachedTokens` (absent or null is `none`, never 0). A line that cannot be read is COUNTED (`unreadable` in the document), never skipped silently and never the end of the report (`readAll_count`).
* THE WINDOW (`windowOf`): `DAYS` whole days ending at the clock (`now` inclusive); with no `DAYS` it is everything on record, from the earliest row to `now` (`windowOf_none_covers`: every row not after `now` is in it). There is no default number of days of ours. A window never starts before the epoch and `0` days is the empty window.
* THE DOCUMENT (`document`): ONE canonical JSON object, shares in millionths, money in pico-dollars, a figure with no denominator `null`; `render` is its compact text. `human` is a function of the same record (percentages and dollars by integer arithmetic).
* THE PROGRAM (`run`): the outcomes, then the clock; a failure of the store ends the run with its exit code and one line on stderr, nothing printed; else the text is printed once and the exit is 0.

Proved (each with a witness): `readAll_count`, `windowOf_end`, `windowOf_none_covers`, `windowOf_days_len`, `windowOf_zero`, `run_unreachable`, `run_prints_once`; the figures themselves are `HealthReport`'s. -/
namespace LungSpec.HealthRun
open LeanJson.Compat LungSpec.HealthReport LungSpec.FleetProject LungSpec.PoolRowsRead

/-- An outcome row as the report reads it. -/
def rowOf (j : Json) : Except String Row := do
  let f ← finishedOf j
  let b ← j.getObjVal? "body"
  return { tick := f.tick, host := f.host, project := f.project.getD "", fate := f.fate, spentPico := f.spentPico, wallS := f.wallS,
           rounds := ← number? b "rounds", calls := ← number? b "calls", promptTokens := ← number? b "promptTokens", cachedTokens := ← number? b "cachedTokens" }

/-- The gateway has already scoped the SQL rows to its caller. Decode its
    projection without converting decimal pico strings through a float. -/
def gatewayRow (j : Json) : Except String Row := do
  let ending ← endingOf (← text j "outcome")
  let amount ← match ← text? j "spent_pico" with
    | none => pure none
    | some s => match s.toNat? with
      | some n => pure (some n)
      | none => throw "invalid spent_pico"
  return {
    tick := ← number j "tick", host := ← text j "host", project := ← text j "project",
    fate := fateOfEnding ending (← text? j "kind") none, spentPico := amount,
    wallS := ← number? j "wall_s", calls := ← number? j "calls", rounds := ← number? j "rounds",
    promptTokens := ← number? j "prompt_tokens", cachedTokens := ← number? j "cached_tokens" }

/-- Operator wording for the known subtotal, including fully unpriced groups. -/
def spendSummary (amount pricedRows rows : Nat) : String :=
  let cost := if pricedRows = 0 then "no reported cost" else s!"known ${Money.toDecimal amount}"
  s!"{cost} ({pricedRows} priced, {rows - pricedRows} unpriced)"

example : spendSummary 348136050000 4 6 = "known $0.34813605 (4 priced, 2 unpriced)" := by decide +kernel
example : spendSummary 0 0 1 ≠ spendSummary 0 1 1 := by decide +kernel

/-- The rows the lines give, and how many lines could not be read. -/
def readAll (lines : List String) : List Row × Nat :=
  let rows := lines.filterMap fun l => match Json.parse l with | .error _ => none | .ok j => (rowOf j).toOption
  (rows, lines.length - rows.length)

/-- Nothing is lost: the rows and the unreadable lines are the lines. -/
theorem readAll_count (lines : List String) : (readAll lines).1.length + (readAll lines).2 = lines.length := by
  have := List.length_filterMap_le (fun l => match Json.parse l with | .error _ => none | .ok j => (rowOf j).toOption) lines
  simp only [readAll]; omega

example : readAll [] = ([], 0) := rfl
/-- Non-vacuity of the reading: an outcome row as the store writes it is read, with the numbers its body does not report `none`. -/
example : rowOf (Json.mkObj [("msg_id", toJson 1), ("id", Json.str "a"), ("gen", toJson 1), ("host", Json.str "h"), ("at", toJson 5),
    ("body", Json.mkObj [("outcome", Json.str "cancelled")])]) = .ok { tick := 5, host := "h", project := "", fate := .cancelled } := by decide +kernel
/-- A row with no `body` is not read (the line is then counted in `unreadable`). -/
example : (rowOf (Json.mkObj [("msg_id", toJson 1)])).toOption = none := by decide +kernel

/-- The window: `DAYS` days ending at `now` inclusive, or all of the record. -/
def windowOf (days : Option Nat) (now : Nat) (rows : List Row) : Window :=
  match days with
  | some d => { start := now + 1 - min (d * daySeconds) (now + 1), len := min (d * daySeconds) (now + 1) }
  | none => let s := rows.foldl (fun a r => min a r.tick) (now + 1); { start := s, len := now + 1 - s }

/-- Every window ends just after `now`: the clock is the end, a row at `now` is in. -/
theorem windowOf_end (days : Option Nat) (now : Nat) (rows : List Row) : (windowOf days now rows).start + (windowOf days now rows).len = now + 1 := by
  cases days with
  | some d => simp only [windowOf]; have := Nat.min_le_right (d * daySeconds) (now + 1); omega
  | none =>
    simp only [windowOf]
    have h : ∀ (l : List Row) (a : Nat), l.foldl (fun a r => min a r.tick) a ≤ a := by
      intro l; induction l with
      | nil => intro a; simp
      | cons r t ih => intro a; exact Nat.le_trans (ih _) (Nat.min_le_left _ _)
    have := h rows (now + 1); omega

theorem windowOf_days_len (d now : Nat) (rows : List Row) : (windowOf (some d) now rows).len ≤ d * daySeconds := Nat.min_le_left _ _

theorem windowOf_zero (now : Nat) (rows : List Row) : (windowOf (some 0) now rows).len = 0 := by simp [windowOf]

/-- With no `DAYS` the window holds every row that is not after the clock. -/
theorem windowOf_none_covers (now : Nat) (rows : List Row) (r : Row) (hr : r ∈ rows) (ht : r.tick ≤ now) : inWin (windowOf none now rows) r = true := by
  have h : ∀ (l : List Row) (a : Nat), r ∈ l → l.foldl (fun a r => min a r.tick) a ≤ r.tick := by
    intro l; induction l with
    | nil => intro a h; simp at h
    | cons x t ih =>
      intro a h
      simp only [List.foldl_cons]
      rcases List.mem_cons.1 h with rfl | h
      · have g : ∀ (l : List Row) (a : Nat), l.foldl (fun a r => min a r.tick) a ≤ a := by
          intro l; induction l with
          | nil => intro a; simp
          | cons r t ih => intro a; exact Nat.le_trans (ih _) (Nat.min_le_left _ _)
        exact Nat.le_trans (g t _) (Nat.min_le_right _ _)
      · exact ih _ h
  have := h rows (now + 1) hr
  have e := windowOf_end none now rows
  simp only [inWin, decide_eq_true_eq]
  simp only [windowOf] at e ⊢
  omega

example : windowOf (some 1) 100000 [] = ⟨100001 - 86400, 86400⟩ := rfl
example : windowOf (some 1) 10 [] = ⟨0, 11⟩ := rfl
example : windowOf none 100 [{ tick := 40, host := "h", project := "p", fate := .cancelled }] = ⟨40, 61⟩ := by decide

/-! ## The document and the human text -/

def num (n : Nat) : Json := toJson n
def opt (o : Option Nat) : Json := match o with | some n => toJson n | none => Json.null

/-- At least cents for the gateway, without losing sub-cent precision. -/
def usd (p : Nat) : String :=
  let cent := Money.picoPerDollar / 100
  if p % cent == 0 then s!"${p / Money.picoPerDollar}.{Money.padLeft 2 (p / cent % 100)}"
  else "$" ++ Money.toDecimal p

/-- Preserve the numeric CLI and string gateway wire formats. Both expose
    the same coverage and exact human-readable subtotal. -/
def spendFields (encode : Nat → Json) (amount pricedRows rows : Nat) : List (String × Json) :=
  [("spent_pico", encode amount), ("spent_usd", Json.str (usd amount)),
   ("priced_rows", num pricedRows), ("unpriced_rows", num (rows - pricedRows)),
   ("spend_summary", Json.str (spendSummary amount pricedRows rows))]

def groupJson (encode : Nat → Json) (g : Group) : Json :=
  Json.mkObj (spendFields encode g.spentPico g.pricedRows g.rows ++ [("key", Json.str g.key), ("rows", num g.rows), ("landed", num g.landed), ("blocked", num g.blocked), ("cancelled", num g.cancelled), ("findings", num g.findings),
    ("calls", num g.calls)])

/-- The canonical document of a report (and of the count of lines that could not be read). -/
def document (r : Report) (unreadable : Nat) (encode : Nat → Json := num) : Json :=
  Json.mkObj (spendFields encode r.spentPico r.pricedRows r.rows ++ [("window", Json.mkObj [("start", num r.window.start), ("length_seconds", num r.window.len)]), ("unreadable", num unreadable),
    ("rows", num r.rows), ("landed", num r.landed), ("blocked", num r.blocked), ("cancelled", num r.cancelled), ("findings", num r.findings),
    ("landed_per_day", Json.arr (r.landedPerDay.map num).toArray), ("wall_p50_s", opt r.wallP50), ("wall_p90_s", opt r.wallP90),
    ("first_try_micro", opt r.firstTry), ("calls", num r.calls), ("cache_micro", opt r.cacheShare),
    ("busy_workers_micro", opt r.busyMicro), ("failure_micro", opt r.failure),
    ("hosts", Json.arr (r.hosts.map (groupJson encode)).toArray), ("projects", Json.arr (r.projects.map (groupJson encode)).toArray),
    ("not_landed", Json.arr (r.notLanded.map (groupJson encode)).toArray)])

/-- Pure projection of the LAN gateway's already-authorized health query. -/
def gatewayDocument (start len input : String) : Except String String := do
  let some s := start.toNat? | throw "invalid window start"
  let some n := len.toNat? | throw "invalid window length"
  let raw ← (← Json.parse input).getArr?
  -- A notification about an assignment is not another assignment. Its own
  -- outcome stays in the queue; select by archived envelope, not item name.
  let work := raw.toList.filter fun j => (text? j "message_kind").toOption.join != some "outcome_wake"
  let rows := work.filterMap (fun j => (gatewayRow j).toOption)
  return (document (report ⟨s, n⟩ rows) (work.length - rows.length) (Json.str ∘ toString)).compress

def render (r : Report) (unreadable : Nat) : String := (document r unreadable).compress

/-- A share in millionths as a percentage with two decimals (`1/3` is `33.33%`); none is a dash. -/
def pct (o : Option Nat) : String :=
  match o with
  | none => "-"
  | some m => s!"{m / 10000}.{if m % 10000 / 100 < 10 then "0" else ""}{m % 10000 / 100}%"

example : pct (some 333333) = "33.33%" ∧ pct (some 50000) = "5.00%" ∧ pct none = "-" := by decide +kernel
example : usd 1234000000000 = "$1.234" ∧ usd 0 = "$0.00" ∧ usd 1500000000000 = "$1.50" := by decide +kernel

def secs (o : Option Nat) : String := match o with | some n => s!"{n}s" | none => "-"

def groupLine (g : Group) : String := s!"  {g.key}: {g.rows} rows, {g.landed} landed, {g.blocked} blocked, {g.cancelled} cancelled, {g.findings} findings, {g.calls} calls, {spendSummary g.spentPico g.pricedRows g.rows}"

/-- The human text: a function of the report alone. -/
def human (r : Report) (unreadable : Nat) : String :=
  let busy := match r.busyMicro with | some m => s!"{m / 1000000}.{(m % 1000000) / 10000}" | none => "-"
  "\n".intercalate (
    [s!"rows {r.rows}: landed {r.landed}, blocked {r.blocked}, cancelled {r.cancelled} ({unreadable} unreadable), findings {r.findings}",
     s!"landed per day: {r.landedPerDay}", s!"wall p50 {secs r.wallP50}, p90 {secs r.wallP90}; first try {pct r.firstTry}; failure {pct r.failure}",
     s!"calls {r.calls}, {spendSummary r.spentPico r.pricedRows r.rows}, cache {pct r.cacheShare}, busy workers {busy}", "hosts:"] ++ r.hosts.map groupLine ++ ["projects:"] ++ r.projects.map groupLine
    ++ ["not landed, by kind:"] ++ r.notLanded.map groupLine)

/-! ## The program -/

/-- The ports are `fleet-view`'s (`FleetViewRun.Ports`): the program uses only `outcomes`, `nowMs`, `out` and `errLine`, so the boundary binds nothing new. -/
abbrev Ports := FleetViewRun.Ports

/-- `lung-queue health [--human] [DAYS]`. -/
def run {m : Type → Type} [Monad m] (p : Ports m) (days : Option Nat) (asText : Bool) : m Nat := do
  match ← p.outcomes with
  | .error e => do p.errLine e.message; pure e.exit
  | .ok lines =>
    let now := (← p.nowMs) / 1000
    let (rows, bad) := readAll lines
    let r := report (windowOf days now rows) rows
    p.out (if asText then human r bad else render r bad)
    pure QueueCli.exitOk

/-- The same program with the exit as the process's code (the binary only performs it). -/
def exit (p : Ports IO) (days : Option Nat) (asText : Bool) : IO UInt32 := (·.toUInt32) <$> run p days asText

inductive Seen where
  | outcomes | now | out (t : String) | errLine (t : String)
  deriving DecidableEq, Repr

def tracePorts (outs : Except QueueCli.Err (List String)) (ms : Nat) : Ports (StateM (List Seen)) where
  env _ := pure none
  readFile _ := pure none
  listDir _ := pure none
  snapshot := pure (.ok [])
  outcomes := do modify (· ++ [.outcomes]); pure outs
  mtime _ := pure none
  nowMs := do modify (· ++ [.now]); pure ms
  out t := modify (· ++ [.out t])
  errLine t := modify (· ++ [.errLine t])

/-- An unreachable or refusing store: its exit code, one line on stderr, the clock never read, nothing printed. -/
theorem run_unreachable (e : QueueCli.Err) (ms : Nat) (days : Option Nat) (t : Bool) :
    (run (tracePorts (.error e) ms) days t).run [] = (e.exit, [.outcomes, .errLine e.message]) := by
  simp [run, tracePorts, StateT.run, bind, pure, StateT.bind, StateT.pure, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet]

/-- A store that answers: the document is printed ONCE, and the exit is 0. -/
theorem run_prints_once (lines : List String) (ms : Nat) (days : Option Nat) :
    (run (tracePorts (.ok lines) ms) days false).run [] =
      (QueueCli.exitOk, [.outcomes, .now, .out (render (report (windowOf days (ms / 1000) (readAll lines).1) (readAll lines).1) (readAll lines).2)]) := by
  simp [run, tracePorts, StateT.run, bind, pure, StateT.bind, StateT.pure, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet]

end LungSpec.HealthRun
