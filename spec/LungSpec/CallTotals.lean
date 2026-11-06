import LungSpec.CallNumbers
/-! # The per-call numbers, read: rows, totals, the share of wall time in the model, and the table `lung-agent usage` prints

Part 2 of `LungSpec.CallNumbers` (the record and its codec). A journal's numbers are folded into **rows** (each call is a step: the tools that ran before it, the harness, the model; with the gate that ran after it, if it finished), the rows into **totals**, and the totals into the one
number the efficiency work is about: the share of wall time in model inference, with the split of the rest (tools, harness, retry waits).

What is proved: **the attach keeps every call record, in order, and never invents one** (`rows_calls`, `rows_length`); **the fold adds up** (`totals_nil`, `totals_append`: the totals of two runs are the sum of their totals);
wall time is its four parts (`wall_eq`); the share is at most all of it (`share_le`); a journal without numbers is said so (`render_empty`). What is not proved: the layout of the table (columns and padding), which is
pinned by the boundary check `scripts/test_percall.sh` against the real binary. -/
namespace LungSpec.CallNumbers
open LungSpec LungSpec.Records

/-! ## Rows: each call with what ran after it -/

/-- A call (one step of the run: the tools that ran before it, the harness, the model) and the gate that ran after it, if it finished. -/
structure Row where
  c : Call
  gateMs : Nat

/-- One record folded in (newest row first). A gate before any call belongs to no call and is dropped. -/
def step (acc : List Row) : Rec → List Row
  | .call c => ⟨c, 0⟩ :: acc
  | .gate ms => match acc with
    | [] => []
    | r :: more => { r with gateMs := r.gateMs + ms } :: more

def rows (rs : List Rec) : List Row := (rs.foldl step []).reverse

def Rec.call? : Rec → Option Call
  | .call c => some c
  | _ => none

theorem step_calls (acc : List Row) (r : Rec) :
    (step acc r).map (·.c) = (match r with | .call c => [c] | _ => []) ++ acc.map (·.c) := by
  cases r with
  | call c => rfl
  | gate ms => cases acc <;> simp [step]

theorem foldl_calls (rs : List Rec) : ∀ acc : List Row,
    (rs.foldl step acc).map (·.c) = (rs.filterMap Rec.call?).reverse ++ acc.map (·.c) := by
  induction rs with
  | nil => intro acc; simp
  | cons r rs ih =>
    intro acc
    rw [List.foldl_cons, ih, step_calls]
    cases r <;> simp [Rec.call?, List.filterMap_cons]

/-- **The attach keeps every call record, in order, and invents none.** -/
theorem rows_calls (rs : List Rec) : (rows rs).map (·.c) = rs.filterMap Rec.call? := by
  simp [rows, List.map_reverse, foldl_calls]

theorem rows_length (rs : List Rec) : (rows rs).length = (rs.filterMap Rec.call?).length := by
  have := congrArg List.length (rows_calls rs)
  simpa using this

/-- The numbers a journal holds, in order. -/
def recsOf (es : List Entry) : List Rec := es.filterMap Rec.ofEntry

/-! ## Totals -/

structure Totals where
  calls : Nat
  prompt : Nat
  cached : Nat
  completion : Nat
  reasoning : Nat
  units : Nat
  modelMs : Nat
  harnessMs : Nat
  waitMs : Nat
  toolMs : Nat
  toolCalls : Nat
  multi : Nat             -- replies with two or more tool calls
  conc : Nat              -- batches that ran concurrently
  deriving DecidableEq

def Totals.zero : Totals := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

def Totals.plus (a b : Totals) : Totals :=
  ⟨a.calls + b.calls, a.prompt + b.prompt, a.cached + b.cached, a.completion + b.completion, a.reasoning + b.reasoning, a.units + b.units,
   a.modelMs + b.modelMs, a.harnessMs + b.harnessMs, a.waitMs + b.waitMs, a.toolMs + b.toolMs, a.toolCalls + b.toolCalls, a.multi + b.multi, a.conc + b.conc⟩

def Row.toolMs (r : Row) : Nat := r.c.tools.wallMs + r.gateMs

def Row.totals (r : Row) : Totals :=
  ⟨1, r.c.prompt, r.c.cached, r.c.completion, r.c.reasoning.getD 0, r.c.units, r.c.modelMs, r.c.harnessMs, r.c.waitMs, r.toolMs, r.c.calls,
   if 2 ≤ r.c.calls then 1 else 0, if r.c.tools.wallMs ≠ 0 ∧ r.c.tools.conc then 1 else 0⟩

def totals (rs : List Row) : Totals := rs.foldr (fun r t => r.totals.plus t) Totals.zero

theorem Totals.plus_zero (a : Totals) : a.plus .zero = a := by cases a; simp [plus, zero]

theorem Totals.plus_assoc (a b c : Totals) : (a.plus b).plus c = a.plus (b.plus c) := by
  cases a; cases b; cases c; simp [plus, Nat.add_assoc]

theorem totals_nil : totals [] = .zero := rfl

/-- **The fold adds up**: the totals of two runs together are the sum of their totals. -/
theorem totals_append (a b : List Row) : totals (a ++ b) = (totals a).plus (totals b) := by
  induction a with
  | nil => simp [totals, Totals.zero, Totals.plus]
  | cons r a ih => simp only [totals, List.cons_append, List.foldr_cons] at ih ⊢; rw [ih, Totals.plus_assoc]

/-- Wall time: the model, the harness, the retry waits and the tools (gates included). -/
def Totals.wall (t : Totals) : Nat := t.modelMs + t.harnessMs + t.waitMs + t.toolMs

theorem wall_eq (t : Totals) : t.wall = t.modelMs + t.harnessMs + t.waitMs + t.toolMs := rfl

/-- The share of wall time in model inference, in tenths of a percent (0 for an empty run). -/
def Totals.share (t : Totals) : Nat := if t.wall = 0 then 0 else t.modelMs * 1000 / t.wall

theorem share_le (t : Totals) : t.share ≤ 1000 := by
  unfold Totals.share
  split
  · omega
  · rename_i h
    apply Nat.div_le_of_le_mul
    unfold Totals.wall at *
    omega

/-! ## The table `lung-agent usage` prints -/

def pad (w : Nat) (s : String) : String := "".pushn ' ' (w - s.length) ++ s

/-- Cache hit of a call in percent (the cached tokens are clamped to the prompt). -/
def hitPct (prompt cached : Nat) : Nat := if prompt = 0 then 0 else min cached prompt * 100 / prompt

def tenths (n : Nat) : String := s!"{n / 10}.{n % 10}"

def Row.toolNames (r : Row) : String :=
  let per := (r.c.tools.per.map fun (n, ms) => s!"{n}:{ms}").foldl (fun a b => if a.isEmpty then b else a ++ "," ++ b) ""
  let per := if r.gateMs = 0 then per else (if per.isEmpty then "" else per ++ " ") ++ s!"gate:{r.gateMs}"
  if per.isEmpty then "-" else per

def header : String :=
  pad 4 "#" ++ pad 8 "prompt" ++ pad 8 "cached" ++ pad 5 "hit%" ++ pad 7 "compl" ++ pad 7 "reason" ++ pad 8 "units" ++ pad 9 "model_ms" ++
  pad 8 "tool_ms" ++ pad 9 "harn_ms" ++ pad 8 "wait_ms" ++ pad 5 "n" ++ pad 5 "par" ++ pad 8 "t_s" ++ pad 14 "provider" ++ "  tools (ms)"

/-- One row; `t0` is the monotonic clock at the first response of the run (the table's `t_s` is seconds since it). -/
def Row.render (t0 i : Nat) (r : Row) : String :=
  pad 4 (toString i) ++ pad 8 (toString r.c.prompt) ++ pad 8 (toString r.c.cached) ++ pad 5 (toString (hitPct r.c.prompt r.c.cached)) ++
  pad 7 (toString r.c.completion) ++ pad 7 ((r.c.reasoning.map toString).getD "?") ++ pad 8 (toString r.c.units) ++ pad 9 (toString r.c.modelMs) ++
  pad 8 (toString r.toolMs) ++ pad 9 (toString r.c.harnessMs) ++ pad 8 (toString r.c.waitMs) ++ pad 5 (toString r.c.calls) ++
  pad 5 (if r.c.tools.wallMs ≠ 0 ∧ r.c.tools.conc then "yes" else "no") ++ pad 8 (tenths ((r.c.mono - t0) / 100)) ++ pad 14 (r.c.provider.getD "?") ++ "  " ++ r.toolNames ++ (if r.c.ok then "" else "  FAILED")

/-- What a journal without per-call records says (an older journal, or a run that made no model call). -/
def noNumbers : String := "no per-call numbers in this journal"

/-- The whole report: a table of the calls, then the totals, the one number (the share of wall time in model inference) and the split of the rest. -/
def render (rs : List Row) : List String :=
  if rs.isEmpty then [noNumbers] else
  let t := totals rs
  let t0 := (rs.head?.map (·.c.mono)).getD 0
  let part (name : String) (ms : Nat) : String := s!"  {name}: {ms} ms ({tenths (if t.wall = 0 then 0 else ms * 1000 / t.wall)}%)"
  [header] ++ (rs.zipIdx.map fun (r, i) => r.render t0 (i + 1)) ++
  [s!"calls {t.calls}, wall {t.wall} ms, prompt {t.prompt} tokens, cached {t.cached} ({hitPct t.prompt t.cached}%), completion {t.completion}, reasoning {t.reasoning}, units {t.units}",
   s!"tool calls {t.toolCalls}, replies with several tool calls {t.multi}, batches run concurrently {t.conc}",
   s!"share of wall time in model inference: {tenths t.share}%",
   "the rest:", part "tools" t.toolMs, part "harness" t.harnessMs, part "waiting" t.waitMs]

/-- **A journal without numbers is said so**, not shown as a run of zeros. -/
theorem render_empty : render [] = [noNumbers] := rfl

