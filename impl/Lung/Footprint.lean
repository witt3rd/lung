import Lung.Interp
import Lung.Env
open LungSpec LungSpec.System

/-! The per-agent footprint probe (scripts/fgate.sh; docs/measurements.md). A measurement tool, not part of the agent: no module imports it, so
`lung-agent` never reaches it (the closure gate's numbers do not move) and no boundary is crossed except the test-only counting allocator
(`scripts/fgate-shim.c`, linked by the `lung-footprint` target and by nothing shipped). Deterministic: one thread, no clock, no I/O but stdout.
Prints `key value` lines: m1 live bytes per parked agent, m2 live bytes per agent per tool turn, m3 allocations and bytes of one pure turn at depth 0/50/200. -/

/-- 0 = allocations so far, 1 = bytes allocated so far, 2 = live bytes. -/
@[extern "fp_stat"] opaque fpStat (what : UInt32) : IO Nat
/-- Forces its argument (computed before the call, never floated past a counter read or dropped as dead). -/
@[extern "fp_touch"] opaque fpTouch (h : @& Host) : IO Unit
/-- Zero, unknown to the compiler: added to a seed so that no agent is a closed term. -/
@[extern "fp_zero"] opaque fpZero : IO Nat

def prof : Profile := Lung.Interp.profileOf {} 3

partial def settle (p : Profile) (h : Host) : Host :=
  match hostStep p h [] with | none => h | some (h', _) => settle p h'

/-- One tool turn: the model replies with one call, the tool answers, the machine issues the next call. -/
def toolTurn (p : Profile) (h : Host) (i : Nat) : Host :=
  let h := settle p (h.enqueue [(.llmReply (.ref (10 + 2 * i) 8) 20 [⟨i, 1, 3⟩] false, none)])
  settle p (h.enqueue [(.toolDone ⟨i, .ok 4⟩ (11 + 2 * i) 4, none)])

/-- A commissioned agent with a model call in flight, `depth` tool turns old; distinct per `k` (or the compiler shares one closed term). -/
@[noinline] def mkAgent (p : Profile) (k depth : Nat) : Host :=
  let a : Agent := { agentInit p with budget := p.limits.budget + k }
  (List.range depth).foldl (toolTurn p) (settle p { turn := { agent := a }, queue := [(.deliver .owner ⟨1, .ref 1 (10 + k % 7)⟩, none)] })

/-- Live bytes added by `n` agents `depth` turns old (the array is kept alive until measured). -/
def liveOf (p : Profile) (n depth : Nat) : IO Nat := do
  let z ← fpZero
  let before ← fpStat 2
  let mut arr : Array Host := Array.mkEmpty n
  for k in [0:n] do
    let a := mkAgent p (k + z) depth
    fpTouch a
    arr := arr.push a
  let after ← fpStat 2
  IO.eprintln s!"kept {arr.size}"
  return (after - before)

/-- Allocations and bytes of whatever `body` does between two counter reads. -/
@[noinline] def window (body : IO Unit) : IO (Nat × Nat) := do
  let a0 ← fpStat 0; let b0 ← fpStat 1
  body
  let a1 ← fpStat 0; let b1 ← fpStat 1
  return (a1 - a0, b1 - b0)

/-- One pure turn on an agent already `depth` turns old; what an empty window costs is measured and removed. -/
def turnAt (p : Profile) (depth : Nat) : IO (Nat × Nat) := do
  let z ← fpZero
  let r ← IO.mkRef (mkAgent p (1 + z) depth)
  fpTouch (← r.get)
  let (ca, cb) ← window (pure ())
  let (a, b) ← window (r.modify (toolTurn p · depth))
  fpTouch (← r.get)
  return (a - ca, b - cb)

def main (args : List String) : IO UInt32 := do
  let n := (args.headD "20000").toNat!
  let p := prof
  let l0 ← liveOf p n 0
  let l10 ← liveOf p n 10
  IO.println s!"agents {n}"
  IO.println s!"m1_bytes_per_agent {l0 / n}"
  IO.println s!"m2_bytes_per_turn {(l10 - l0) / (n * 10)}"
  for d in [0, 50, 200] do
    let (a, b) ← turnAt p d
    IO.println s!"m3_allocs_d{d} {a}"
    IO.println s!"m3_bytes_d{d} {b}"
  return 0
