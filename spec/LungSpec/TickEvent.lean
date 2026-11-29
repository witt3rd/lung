import Lean.Data.Json
import VbmDispatcher
import LungSpec.JsonBridge
/-! # LungSpec.TickEvent: a tick's facts as one typed event, with a round trip (telemetry audit item 5, G2; UNWIRED)

A tick (`VbmDispatcher.Tick`) ends in a `TickResult`, and the prose line it prints says only `skipped`, `idle`, `unreachable` or the claim: not WHICH guard refused, not how much was waiting, not when, not where
(docs/studies/telemetry-audit/README.md, rows 17 and 19, gap G2, note N4). This module states the tick's facts as data: the eight guards of `Pool.ready` as a record, the guards that fail as a list, the counts
of the queue, and one event with a JSON line and a decoder. **Nothing imports it** (item 5 lands the spec first; the wiring is item 6, `Lung.DispatchTick` and `ServeMain`).

* **The guards** (`Guards`, `Guard`): the eight tests of `VbmDispatcher.Pool.ready` (the off switch, draining, the slice's CPU pressure, the slice's memory use, free disk, free memory, the machine's CPU pressure,
  the machine's memory stall), each a field that is `true` when the guard PASSES. `Guards.of` reads them from the same `Params`, `Quals` and `Local` the guard reads; none is re-derived by hand: `Guards.ready_of` proves
  that the record's conjunction IS `Pool.ready`.
* **`failing`** is the list of guards that do not pass, in the order of `Guard.all`. **`failing_nil_iff`: `failing = [] ↔ Pool.ready = true`**. A guard is on the list exactly when its test fails (`mem_failing_off`,
  `mem_failing_sysCpu`), and the tick machine skips exactly when the list is not empty (`step_skipped_iff`).
* **The counts** (`Counts`): `claimable` (the entries `Pool.Queue.canClaim` and not `deferred` for this host: the queue's side, apart from the host's guards, so a skipped tick with `claimable > 0` is "idle capacity with
  ready work"), `held` (entries a host holds) and `claimed` (what THIS tick claimed: 1 for `started`, else 0: `claimed_iff`, `claimed_le_one`). `choose_isSome_iff`: the machine chooses an item exactly when the guards pass and
  `claimable` is positive, so `claimable` is exact, not an upper bound.
* **The event** (`TickEvent`): the host's id, the UTC time (a PARAMETER of the builder, never read from a clock here: milliseconds since the Unix epoch), the failing guards, the counts and what the tick did (`TickResult`).
  `build` makes it from the readings, the queue and the result (`build_failing_nil_iff`: its `failing` is empty exactly when the host was ready).
* **The line** (`TickEvent.toJson`, `TickEvent.ofJson`, `TickEvent.line`): ONE JSON object per tick. **The key names are a format WE define and are the WIRE CONTRACT of the telemetry**: `ev` (always `"tick"`), `t`, `host`,
  `end` (`started`, `skipped`, `idle` or `storeUnreachable`), `item`, `msg`, `gen` (numbers when `end` is `started`, else `null`), `failing` (the guard names, array), `claimable`, `held`, `claimed`. A reader
  or a writer of the line changes with this file. The guard names are `Guard.name`. **The decoder is strict**: a missing key, a key of the wrong type, an unknown `ev`, `end` or guard name is refused (`none`), never defaulted.
  **`event_roundtrip`: `TickEvent.ofJson e.toJson = some e`** for every event, at the level of JSON values (turning a value into bytes and back is the toolchain's `Json.compress` and `Json.parse`, as in every codec here).
  `Guard.ofName_name` and `Guard.name_inj` make the guard names a bijection.
* **Witnesses**: a tick that claimed (`claimed_witness`: one item claimable, none held, `claimed = 1`, no guard failing) and a tick that was idle for a named guard (`idle_witness`: the machine's CPU pressure at its
  ceiling, so `failing = [.sysCpuPressure]` while one item waited); `choose_isSome_witness` and the round trip of each (`claimed_roundtrip_witness`, `idle_roundtrip_witness`).

Not proved: that the interpreter reads the readings it hands over or prints the line (item 6); that `Json.compress` and `Json.parse` are inverse (the toolchain); that the clock the caller reads is UTC. -/
open Lean

namespace LungSpec.TickEvent
open VbmDispatcher Pool

/-! ## The eight guards -/

/-- The eight tests of `Pool.ready`, one constructor each. -/
inductive Guard where
  | off | draining | cpuPressure | memUsedPermille | diskFree | memFree | sysCpuPressure | sysMemPressure
  deriving DecidableEq, Repr

def Guard.all : List Guard :=
  [.off, .draining, .cpuPressure, .memUsedPermille, .diskFree, .memFree, .sysCpuPressure, .sysMemPressure]

theorem Guard.mem_all (g : Guard) : g ∈ Guard.all := by cases g <;> simp [Guard.all]

/-- The wire name of a guard: part of the telemetry's contract. -/
def Guard.name : Guard → String
  | .off => "off"
  | .draining => "draining"
  | .cpuPressure => "cpuPressure"
  | .memUsedPermille => "memUsedPermille"
  | .diskFree => "diskFree"
  | .memFree => "memFree"
  | .sysCpuPressure => "sysCpuPressure"
  | .sysMemPressure => "sysMemPressure"

/-- The guard a name stands for; `none` for a word that names no guard (never a default). -/
def Guard.ofName (n : String) : Option Guard := Guard.all.find? fun g => g.name == n

theorem Guard.ofName_name (g : Guard) : Guard.ofName g.name = some g := by cases g <;> decide

theorem Guard.name_inj {a b : Guard} (h : a.name = b.name) : a = b := by
  have := Guard.ofName_name a
  rw [h, Guard.ofName_name b] at this
  exact (Option.some.inj this).symm

/-- What `Pool.ready` reads, one field per test; a field is `true` when its guard PASSES. -/
structure Guards where
  notOff : Bool
  notDraining : Bool
  cpuUnder : Bool
  memUsedUnder : Bool
  diskEnough : Bool
  memEnough : Bool
  sysCpuUnder : Bool
  sysMemUnder : Bool
  deriving DecidableEq, Repr

/-- The tests, from the same `Params`, `Quals` and `Local` that `Pool.ready` reads. -/
def Guards.of (pr : Params) (me : Quals) (lc : Local) : Guards :=
  ⟨!lc.off, !me.draining, lc.cpuPressure < pr.pressureCeil, lc.memUsedPermille < pr.memCeil,
   pr.diskFloor ≤ lc.diskFreeGb, pr.memFloor ≤ lc.memFreeGb, lc.sysCpuPressure < pr.sysCpuCeil, lc.sysMemPressure < pr.sysMemCeil⟩

def Guards.passes (g : Guards) : Guard → Bool
  | .off => g.notOff
  | .draining => g.notDraining
  | .cpuPressure => g.cpuUnder
  | .memUsedPermille => g.memUsedUnder
  | .diskFree => g.diskEnough
  | .memFree => g.memEnough
  | .sysCpuPressure => g.sysCpuUnder
  | .sysMemPressure => g.sysMemUnder

/-- The host is ready: every guard passes. -/
def Guards.ready (g : Guards) : Bool := Guard.all.all g.passes

/-- The guards that do not pass, in the order of `Guard.all`. -/
def Guards.failing (g : Guards) : List Guard := Guard.all.filter fun x => !g.passes x

/-- **The record's conjunction IS the dispatcher's guard.** -/
theorem Guards.ready_of (pr : Params) (me : Quals) (lc : Local) : (Guards.of pr me lc).ready = Pool.ready pr me lc := by
  simp only [Guards.ready, Guard.all, Guards.of, Guards.passes, Pool.ready, List.all_cons, List.all_nil, Bool.and_true, Bool.and_assoc]

/-- **`failing = [] ↔ ready`**, for a record. -/
theorem Guards.failing_nil_iff (g : Guards) : g.failing = [] ↔ g.ready = true := by
  simp only [Guards.failing, Guards.ready, List.filter_eq_nil_iff, List.all_eq_true, Bool.not_eq_true']
  constructor
  · intro h x hx; simpa using h x hx
  · intro h x hx; simpa using h x hx

/-- The guards of a tick that fail, computed from the tick's own readings. -/
def failing (pr : Params) (me : Quals) (lc : Local) : List Guard := (Guards.of pr me lc).failing

/-- **`failing = [] ↔ Pool.ready = true`** (audit G2). -/
theorem failing_nil_iff (pr : Params) (me : Quals) (lc : Local) : failing pr me lc = [] ↔ Pool.ready pr me lc = true := by
  rw [failing, Guards.failing_nil_iff, Guards.ready_of]

/-- A guard is on the list exactly when its test does not pass. -/
theorem mem_failing (pr : Params) (me : Quals) (lc : Local) (x : Guard) :
    x ∈ failing pr me lc ↔ (Guards.of pr me lc).passes x = false := by
  simp [failing, Guards.failing, Guard.mem_all]

theorem mem_failing_off (pr : Params) (me : Quals) (lc : Local) : Guard.off ∈ failing pr me lc ↔ lc.off = true := by
  rw [mem_failing]; simp [Guards.of, Guards.passes]

theorem mem_failing_sysCpu (pr : Params) (me : Quals) (lc : Local) :
    Guard.sysCpuPressure ∈ failing pr me lc ↔ pr.sysCpuCeil ≤ lc.sysCpuPressure := by
  rw [mem_failing]; simp [Guards.of, Guards.passes]

/-- **The tick machine skips exactly when a guard fails.** -/
theorem step_skipped_iff (cfg : TickConfig) (lc : Local) :
    (Tick.step cfg .reading (.readings lc)).1 = .ended .skipped ↔ failing cfg.params cfg.me lc ≠ [] := by
  have h := failing_nil_iff cfg.params cfg.me lc
  by_cases hr : Pool.ready cfg.params cfg.me lc = true
  · simp [Tick.step, hr] at h ⊢
    exact h
  · have hf : ¬ failing cfg.params cfg.me lc = [] := fun e => hr (h.mp e)
    simp [Tick.step, hr, hf]

/-! ## The counts -/

/-- What a tick saw in the queue and did to it. -/
structure Counts where
  /-- Entries this host could claim now (`canClaim`, not `deferred`), whatever its own guards say. -/
  claimable : Nat
  /-- Entries a host holds (claimed, running or gated). -/
  held : Nat
  /-- Entries THIS tick claimed: 1 when it started one, else 0. -/
  claimed : Nat
  deriving DecidableEq, Repr

def claimableCount (pr : Params) (q : Queue) (me : Quals) (lc : Local) : Nat :=
  (q.entries.filter fun e => q.canClaim e me && !deferred pr lc.now me e).length

def heldCount (q : Queue) : Nat := (q.entries.filter fun e => e.state.holder?.isSome).length

def claimedBy : TickResult → Nat
  | .started _ _ _ => 1
  | _ => 0

theorem claimed_le_one (r : TickResult) : claimedBy r ≤ 1 := by cases r <;> simp [claimedBy]

theorem claimed_iff (r : TickResult) : claimedBy r = 1 ↔ ∃ i m g, r = .started i m g := by
  cases r <;> simp [claimedBy]

theorem claimed_iff_witness : claimedBy (.started 1 2 3) = 1 := rfl

/-- **`claimable` is exact**: the machine's `choose` finds an item exactly when the guards pass and one is claimable. -/
theorem choose_isSome_iff (pr : Params) (q : Queue) (me : Quals) (lc : Local) :
    (choose pr q me lc).isSome = true ↔ Pool.ready pr me lc = true ∧ 0 < claimableCount pr q me lc := by
  unfold choose claimableCount
  by_cases hr : Pool.ready pr me lc = true
  · simp only [hr, Bool.not_true, Bool.false_eq_true, ↓reduceIte, true_and]
    generalize (q.entries.filter fun e => q.canClaim e me && !deferred pr lc.now me e) = l
    cases l with
    | nil => simp [best?]
    | cons x xs => simp [best?]
  · simp [hr]

/-! ## The event -/

/-- One tick's facts. `t` is the UTC time in milliseconds since the Unix epoch, given by the caller. -/
structure TickEvent where
  host : String
  t : Nat
  failing : List Guard
  counts : Counts
  did : TickResult
  deriving DecidableEq, Repr

/-- The event of a tick, from its readings and the queue it saw. The time and the host's id are parameters: nothing here reads a clock. -/
def build (host : String) (t : Nat) (pr : Params) (me : Quals) (lc : Local) (q : Queue) (did : TickResult) : TickEvent :=
  ⟨host, t, failing pr me lc, ⟨claimableCount pr q me lc, heldCount q, claimedBy did⟩, did⟩

theorem build_failing_nil_iff (host : String) (t : Nat) (pr : Params) (me : Quals) (lc : Local) (q : Queue) (did : TickResult) :
    (build host t pr me lc q did).failing = [] ↔ Pool.ready pr me lc = true :=
  failing_nil_iff pr me lc

/-! ## The JSON line: a format we define; its key names are the telemetry's wire contract -/

def endName : TickResult → String
  | .started _ _ _ => "started"
  | .skipped => "skipped"
  | .idle => "idle"
  | .storeUnreachable => "storeUnreachable"

def numOrNull : Option Nat → Json
  | some n => (n : Json)
  | none => Json.null

def itemOf : TickResult → Option Nat
  | .started i _ _ => some i
  | _ => none

def msgOf : TickResult → Option Nat
  | .started _ m _ => some m
  | _ => none

def genOf : TickResult → Option Nat
  | .started _ _ g => some g
  | _ => none

def TickEvent.fields (e : TickEvent) : List (String × Json) :=
  [("ev", Json.str "tick"), ("t", (e.t : Json)), ("host", Json.str e.host), ("end", Json.str (endName e.did)),
   ("item", numOrNull (itemOf e.did)), ("msg", numOrNull (msgOf e.did)), ("gen", numOrNull (genOf e.did)),
   ("failing", Json.arr (e.failing.toArray.map fun g => Json.str g.name)),
   ("claimable", (e.counts.claimable : Json)), ("held", (e.counts.held : Json)), ("claimed", (e.counts.claimed : Json))]

def TickEvent.keys : List String :=
  ["ev", "t", "host", "end", "item", "msg", "gen", "failing", "claimable", "held", "claimed"]

def TickEvent.toJson (e : TickEvent) : Json := Json.mkObj e.fields

/-- The line: the object as compact text. -/
def TickEvent.line (e : TickEvent) : String := e.toJson.compress

/-- A required string key. -/
def reqStr (j : Json) (k : String) : Option String := (j.getObjVal? k).toOption.bind (·.getStr?.toOption)

def resultOf (j : Json) : Option TickResult :=
  match reqStr j "end" with
  | none => none
  | some w =>
    if w == "started" then do
      let i ← LeanRecords.jreq j "item"
      let m ← LeanRecords.jreq j "msg"
      let g ← LeanRecords.jreq j "gen"
      pure (.started i m g)
    else if w == "skipped" then some .skipped
    else if w == "idle" then some .idle
    else if w == "storeUnreachable" then some .storeUnreachable
    else none

/-- The failing guards: an array of known guard names, every one of them. -/
def failingOf (j : Json) : Option (List Guard) :=
  match (j.getObjVal? "failing").toOption.bind (·.getArr?.toOption) with
  | none => none
  | some arr => arr.toList.mapM fun x => x.getStr?.toOption.bind Guard.ofName

/-- The strict decoder: every key required, an unknown word refused. -/
def TickEvent.ofJson (j : Json) : Option TickEvent := do
  let ev ← reqStr j "ev"
  if ev == "tick" then
    let host ← reqStr j "host"
    let t ← LeanRecords.jreq j "t"
    let did ← resultOf j
    let failing ← failingOf j
    let claimable ← LeanRecords.jreq j "claimable"
    let held ← LeanRecords.jreq j "held"
    let claimed ← LeanRecords.jreq j "claimed"
    pure ⟨host, t, failing, ⟨claimable, held, claimed⟩, did⟩
  else none

/-- Read a line: the toolchain's parse, then the decoder. -/
def TickEvent.ofLine (s : String) : Option TickEvent :=
  match Json.parse s with
  | .ok j => TickEvent.ofJson j
  | .error _ => none

theorem TickEvent.get {e : TickEvent} {k : String} {v : Json} (hm : (k, v) ∈ e.fields) : e.toJson.getObjVal? k = .ok v :=
  LeanRecords.mkObj_get e.fields TickEvent.keys rfl (by decide) hm

theorem reqStr_of {j : Json} {k s : String} (h : j.getObjVal? k = .ok (Json.str s)) : reqStr j k = some s := by
  unfold reqStr; rw [h]; rfl

theorem mapM_names (l : List Guard) :
    (l.toArray.map fun g => Json.str g.name).toList.mapM (fun x => x.getStr?.toOption.bind Guard.ofName) = some l := by
  rw [Array.toList_map, List.toList_toArray]
  induction l with
  | nil => rfl
  | cons g gs ih =>
    have hg : (Json.str g.name).getStr?.toOption.bind Guard.ofName = some g := Guard.ofName_name g
    simp only [List.map_cons, List.mapM_cons, ih, hg]
    rfl

theorem failingOf_of {j : Json} {l : List Guard}
    (h : j.getObjVal? "failing" = .ok (Json.arr (l.toArray.map fun g => Json.str g.name))) : failingOf j = some l := by
  unfold failingOf
  rw [h]
  exact mapM_names l

theorem resultOf_end (did : TickResult) (j : Json) (hend : j.getObjVal? "end" = .ok (Json.str (endName did)))
    (hi : j.getObjVal? "item" = .ok (numOrNull (itemOf did))) (hm : j.getObjVal? "msg" = .ok (numOrNull (msgOf did)))
    (hg : j.getObjVal? "gen" = .ok (numOrNull (genOf did))) : resultOf j = some did := by
  have hs := reqStr_of hend
  cases did with
  | started i m g =>
    simp only [numOrNull, itemOf, msgOf, genOf] at hi hm hg
    simp [resultOf, hs, endName, LeanRecords.jreq_of hi, LeanRecords.jreq_of hm, LeanRecords.jreq_of hg]
  | skipped => simp [resultOf, hs, endName]
  | idle => simp [resultOf, hs, endName]
  | storeUnreachable => simp [resultOf, hs, endName]

/-- **What the tick writes, it reads back**: for every event, as a JSON value. -/
theorem event_roundtrip (e : TickEvent) : TickEvent.ofJson e.toJson = some e := by
  have h0 : e.toJson.getObjVal? "ev" = .ok (Json.str "tick") := TickEvent.get (by simp [TickEvent.fields])
  have h1 : e.toJson.getObjVal? "t" = .ok (e.t : Json) := TickEvent.get (by simp [TickEvent.fields])
  have h2 : e.toJson.getObjVal? "host" = .ok (Json.str e.host) := TickEvent.get (by simp [TickEvent.fields])
  have h3 : e.toJson.getObjVal? "end" = .ok (Json.str (endName e.did)) := TickEvent.get (by simp [TickEvent.fields])
  have h4 : e.toJson.getObjVal? "item" = .ok (numOrNull (itemOf e.did)) := TickEvent.get (by simp [TickEvent.fields])
  have h5 : e.toJson.getObjVal? "msg" = .ok (numOrNull (msgOf e.did)) := TickEvent.get (by simp [TickEvent.fields])
  have h6 : e.toJson.getObjVal? "gen" = .ok (numOrNull (genOf e.did)) := TickEvent.get (by simp [TickEvent.fields])
  have h7 : e.toJson.getObjVal? "failing" = .ok (Json.arr (e.failing.toArray.map fun g => Json.str g.name)) :=
    TickEvent.get (by simp [TickEvent.fields])
  have h8 : e.toJson.getObjVal? "claimable" = .ok (e.counts.claimable : Json) := TickEvent.get (by simp [TickEvent.fields])
  have h9 : e.toJson.getObjVal? "held" = .ok (e.counts.held : Json) := TickEvent.get (by simp [TickEvent.fields])
  have h10 : e.toJson.getObjVal? "claimed" = .ok (e.counts.claimed : Json) := TickEvent.get (by simp [TickEvent.fields])
  have hr := resultOf_end e.did e.toJson h3 h4 h5 h6
  have hf := failingOf_of h7
  simp only [TickEvent.ofJson, reqStr_of h0, reqStr_of h2, LeanRecords.jreq_of h1, LeanRecords.jreq_of h8, LeanRecords.jreq_of h9,
    LeanRecords.jreq_of h10, hr, hf, bind, Option.bind, pure]
  obtain ⟨host, t, failing, ⟨c1, c2, c3⟩, did⟩ := e
  simp

/-! ## Witnesses -/

/-- A ready host, an idle slice with headroom, one claimable item and one that waits for it (`pr₀`, `lc₀`, `mk`, `item` are `Pool`'s own examples). -/
def witnessQueue : Queue := mk [item 1, item 2 1 [] [1]]

/-- A tick that claimed item 1: no guard failing, one claimable, none held, one claimed. -/
def claimedEvent : TickEvent := build "h1" 1700000000000 pr₀ (hq 1) (lc₀ 5) witnessQueue (.started 1 7 1)

theorem claimed_witness :
    claimedEvent = ⟨"h1", 1700000000000, [], ⟨1, 0, 1⟩, .started 1 7 1⟩ := by decide

/-- The machine's CPU pressure at its ceiling (`pr₀.sysCpuCeil = 500`): the host is skipped for that guard alone, while one item waits. -/
def idleEvent : TickEvent :=
  build "h1" 1700000020000 pr₀ (hq 1) { lc₀ 6 with sysCpuPressure := 500 } witnessQueue .skipped

theorem idle_witness :
    idleEvent = ⟨"h1", 1700000020000, [.sysCpuPressure], ⟨1, 0, 0⟩, .skipped⟩ := by decide

/-- Non-vacuity of `choose_isSome_iff`: the guards pass and one item is claimable, and the machine chooses it. -/
theorem choose_isSome_witness : choose pr₀ witnessQueue (hq 1) (lc₀ 5) = some 1 ∧ 0 < claimableCount pr₀ witnessQueue (hq 1) (lc₀ 5) := by decide

theorem claimed_roundtrip_witness : TickEvent.ofJson claimedEvent.toJson = some claimedEvent := event_roundtrip _

theorem idle_roundtrip_witness : TickEvent.ofJson idleEvent.toJson = some idleEvent := event_roundtrip _

/-- Non-vacuity of `step_skipped_iff`: a host with the machine's CPU pressure at its ceiling is skipped. -/
theorem step_skipped_witness :
    (Tick.step ⟨pr₀, hq 1⟩ .reading (.readings { lc₀ 6 with sysCpuPressure := 500 })).1 = .ended .skipped :=
  (step_skipped_iff _ _).mpr (by decide)

end LungSpec.TickEvent
