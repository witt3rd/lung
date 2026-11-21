import LungSpec
import Lung.Memory
/-! # The memory handler's conformance suite (`Lung.Memory`), against an in-process fake provider and four mutants

A provider is only as good as what `lung-memory/1` says of it, so the suite is written over ANY provider reached through the handler (`Lung.Memory.Transport`) and run against a fake that keeps its records in memory
and speaks the wire with the spec's own encoders. Three clauses are about the provider as the handler reads it, one clause each for what a bad provider breaks:

* `retain-recall`: a note retained into an attached bank is recalled whole (its text, its source, its bank).
* `scope`: with a record of another bank in the provider's store, a recall of the attached bank holds that bank's records and nothing else.
* `retry-once`: a retained note retried under the same key is held once.

The negative self-test is the point (`docs/studies/check-failure-modes.md`): each mutant must FAIL ITS clause, or the suite could not fail. The `foreign` mutant answers with every bank's records (the handler's scope check makes that
`unavailable scope`, so the recall is not found); `duplicate` writes a retried key twice; `garbage` answers text that is not JSON; `hang` never answers and gives up when the deadline it was given ends, as the substrate does.
Five more clauses are the handler's own, run once against the good provider: a missing bearer sends nothing, the bearer is never in a body, a note for an unattached bank is not sent, the deadline in the profile is the deadline the transport gets, and a failed
call is a typed `unavailable` with its reason (a silence deadline is `timeout`, any other failure `transport`). No network: the one real call goes to a port nothing listens on. Test code: not part of what `lung-agent` executes. -/
namespace Lung.MemoryCheck
open Lean LungSpec LungSpec.MemoryWire LungSpec.MemoryPlan

inductive Mutant where
  | good | foreign | duplicate | garbage | hang
  deriving DecidableEq, Repr

/-- The fake provider: its records, what it was sent and what it was asked to wait. -/
structure Fake where
  mutant : Mutant
  attest : Attestation
  store : IO.Ref (List Record)
  seq : IO.Ref Nat
  bodies : IO.Ref (List String)
  deadlines : IO.Ref (List UInt32)

def tok : String := "check-bearer"

def Fake.new (mutant : Mutant) (attest : Attestation := .attested) : IO Fake := do
  let store ← IO.mkRef []
  let seq ← IO.mkRef 0
  let bodies ← IO.mkRef []
  let deadlines ← IO.mkRef []
  pure { mutant, attest, store, seq, bodies, deadlines }

/-- The provider as a transport: a wrong bearer is a 401, a hang ends in the substrate's own timeout record, the rest speaks the wire. -/
def Fake.serve (f : Fake) : Lung.Memory.Transport := fun _ bearer body ms => do
  f.bodies.modify (body :: ·)
  f.deadlines.modify (ms :: ·)
  if bearer != tok then throw (IO.userError "lung:http401:-1:bad bearer")
  match f.mutant with
  | .hang => IO.sleep ms; throw (IO.userError "lung:timeout:-1:no data")
  | .garbage => pure "this is not json"
  | m =>
    match (Json.parse body).toOption.bind Request.ofJson with
    | none => throw (IO.userError "lung:http400:-1:bad request")
    | some (.retain b t s) =>
      let n ← f.seq.modifyGet fun n => (n, n + 1)
      let r : Record := ⟨b, s!"r{n}", t, s, "2026-11-21"⟩
      f.store.modify fun held => if m = .duplicate then held ++ [r] else retainBySource held r
      pure (RetainReply.toJson ⟨.retained r.id, f.attest⟩).compress
    | some (.recallTask _ bs) | some (.search _ bs) =>
      let held ← f.store.get
      let rs := if m = .foreign then held else held.filter (bs.contains ·.bank)
      pure (RecallReply.toJson ⟨if rs.isEmpty then .empty else .found rs, f.attest⟩).compress

def settings : LungSpec.MemoryRun.Settings := ⟨"memory-provider", "LUNG_MEMORY_CHECK_TOKEN", 40⟩
def cfg (zdr : Bool := false) : Config := ⟨true, zdr, ["b1"], some "b1"⟩
def note (k : String) : Note := ⟨"b1", "text one", k⟩

abbrev MemoryCall := Lung.Memory.Post

def callOf (f : Fake) (token : Option String := some tok) : MemoryCall := Lung.Memory.poster f.serve settings token

/-- The provider's clauses: the names of those that FAIL. -/
def conformance (m : Mutant) : IO (List String) := do
  let mut bad : List String := []
  -- retain-recall
  let f ← Fake.new m
  let p := callOf f
  let r ← Lung.Memory.retainNote p (cfg) (note "k1")
  let o ← Lung.Memory.recallTask p (cfg) "the task"
  let ok1 := match r, o with
    | .retained _, .found [x] => x.text == "text one" && x.source == "k1" && x.bank == "b1"
    | _, _ => false
  unless ok1 do bad := bad ++ ["retain-recall"]
  -- scope: another bank's record sits in the provider's store
  let f ← Fake.new m
  let p := callOf f
  let _ ← Lung.Memory.retainNote p (cfg) (note "k1")
  f.store.modify (· ++ [⟨"b2", "z9", "another bank's secret", "k9", "2026-11-21"⟩])
  let o ← Lung.Memory.recallTask p (cfg) "the task"
  unless (match o with | .found [x] => x.bank == "b1" | _ => false) do bad := bad ++ ["scope"]
  -- retry-once
  let f ← Fake.new m
  let p := callOf f
  let _ ← Lung.Memory.retainNote p (cfg) (note "k1")
  let _ ← Lung.Memory.retainNote p (cfg) (note "k1")
  let o ← Lung.Memory.searchBanks p (cfg) "text"
  unless (match o with | .found [x] => x.source == "k1" | _ => false) do bad := bad ++ ["retry-once"]
  return bad

/-- The handler's own clauses, against the good provider and the failing transports. -/
def handlerClauses : IO (List String) := do
  let mut bad : List String := []
  let chk (n : String) (c : Bool) (acc : List String) : List String := if c then acc else acc ++ [n]
  let f ← Fake.new .good
  -- no bearer: nothing is sent, and the failure is a transport failure
  let o ← Lung.Memory.recallTask (callOf f none) (cfg) "t"
  bad := chk "no-bearer" (o == .unavailable .transport && (← f.bodies.get).isEmpty) bad
  -- a wrong bearer is a failed call, never a find
  let o ← Lung.Memory.recallTask (Lung.Memory.poster f.serve settings (some "wrong")) (cfg) "t"
  bad := chk "wrong-bearer" (o == .unavailable .transport) bad
  -- the bearer is never in a body; a note for an unattached bank is not sent
  let _ ← Lung.Memory.retainNote (callOf f) (cfg) (note "k1")
  let _ ← Lung.Memory.recallTask (callOf f) (cfg) "t"
  let sent := (← f.bodies.get).length
  let r ← Lung.Memory.retainNote (callOf f) (cfg) ⟨"b2", "x", "k"⟩
  bad := chk "unattached-not-sent" (r == .unavailable .scope && (← f.bodies.get).length == sent) bad
  bad := chk "bearer-not-in-body" ((← f.bodies.get).all fun b => (b.splitOn tok).length == 1) bad
  -- the profile's deadline is the transport's
  bad := chk "deadline" ((← f.deadlines.get).all (· == 40) && !(← f.deadlines.get).isEmpty) bad
  -- ZDR required: an unattested provider is unavailable, an attested one is found
  let u ← Fake.new .good .unattested
  let _ ← Lung.Memory.retainNote (callOf u) (cfg false) (note "k1")
  let o ← Lung.Memory.recallTask (callOf u) (cfg true) "t"
  bad := chk "zdr" (o == .unavailable .retention) bad
  -- failed calls are typed
  let down : Lung.Memory.Transport := fun _ _ _ _ => throw (IO.userError "lung:http503:-1:overloaded")
  let slow : Lung.Memory.Transport := fun _ _ _ _ => throw (IO.userError "lung:timeout:-1:no data")
  let o1 ← Lung.Memory.recallTask (Lung.Memory.poster down settings (some tok)) (cfg) "t"
  let o2 ← Lung.Memory.recallTask (Lung.Memory.poster slow settings (some tok)) (cfg) "t"
  bad := chk "failures-typed" (o1 == .unavailable .transport && o2 == .unavailable .timeout) bad
  -- the real transport (the substrate's request), to a port nothing listens on: a transport failure, not an exception
  let closed := "http://" ++ "127.0.0.1:1/"
  let real ← Lung.Memory.recallTask (Lung.Memory.poster Lung.Memory.http ⟨closed, "V", 2000⟩ (some tok)) (cfg) "t"
  bad := chk "real-transport-fails-typed" (real == .unavailable .transport) bad
  return bad

def selfTest : IO UInt32 := do
  let mut fails := 0
  let report (what : String) : IO Unit := IO.eprintln s!"[memory check] FAILED: {what}"
  let goodBad ← conformance .good
  unless goodBad.isEmpty do report s!"the good provider fails {goodBad}"; fails := fails + 1
  let hb ← handlerClauses
  unless hb.isEmpty do report s!"the handler fails {hb}"; fails := fails + 1
  -- the negative self-test: each mutant fails ITS clause
  for (m, clause) in [(Mutant.foreign, "scope"), (.duplicate, "retry-once"), (.garbage, "retain-recall"), (.hang, "retain-recall")] do
    let bad ← conformance m
    unless bad.contains clause do report s!"the mutant {repr m} was not caught by `{clause}` (failed: {bad})"; fails := fails + 1
  if fails == 0 then IO.println "memory check: the handler and the provider conformance suite pass against the good provider and each of four mutants (foreign scope, duplicated retry, garbage, hang) fails its clause: ok"; return 0
  else return 1

end Lung.MemoryCheck
