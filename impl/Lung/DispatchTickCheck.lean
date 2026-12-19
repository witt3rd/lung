import Lung.DispatchTick
import LeanJson.Compat
import LungSpec.TickEvent
/-! # The dispatcher's tick against a fake queue

The queue is a fake psql that serves the snapshot, the outcomes and the claim by the query it reads (and logs every call), the host's readings come from fixture files, and the profile is real JSON. Checked: a tick claims exactly the item
`choose` returns (the higher priority of two), by name, from the queue it was told; a host that is off reads no queue at all; a lost race reads again and, the item now held by another host, ends idle; an unreachable queue and a row that cannot be read
each end `storeUnreachable`; a profile missing a number is refused by name; and the command line's exit codes. The suite shows it can fail: a tick that ignores the off switch and one that asks the wrong queue are each caught.
Test code: not part of what `lung-agent` executes. -/
namespace Lung.DispatchTickCheck
open LeanJson.Compat VbmDispatcher Lung.DispatchTick

def has (s sub : String) : Bool := (s.splitOn sub).length > 1
def count (s sub : String) : Nat := (s.splitOn sub).length - 1

def profileJson : Json :=
  Json.mkObj [("id", "h1"), ("labels", Json.arr #["lean"]), ("quantum", 600), ("patience", 120), ("pressureCeil", 250), ("memCeil", 750), ("diskFloorGB", 0), ("memFloorGB", 0), ("sysCpuCeil", 300), ("sysMemCeil", 100), ("claim_reserve_gb", 0)]

def row (msg : Nat) (id : String) (prio : Nat) (visible : Bool := true) (host : Option String := none) (extra : List (String × Json) := []) (deps : Array Json := #[]) : String :=
  (Json.mkObj [("msg_id", msg), ("gen", if visible then 0 else 1), ("visible", visible), ("exhausted", false), ("host", match host with | some h => Json.str h | none => Json.null),
    ("enq_at", 1000), ("vt_at", if visible then 1000 else 3000), ("db_now", 2000),
    ("body", Json.mkObj (([("id", Json.str id), ("deps", Json.arr deps), ("keys", Json.arr #[]), ("class", "impl"), ("needs", Json.arr #["lean"]), ("project", "lung"), ("retries", (1:Nat)), ("priority", prio)] : List (String × Json)) ++ extra))]).compress

/-- A scratch directory with a fake psql: snapshot reads answer `snap.N` (the last one repeats), outcomes `outs`, claims `claim.out`; every call is logged. -/
def withScratch {α : Type} (snaps : List (List String)) (outs : List String) (claimOut : String) (psqlExit : Nat) (act : String → IO α) : IO α := do
  let dir := s!"{(← IO.getEnv "TMPDIR").getD "/tmp"}/dispatch-tick-{← IO.monoNanosNow}"
  IO.FS.createDirAll dir
  for (rows, i) in snaps.zipIdx do IO.FS.writeFile s!"{dir}/snap.{i + 1}" ("\n".intercalate rows ++ "\n")
  IO.FS.writeFile s!"{dir}/snap.last" ("\n".intercalate (snaps.getLast?.getD []) ++ "\n")
  IO.FS.writeFile s!"{dir}/outs" ("\n".intercalate outs ++ "\n")
  IO.FS.writeFile s!"{dir}/claim.out" claimOut
  IO.FS.writeFile s!"{dir}/psql" (s!"#!/bin/sh\nq=$(cat)\nprintf '%s\\n' \"$@\" \"$q\" >> {dir}/log\nif [ {psqlExit} != 0 ]; then echo down >&2; exit {psqlExit}; fi\n" ++
    s!"case \"$q\" in\n *lung.snapshot*) n=$(cat {dir}/n 2>/dev/null || echo 0); n=$((n+1)); echo $n > {dir}/n; if [ -f {dir}/snap.$n ]; then cat {dir}/snap.$n; else cat {dir}/snap.last; fi;;\n *lung.outcomes*) cat {dir}/outs;;\n *lung.claim*) cat {dir}/claim.out;;\nesac\n")
  let rwx : IO.AccessRight := { read := true, write := true, execution := true }
  IO.setAccessRights s!"{dir}/psql" { user := rwx, group := rwx, other := rwx }
  try act dir finally IO.FS.removeDirAll dir

def profile₀ : Profile := { id := "h1", labels := ["lean"], params := ⟨600, 120, 250, 750, 0, 0, 300, 100⟩, claimReserveGb := 0 }

def envOf (dir : String) (queue : String := "pool") : Env :=
  { profile := profile₀, conn := { psql := #[s!"{dir}/psql"] }, queue, lease := 120, paths := { cgroupSlice := none, procPressure := s!"{dir}/no-pressure-files", offSwitch := s!"{dir}/off", diskDir := dir, now := 0 }, clock := pure 2000 }

def failures (run : Env → IO Result) : IO (List String) := do
  let badR ← IO.mkRef ([] : List String)
  let note (m : String) : IO Unit := badR.modify (· ++ [m])
  let claimed := "{\"msg_id\":9,\"gen\":1,\"body\":{\"id\":\"b\"}}\n"
  -- (a) two pending items: the higher priority is claimed, by name, from the queue named
  withScratch [[row 1 "a" 1, row 2 "b" 5]] [] claimed 0 fun dir => do
    let r ← run (envOf dir)
    match r.ended with
    | .started _ 9 1 => pure ()
    | other => note s!"(a) the tick ended {repr other}, not started with the store's message and generation"
    if r.claimed.map (·.1) != some "b" then note s!"(a) it claimed {r.claimed.map (·.1)}, not b (priority 5)"
    let log ← (IO.FS.readFile s!"{dir}/log") <|> pure ""
    if count log "id=b" != 1 || has log "id=a" then note "(a) the claim was not for exactly the chosen item"
    unless has log "q=pool" do note "(a) the queue named was not asked"
  -- Knowledge delivery must neither poison the next tick nor satisfy a code
  -- dependency. A pending investigation is reserved for a report supervisor.
  let investigation := row 3 "inspect" 10 (extra := [("deliverable", "finding")])
  let dependent := row 1 "a" 9 (deps := #["report"])
  let outcome := "{\"msg_id\":4,\"gen\":1,\"host\":\"x\",\"at\":1000,\"id\":\"report\",\"body\":{\"outcome\":\"finding\"}}"
  let tasks := [investigation, dependent, row 2 "b" 1]
  withScratch [tasks] [outcome] claimed 0 fun dir => do
    let r ← run (envOf dir)
    if r.claimed.map (·.1) != some "b" then note "(a2) investigation or its dependent displaced ordinary work"
  withScratch [tasks] [outcome.replace "finding" "landed"] claimed 0 fun dir => do
    let r ← run (envOf dir)
    if r.claimed.map (·.1) != some "a" then note "(a3) actual landed dependency did not unlock work"
  -- (b) the host is off: no queue is read at all
  withScratch [[row 1 "a" 1]] [] claimed 0 fun dir => do
    IO.FS.writeFile s!"{dir}/off" ""
    let r ← run (envOf dir)
    if r.ended != .skipped then note s!"(b) an off host ended {repr r.ended}"
    if (← (IO.FS.readFile s!"{dir}/log") <|> pure "") != "" then note "(b) an off host read the queue"
  -- (c) a lost race: the claim gives nothing, the queue is read again and the item is now held by another host: idle
  withScratch [[row 1 "a" 1], [row 1 "a" 1 (visible := false) (host := some "x")]] [] "" 0 fun dir => do
    let r ← run (envOf dir)
    if r.ended != .idle then note s!"(c) after a lost race the tick ended {repr r.ended}, not idle"
    let log ← (IO.FS.readFile s!"{dir}/log") <|> pure ""
    if count log "lung.snapshot" != 2 then note s!"(c) the queue was read {count log "lung.snapshot"} times, not twice"
  -- A full host leaves the item pending. A third (empty) snapshot makes the
  -- negative control finite even if the driver regresses to a busy retry.
  withScratch [[row 1 "a" 1], [row 1 "a" 1], []] [] "" 0 fun dir => do
    let r ← run (envOf dir)
    let log ← IO.FS.readFile s!"{dir}/log"
    if r.ended != .idle || r.claimed.isSome || count log "id=a" != 1 || count log "lung.snapshot" != 2 then
      note "(c2) a refused but still visible item must yield after one reread"
  let both := [row 1 "a" 9, row 2 "b" 1]
  withScratch [both, both, both, []] [] "" 0 fun dir => do
    let r ← run (envOf dir)
    let log ← IO.FS.readFile s!"{dir}/log"
    if r.ended != .idle || count log "id=a" != 1 || count log "id=b" != 1 || count log "lung.snapshot" != 3 then
      note "(c3) a visible refusal must neither starve the other candidate nor loop back to the first"
  -- (d) an unreachable queue, and a row that cannot be read: nothing started
  withScratch [[row 1 "a" 1]] [] claimed 2 fun dir => do
    if (← run (envOf dir)).ended != .storeUnreachable then note "(d) an unreachable queue did not end storeUnreachable"
  withScratch [["{\"msg_id\":1}"]] [] claimed 0 fun dir => do
    if (← run (envOf dir)).ended != .storeUnreachable then note "(d) a row that cannot be read did not end storeUnreachable"
    if has ((← (IO.FS.readFile s!"{dir}/log") <|> pure "")) "lung.claim" then note "(d) a claim was made over rows that could not be read"
  -- (e) nothing to choose
  withScratch [[]] [] claimed 0 fun dir => do
    if (← run (envOf dir)).ended != .idle then note "(e) an empty queue did not end idle"
  badR.get

/-- Typed TickEvent emission: started, skipped (off), idle and storeUnreachable each produce a round-trippable `TickEvent.line` whose decoded fields match the tick. -/
def tickEventFailures (run : Env → IO Result) : IO (List String) := do
  let badR ← IO.mkRef ([] : List String)
  let note (m : String) : IO Unit := badR.modify (· ++ [m])
  let claimed := "{\"msg_id\":9,\"gen\":1,\"body\":{\"id\":\"b\"}}\n"
  let checkEvent (label : String) (r : Result) (wantEnd : TickResult) (wantFailing : List LungSpec.TickEvent.Guard) (wantClaimable wantClaimed : Nat) : IO Unit := do
    match r.event with
    | none => note s!"{label}: missing TickEvent"
    | some ev =>
      match LungSpec.TickEvent.TickEvent.ofLine ev.line with
      | none => note s!"{label}: TickEvent.ofLine failed on {ev.line}"
      | some dec =>
        if dec != ev then note s!"{label}: round-trip mismatch"
        if dec.did != wantEnd then note s!"{label}: did={repr dec.did}, want {repr wantEnd}"
        if dec.failing != wantFailing then note s!"{label}: failing={repr dec.failing}, want {repr wantFailing}"
        if dec.counts.claimable != wantClaimable || dec.counts.claimed != wantClaimed then
          note s!"{label}: counts={repr dec.counts}, want claimable={wantClaimable} claimed={wantClaimed}"
  withScratch [[row 1 "a" 1]] [] claimed 0 fun dir => do
    let r ← run (envOf dir)
    checkEvent "started" r (.started 1 9 1) [] 1 1
  withScratch [[row 1 "a" 1]] [] claimed 0 fun dir => do
    IO.FS.writeFile s!"{dir}/off" ""
    let r ← run (envOf dir)
    checkEvent "skipped" r .skipped [.off] 0 0
  withScratch [[]] [] claimed 0 fun dir => do
    let r ← run (envOf dir)
    checkEvent "idle" r .idle [] 0 0
  withScratch [[row 1 "a" 1]] [] claimed 2 fun dir => do
    let r ← run (envOf dir)
    checkEvent "storeUnreachable" r .storeUnreachable [] 0 0
  badR.get

/-- The profile with the `addressed` switch on, and the env of a scratch directory under it. -/
def envOn (dir : String) : Env := { envOf dir with profile := { profile₀ with addressed := true } }

/-- Mutant: a filter that drops nothing. -/
def dropsNothing : Bool → Bool → List String → List String × List (String × LungSpec.Addressing.Refusal) := fun _ _ l => (l, [])

/-- Mutant: a filter that drops every row whose body has an `about` (and is blind to the rest of the address). -/
def dropsAbout : Bool → Bool → List String → List String × List (String × LungSpec.Addressing.Refusal) := fun _ _ l =>
  (l.filter fun line => match Json.parse line with
    | .ok j => match j.getObjVal? "body" with
      | .ok b => (b.getObjVal? "about").toOption.isNone
      | .error _ => true
    | .error _ => true, [])

/-- The claim reads the address (mesh wiring step 1): (a) today's items are claimed as before, flag on and off; (b) a steer of a held item is not claimed, and is claimed once its target has ended; (c) a malformed `to` is not claimed, the tick ends idle;
(d) a `to` is not claimed by a host without identities; and with the flag off every one of these rows is claimed as today. -/
def addressedFailures (run : Env → IO Result) : IO (List String) := do
  let badR ← IO.mkRef ([] : List String)
  let note (m : String) : IO Unit := badR.modify (· ++ [m])
  let claimed := "{\"msg_id\":9,\"gen\":1,\"body\":{\"id\":\"b\"}}\n"
  let chose (r : Result) : Option String := r.claimed.map (·.1)
  -- (a) today's items, flag on: the higher priority, as with the flag off
  withScratch [[row 1 "a" 1, row 2 "b" 5]] [] claimed 0 fun dir => do
    let r ← run (envOn dir)
    if chose r != some "b" then note s!"(a) flag on: claimed {chose r}, not b"
  -- (b) a steer of a held item (priority 9) is not claimed: the plain item is; the steer and the held target both stay
  let held := row 1 "t" 1 (visible := false) (host := some "x")
  let steer := row 2 "s" 9 (extra := [("about", "t")])
  withScratch [[held, steer, row 3 "n" 1]] [] claimed 0 fun dir => do
    let r ← run (envOn dir)
    if chose r != some "n" then note s!"(b) a steer of a held item: claimed {chose r}, not n"
  --     with the flag off the steer is an ordinary item, as today
  withScratch [[held, steer, row 3 "n" 1]] [] claimed 0 fun dir => do
    let r ← run { envOn dir with profile := profile₀ }
    if chose r != some "s" then note s!"(b) flag off: claimed {chose r}, not s (the old behaviour)"
  --     the target has ended (no live row): the steer is an ordinary item
  withScratch [[steer, row 3 "n" 1]] [] claimed 0 fun dir => do
    let r ← run (envOn dir)
    if chose r != some "s" then note s!"(b) a steer of an ended item: claimed {chose r}, not s"
  -- (c) a malformed `to`: nothing is claimed, the tick ends idle, the row stays
  withScratch [[row 1 "m" 5 (extra := [("to", (7 : Nat))])]] [] claimed 0 fun dir => do
    let r ← run (envOn dir)
    if r.ended != .idle then note s!"(c) a malformed `to` ended {repr r.ended}, not idle"
    if has ((← (IO.FS.readFile s!"{dir}/log") <|> pure "")) "lung.claim" then note "(c) a malformed `to` was claimed"
  -- (d) a `to` on a host without identities: not claimed; a plain item beside it is
  withScratch [[row 1 "w" 9 (extra := [("to", "cookie")]), row 2 "n" 1]] [] claimed 0 fun dir => do
    let r ← run (envOn dir)
    if chose r != some "n" then note s!"(d) a row with `to`: claimed {chose r}, not n"
  withScratch [[row 1 "w" 9 (extra := [("to", "cookie")])]] [] claimed 0 fun dir => do
    if (← run (envOn dir)).ended != .idle then note "(d) a lone row with `to` did not end idle"
    if has ((← (IO.FS.readFile s!"{dir}/log") <|> pure "")) "lung.claim" then note "(d) a row with `to` was claimed"
  -- (e) a host with `identities` serves the row with a `to` (it routes it at the launch); a malformed one is still refused and a steer of a held item still held
  let envIds (dir : String) : Env := { envOn dir with profile := { profile₀ with addressed := true, identities := true } }
  withScratch [[row 1 "w" 9 (extra := [("to", "cookie")]), row 2 "n" 1]] [] claimed 0 fun dir => do
    let r ← run (envIds dir)
    if chose r != some "w" then note s!"(e) a host with identities: claimed {chose r}, not w (the row with a `to`)"
  withScratch [[row 1 "m" 5 (extra := [("to", (7 : Nat))]), row 2 "n" 1]] [] claimed 0 fun dir => do
    let r ← run (envIds dir)
    if chose r != some "n" then note s!"(e) a host with identities: a malformed `to` made it claim {chose r}, not n"
  withScratch [[held, row 2 "s" 9 (extra := [("about", "t"), ("to", "cookie")]), row 3 "n" 1]] [] claimed 0 fun dir => do
    let r ← run (envIds dir)
    if chose r != some "n" then note s!"(e) a host with identities: a steer of a held item was claimed ({chose r})"
  badR.get

/-- Mutant: a filter that ignores the host's `identities` (it holds back every `to`, as a host without them does). -/
def ignoresIdentities : Bool → Bool → List String → List String × List (String × LungSpec.Addressing.Refusal) := fun _ on l => LungSpec.AddressedRows.filter false on l

/-- A fake slice (`memory.max` of 6 GiB, `memory.current` as given, no CPU pressure) in the scratch directory, and the env that reads it with `running` items live. -/
def envSlice (dir : String) (cur : Nat) (running : Nat) (reserve : Nat) : IO Env := do
  IO.FS.createDirAll s!"{dir}/slice"
  IO.FS.writeFile s!"{dir}/slice/memory.max" "6442450944\n"
  IO.FS.writeFile s!"{dir}/slice/memory.current" s!"{cur}\n"
  IO.FS.writeFile s!"{dir}/slice/cpu.pressure" "some avg10=0.00 avg60=0.00 avg300=0.00 total=0\nfull avg10=0.00 avg60=0.00 avg300=0.00 total=0\n"
  let e := envOf dir
  pure { e with profile := { profile₀ with claimReserveGb := reserve }, paths := { e.paths with cgroupSlice := some s!"{dir}/slice", running } }

/-- A host claims only when one more peak fits (`claim_reserve_gb`, `LungSpec.DispatchHostRead.reserveOk`): a limit of 6 GiB with one item running refuses a reserve of 5 (the tick is skipped and reads no queue), an idle slice admits it,
a slice already using 2 GiB refuses it, a reserve of 3 admits one running item (2 x 3 fits), and with explicit opt-out `0` one running item changes nothing. -/
def reserveFailures (run : Env → IO Result) : IO (List String) := do
  let badR ← IO.mkRef ([] : List String)
  let note (m : String) : IO Unit := badR.modify (· ++ [m])
  let claimed := "{\"msg_id\":9,\"gen\":1,\"body\":{\"id\":\"b\"}}\n"
  let case (name : String) (cur running : Nat) (reserve : Nat) (wantClaim : Bool) : IO Unit :=
    withScratch [[row 1 "a" 1, row 2 "b" 5]] [] claimed 0 fun dir => do
      let r ← run (← envSlice dir cur running reserve)
      let log ← (IO.FS.readFile s!"{dir}/log") <|> pure ""
      match wantClaim, r.ended with
      | true, .started _ 9 1 => pure ()
      | false, .skipped => if log != "" then note s!"{name}: a skipped tick read the queue"
      | _, other => note s!"{name}: the tick ended {repr other}, wanted {if wantClaim then "a claim" else "a skip"}"
  case "one running, reserve 5, limit 6" 0 1 5 false
  case "idle, reserve 5, limit 6" 0 0 5 true
  case "idle but 2 GiB in use, reserve 5, limit 6" 2147483648 0 5 false
  case "one running, reserve 3, limit 6" 0 1 3 true
  case "one running, explicit opt-out 0" 0 1 0 true
  badR.get

def cliCases : IO (List String) := do
  let badR ← IO.mkRef ([] : List String)
  let note (m : String) : IO Unit := badR.modify (· ++ [m])
  withScratch [[row 1 "a" 1]] [] "{\"msg_id\":9,\"gen\":1,\"body\":{}}\n" 0 fun dir => do
    IO.FS.writeFile s!"{dir}/profile.json" profileJson.compress
    let e := envOf dir
    if (← cli e.conn e.paths ["tick", s!"{dir}/profile.json", "pool", "120"]) != 0 then note "a won claim is not exit 0"
    if (← cli e.conn e.paths ["tick", s!"{dir}/profile.json", "pool", "soon"]) != 2 then note "a lease that is not a number is not exit 2"
    if (← cli e.conn e.paths ["bogus"]) != 2 then note "an unknown command is not exit 2"
    -- a profile missing a number is refused by name
    IO.FS.writeFile s!"{dir}/bad.json" ((Json.mkObj [("id", "h1"), ("labels", Json.arr #[])]).compress)
    if (← cli e.conn e.paths ["tick", s!"{dir}/bad.json", "pool", "120"]) != 2 then note "a profile missing its numbers is not exit 2"
    match Profile.ofJson profileJson with
    | .ok p => if p.id != profile₀.id || p.labels != profile₀.labels || p.params != profile₀.params then note "the profile JSON does not decode to the profile the suite assumes"
    | .error w => note s!"the suite's profile does not decode: {w}"
    match Profile.ofJson (Json.mkObj [("id", "h1"), ("labels", Json.arr #[]), ("quantum", 1)]) with
    | .error w => unless has w "patience" do note s!"the refusal does not name the missing key: {w}"
    | .ok _ => note "a profile missing numbers decoded"
    -- a `claim_reserve_gb` that is not a whole number is refused naming the key, and a profile missing `claim_reserve_gb` is refused naming it
    IO.FS.writeFile s!"{dir}/reserve.json" ((profileJson.setObjVal! "claim_reserve_gb" (Json.str "five")).compress)
    if (← cli e.conn e.paths ["tick", s!"{dir}/reserve.json", "pool", "120"]) != 2 then note "a claim_reserve_gb that is not a number is not exit 2"
    let noReserve := Json.mkObj [("id", "h1"), ("labels", Json.arr #["lean"]), ("quantum", 600), ("patience", 120), ("pressureCeil", 250), ("memCeil", 750), ("diskFloorGB", 0), ("memFloorGB", 0), ("sysCpuCeil", 300), ("sysMemCeil", 100)]
    match Profile.ofJson noReserve with
    | .error w => unless has w "claim_reserve_gb" do note s!"missing claim_reserve_gb refusal does not name the key: {w}"
    | .ok _ => note "a profile missing claim_reserve_gb decoded"
    IO.FS.writeFile s!"{dir}/off" ""
    if (← cli e.conn e.paths ["tick", s!"{dir}/profile.json", "pool", "120"]) != 10 then note "a tick that started nothing is not exit 10"
  withScratch [[row 1 "a" 1]] [] "" 2 fun dir => do
    IO.FS.writeFile s!"{dir}/profile.json" profileJson.compress
    let e := envOf dir
    if (← cli e.conn e.paths ["tick", s!"{dir}/profile.json", "pool", "120"]) != 3 then note "an unreachable queue is not exit 3"
  badR.get

def selfTest : IO UInt32 := do
  let mut bad := 0
  let honest ← failures tick
  unless honest.isEmpty do
    for l in honest do IO.eprintln s!"[dispatch-tick] {l}"
    bad := bad + 1
  -- the claim reads the address; today's cases hold with the flag on; and the suite catches a filter that drops nothing and one that drops every row with `about`
  let flagOn (e : Env) : IO Result := tick { e with profile := { e.profile with addressed := true } }
  let onFailures ← failures flagOn
  unless onFailures.isEmpty do
    for l in onFailures do IO.eprintln s!"[dispatch-tick] flag on: {l}"
    bad := bad + 1
  let ad ← addressedFailures tick
  unless ad.isEmpty do
    for l in ad do IO.eprintln s!"[dispatch-tick] {l}"
    bad := bad + 1
  if (← addressedFailures fun e => tick { e with addressed := dropsNothing }).isEmpty then IO.eprintln "[dispatch-tick] a filter that drops nothing passes (the suite cannot fail)"; bad := bad + 1
  if (← addressedFailures fun e => tick { e with addressed := dropsAbout }).isEmpty then IO.eprintln "[dispatch-tick] a filter that drops every row with `about` passes (the suite cannot fail)"; bad := bad + 1
  if (← addressedFailures fun e => tick { e with addressed := ignoresIdentities }).isEmpty then IO.eprintln "[dispatch-tick] a filter that ignores the host's identities passes (the suite cannot fail)"; bad := bad + 1
  -- the reserve of `claim_reserve_gb`: the cases hold, and a verdict that ignores the reserve fails them
  let rs ← reserveFailures tick
  unless rs.isEmpty do
    for l in rs do IO.eprintln s!"[dispatch-tick] {l}"
    bad := bad + 1
  let ignoresReserve (e : Env) : IO Result := tick { e with profile := { e.profile with claimReserveGb := 0 } }
  if (← reserveFailures ignoresReserve).isEmpty then IO.eprintln "[dispatch-tick] a verdict that ignores the reserve passes (the suite cannot fail)"; bad := bad + 1
  let c ← cliCases
  unless c.isEmpty do
    for l in c do IO.eprintln s!"[dispatch-tick] {l}"
    bad := bad + 1
  -- the suite can fail: a tick that ignores the off switch, and one that asks the wrong queue
  let ignoresOff (e : Env) : IO Result := tick { e with paths := { e.paths with offSwitch := "/nonexistent/off" } }
  if (← failures ignoresOff).isEmpty then IO.eprintln "[dispatch-tick] a tick that ignores the off switch passes (the suite cannot fail)"; bad := bad + 1
  let wrongQueue (e : Env) : IO Result := tick { e with queue := "other" }
  if (← failures wrongQueue).isEmpty then IO.eprintln "[dispatch-tick] a tick that asks the wrong queue passes (the suite cannot fail)"; bad := bad + 1
  let te ← tickEventFailures tick
  unless te.isEmpty do
    for l in te do IO.eprintln s!"[dispatch-tick] {l}"
    bad := bad + 1
  let dropsFailing (e : Env) : IO Result := do
    let r ← tick e
    pure { r with event := r.event.map fun ev => { ev with failing := [] } }
  if (← tickEventFailures dropsFailing).isEmpty then IO.eprintln "[dispatch-tick] a TickEvent dropping failing guards passes (the suite cannot fail)"; bad := bad + 1
  pure (if bad == 0 then 0 else 1)

end Lung.DispatchTickCheck
