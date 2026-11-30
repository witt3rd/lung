import LeanJson.Compat
import Std.Time
import LungSpec.AddressedRows
import LungSpec.DispatchTickPlan
import LungSpec.DispatchTickRead
import LungSpec.TickEvent
import Lung.Dispatch
import Lung.DispatchHost
import Lung.PoolQueue
import Lung.PoolRows
/-! # The dispatcher's tick, with real ports

The host's readings (`Lung.DispatchHost`), the queue (`Lung.PoolQueue`), and the store's rows read as the queue `choose` works on (`Lung.PoolRows`), composed under `Lung.Dispatch.driveTick`. Nothing here decides: the guard, the choice, the claim and the end
are `VbmDispatcher.Tick.step` over `VbmDispatcher.Pool`. The host's numbers are its profile's DATA and every one is required: a profile missing one is refused by name, never defaulted. A row the adapter cannot read, or a store that cannot be reached, ends
the tick `storeUnreachable` (fail-stop: nothing started). The command line is `lung-dispatch tick PROFILE.json QUEUE LEASE_S`: exit 0 and the claim as one JSON line when this host won an item, 10 when it started nothing (no headroom, nothing to choose), 3 when the
store could not be reached, 2 for a usage error. Not wired into `lung-agent`. Decision 0042. -/
namespace Lung.DispatchTick
open LeanJson.Compat VbmDispatcher Lung.Dispatch

/-- The host profile (`LungSpec.DispatchTickPlan.Profile`): the numbers and names the tick needs, each required. -/
abbrev Profile := LungSpec.DispatchTickPlan.Profile

/-- The profile read from JSON: `LungSpec.DispatchTickPlan.readProfile`, its typed refusal told in words (the key is named). -/
def Profile.ofJson (j : Json) : Except String Profile :=
  (LungSpec.DispatchTickPlan.readProfile j).mapError (·.text)

/-- A host's `HostId`: the hash of its name (ids are only ever compared for equality). -/
def hostIdOf (name : String) : Nat := name.hash.toNat

def Profile.quals (p : Profile) : Pool.Quals := ⟨hostIdOf p.id, p.labels, false⟩

def Profile.tickConfig (p : Profile) : TickConfig := ⟨p.params, p.quals⟩

/-- The slice this process runs in, when it is the pool's: the line `0::PATH` of `/proc/self/cgroup`, whose directory under the cgroup mount is the slice if its last component is `lung-pool.slice`. -/
def sliceOf (cgroupFile : String) (mount : String := "/sys/fs/cgroup") : IO (Option String) := do
  let text ← (try IO.FS.readFile cgroupFile catch _ => pure "")
  pure (LungSpec.DispatchTickRead.sliceOfText text mount)

/-- What the tick needs to reach the world. -/
structure Env where
  profile : Profile
  conn : Lung.PoolQueue.Conn
  queue : String
  lease : Nat
  /-- Where the host's readings come from (the caller decides the slice; the tick's `now` is filled in per reading). -/
  paths : Lung.DispatchHost.Paths
  /-- The tick's own clock, seconds. -/
  clock : IO Nat
  /-- The claim's reading of the address (`LungSpec.AddressedRows.filter`, the flags being the profile's `identities` and `addressed`); a field only so that the suite can swap in a wrong one and see it caught. -/
  addressed : Bool → Bool → List String → List String × List (String × LungSpec.Addressing.Refusal) := LungSpec.AddressedRows.filter

/-- What a tick leaves: how it ended, when it started something, the item's name and body, and the typed `TickEvent` facts. -/
structure Result where
  ended : TickResult
  claimed : Option (String × Json)
  /-- When the item was enqueued, whole seconds of the database's clock (telemetry: the queue wait). -/
  enq : Option Nat := none
  /-- The database's clock when the item was claimed, whole seconds (telemetry: the queue wait). -/
  dbNow : Option Nat := none
  /-- The typed telemetry event of this tick, when `readHost` ran. -/
  event : Option LungSpec.TickEvent.TickEvent := none

def ports (e : Env) (localR : IO.Ref (Option Pool.Local)) (rows : IO.Ref (Option Lung.PoolRows.Rows)) (won : IO.Ref (Option (String × Json))) (enq : IO.Ref (Option Nat)) (dbNow : IO.Ref (Option Nat)) (ended : IO.Ref (Option TickResult)) : TickPorts where
  readHost := do
    let lc ← Lung.DispatchHost.readLocal { e.paths with now := ← e.clock, reserveGb := some e.profile.claimReserveGb }
    localR.set (some lc)
    pure (.readings lc)
  readQueue := do
    match ← Lung.PoolQueue.snapshot e.conn e.queue with
    | .error _ => pure .storeDown
    | .ok data =>
      match ← Lung.PoolQueue.outcomes e.conn e.queue with
      | .error _ => pure .storeDown
      | .ok outs =>
        -- with `addressed` on, the rows this host does not serve (an item with a `to`, unless the host has `identities`) never reach `choose` (they stay in the store); a row whose address does not decode is told, with its typed refusal
        let (data, refused) := e.addressed e.profile.identities e.profile.addressed data
        for (id, why) in refused do IO.eprintln (LungSpec.AddressedRows.refusalLine id why)
        let lb : Lung.PoolRows.Labels := { hostId := fun n => some (hostIdOf n), all := e.profile.labels }
        match Lung.PoolRows.queueOf lb data outs with
        | .error why => IO.eprintln s!"dispatch: the store's rows cannot be read: {why}"; pure .storeDown
        | .ok r => rows.set (some r); pure (.queue r.queue)
  claim := fun id => do
    let some r ← rows.get | pure .storeDown
    let some name := r.nameOf id | pure .storeDown
    match ← Lung.PoolQueue.claim e.conn e.queue (some name) e.lease with
    | .error _ => pure .storeDown
    | .ok none => pure .claimLost
    | .ok (some cl) =>
      won.set (some (name, cl.body))
      let snap := (r.live.find? (·.1 == cl.msg)).map (·.2)
      enq.set (snap.map (·.enq))
      dbNow.set (snap.map (·.now))
      pure (.claimWon cl.msg cl.gen)
  endTick := fun r => ended.set (some r)

/-- One tick of this host. -/
def tick (e : Env) : IO Result := do
  let localR ← IO.mkRef none
  let rows ← IO.mkRef none
  let won ← IO.mkRef none
  let enq ← IO.mkRef none
  let dbNow ← IO.mkRef none
  let ended ← IO.mkRef none
  let _ ← runTick e.profile.tickConfig (ports e localR rows won enq dbNow ended)
  let did := (← ended.get).getD .storeUnreachable
  let tMs := (← Std.Time.Timestamp.now).toMillisecondsSinceUnixEpoch.val.toNat
  let q := ((← rows.get).map (·.queue)).getD Pool.Queue.empty
  let event := (← localR.get).map fun lc =>
    LungSpec.TickEvent.build e.profile.id tMs e.profile.params e.profile.quals lc q did
  pure { ended := did, claimed := ← won.get, enq := ← enq.get, dbNow := ← dbNow.get, event }

/-- The command: `tick PROFILE.json QUEUE LEASE_S`. The command line, the profile and the exit are `LungSpec.DispatchTickPlan` (`parseArgs`, `profileOfText`, `settle`); this only reads the file, ticks and prints. -/
def cli (conn : Lung.PoolQueue.Conn) (paths : Lung.DispatchHost.Paths) (args : List String) : IO UInt32 := do
  match LungSpec.DispatchTickRead.readTick args with
  | .error words => IO.eprintln words; pure LungSpec.DispatchTickPlan.codeUsage.toUInt32
  | .ok (profilePath, queue, l) =>
    let text ← (try IO.FS.readFile profilePath catch _ => pure "")
    match LungSpec.DispatchTickPlan.profileOfText text with
    | .error why => IO.eprintln s!"dispatch: {why}"; pure 2
    | .ok profile =>
      let r ← tick { profile, conn, queue, lease := l, paths, clock := do pure (← Std.Time.Timestamp.now).toSecondsSinceUnixEpoch.val.toNat }
      let x := LungSpec.DispatchTickPlan.settle profile.id r.ended r.claimed r.enq r.dbNow
      if let some o := x.out then IO.println o
      if let some e := x.err then IO.eprintln e
      if let some ev := r.event then IO.eprintln ev.line
      pure x.code.toUInt32

/-- The real command: the connection from the environment, the host's readings from `$LUNG_HOME` and the process's own cgroup. -/
def main (args : List String) : IO UInt32 := do
  let conn ← match ← Lung.PoolQueue.connFromHost with
    | .ok c => pure c
    | .error why => do IO.eprintln s!"dispatch: {why}"; return 2
  let home := (← IO.getEnv "LUNG_HOME").getD s!"{(← IO.getEnv "HOME").getD ""}/.lung"
  let paths : Lung.DispatchHost.Paths := { cgroupSlice := ← sliceOf "/proc/self/cgroup", offSwitch := s!"{home}/pool.off", diskDir := home, now := 0 }
  cli conn paths args

end Lung.DispatchTick
