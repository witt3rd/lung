import Lean.Data.Json
import Std.Time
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
open Lean VbmDispatcher Lung.Dispatch

/-- The host profile's numbers and names, as the tick needs them; each required. -/
structure Profile where
  id : String
  labels : List String
  params : Pool.Params

private def num (j : Json) (k : String) : Except String Nat :=
  match j.getObjVal? k with
  | .ok v => match v.getNat? with | .ok n => .ok n | .error _ => .error s!"the host profile's {k} is not a whole number"
  | .error _ => .error s!"the host profile has no {k} (the dispatcher takes every number from the profile: none is defaulted)"

def Profile.ofJson (j : Json) : Except String Profile := do
  let id ← match j.getObjVal? "id" with
    | .ok v => match v.getStr? with | .ok s => pure s | .error _ => throw "the host profile's id is not a string"
    | .error _ => throw "the host profile has no id"
  let labels ← match j.getObjVal? "labels" with
    | .ok v => match v.getArr? with
      | .ok a => a.toList.mapM fun x => match x.getStr? with | .ok s => pure s | .error _ => throw "a label of the host profile is not a string"
      | .error _ => throw "the host profile's labels is not a list"
    | .error _ => throw "the host profile has no labels"
  pure { id, labels, params := ⟨← num j "quantum", ← num j "patience", ← num j "pressureCeil", ← num j "memCeil", ← num j "diskFloorGB", ← num j "memFloorGB", ← num j "sysCpuCeil", ← num j "sysMemCeil"⟩ }

/-- A host's `HostId`: the hash of its name (ids are only ever compared for equality). -/
def hostIdOf (name : String) : Nat := name.hash.toNat

def Profile.quals (p : Profile) : Pool.Quals := ⟨hostIdOf p.id, p.labels, false⟩

def Profile.tickConfig (p : Profile) : TickConfig := ⟨p.params, p.quals⟩

/-- The slice this process runs in, when it is the pool's: the line `0::PATH` of `/proc/self/cgroup`, whose directory under the cgroup mount is the slice if its last component is `lung-pool.slice`. -/
def sliceOf (cgroupFile : String) (mount : String := "/sys/fs/cgroup") : IO (Option String) := do
  let text ← (try IO.FS.readFile cgroupFile catch _ => pure "")
  match (text.splitOn "\n").find? (·.startsWith "0::") with
  | none => pure none
  | some l =>
    let path := (l.drop 3).toString
    let dir := (path.splitOn "/").dropLast |> "/".intercalate
    let last := ((dir.splitOn "/").getLast?).getD ""
    pure (if last == "lung-pool.slice" then some (mount ++ dir) else none)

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

/-- What a tick leaves: how it ended, and when it started something, the item's name and body as the store has them. -/
structure Result where
  ended : TickResult
  claimed : Option (String × Lean.Json)
  /-- When the item was enqueued, whole seconds of the database's clock (telemetry: the queue wait). -/
  enq : Option Nat := none

def ports (e : Env) (rows : IO.Ref (Option Lung.PoolRows.Rows)) (won : IO.Ref (Option (String × Lean.Json))) (enq : IO.Ref (Option Nat)) (ended : IO.Ref (Option TickResult)) : TickPorts where
  readHost := do pure (.readings (← Lung.DispatchHost.readLocal { e.paths with now := ← e.clock }))
  readQueue := do
    match ← Lung.PoolQueue.snapshot e.conn e.queue with
    | .error _ => pure .storeDown
    | .ok data =>
      match ← Lung.PoolQueue.outcomes e.conn e.queue with
      | .error _ => pure .storeDown
      | .ok outs =>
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
      enq.set ((r.live.find? (·.1 == cl.msg)).map (·.2.enq))
      pure (.claimWon cl.msg cl.gen)
  endTick := fun r => ended.set (some r)

/-- One tick of this host. -/
def tick (e : Env) : IO Result := do
  let rows ← IO.mkRef none
  let won ← IO.mkRef none
  let enq ← IO.mkRef none
  let ended ← IO.mkRef none
  let _ ← runTick e.profile.tickConfig (ports e rows won enq ended)
  pure { ended := (← ended.get).getD .storeUnreachable, claimed := ← won.get, enq := ← enq.get }

/-- The command: `tick PROFILE.json QUEUE LEASE_S`. -/
def cli (conn : Lung.PoolQueue.Conn) (paths : Lung.DispatchHost.Paths) (args : List String) : IO UInt32 := do
  match args with
  | ["tick", profilePath, queue, lease] =>
    let some l := lease.toNat? | IO.eprintln s!"dispatch: {lease} is not a number"; pure 2
    let text ← (try IO.FS.readFile profilePath catch _ => pure "")
    match Json.parse text >>= Profile.ofJson with
    | .error why => IO.eprintln s!"dispatch: {why}"; pure 2
    | .ok profile =>
      let r ← tick { profile, conn, queue, lease := l, paths, clock := do pure (← Std.Time.Timestamp.now).toSecondsSinceUnixEpoch.val.toNat }
      match r.ended with
      | .started _ msg gen =>
        let (name, body) := r.claimed.getD ("", Json.null)
        IO.println (Json.mkObj [("claimed", name), ("host", profile.id), ("msg", toJson msg), ("gen", toJson gen), ("enq", match r.enq with | some n => toJson n | none => Json.null), ("body", body)]).compress
        pure 0
      | .skipped => IO.eprintln "dispatch: skipped: this host has no headroom"; pure 10
      | .idle => IO.eprintln "dispatch: idle: nothing to claim"; pure 10
      | .storeUnreachable => IO.eprintln "dispatch: the queue is unreachable (nothing started)"; pure 3
  | _ => IO.eprintln "usage: lung-dispatch tick PROFILE.json QUEUE LEASE_S"; pure 2

/-- The real command: the connection from the environment, the host's readings from `$LUNG_HOME` and the process's own cgroup. -/
def main (args : List String) : IO UInt32 := do
  let some conn ← Lung.PoolQueue.connFromEnv | IO.eprintln "dispatch: no database host: set LUNG_POOL_HOST"; pure 2
  let home := (← IO.getEnv "LUNG_HOME").getD s!"{(← IO.getEnv "HOME").getD ""}/.lung"
  let paths : Lung.DispatchHost.Paths := { cgroupSlice := ← sliceOf "/proc/self/cgroup", offSwitch := s!"{home}/pool.off", diskDir := home, now := 0 }
  cli conn paths args

end Lung.DispatchTick
