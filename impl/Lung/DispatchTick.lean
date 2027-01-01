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

/-- The profile read from JSON: `LungSpec.DispatchTickPlan.Profile.ofJson`, its typed refusal told in words (the key is named). -/
abbrev Profile.ofJson := LungSpec.DispatchTickPlan.Profile.ofJson

/-- A host's `HostId`: `LungSpec.DispatchTickPlan.hostIdOf`. -/
abbrev hostIdOf := LungSpec.DispatchTickPlan.hostIdOf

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

/-- What a tick leaves: `LungSpec.DispatchTickPlan.Result`. -/
abbrev Result := LungSpec.DispatchTickPlan.Result

def ports (e : Env) (localR : IO.Ref (Option Pool.Local)) (rows : IO.Ref (Option Lung.PoolRows.Rows)) (won : IO.Ref (Option (String × Json))) (enq : IO.Ref (Option Nat)) (dbNow : IO.Ref (Option Nat)) (ended : IO.Ref (Option TickResult)) : TickPorts where
  readHost := do
    let lc0 ← Lung.DispatchHost.readLocal (LungSpec.DispatchTickRead.localPathsForTick e.paths (← e.clock) e.profile)
    let lc ←
      if lc0.off then
        pure lc0
      else do
        let dr ← Lung.PoolQueue.isHostDraining e.conn e.profile.id
        pure (if dr then { lc0 with off := true } else lc0)
    localR.set (some lc)
    pure (.readings lc)
  readQueue := do
    match ← Lung.PoolQueue.dispatchSnapshot e.conn e.queue with
    | .error _ => pure .storeDown
    | .ok data =>
      match ← Lung.PoolQueue.outcomes e.conn e.queue with
      | .error _ => pure .storeDown
      | .ok outs =>
        -- with `addressed` on, the rows this host does not serve (an item with a `to`, unless the host has `identities`) never reach `choose` (they stay in the store); a row whose address does not decode is told, with its typed refusal
        let (data, refused) := e.addressed e.profile.identities e.profile.addressed data
        for (id, why) in refused do IO.eprintln (LungSpec.AddressedRows.refusalLine id why)
        match Lung.PoolRows.queueOf (LungSpec.DispatchTickRead.labelsOf e.profile) data outs with
        | .error why => IO.eprintln (LungSpec.DispatchTickRead.rowsErrorLine why); pure .storeDown
        | .ok r =>
          let localRows := r.forHost e.profile.id
          rows.set (some localRows)
          -- Also reached after a lost claim. Do not turn an unreadable
          -- directory into evidence that the drain marker is absent.
          let (dir, file) := LungSpec.DispatchHostRead.offSwitchParts e.paths.offSwitch
          let names ← try
            pure (some (LungSpec.DispatchHostRead.dirFileNames (← System.FilePath.readDir dir)))
          catch _ => pure none
          pure (LungSpec.DispatchTickRead.afterQueueRead file names localRows.queue)
  claim := fun id => do
    let some r ← rows.get | pure .storeDown
    let some name := r.nameOf id | pure .storeDown
    match ← Lung.PoolQueue.claim e.conn e.queue (some name) e.lease with
    | .error _ => pure .storeDown
    | .ok none => pure .claimLost
    | .ok (some cl) =>
      won.set (some (name, cl.body))
      let (eAt, dAt) := LungSpec.DispatchTickRead.claimTimes r cl.msg
      enq.set eAt
      dbNow.set dAt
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
  let _ ← runTick (LungSpec.DispatchTickPlan.Profile.tickConfig e.profile) (ports e localR rows won enq dbNow ended)
  let tMs := (← Std.Time.Timestamp.now).toMillisecondsSinceUnixEpoch.val.toNat
  let rs ← rows.get
  pure (LungSpec.DispatchTickPlan.mkResult e.profile (← ended.get) (← localR.get) (rs.map (·.queue)) (← won.get) (← enq.get) (← dbNow.get) tMs)

/-- The command: `tick PROFILE.json QUEUE LEASE_S`. The command line, the profile and the exit are `LungSpec.DispatchTickPlan` (`parseArgs`, `profileOfText`, `settle`); this only reads the file, ticks and prints. -/
def cli (conn : Lung.PoolQueue.Conn) (paths : Lung.DispatchHost.Paths) (args : List String) : IO UInt32 := do
  match LungSpec.DispatchTickRead.readTick args with
  | .error words => IO.eprintln words; pure LungSpec.DispatchTickPlan.codeUsage.toUInt32
  | .ok (profilePath, queue, l) =>
    let text ← (try IO.FS.readFile profilePath catch _ => pure "")
    match LungSpec.DispatchTickPlan.profileOfText text with
    | .error why => IO.eprintln (LungSpec.DispatchTickRead.dispatchErrorLine why); pure LungSpec.DispatchTickPlan.codeUsage.toUInt32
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
    | .error why => do IO.eprintln (LungSpec.DispatchTickRead.dispatchErrorLine why); return LungSpec.DispatchTickPlan.codeUsage.toUInt32
  let home := LungSpec.DispatchTickRead.homeDirOf (← IO.getEnv "LUNG_HOME") (← IO.getEnv "HOME")
  let paths := LungSpec.DispatchTickRead.hostPathsOf home (← sliceOf "/proc/self/cgroup")
  cli conn paths args

end Lung.DispatchTick
