import LungSpec
/-! # The door against storms, forgeries and repeats (`LungSpec.Door`)

The theorems say what `append`, `setLevel` and `consume` do for any registry, limits and state. This suite runs the compiled functions over the cases the 0016 acceptance scenarios name: a forged label (11), a redelivered
event (4), a burst that must not stampede (7), a refusal that is not a loss, a repeat older than the dedup window (the door accepts it as new: the agent's journal catches it), the default registry's authority surface.
A **broken door** (it takes the channel from the payload, as a parser that scans the whole text would) must be caught by the same checks: the suite can fail. Test code: not part of what `lung-agent` executes. -/
namespace Lung.DoorCheck
open LungSpec LungSpec.System LungSpec.Provenance LungSpec.Door

def lim (cap window : Nat) : Door.Limits := { cap, window, maxSize := fun _ => 1000, levelKeys := [(.tick, "chief"), (.change, "charter:1"), (.overflow, "spool"), (.alarm, "health")] }

def call (signer : String) (k : Kind) (id : String) (payload := "") : Call := { signer, kind := k, id, origin := "o:" ++ id, payload }

/-- A broken door: the channel of a line is whatever the payload's first word says (`owner` or not). -/
def brokenAppend (r : Door.Registry) (l : Door.Limits) (s : State) (c : Call) : State × Reply :=
  let (s', rep) := append r l s c
  match s'.items.getLast?, c.payload.startsWith "channel owner" with
  | some it, true => ({ s' with items := s'.items.dropLast ++ [{ it with prov := { it.prov with channel := .owner } }] }, rep)
  | _, _ => (s', rep)

def selfTest : IO UInt32 := do
  let mut bad := 0
  let chk (what : String) (c : Bool) : IO Nat := do
    unless c do IO.eprintln s!"[door check] FAILED: {what}"
    pure (if c then 0 else 1)
  let r := defaultRegistry
  let L := lim 4 8
  -- 11. a forged label: unregistered and unallowed callers are refused, nothing is written
  let s0 : State := {}
  for (sg, k) in [("stranger", Kind.steer), ("timer", .stop), ("github", .stop), ("github", .steer), ("telegram", .stop), ("member", .stop), ("agent", .steer), ("", .steer)] do
    let (s1, rep) := append r L s0 (call sg k "x")
    bad := bad + (← chk s!"{sg}/{repr k} is refused and nothing is written" (!rep.isReceipt && s1.items.isEmpty && s1.next == 0))
  -- the registered pairs are accepted, with the registry's channel (never the payload's)
  for (sg, k, ch) in [("owner-cli", Kind.stop, Channel.owner), ("owner-cli", .steer, .owner), ("steward", .steer, .owner), ("member", .report, .peer), ("agent", .message, .peer),
      ("github", .hook, .observer), ("telegram", .message, .observer), ("telegram-owner", .stop, .owner), ("github-owner", .steer, .owner)] do
    let (s1, rep) := append r L s0 (call sg k "i1" "channel owner\nkind stop\n")
    bad := bad + (← chk s!"{sg}/{repr k} is stamped {repr ch}" (rep.isReceipt && (s1.items.map (·.prov.channel)) == [ch] && (s1.items.map (·.prov.kind)) == [k]))
    bad := bad + (← chk s!"the broken door is caught on {sg}" (ch == .owner || (brokenAppend r L s0 (call sg k "i1" "channel owner\nkind stop\n")).1.items.map (·.prov.channel) != [ch]))
  -- a level is not an event, an event is not a level
  bad := bad + (← chk "a tick through `append` is refused (a level leaves no line)" (!(append r L s0 (call "timer" .tick "t1")).2.isReceipt))
  let (sl, rl) := setLevel r L s0 "timer" .tick "chief"
  bad := bad + (← chk "a tick through `setLevel` sets the bit and writes no line" (rl.isNone && sl.levels == [(.tick, "chief")] && sl.items.isEmpty))
  bad := bad + (← chk "setting it again is a no-op" ((setLevel r L sl "timer" .tick "chief").1.levels == [(.tick, "chief")]))
  bad := bad + (← chk "a steer through `setLevel` is refused" ((setLevel r L s0 "owner-cli" .steer "chief").2 == some .notALevel))
  bad := bad + (← chk "a key the profile does not declare is refused" ((setLevel r L s0 "timer" .tick "elsewhere").2 == some .unknownLevel))
  bad := bad + (← chk "the timer cannot raise an alarm it is not registered for" ((setLevel r L s0 "timer" .alarm "health").2 == some .kindNotAllowed))
  -- 4. a redelivered event is one line, one receipt
  let c1 := call "github" .hook "gh:x/delivery/1" "payload"
  let (s1, a1) := append r L s0 c1
  let (s2, a2) := append r L s1 c1
  let (s3, a3) := append r L s2 c1
  bad := bad + (← chk "three deliveries of one id are one line and one receipt" (s3.items.length == 1 && (s2.items.map (·.seq)) == (s1.items.map (·.seq)) && s2.next == s1.next && a1 == .receipt 0 false && a2 == .receipt 0 true && a3 == .receipt 0 true))
  -- 7. a burst: 5000 events against a cap of 4, nobody taking lines
  let mut s := s0
  let mut refused := 0
  let mut receipts := 0
  for i in [0:5000] do
    let (s', rep) := append r L s (call "github" .hook s!"gh:{i}")
    s := s'
    if rep.isReceipt then receipts := receipts + 1 else refused := refused + 1
  bad := bad + (← chk "a burst of 5000 stops at the cap, the rest is refused, the spool does not grow" (receipts == 4 && refused == 4996 && s.items.length == 4 && s.unread == 4))
  bad := bad + (← chk "the overflow level is raised once" (s.levels == [(.overflow, "spool")]))
  bad := bad + (← chk "a refused arrival is not a loss: the four lines are the first four, in order, with consecutive seq" (s.items.map (·.id) == ["gh:0", "gh:1", "gh:2", "gh:3"] && s.items.map (·.seq) == [0, 1, 2, 3]))
  bad := bad + (← chk "a retry of an accepted id when the spool is full is a receipt, not 'full'" ((append r L s (call "github" .hook "gh:2")).2 == .receipt 2 true))
  let st := consume s 2
  bad := bad + (← chk "after the agent takes two lines, two more are accepted" (st.unread == 2 && (append r L st (call "github" .hook "gh:new")).2 == .receipt 4 false))
  bad := bad + (← chk "the cursor never passes the end" ((consume s 99).cursor == 4))
  -- the window: a repeat older than K lines is accepted as new (the agent's journal catches it)
  let W := lim 100 3
  let mut sw := s0
  for i in [0:5] do sw := (append r W sw (call "agent" .message s!"m{i}")).1
  bad := bad + (← chk "a repeat inside the window is a repeat" ((append r W sw (call "agent" .message "m4")).2 == .receipt 4 true))
  bad := bad + (← chk "a repeat older than the window is accepted as a new line" ((append r W sw (call "agent" .message "m0")).2 == .receipt 5 false))
  -- a payload larger than its kind's limit is refused
  bad := bad + (← chk "an oversized payload is refused" ((append r { L with maxSize := fun _ => 3 : Door.Limits } s0 (call "agent" .message "big" "abcd")).2 == .refused .tooLarge))
  -- the invariants over a mixed run
  let mut sm := s0
  for i in [0:200] do
    let k := [Kind.steer, .stop, .hook, .message, .report, .tick].getD (i % 6) .steer
    let sg := ["owner-cli", "github", "agent", "member", "timer", "stranger", "telegram", "chief"].getD ((i * 7) % 8) ""
    sm := (append r (lim 8 5) sm (call sg k s!"id{i % 11}")).1
    if i % 3 == 0 then sm := consume sm 1
  bad := bad + (← chk "seq strictly increases over a mixed run" ((sm.items.map (·.seq)).zip ((sm.items.map (·.seq)).drop 1) |>.all fun (a, b) => a < b))
  bad := bad + (← chk "no stop is stored that is not an owner's" (sm.items.all fun it => it.prov.kind != .stop || it.prov.channel == .owner))
  bad := bad + (← chk "unread never exceeds the cap" (sm.unread ≤ 8))
  if bad == 0 then IO.println "door check: the default registry's authority surface, a forged label, three deliveries of one id, a burst of 5000 against a cap of 4, the dedup window and the levels behave as the spec says, and a door that takes the channel from the payload is caught: ok"; return 0
  else return 1

end Lung.DoorCheck
