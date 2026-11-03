import LungSpec
import Lung.Limits
import Lung.Env
/-! # The bounded follow-up queue, run as compiled code (decision 0009)

The theorems say what the machine does at the boundary; this suite runs the *compiled* step through a scenario and checks the same things,
and runs two deliberately broken steps that must be rejected (a gate that cannot fail checks nothing): one that drops a refused follow-up
silently, one that lets a full follow-up ring refuse a steer. Test code: not part of what `lung-agent` executes. -/
namespace Lung.MailboxCheck
open LungSpec LungSpec.System

/-- Exactly one effect: the typed refusal, to `to`. -/
def isRefusal (to : ActorId) : List SEffect → Bool
  | [.send t (.failure .queueFull)] => t == to
  | _ => false

abbrev Step := Turn → Envelope → Turn × List SEffect

def profile (cap : Nat) : Profile := Lung.Interp.profileOf { followCap := cap, window := 1000 } 1

def real (p : Profile) : Step := fun t e => turnStep p t (.deliver .peer e)

/-- Refuses nothing it should not, drops nothing silently: the run of a scenario against a step, as the list of things that went wrong. -/
def scenario (cap : Nat) (step : Step) : List String := Id.run do
  let p := profile cap
  let mut errs : List String := []
  -- the commission from the commissioner (actor 1) starts the agent; it now waits on a model call
  let mut t : Turn := (turnStep p { agent := agentInit p } (.deliver .owner ⟨1, .ref 1 5⟩)).1
  let steer := fun (t : Turn) => step t ⟨1, .ref 9 5⟩
  -- `cap` follow-ups from actor 7 are buffered, in order, asking for nothing
  for i in [0:cap] do
    let r := step t ⟨7, .ref (100 + i) 5⟩
    if !r.2.isEmpty then errs := errs ++ [s!"follow-up {i} within the bound was not simply buffered"]
    t := r.1
  if t.agent.later.length != cap then errs := errs ++ [s!"expected {cap} buffered follow-ups, found {t.agent.later.length}"]
  if t.agent.later != (List.range cap).map (fun i => Block.user 7 (.ref (100 + i) 5)) then errs := errs ++ ["follow-ups are not in arrival order"]
  -- one more is refused, typed and told to its sender, and nothing changes
  let r := step t ⟨7, .ref 999 5⟩
  if !isRefusal 7 r.2 then errs := errs ++ ["a follow-up over the bound was not refused with queueFull to its sender (dropped silently?)"]
  if r.1.agent.later != t.agent.later then errs := errs ++ ["a refused follow-up changed the queue"]
  -- a steer is not refused because follow-ups filled their bound
  let s := steer t
  if !s.2.isEmpty || s.1.agent.pending.length != 1 then errs := errs ++ ["a steer was refused (or not buffered) because the follow-up ring was full"]
  if s.1.agent.later != t.agent.later then errs := errs ++ ["a steer disturbed the follow-up ring"]
  return errs

/-- Replaying the recorded events through the host loop reaches the same state, refusals included. -/
def replayCheck (cap : Nat) : List String := Id.run do
  let p := profile cap
  let evs : List SEvent := [.deliver .owner ⟨1, .ref 1 5⟩] ++ (List.range (cap + 2)).map (fun i => .deliver .peer ⟨7, .ref (100 + i) 5⟩)
  let live := evs.foldl (fun t e => (hostTurn p t e).1) { agent := agentInit p }
  let again := replayHost p evs
  if live.agent.later != again.agent.later || live.agent.phase != again.agent.phase then ["replay did not reproduce the state"] else []

def dropsSilently (p : Profile) : Step := fun t e =>
  let r := real p t e
  if isRefusal e.sender r.2 then (r.1, []) else r

def refusesSteers (p : Profile) : Step := fun t e =>
  if t.agent.follow.len < t.agent.follow.cap then real p t e else (t, [.send e.sender (.failure .queueFull)])

def selfTest : IO UInt32 := do
  let mut bad := 0
  for cap in [0, 1, 3] do
    for m in scenario cap (real (profile cap)) ++ replayCheck cap do
      IO.eprintln s!"[mailbox] cap {cap}: FAILED: {m}"; bad := bad + 1
  -- the broken steps must be rejected
  if (scenario 2 (dropsSilently (profile 2))).isEmpty then IO.eprintln "[mailbox] the silent-drop step was accepted"; bad := bad + 1
  if (scenario 2 (refusesSteers (profile 2))).isEmpty then IO.eprintln "[mailbox] the step that refuses steers when follow-ups are full was accepted"; bad := bad + 1
  if bad == 0 then IO.println "mailbox: the follow-up ring is bounded, FIFO, refuses with queueFull (told to the sender), never blocks a steer, replays; two broken steps rejected: ok"
  return if bad == 0 then 0 else 1

end Lung.MailboxCheck
