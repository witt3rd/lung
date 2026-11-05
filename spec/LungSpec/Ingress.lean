import LungSpec.Actor
/-! # Ingress: admission policy and thread subscriptions (docs/plan.md, super-agent item 3)

STATUS: standing design, not wired into System or lung-agent (as of 2026-11-03). Disposition (decision 0016 section 12, slice W1): `Mode` is rebased onto the wake policy's verdicts (`Wake.ofAdmission`, `Wake.admitted_iff_not_ignored`: admitted means not ignored), so `unadmitted_wakes_nobody` is the wake table's `ignore`; the thread subscriptions (`route`, `subs`, `subscribe`) stay design until the steward's producer (slice G1) decides whether a GitHub thread subscribes a worker.

Events from the environment (chat messages, review comments, CI results) enter through a deterministic
*fast path* before any model is consulted: a policy per source drops noise, and an event on a thread that a
worker has subscribed to goes **straight to that worker by code**, never through the router. Only an
admitted event on an unsubscribed thread reaches the router (the *slow path*, a model call). A subscription
is granted by the subscriber's parent, like a peer grant. Locked specification.
-/
namespace LungSpec

abbrev Source := Nat
abbrev Thread := Nat

structure Trigger where
  source   : Source
  thread   : Thread
  explicit : Bool      -- the agent was addressed directly (an @-mention, an assignment)
  payload  : Payload

/-- What the policy says about a source. -/
inductive Mode | ignore | explicitOnly | candidate
  deriving DecidableEq

abbrev Policy := Source → Mode

/-- Deterministic admission: no model involved. -/
def admitted (pol : Policy) (t : Trigger) : Bool :=
  match pol t.source with
  | .ignore => false
  | .explicitOnly => t.explicit
  | .candidate => true

/-- Many-to-many subscriptions: the workers subscribed to each thread. -/
abbrev Subs := Thread → List ActorId

/-- Where an event goes. The router is `router`; an unadmitted event goes nowhere. -/
def route (pol : Policy) (subs : Subs) (router : ActorId) (t : Trigger) : List ActorId :=
  if admitted pol t then
    match subs t.thread with
    | [] => [router]            -- slow path: nobody owns the thread yet
    | ws => ws                  -- fast path: pass-through to every subscriber, by code
  else []

/-- **An ignored or unaddressed event wakes nobody and costs nothing.** -/
theorem unadmitted_wakes_nobody (pol : Policy) (subs : Subs) (router : ActorId) (t : Trigger)
    (h : admitted pol t = false) : route pol subs router t = [] := by
  simp [route, h]

theorem ignored_source_wakes_nobody (pol : Policy) (subs : Subs) (router : ActorId) (t : Trigger)
    (h : pol t.source = .ignore) : route pol subs router t = [] :=
  unadmitted_wakes_nobody pol subs router t (by simp [admitted, h])

/-- **Pass-through**: a subscribed thread's events never reach the router, only its subscribers. -/
theorem subscribed_skips_router (pol : Policy) (subs : Subs) (router : ActorId) (t : Trigger)
    (w : ActorId) (ws : List ActorId) (hs : subs t.thread = w :: ws) :
    route pol subs router t = [] ∨ route pol subs router t = w :: ws := by
  by_cases h : admitted pol t = true
  · right; simp [route, h, hs]
  · left; simp at h; simp [route, h]

/-- The router is never consulted for a thread that has subscribers (provided it is not one itself). -/
theorem subscribed_never_routes_to_router (pol : Policy) (subs : Subs) (router : ActorId) (t : Trigger)
    (hne : subs t.thread ≠ []) (hr : router ∉ subs t.thread) : router ∉ route pol subs router t := by
  intro h
  unfold route at h
  split at h
  · split at h
    · rename_i heq; exact hne heq
    · exact hr h
  · simp at h

/-- Every target is the router (an unowned thread) or a current subscriber of the thread. -/
theorem route_targets (pol : Policy) (subs : Subs) (router : ActorId) (t : Trigger) :
    ∀ a ∈ route pol subs router t, a = router ∨ a ∈ subs t.thread := by
  intro a ha
  unfold route at ha
  split at ha
  · split at ha
    · simp at ha; exact Or.inl ha
    · rename_i ws hne; exact Or.inr (by simpa [hne] using ha)
  · simp at ha

/-- A subscription is a grant from the subscriber's parent: only a parent can add one. -/
def subscribe (t : Topology) (subs : Subs) (granter w : ActorId) (th : Thread) : Subs :=
  if t.parent w = some granter then fun x => if x = th then subs x ++ [w] else subs x else subs

theorem subscribe_needs_parent (t : Topology) (subs : Subs) (granter w : ActorId) (th : Thread)
    (h : t.parent w ≠ some granter) : subscribe t subs granter w th = subs := by
  simp [subscribe, h]

theorem subscribe_adds (t : Topology) (subs : Subs) (granter w : ActorId) (th : Thread)
    (h : t.parent w = some granter) : w ∈ subscribe t subs granter w th th := by
  simp [subscribe, h]

end LungSpec
