module

public import LungSpec.BeatPolicy

/-! # ChannelRouter: Typed Outbound Multi-Surface Switchboard

Pure, total, decidable Lean 4.36.0 specification for routing outbound agent utterances across
multiple communication surfaces (`telegram`, `voice`, `presence`, `webUi`):

- **Quiet-hours suppression:** proactive (`originSurface = none`) + `.normal` utterances inside
  `policy.quietWindow` return `[]` (caller defers via `BeatPolicy`).
- **Urgent override:** `.urgent` utterances always emit their primary delivery intent, even inside
  quiet hours.
- **No-echo mirror fan-out:** mirror targets strictly exclude both the primary `(targetSurface, channelRef)`
  and any entry matching `originSurface`.
- **Deduplication:** output `(surface, channelRef)` pairs have `.Nodup`.

100% generic, domain- and tenant-agnostic. Pure: no I/O, no heuristics. -/

@[expose] public section

namespace LungSpec.ChannelRouter

open LungSpec.BeatPolicy

/-- Communication surface for inbound/outbound utterances. -/
inductive Surface where
  | telegram
  | voice
  | presence
  | webUi
  deriving DecidableEq, Repr

/-- Outbound urgency class. -/
inductive Urgency where
  | normal
  | urgent
  deriving DecidableEq, Repr

/-- Typed outbound utterance submitted to the switchboard. -/
structure OutboundUtterance where
  utteranceId   : String
  agentId       : String
  originSurface : Option Surface
  targetSurface : Surface
  channelRef    : String
  text          : String
  urgency       : Urgency := .normal
  deriving DecidableEq, Repr

/-- Switchboard policy: mirror fan-out targets and optional quiet window. -/
structure RouterPolicy where
  mirrorTargets : List (Surface × String) := []
  quietWindow   : Option QuietWindow := none
  deriving DecidableEq, Repr

/-- One concrete delivery intent emitted by the switchboard. -/
structure DeliveryIntent where
  surface    : Surface
  channelRef : String
  isMirror   : Bool
  deriving DecidableEq, Repr

def DeliveryIntent.targetKey (i : DeliveryIntent) : Surface × String :=
  (i.surface, i.channelRef)

/-- Deduplicate `(Surface × String)` targets while preserving first-seen order and excluding `seen`. -/
def dedupTargets (seen : List (Surface × String)) : List (Surface × String) → List (Surface × String)
  | [] => []
  | k :: rest =>
    if seen.contains k then dedupTargets seen rest
    else k :: dedupTargets (k :: seen) rest

/-- Route an `OutboundUtterance` under `RouterPolicy` at `localMin` (local minutes since midnight). -/
def routeUtterance (u : OutboundUtterance) (p : RouterPolicy) (localMin : Nat) : List DeliveryIntent :=
  let quietNow : Bool :=
    match p.quietWindow with
    | none => false
    | some w => inQuietWindow w localMin
  if u.originSurface.isNone && u.urgency == .normal && quietNow then
    []
  else
    let primaryKey : Surface × String := (u.targetSurface, u.channelRef)
    let primary : DeliveryIntent := { surface := u.targetSurface, channelRef := u.channelRef, isMirror := false }
    let eligibleMirrors := p.mirrorTargets.filter fun (s, ref) =>
      (s, ref) != primaryKey && some s != u.originSurface
    let uniqueMirrors := dedupTargets [primaryKey] eligibleMirrors
    primary :: uniqueMirrors.map fun (s, ref) => { surface := s, channelRef := ref, isMirror := true }

/-! ## Helper Lemmas -/

private theorem mem_dedupTargets_not_seen (seen : List (Surface × String)) :
    ∀ (xs : List (Surface × String)) (x : Surface × String),
      x ∈ dedupTargets seen xs → x ∉ seen ∧ x ∈ xs
  | [], _, h => by cases h
  | k :: rest, x, h => by
    unfold dedupTargets at h
    by_cases hc : seen.contains k = true
    · simp only [hc, ↓reduceIte] at h
      have ⟨hns, hmr⟩ := mem_dedupTargets_not_seen seen rest x h
      exact ⟨hns, List.mem_cons_of_mem k hmr⟩
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at h
      rcases h with rfl | hr
      · refine ⟨?_, List.mem_cons_self⟩
        intro hin
        exact hc (List.contains_iff_mem.mpr hin)
      · have ⟨hns, hmr⟩ := mem_dedupTargets_not_seen (k :: seen) rest x hr
        exact ⟨fun hin => hns (List.mem_cons_of_mem k hin), List.mem_cons_of_mem k hmr⟩

private theorem dedupTargets_nodup (seen : List (Surface × String)) :
    ∀ (xs : List (Surface × String)), (dedupTargets seen xs).Nodup
  | [] => List.nodup_nil
  | k :: rest => by
    unfold dedupTargets
    by_cases hc : seen.contains k = true
    · simp only [hc, ↓reduceIte]
      exact dedupTargets_nodup seen rest
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]
      refine List.nodup_cons.mpr ⟨?_, dedupTargets_nodup (k :: seen) rest⟩
      intro hmem
      have ⟨hns, _⟩ := mem_dedupTargets_not_seen (k :: seen) rest k hmem
      exact hns List.mem_cons_self

/-! ## Proof Obligations -/

/-- **Quiet hours suppress proactive `.normal` utterances.** -/
theorem routeUtterance_quiet_suppresses_proactive (u : OutboundUtterance) (p : RouterPolicy)
    (w : QuietWindow) (localMin : Nat)
    (hpro : u.originSurface = none) (hurg : u.urgency = .normal)
    (hw : p.quietWindow = some w) (hq : inQuietWindow w localMin = true) :
    routeUtterance u p localMin = [] := by
  simp [routeUtterance, hpro, hurg, hw, hq]

/-- **`.urgent` utterances always emit their primary intent, even inside quiet hours.** -/
theorem routeUtterance_urgent_overrides_quiet (u : OutboundUtterance) (p : RouterPolicy) (localMin : Nat)
    (hurg : u.urgency = .urgent) :
    { surface := u.targetSurface, channelRef := u.channelRef, isMirror := false } ∈ routeUtterance u p localMin := by
  simp [routeUtterance, hurg]

/-- **No-echo mirror invariant:** no mirror intent ever targets the primary `(targetSurface, channelRef)`
    or echoes back to `u.originSurface`. -/
private theorem map_targetKey_mirrors (xs : List (Surface × String)) :
    (xs.map fun (s, ref) => ({ surface := s, channelRef := ref, isMirror := true } : DeliveryIntent)).map DeliveryIntent.targetKey = xs := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨s, ref⟩
    simp [DeliveryIntent.targetKey, ih]

theorem routeUtterance_no_echo_mirror (u : OutboundUtterance) (p : RouterPolicy) (localMin : Nat)
    (i : DeliveryIntent) (hmem : i ∈ routeUtterance u p localMin) (hmir : i.isMirror = true) :
    (i.surface, i.channelRef) ≠ (u.targetSurface, u.channelRef) ∧ some i.surface ≠ u.originSurface := by
  unfold routeUtterance at hmem
  dsimp only at hmem
  by_cases hsup : (u.originSurface.isNone && u.urgency == .normal &&
      match p.quietWindow with | none => false | some w => inQuietWindow w localMin) = true
  · simp only [hsup, ↓reduceIte] at hmem
    cases hmem
  · simp only [ite_eq_right hsup, List.mem_cons, List.mem_map] at hmem
    rcases hmem with rfl | ⟨⟨s, ref⟩, hmd, rfl⟩
    · simp at hmir
    · have ⟨_, hfilt⟩ := mem_dedupTargets_not_seen _ _ (s, ref) hmd
      simp only [List.mem_filter, Bool.and_eq_true, bne_iff_ne] at hfilt
      exact hfilt.2

/-- **Deduplication invariant:** output `(surface, channelRef)` pairs have no duplicates. -/
theorem routeUtterance_nodup (u : OutboundUtterance) (p : RouterPolicy) (localMin : Nat) :
    ((routeUtterance u p localMin).map DeliveryIntent.targetKey).Nodup := by
  unfold routeUtterance
  dsimp only
  by_cases hsup : (u.originSurface.isNone && u.urgency == .normal &&
      match p.quietWindow with | none => false | some w => inQuietWindow w localMin) = true
  · simp only [hsup, ↓reduceIte]
    exact List.nodup_nil
  · simp only [ite_eq_right hsup, List.map_cons, map_targetKey_mirrors, DeliveryIntent.targetKey]
    refine List.nodup_cons.mpr ⟨?_, dedupTargets_nodup _ _⟩
    intro hmem
    have ⟨hns, _⟩ := mem_dedupTargets_not_seen _ _ _ hmem
    exact hns List.mem_cons_self

/-! ## Non-vacuity witnesses (`decide +kernel`) -/

def samplePolicy : RouterPolicy := {
  mirrorTargets := [(.telegram, "tg-1"), (.webUi, "ui-1"), (.webUi, "ui-1"), (.voice, "v-1")]
  quietWindow := some overnightQuiet
}

-- Proactive normal utterance during quiet hours (23:00 = 1380) is suppressed
example :
    routeUtterance
      { utteranceId := "u1", agentId := "a1", originSurface := none, targetSurface := .telegram, channelRef := "tg-1", text := "check-in", urgency := .normal }
      samplePolicy 1380 = [] := by decide +kernel

-- Urgent proactive utterance during quiet hours overrides quiet and fans out without duplicates or echo
example :
    routeUtterance
      { utteranceId := "u2", agentId := "a1", originSurface := none, targetSurface := .telegram, channelRef := "tg-1", text := "alert", urgency := .urgent }
      samplePolicy 1380 =
      [ { surface := .telegram, channelRef := "tg-1", isMirror := false }
      , { surface := .webUi, channelRef := "ui-1", isMirror := true }
      , { surface := .voice, channelRef := "v-1", isMirror := true } ] := by decide +kernel

-- Reply originating from voice does NOT echo back to voice
example :
    routeUtterance
      { utteranceId := "u3", agentId := "a1", originSurface := some .voice, targetSurface := .telegram, channelRef := "tg-1", text := "reply", urgency := .normal }
      samplePolicy 720 =
      [ { surface := .telegram, channelRef := "tg-1", isMirror := false }
      , { surface := .webUi, channelRef := "ui-1", isMirror := true } ] := by decide +kernel

/-- A channel transport supplies one ordered burst per sender and topic. A
    command boundary is a separate burst. Never promote quoted text to a command. -/
structure Incoming where
  chat : Int
  topic : Nat
  sender : Nat
  forwarded : Bool
  media : Bool
  command : Bool
  deriving DecidableEq, Repr

def Incoming.control (p : Incoming) := p.command && !p.forwarded && !p.media

/-- Within a transport burst, a forward or image and its surrounding comments
    form one turn. Plain conversation keeps its original turn boundaries. -/
def incomingTurns (ps : List Incoming) : List (List Incoming) :=
  if ps.any (fun p => p.forwarded || p.media) then [ps] else ps.map (fun p => [p])

theorem incoming_preserves_order (ps : List Incoming) : (incomingTurns ps).flatten = ps := by
  unfold incomingTurns
  split
  · simp
  · induction ps <;> simp_all

theorem forwarded_not_control (p : Incoming) (h : p.forwarded = true) : p.control = false := by
  simp [Incoming.control, h]

example : (Incoming.mk 1 0 2 true false true).control = false := rfl
example : incomingTurns [⟨1,0,2,false,false,false⟩,⟨1,0,2,true,true,false⟩] =
    [[⟨1,0,2,false,false,false⟩,⟨1,0,2,true,true,false⟩]] := by decide

end LungSpec.ChannelRouter

end
