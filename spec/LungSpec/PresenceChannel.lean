module

/-! # PresenceChannel: Full-Duplex WebRTC A/V Presence State Machine (D3)

Pure, total, decidable Lean 4.36.0 specification for generic full-duplex multimodal A/V
presence channels (`cloud/channels/presence/`):

1. **Transport DTLS role (`TransportKind`, `dtlsSetupRole`):**
   Browser/LiveKit uses `actpass`; GStreamer `webrtcsink` hardware endpoints require DTLS
   server role (`passive`).
2. **Generation-counter barge-in (`PresenceState`, `onBargeIn`, `shouldDeliverChunk`):**
   Every barge-in increments `generation`, guaranteeing no stale TTS audio chunk from an
   earlier generation is ever played (`bargeIn_cancels_stale_generation`).
3. **Speaker echo gate (`shouldAcceptMicAudio`):**
   While the agent is speaking and echo gate is closed, ambient mic audio is suppressed
   unless explicit barge-in is detected (`echoGate_suppresses_while_speaking`).
4. **Two-speed System-1 → System-2 handoff (`System1Directive`, `needsSlowEscalation`).**

100% generic, domain- and tenant-agnostic. Pure: no I/O, no heuristics. -/

@[expose] public section

namespace LungSpec.PresenceChannel

/-- Supported WebRTC A/V transport adapters. -/
inductive TransportKind where
  | browserLiveKit
  | gstreamerWebrtcsink
  deriving DecidableEq, Repr

/-- SDP `a=setup:` attribute required for the transport adapter. -/
def dtlsSetupRole : TransportKind → String
  | .browserLiveKit => "actpass"
  | .gstreamerWebrtcsink => "passive"

/-- Audio/TTS playback & echo-gate state of a live presence session. -/
structure PresenceState where
  generation   : Nat := 0
  speaking     : Bool := false
  echoGateOpen : Bool := true
  deriving DecidableEq, Repr

/-- Transition when TTS playback starts for a new utterance. -/
def startSpeaking (st : PresenceState) : PresenceState :=
  { generation := st.generation + 1, speaking := true, echoGateOpen := false }

/-- Transition when TTS playback finishes cleanly. -/
def finishSpeaking (st : PresenceState) : PresenceState :=
  { st with speaking := false, echoGateOpen := true }

/-- Transition when user barge-in cancels active TTS playback. -/
def onBargeIn (st : PresenceState) : PresenceState :=
  { generation := st.generation + 1, speaking := false, echoGateOpen := true }

/-- Whether a synthesized TTS audio chunk belonging to `chunkGen` may be played. -/
def shouldDeliverChunk (st : PresenceState) (chunkGen : Nat) : Bool :=
  st.speaking && (chunkGen == st.generation)

/-- Whether incoming microphone PCM frames should be forwarded to System-1 VAD/ASR. -/
def shouldAcceptMicAudio (st : PresenceState) (bargeInDetected : Bool) : Bool :=
  if st.speaking && !st.echoGateOpen then bargeInDetected else true

/-- Typed System-1 realtime directive. -/
inductive System1Directive where
  | speak (text : String)
  | deferToSlow (brief : String)
  | staySilent
  deriving DecidableEq, Repr

/-- Whether a System-1 directive requires escalating a turn to `lung-agent` System-2. -/
def needsSlowEscalation : System1Directive → Bool
  | .deferToSlow _ => true
  | .speak _ | .staySilent => false

/-! ## Proof Obligations -/

/-- **Barge-in cancels every stale TTS chunk** from the current or earlier generation. -/
theorem bargeIn_cancels_stale_generation (st : PresenceState) (chunkGen : Nat) :
    shouldDeliverChunk (onBargeIn st) chunkGen = false := by
  simp [shouldDeliverChunk, onBargeIn]

/-- **Barge-in strictly advances the generation counter.** -/
theorem bargeIn_advances_generation (st : PresenceState) :
    st.generation < (onBargeIn st).generation := by
  simp [onBargeIn]

/-- **Echo gate suppresses mic feedback while speaking** unless barge-in is detected. -/
theorem echoGate_suppresses_while_speaking (st : PresenceState)
    (hs : st.speaking = true) (hg : st.echoGateOpen = false) :
    shouldAcceptMicAudio st false = false := by
  simp [shouldAcceptMicAudio, hs, hg]

/-- **Barge-in always passes through the echo gate.** -/
theorem echoGate_allows_bargeIn (st : PresenceState) :
    shouldAcceptMicAudio st true = true := by
  unfold shouldAcceptMicAudio
  split <;> rfl

/-- **GStreamer `webrtcsink` always negotiates DTLS server role (`passive`).** -/
theorem gstreamer_dtls_passive :
    dtlsSetupRole .gstreamerWebrtcsink = "passive" := rfl

/-! ## Non-vacuity witnesses (`decide +kernel`) -/

example : dtlsSetupRole .browserLiveKit = "actpass" := by decide +kernel
example : dtlsSetupRole .gstreamerWebrtcsink = "passive" := by decide +kernel
example : shouldDeliverChunk (startSpeaking {}) 1 = true := by decide +kernel
example : shouldDeliverChunk (onBargeIn (startSpeaking {})) 1 = false := by decide +kernel
example : shouldAcceptMicAudio (startSpeaking {}) false = false := by decide +kernel
example : shouldAcceptMicAudio (startSpeaking {}) true = true := by decide +kernel
example : needsSlowEscalation (.deferToSlow "check history") = true := by decide +kernel
example : needsSlowEscalation .staySilent = false := by decide +kernel

end LungSpec.PresenceChannel

end
