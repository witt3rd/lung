module

public import LungSpec.ChatSession

/-! # LungSpec.VoiceChannel: formal specification of WebRTC + SIP voice channels (decision 0087)

STATUS: unwired (spec lands first; `@lung/ui/server` and `cloud/channels/voice/` wire it in Slices 2–4).

Proves the security, profile-isolation, barge-in, and spoken-confirmation invariants shared by every
Lung App Framework voice deployment (self-hosted LiveKit WebRTC + SIP cascade over OpenRouter):

* `unlinked_caller_refused`: an unlinked or inactive caller is always refused (fail closed).
* `sip_steward_without_pin_refused`: a SIP call requesting a `steward` profile without DTMF PIN
  verification is always refused (defeats caller-ID spoofing).
* `product_user_never_gets_steward_profile`: requesting a `steward` profile without an operator role
  is refused, never silently downgraded or granted steward tools.
* `barge_in_interrupts_speaking`: user speech during `.speaking` always transitions to `.interrupted`
  so TTS stops immediately.
* `mutating_voice_tool_requires_confirmation`: mutating tools (`submitWork`, `setInitiativeStatus`,
  `answerAsk`) are refused unless explicit spoken confirmation (`confirmed = true`) is present;
  read-only tools (`dbQuery`, `productContext`, `recall`) are allowed without confirmation.
-/

@[expose] public section

namespace LungSpec.VoiceChannel

/-- Voice transport medium. -/
inductive VoiceTransport where
  | webrtc
  | sip
  deriving DecidableEq, Repr

/-- Requested voice session profile kind. -/
inductive RequestedProfile where
  | productUser (tenantId : String) (scopeId : Option String)
  | steward (projectSlug : Option String)
  deriving DecidableEq, Repr

/-- Typed principal verification facts supplied by the auth/channel port. -/
structure CallerAuth where
  linked : Bool
  principalActive : Bool
  isOperator : Bool
  pinVerified : Bool
  deriving DecidableEq, Repr

/-- Typed refusal reasons for voice call admission. -/
inductive VoiceRefusal where
  | unlinkedCaller
  | inactivePrincipal
  | forbiddenStewardRole
  | sipPinRequired
  deriving DecidableEq, Repr

/-- Result of admitting a WebRTC or SIP voice call. -/
inductive VoiceAuthDecision where
  | allow (profile : ChatSession.ChatProfile)
  | refuse (reason : VoiceRefusal)
  deriving DecidableEq, Repr

/-- Fail-closed voice call admission rule (decision 0087). -/
def authorizeCall (transport : VoiceTransport) (auth : CallerAuth)
    (req : RequestedProfile) : VoiceAuthDecision :=
  if !auth.linked then .refuse .unlinkedCaller
  else if !auth.principalActive then .refuse .inactivePrincipal
  else
    match req with
    | .productUser tenantId scopeId =>
      .allow (.productUser tenantId scopeId)
    | .steward projSlug =>
      if !auth.isOperator then .refuse .forbiddenStewardRole
      else if transport == .sip && !auth.pinVerified then .refuse .sipPinRequired
      else .allow (.steward projSlug false)

/-- Voice turn state machine supporting VAD endpointing and barge-in interruption. -/
inductive VoiceTurnState where
  | listening (turn : Nat)
  | thinking (turn : Nat)
  | speaking (turn : Nat) (utteranceSeq : Nat)
  | interrupted (turn : Nat)
  deriving DecidableEq, Repr

/-- Typed events driving the voice turn state machine. -/
inductive VoiceEvent where
  | userSpeechStart
  | userSpeechEnd
  | ttsStart (utteranceSeq : Nat)
  | ttsEnd
  | resumeListening
  deriving DecidableEq, Repr

/-- Advance the voice turn state machine on one event. -/
def stepVoice (st : VoiceTurnState) (ev : VoiceEvent) : VoiceTurnState :=
  match st, ev with
  | .listening t, .userSpeechEnd => .thinking t
  | .thinking t, .ttsStart uSeq => .speaking t uSeq
  | .speaking t _, .userSpeechStart => .interrupted t
  | .speaking t _, .ttsEnd => .listening (t + 1)
  | .interrupted t, .resumeListening => .listening (t + 1)
  | .interrupted t, .userSpeechEnd => .thinking (t + 1)
  | _, _ => st

/-- Voice tool classes (read-only vs. mutating). -/
inductive VoiceToolKind where
  | dbQuery
  | productContext
  | recall
  | submitWork
  | setInitiativeStatus
  | answerAsk
  deriving DecidableEq, Repr

/-- Whether a voice tool mutates fleet or application state. -/
def isMutatingTool : VoiceToolKind → Bool
  | .submitWork | .setInitiativeStatus | .answerAsk => true
  | .dbQuery | .productContext | .recall => false

/-- Whether a voice tool call may execute given the session profile and spoken confirmation state. -/
def allowVoiceTool (profile : ChatSession.ChatProfile) (tool : VoiceToolKind) (spokenConfirmed : Bool) : Bool :=
  match profile with
  | .productUser _ _ =>
    match tool with
    | .productContext | .recall => true
    | _ => false
  | .steward _ _ =>
    if isMutatingTool tool then spokenConfirmed else true

/-! ## Proved properties -/

/-- Unlinked callers are always refused regardless of transport or requested profile. -/
theorem unlinked_caller_refused (t : VoiceTransport) (auth : CallerAuth) (req : RequestedProfile)
    (h : auth.linked = false) :
    authorizeCall t auth req = .refuse .unlinkedCaller := by
  simp [authorizeCall, h]

/-- Inactive principals are always refused. -/
theorem inactive_principal_refused (t : VoiceTransport) (auth : CallerAuth) (req : RequestedProfile)
    (hl : auth.linked = true) (ha : auth.principalActive = false) :
    authorizeCall t auth req = .refuse .inactivePrincipal := by
  simp [authorizeCall, hl, ha]

/-- Non-operators requesting a `steward` voice session are always refused. -/
theorem non_operator_steward_refused (t : VoiceTransport) (auth : CallerAuth) (proj : Option String)
    (hl : auth.linked = true) (ha : auth.principalActive = true) (ho : auth.isOperator = false) :
    authorizeCall t auth (.steward proj) = .refuse .forbiddenStewardRole := by
  simp [authorizeCall, hl, ha, ho]

/-- SIP calls requesting a `steward` session without DTMF PIN verification are always refused. -/
theorem sip_steward_without_pin_refused (auth : CallerAuth) (proj : Option String)
    (hl : auth.linked = true) (ha : auth.principalActive = true)
    (ho : auth.isOperator = true) (hp : auth.pinVerified = false) :
    authorizeCall .sip auth (.steward proj) = .refuse .sipPinRequired := by
  simp [authorizeCall, hl, ha, ho, hp]

/-- Barge-in theorem: user speech during `.speaking` always transitions to `.interrupted`. -/
theorem barge_in_interrupts_speaking (turn uSeq : Nat) :
    stepVoice (.speaking turn uSeq) .userSpeechStart = .interrupted turn := rfl

/-- Mutating voice tools are always refused without explicit spoken confirmation. -/
theorem mutating_voice_tool_requires_confirmation (profile : ChatSession.ChatProfile) (tool : VoiceToolKind)
    (hm : isMutatingTool tool = true) :
    allowVoiceTool profile tool false = false := by
  cases profile with
  | productUser _ _ =>
    cases tool <;> simp [isMutatingTool] at hm <;> rfl
  | steward _ _ =>
    simp [allowVoiceTool, hm]

/-- Product-user voice sessions can never invoke `dbQuery`, `submitWork`, `setInitiativeStatus`, or `answerAsk`. -/
theorem product_user_never_gets_steward_tools (tenantId : String) (scopeId : Option String) (confirmed : Bool) :
    allowVoiceTool (.productUser tenantId scopeId) .dbQuery confirmed = false ∧
    allowVoiceTool (.productUser tenantId scopeId) .submitWork confirmed = false ∧
    allowVoiceTool (.productUser tenantId scopeId) .setInitiativeStatus confirmed = false ∧
    allowVoiceTool (.productUser tenantId scopeId) .answerAsk confirmed = false := by
  simp [allowVoiceTool]

/-- Non-vacuity witness exercising all four invariants. -/
theorem witness_voice_channel :
    let opNoPin : CallerAuth := ⟨true, true, true, false⟩
    let opWithPin : CallerAuth := ⟨true, true, true, true⟩
    let grower : CallerAuth := ⟨true, true, false, false⟩
    authorizeCall .sip opNoPin (.steward (some "acme")) = .refuse .sipPinRequired ∧
    authorizeCall .sip opWithPin (.steward (some "acme")) = .allow (.steward (some "acme") false) ∧
    authorizeCall .webrtc grower (.productUser "acme" (some "org-1")) = .allow (.productUser "acme" (some "org-1")) ∧
    allowVoiceTool (.steward (some "acme") false) .submitWork false = false ∧
    allowVoiceTool (.steward (some "acme") false) .submitWork true = true ∧
    stepVoice (.speaking 1 4) .userSpeechStart = .interrupted 1 := by
  decide

end LungSpec.VoiceChannel

end
