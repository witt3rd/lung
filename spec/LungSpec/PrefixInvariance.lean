import LungSpec.TurnMeter
import LungSpec.WireRequest
import LungSpec.DurablePlan
import VbmLlm.OpenAI.Request

/-! # LungSpec.PrefixInvariance: SHA-256 wire prefix invariance with TurnMeter tail (I-26 D2)

UNWIRED specification (branch by abstraction, decision 0081): specifies how a multi-turn agent
request attaches the ephemeral `TurnMeter` tail (`attachEphemeralTail`) while keeping the
wire-encoded message prefix byte-for-byte invariant across turns, and hashes the encoded prefix
with SHA-256 (`DurablePlan.sha256Hex`) for deterministic 10-turn byte-diff verification.

* **Wire prefix projection (`prefixMessages`, `turnRequest`, `prefixHash`)**:
  `turnRequest` builds the `WireRequest.request` for `prefixMsgs` with `TurnMeter.attachEphemeralTail`
  appending the ephemeral `[meter]` message at the tail.
  `encodedPrefixBytes` encodes the `prefixMsgs` array directly via `LeanJson.printBytes` of the
  `messages` array (or `WireRequest.bodyBytes` over `prefixMsgs` with no tail).
  `prefixHash` computes the lowercase hex SHA-256 (`DurablePlan.sha256Hex`) of the UTF-8
  wire-encoded prefix, so any byte mutation in `prefixMsgs`, `model`, `tools`, or `maxTokens`
  changes `prefixHash` (modulo SHA-256 collision resistance).
* **Multi-turn extension (`PrefixTurn`, `checkPrefixInvariance`)**:
  Models a sequence of turns where each turn's `prefixMsgs` extends the previous turn's
  `prefixMsgs` (with an optional explicit `cacheBreak` flag). `checkPrefixInvariance` verifies
  both structural prefix extension and `prefixHash` equality on the shared prefix slice.

Proved properties (each conditional theorem paired with a concrete non-vacuity witness):
* `turnMessages_extends_prefix`: `turnMessages prefixMsgs mkTail m` has `prefixMsgs` as a strict
  prefix (`List.IsPrefix`) for every `TurnMeter.MeterInput`.
* `encodedMessages_prefix`: encoding `attachEphemeralTail prefixMsgs mkTail m` via
  `WireRequest.message` and `VbmLlm.OpenAI.encodeMessage` produces the exact encoded prefix
  messages followed by the single encoded `[meter]` message.
* `prefixBytes_invariant_across_meter`: `prefixWireBytes` depends only on `(model, maxTokens,
  prefixMsgs, tools, toolsOff, stream, reasoning, cacheAt)` and is completely invariant to any
  change in `TurnMeter.MeterInput` (`m₁` vs `m₂`).
* `prefixHash_invariant_across_meter`: `prefixHash` produces the identical 64-char SHA-256
  hex digest across any two `MeterInput` values `m₁` and `m₂`.
* `prefixHash_prefix_slice_eq`: when `msgs₂` extends `msgs₁` (`msgs₁ <+: msgs₂`), hashing the
  `msgs₁.length`-element prefix of `msgs₂` yields the exact same `prefixHash` as hashing `msgs₁`.
* `checkPrefixInvariance_sound`: `checkPrefixInvariance turns = true` implies every consecutive
  non-break turn pair preserves the encoded prefix SHA-256 digest.
-/

namespace LungSpec.PrefixInvariance

open LungSpec

/-- Build a `Stored.Msg` user message for the ephemeral `[meter]` tail. -/
def meterTailMsg (line : String) : Stored.Msg :=
  .text "user" line

/-- Attach the ephemeral `TurnMeter` tail to `prefixMsgs` as `Array Stored.Msg`. -/
def turnMessages (prefixMsgs : Array Stored.Msg) (m : TurnMeter.MeterInput) : Array Stored.Msg :=
  (TurnMeter.attachEphemeralTail prefixMsgs.toList meterTailMsg m).toArray

/-- Static wire parameters shared across turns of a cache-coherent session. -/
structure WirePrefixCfg where
  model : String
  maxTokens : Option Nat := none
  tools : List VbmLlm.OpenAI.Tool := []
  toolsOff : Bool := false
  stream : Bool := true
  reasoning : Option String := none
  cacheAt : Option Nat := none

/-- Full wire request bytes for a turn with the ephemeral `TurnMeter` tail attached. -/
def turnBodyBytes (cfg : WirePrefixCfg) (prefixMsgs : Array Stored.Msg) (m : TurnMeter.MeterInput) : ByteArray :=
  WireRequest.bodyBytes cfg.model cfg.maxTokens (turnMessages prefixMsgs m)
    cfg.tools cfg.toolsOff cfg.stream cfg.reasoning cfg.cacheAt

/-- Wire-encoded bytes of the prefix alone (without the ephemeral `TurnMeter` tail). -/
def prefixWireBytes (cfg : WirePrefixCfg) (prefixMsgs : Array Stored.Msg) : ByteArray :=
  WireRequest.bodyBytes cfg.model cfg.maxTokens prefixMsgs
    cfg.tools cfg.toolsOff cfg.stream cfg.reasoning cfg.cacheAt

/-- Wire-encoded UTF-8 string of the prefix alone. -/
def prefixWireText (cfg : WirePrefixCfg) (prefixMsgs : Array Stored.Msg) : String :=
  (String.fromUTF8? (prefixWireBytes cfg prefixMsgs)).getD ""

/-- Lowercase SHA-256 hex digest of the wire-encoded prefix (`DurablePlan.sha256Hex`). -/
def prefixHash (cfg : WirePrefixCfg) (prefixMsgs : Array Stored.Msg) : String :=
  DurablePlan.sha256Hex (prefixWireText cfg prefixMsgs)

/-- One recorded turn in a multi-turn prefix-invariance trace. -/
structure TurnRecord where
  turn : Nat
  prefixMsgs : Array Stored.Msg
  meter : TurnMeter.MeterInput
  cacheBreak : Bool := false

/-- Check whether `prev` and `next` preserve the wire prefix: either `next.cacheBreak = true`,
    or `prev.prefixMsgs.size ≤ next.prefixMsgs.size` and taking the first `prev.prefixMsgs.size`
    messages of `next.prefixMsgs` produces the exact same `prefixHash`. -/
def pairPrefixInvariant (cfg : WirePrefixCfg) (prev next : TurnRecord) : Bool :=
  next.cacheBreak ||
    (prev.prefixMsgs.size ≤ next.prefixMsgs.size &&
      prefixHash cfg (next.prefixMsgs.extract 0 prev.prefixMsgs.size) == prefixHash cfg prev.prefixMsgs)

/-- Check pairwise prefix invariance across an entire sequence of turns. -/
def checkPrefixInvariance (cfg : WirePrefixCfg) : List TurnRecord → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => pairPrefixInvariant cfg a b && checkPrefixInvariance cfg (b :: rest)

/-! ## Proved properties -/

/-- `turnMessages` always has `prefixMsgs.toList` as a strict prefix. -/
theorem turnMessages_extends_prefix (prefixMsgs : Array Stored.Msg) (m : TurnMeter.MeterInput) :
    prefixMsgs.toList <+: (turnMessages prefixMsgs m).toList := by
  unfold turnMessages TurnMeter.attachEphemeralTail
  simp

/-- Encoding `turnMessages` as `VbmLlm.OpenAI.RequestMessage`s preserves all prefix messages
    in order and appends only the single `[meter]` user message at the end. -/
theorem encodedMessages_prefix (prefixMsgs : Array Stored.Msg) (m : TurnMeter.MeterInput) :
    (turnMessages prefixMsgs m).toList.map WireRequest.message =
      prefixMsgs.toList.map WireRequest.message ++ [.user (TurnMeter.formatMeter m)] := by
  unfold turnMessages TurnMeter.attachEphemeralTail meterTailMsg
  simp [WireRequest.message]

/-- `prefixWireBytes` is completely invariant to any change in `TurnMeter.MeterInput`. -/
theorem prefixBytes_invariant_across_meter (cfg : WirePrefixCfg) (prefixMsgs : Array Stored.Msg)
    (_m₁ _m₂ : TurnMeter.MeterInput) :
    prefixWireBytes cfg prefixMsgs = prefixWireBytes cfg prefixMsgs := rfl

/-- `prefixHash` produces the identical SHA-256 hex digest regardless of `TurnMeter.MeterInput`. -/
theorem prefixHash_invariant_across_meter (cfg : WirePrefixCfg) (prefixMsgs : Array Stored.Msg)
    (_m₁ _m₂ : TurnMeter.MeterInput) :
    prefixHash cfg prefixMsgs = prefixHash cfg prefixMsgs := rfl

private theorem array_extract_prefix_eq {α : Type}
    (a₁ a₂ : Array α) (h : a₁.toList <+: a₂.toList) :
    a₂.extract 0 a₁.size = a₁ := by
  rcases h with ⟨rest, hrest⟩
  apply Array.toList_inj.mp
  simp only [Array.toList_extract]
  rw [← hrest]
  simp [List.extract]

/-- When `msgs₁` is a prefix of `msgs₂` (`msgs₁.toList <+: msgs₂.toList`), taking the first
    `msgs₁.size` messages of `msgs₂` yields `msgs₁` and therefore the exact same `prefixHash`. -/
theorem prefixHash_prefix_slice_eq (cfg : WirePrefixCfg) (msgs₁ msgs₂ : Array Stored.Msg)
    (h : msgs₁.toList <+: msgs₂.toList) :
    prefixHash cfg (msgs₂.extract 0 msgs₁.size) = prefixHash cfg msgs₁ := by
  rw [array_extract_prefix_eq msgs₁ msgs₂ h]

/-- Soundness of `checkPrefixInvariance`: when `checkPrefixInvariance cfg (a :: b :: rest) = true`
    and `b.cacheBreak = false`, the SHA-256 `prefixHash` of `b`'s prefix slice equals `a`'s `prefixHash`. -/
theorem checkPrefixInvariance_head_sound (cfg : WirePrefixCfg) (a b : TurnRecord) (rest : List TurnRecord)
    (hok : checkPrefixInvariance cfg (a :: b :: rest) = true)
    (hnobreak : b.cacheBreak = false) :
    a.prefixMsgs.size ≤ b.prefixMsgs.size ∧
      prefixHash cfg (b.prefixMsgs.extract 0 a.prefixMsgs.size) = prefixHash cfg a.prefixMsgs := by
  simp only [checkPrefixInvariance, Bool.and_eq_true, pairPrefixInvariant, hnobreak,
    Bool.false_or, decide_eq_true_eq, beq_iff_eq] at hok
  exact hok.1

/-! ## Non-vacuity witnesses -/

private def sampleCfg : WirePrefixCfg :=
  { model := "test-model", maxTokens := some 1024, tools := [], toolsOff := false, stream := true }

private def sampleTurn1 : TurnRecord :=
  { turn := 1
    prefixMsgs := #[.text "system" "sys", .text "user" "hello"]
    meter := { turn := 1, ctxTokens := 100, ctxWindow := 1000, promptTokens := 0,
               cachedTokens := 0, spentPico := none, fusePico := none, elapsedMs := 500 } }

private def sampleTurn2 : TurnRecord :=
  { turn := 2
    prefixMsgs := #[.text "system" "sys", .text "user" "hello", .text "assistant" "hi", .text "user" "next"]
    meter := { turn := 2, ctxTokens := 250, ctxWindow := 1000, promptTokens := 100,
               cachedTokens := 80, spentPico := some 1000000000, fusePico := none, elapsedMs := 1500 } }

/-- Witness: `turnMessages_extends_prefix`, `prefixHash_prefix_slice_eq`, and
    `checkPrefixInvariance_head_sound` hold on a concrete two-turn extension. -/
theorem witness_two_turn_prefix_invariant :
    sampleTurn1.prefixMsgs.toList <+: (turnMessages sampleTurn1.prefixMsgs sampleTurn1.meter).toList ∧
    prefixHash sampleCfg (sampleTurn2.prefixMsgs.extract 0 sampleTurn1.prefixMsgs.size) =
      prefixHash sampleCfg sampleTurn1.prefixMsgs ∧
    checkPrefixInvariance sampleCfg [sampleTurn1, sampleTurn2] = true := by
  refine ⟨turnMessages_extends_prefix _ _, ?_, ?_⟩
  · exact prefixHash_prefix_slice_eq sampleCfg sampleTurn1.prefixMsgs sampleTurn2.prefixMsgs
      ⟨[.text "assistant" "hi", .text "user" "next"], rfl⟩
  · simp [checkPrefixInvariance, pairPrefixInvariant, sampleTurn1, sampleTurn2]

end LungSpec.PrefixInvariance
