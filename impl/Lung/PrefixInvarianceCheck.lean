import LungSpec.TurnMeter
import LungSpec.PrefixInvariance
import LungSpec.WireRequest
import Lung.Durable
/-! # Conformance suite for `LungSpec.TurnMeter` & `LungSpec.PrefixInvariance` (`lung-check`)

Verifies 10-turn SHA-256 wire prefix invariance when attaching the ephemeral `[meter]` tail
(`LungSpec.TurnMeter.formatMeter` / `LungSpec.PrefixInvariance.turnMessages`) across an
append-only multi-turn conversation:
1. Over 10 consecutive turns with varying `turn`, `ctxTokens`, `promptTokens`, `cachedTokens`,
   `spentPico`, `fusePico`, and `elapsedMs`, the prefix SHA-256 (`Lung.sha256Hex` /
   `LungSpec.PrefixInvariance.prefixHash`) of every turn's prefix slice matches the prior
   turn's prefix hash byte-for-byte (`checkPrefixInvariance = true`).
2. Comparing `turnBodyBytes` across distinct `MeterInput` values for the same prefix keeps
   the prefix slice identical while changing only the trailing `[meter]` user message.
3. Mutating any single byte in a prefix message changes `prefixHash` and fails
   `checkPrefixInvariance` (negative mutant check).
-/
namespace Lung.PrefixInvarianceCheck
open LungSpec

private def sampleCfg : PrefixInvariance.WirePrefixCfg :=
  { model := "mock-model"
    maxTokens := some 2048
    tools := []
    toolsOff := false
    stream := true
    reasoning := none
    cacheAt := some 1 }

private def mkTurnRecord (t : Nat) (pfx : Array Stored.Msg) : PrefixInvariance.TurnRecord :=
  { turn := t
    prefixMsgs := pfx
    meter :=
      { turn := t
        ctxTokens := 400 + t * 250
        ctxWindow := 128000
        promptTokens := if t <= 1 then 0 else 350 + t * 200
        cachedTokens := if t <= 1 then 0 else 300 + t * 180
        spentPico := some (t * 150000000000)
        fusePico := some 5000000000000
        elapsedMs := t * 1250 }
    cacheBreak := false }

private def buildTenTurns : List PrefixInvariance.TurnRecord :=
  (List.range 10).foldl
    (fun acc idx =>
      let t := idx + 1
      let prev := match acc.getLast? with
        | some r => r.prefixMsgs
        | none => #[.text "system" "You are a verified agent."]
      let pfx := prev
        |>.push (.text "user" s!"turn {t} request")
        |>.push (.text "assistant" s!"turn {t} reply")
      acc ++ [mkTurnRecord t pfx])
    []

def selfTest : IO UInt32 := do
  let good ← IO.mkRef true
  let check (what : String) (ok : Bool) : IO Unit := do
    unless ok do
      IO.eprintln s!"[prefix-invariance-check] FAILED: {what}"
      good.set false

  let turns := buildTenTurns
  check "10 turns constructed" (turns.length == 10)

  -- 1. Pairwise 10-turn SHA-256 byte-diff check via LungSpec.PrefixInvariance.checkPrefixInvariance
  check "10-turn checkPrefixInvariance passes" (PrefixInvariance.checkPrefixInvariance sampleCfg turns)

  -- 2. Explicit SHA-256 prefix-slice equality for every consecutive turn pair (t -> t+1)
  let mut prev? : Option PrefixInvariance.TurnRecord := none
  for rec in turns do
    let full := PrefixInvariance.turnMessages rec.prefixMsgs rec.meter
    let tailLine := TurnMeter.formatMeter rec.meter
    check s!"turn {rec.turn} tail starts with [meter]" (tailLine.startsWith "[meter] ")
    check s!"turn {rec.turn} tail is single-line" (!tailLine.contains '
' && !tailLine.contains '
')
    check s!"turn {rec.turn} appends exactly 1 tail message" (full.size == rec.prefixMsgs.size + 1)
    check s!"turn {rec.turn} last message is [meter]" (full[rec.prefixMsgs.size]? == some (Stored.Msg.text "user" tailLine))
    -- Prefix slice of turnMessages matches prefixMsgs byte-for-byte in wire encoding and SHA-256
    let hSlice := PrefixInvariance.prefixHash sampleCfg (full.extract 0 rec.prefixMsgs.size)
    let hPfx := PrefixInvariance.prefixHash sampleCfg rec.prefixMsgs
    check s!"turn {rec.turn} wire prefix SHA-256 matches prefixMsgs" (hSlice == hPfx)
    -- Verify Lung.sha256Hex agrees with PrefixInvariance.prefixHash
    let wireText := PrefixInvariance.prefixWireText sampleCfg rec.prefixMsgs
    check s!"turn {rec.turn} Lung.sha256Hex matches prefixHash" (Lung.sha256Hex wireText == hPfx)
    if let some prev := prev? then
      let prevBytes := PrefixInvariance.prefixWireBytes sampleCfg prev.prefixMsgs
      let nextSliceBytes := PrefixInvariance.prefixWireBytes sampleCfg (rec.prefixMsgs.extract 0 prev.prefixMsgs.size)
      check s!"turn {prev.turn}->{rec.turn} prefix bytes identical" (prevBytes == nextSliceBytes)
      check s!"turn {prev.turn}->{rec.turn} prefix SHA-256 identical"
        (Lung.sha256Hex (PrefixInvariance.prefixWireText sampleCfg prev.prefixMsgs) ==
         Lung.sha256Hex (PrefixInvariance.prefixWireText sampleCfg (rec.prefixMsgs.extract 0 prev.prefixMsgs.size)))
    prev? := some rec

  -- 3. Same prefix under two different MeterInputs produces identical prefixHash and different full body bytes
  if let some t1 := turns.head? then
    let mA := t1.meter
    let mB : TurnMeter.MeterInput :=
      { turn := 99, ctxTokens := 99999, ctxWindow := 128000, promptTokens := 50000,
        cachedTokens := 49000, spentPico := some 999000000000, fusePico := some 5000000000000,
        elapsedMs := 3661000 }
    let bodyA := PrefixInvariance.turnBodyBytes sampleCfg t1.prefixMsgs mA
    let bodyB := PrefixInvariance.turnBodyBytes sampleCfg t1.prefixMsgs mB
    check "different MeterInput changes full turnBodyBytes" (bodyA != bodyB)
    check "different MeterInput keeps prefixHash identical"
      (PrefixInvariance.prefixHash sampleCfg (PrefixInvariance.turnMessages t1.prefixMsgs mA |>.extract 0 t1.prefixMsgs.size) ==
       PrefixInvariance.prefixHash sampleCfg (PrefixInvariance.turnMessages t1.prefixMsgs mB |>.extract 0 t1.prefixMsgs.size))

  -- 4. Negative mutant check: mutating 1 byte in turn 5's prefix must fail checkPrefixInvariance
  let mutatedTurns := turns.map fun rec =>
    if rec.turn == 5 then
      { rec with prefixMsgs := rec.prefixMsgs.set! 1 (.text "user" "turn 1 MUTATED") }
    else rec
  check "mutated prefix fails checkPrefixInvariance" (!PrefixInvariance.checkPrefixInvariance sampleCfg mutatedTurns)

  if ← good.get then
    IO.println "prefix-invariance: 10-turn TurnMeter SHA-256 wire prefix invariance and mutant rejection ok"
    pure 0
  else
    pure 1

end Lung.PrefixInvarianceCheck
