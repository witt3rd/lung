import LungSpec.PoolEvent
import LungSpec.RunSpecRead
/-! # `LungSpec.PoolEvent` boundary check (`lung-check`)

Checks `PoolEvent.event` and `RunSpecRead.telemetryOf` / `RunSpecRead.eventOf` through the real JSON text codec (`Json.parse` / `Json.compress`):
* unreported `completionTokens`, `reasoningTokens`, and `spentExact` serialize as `null`, never `0` or `false`;
* reported `completionTokens`, `reasoningTokens`, and `spentExact` (both `true` and `false`) survive `compress` and `parse`;
* a `base` carrying stale or forged values for those keys is overwritten by `PoolEvent.event`;
* `RunSpecRead.telemetryOf` and `RunSpecRead.eventOf` decode reported `completionTokens`, `reasoningTokens`, and `spentExact` from report JSON, leave absent or ill-typed ones as `none`/`null`, and carry old reports unchanged.
Test code: not part of what `lung-agent` executes. -/
namespace Lung.PoolEventCheck
open LeanJson.Compat LungSpec.PoolEvent VbmWork VbmDispatcher

private def roundtrip (j : Json) : Except String Json :=
  Json.parse j.compress

private def field (j : Json) (k : String) : Option Json :=
  (j.getObjVal? k).toOption

def selfTest : IO UInt32 := do
  let badR ← IO.mkRef 0
  let nR ← IO.mkRef 0
  let expect (what : String) (ok : Bool) : IO Unit := do
    nR.modify (· + 1)
    if !ok then
      IO.eprintln s!"[pool-event] {what}"
      badR.modify (· + 1)
  let rep : Report := ⟨.done [], some "abcdef0123456789"⟩
  let base := Json.mkObj [("id", "item-1"), ("host", "h1"), ("completionTokens", 999), ("reasoningTokens", 888), ("spentExact", false)]
  -- 1. Unreported optional fields serialize as JSON null and overwrite stale base keys
  let evUnreported := event base rep {} 12
  match roundtrip evUnreported with
  | .error e => expect s!"unreported event failed to roundtrip: {e}" false
  | .ok parsed =>
    expect "unreported completionTokens is null" (field parsed "completionTokens" == some Json.null)
    expect "unreported reasoningTokens is null" (field parsed "reasoningTokens" == some Json.null)
    expect "unreported spentExact is null" (field parsed "spentExact" == some Json.null)
    expect "base id is carried" (field parsed "id" == some (Json.str "item-1"))
  -- 2. Reported fields (spentExact = true) survive compress/parse and overwrite base
  let tTrue : Telemetry := { spent := some 100, rounds := some 2, calls := some 4, promptTokens := some 500, cachedTokens := some 200, completionTokens := some 75, reasoningTokens := some 25, spentExact := some true }
  match roundtrip (event base rep tTrue 12) with
  | .error e => expect s!"reported(true) event failed to roundtrip: {e}" false
  | .ok parsed =>
    expect "reported completionTokens is 75" (field parsed "completionTokens" == some (75 : Json))
    expect "reported reasoningTokens is 25" (field parsed "reasoningTokens" == some (25 : Json))
    expect "reported spentExact=true is true" (field parsed "spentExact" == some (Json.bool true))
  -- 3. Reported spentExact = false is preserved distinctly from null
  let tFalse : Telemetry := { completionTokens := some 0, reasoningTokens := some 0, spentExact := some false }
  match roundtrip (event (.obj ∅) rep tFalse 12) with
  | .error e => expect s!"reported(false) event failed to roundtrip: {e}" false
  | .ok parsed =>
    expect "reported completionTokens=0 is 0, not null" (field parsed "completionTokens" == some (0 : Json))
    expect "reported reasoningTokens=0 is 0, not null" (field parsed "reasoningTokens" == some (0 : Json))
    expect "reported spentExact=false is false, not null" (field parsed "spentExact" == some (Json.bool false))
  -- 4. RunSpecRead.telemetryOf + eventOf: full report with completionTokens, reasoningTokens, spentExact = true
  let reportFullJson := "{\"outcome\":\"done\",\"spent\":100,\"rounds\":2,\"calls\":4,\"promptTokens\":500,\"cachedTokens\":200,\"completionTokens\":75,\"reasoningTokens\":25,\"spentExact\":true}"
  match Json.parse reportFullJson with
  | .error e => expect s!"full report failed to parse: {e}" false
  | .ok rj =>
    let t := LungSpec.RunSpecRead.telemetryOf (some rj)
    expect "telemetryOf decodes completionTokens=75" (t.completionTokens == some 75)
    expect "telemetryOf decodes reasoningTokens=25" (t.reasoningTokens == some 25)
    expect "telemetryOf decodes spentExact=true" (t.spentExact == some true)
    match roundtrip (LungSpec.RunSpecRead.eventOf base rep (some rj) 12) with
    | .error e => expect s!"eventOf(full) failed to roundtrip: {e}" false
    | .ok parsed =>
      expect "eventOf(full) completionTokens is 75" (field parsed "completionTokens" == some (75 : Json))
      expect "eventOf(full) reasoningTokens is 25" (field parsed "reasoningTokens" == some (25 : Json))
      expect "eventOf(full) spentExact is true" (field parsed "spentExact" == some (Json.bool true))
  -- 5. RunSpecRead.telemetryOf + eventOf: spentExact = false preserved distinctly from null
  let reportFalseJson := "{\"outcome\":\"done\",\"spent\":100,\"completionTokens\":0,\"reasoningTokens\":0,\"spentExact\":false}"
  match Json.parse reportFalseJson with
  | .error e => expect s!"false report failed to parse: {e}" false
  | .ok rj =>
    let t := LungSpec.RunSpecRead.telemetryOf (some rj)
    expect "telemetryOf decodes completionTokens=0" (t.completionTokens == some 0)
    expect "telemetryOf decodes reasoningTokens=0" (t.reasoningTokens == some 0)
    expect "telemetryOf decodes spentExact=false" (t.spentExact == some false)
    match roundtrip (LungSpec.RunSpecRead.eventOf base rep (some rj) 12) with
    | .error e => expect s!"eventOf(false) failed to roundtrip: {e}" false
    | .ok parsed =>
      expect "eventOf(false) completionTokens is 0" (field parsed "completionTokens" == some (0 : Json))
      expect "eventOf(false) reasoningTokens is 0" (field parsed "reasoningTokens" == some (0 : Json))
      expect "eventOf(false) spentExact is false" (field parsed "spentExact" == some (Json.bool false))
  -- 6. RunSpecRead.telemetryOf + eventOf: old report without new keys, and ill-typed values
  let reportOldJson := "{\"outcome\":\"done\",\"spent\":42,\"rounds\":1,\"calls\":2,\"promptTokens\":100,\"cachedTokens\":50}"
  match Json.parse reportOldJson with
  | .error e => expect s!"old report failed to parse: {e}" false
  | .ok rj =>
    let t := LungSpec.RunSpecRead.telemetryOf (some rj)
    expect "old report completionTokens is none" (t.completionTokens == none)
    expect "old report reasoningTokens is none" (t.reasoningTokens == none)
    expect "old report spentExact is none" (t.spentExact == none)
    match roundtrip (LungSpec.RunSpecRead.eventOf base rep (some rj) 12) with
    | .error e => expect s!"eventOf(old) failed to roundtrip: {e}" false
    | .ok parsed =>
      expect "eventOf(old) completionTokens is null" (field parsed "completionTokens" == some Json.null)
      expect "eventOf(old) reasoningTokens is null" (field parsed "reasoningTokens" == some Json.null)
      expect "eventOf(old) spentExact is null" (field parsed "spentExact" == some Json.null)
  let reportBadJson := "{\"completionTokens\":\"75\",\"reasoningTokens\":-1,\"spentExact\":1}"
  match Json.parse reportBadJson with
  | .error e => expect s!"bad report failed to parse: {e}" false
  | .ok rj =>
    let t := LungSpec.RunSpecRead.telemetryOf (some rj)
    expect "ill-typed completionTokens is none" (t.completionTokens == none)
    expect "ill-typed reasoningTokens is none" (t.reasoningTokens == none)
    expect "ill-typed spentExact is none" (t.spentExact == none)
  let bad ← badR.get
  let n ← nR.get
  if bad == 0 then
    IO.println s!"pool-event check: optional telemetry fields ({n} checks): ok"
    return 0
  else
    IO.eprintln s!"[pool-event] {bad} of {n} checks failed"
    return 1

end Lung.PoolEventCheck
