import LeanJson.Compat
import LungSpec.TelemetryOtlp
import LungSpec.TelemetryShip
import Lung.SinkClickHouse
/-! # `Lung.SinkOtlp`: the OTLP/HTTP JSON log sink adapter (decision 0070, 0054 principle 4)

A BOUNDARY over `LungSpec.TelemetryOtlp` and `Lung.SinkClickHouse.Transport`:
* Reads `telemetry.otlp` and resolves optional `bearer_env` via `LungSpec.TelemetryOtlp.openPlanM` (absent or `false` is OFF; unset/empty `bearer_env` fails closed with `Refusal.unsetEnv`).
* Prepares batch payloads via `LungSpec.TelemetryOtlp.prepareBatch` and posts them over `tr` (`application/json`).
* Decides nothing (`deciding = 0` under G2): profile parsing, bearer resolution, URL construction, bearer header formatting, and OTLP JSON encoding live in `LungSpec.TelemetryOtlp`. -/
namespace Lung.SinkOtlp
open LeanJson.Compat LungSpec LungSpec.TelemetryOtlp

/-- OTLP HTTP/TLS sink handle: `exportBatch` posts a non-empty batch to `<endpoint>/v1/logs` and returns `.ok ()` on HTTP 2xx or `.error rawSubstrateTag` on failure (never throws). -/
structure Handle where
  cfg : Cfg
  exportBatch : List TelemetryEvent.Event → IO (Except String Unit)

/-- Build the batch-export boundary over `tr` with an already-resolved optional bearer token. -/
def mkHandle (tr : Lung.SinkClickHouse.Transport) (cfg : Cfg) (bearer : Option String) : Handle where
  cfg := cfg
  exportBatch := fun evs => do
    match prepareBatch cfg bearer evs with
    | none => pure (.ok ())
    | some req =>
      try
        discard <| tr "POST" req.url req.headers "application/json" req.body req.timeoutMs
        pure (.ok ())
      catch e =>
        pure (.error (toString e))

/-- Open the OTLP sink from a host profile JSON: returns `.ok none` when `telemetry` or `telemetry.otlp` is absent/`false` (feature off by default), `.ok (some handle)` when configured (and any named `bearer_env` is set), or `.error refusal` (never containing a secret value). -/
def openWith (tr : Lung.SinkClickHouse.Transport) (prof : Json) : IO (Except Refusal (Option Handle)) := do
  match ← openPlanM prof (fun k => IO.getEnv k) with
  | .error r => pure (.error r)
  | .ok none => pure (.ok none)
  | .ok (some (cfg, bearer)) => pure (.ok (some (mkHandle tr cfg bearer)))

/-- Open the OTLP sink over the real HTTP/TLS substrate. -/
def open? (prof : Json) : IO (Except Refusal (Option Handle)) :=
  openWith Lung.SinkClickHouse.httpTransport prof

end Lung.SinkOtlp
