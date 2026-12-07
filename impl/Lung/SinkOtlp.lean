import LeanJson.Compat
import LungSpec.TelemetryOtlp
import LungSpec.TelemetryShip
import Lung.SinkClickHouse
/-! # `Lung.SinkOtlp`: the OTLP/HTTP JSON log sink adapter (decision 0070, 0054 principle 4)

A BOUNDARY over `LungSpec.TelemetryOtlp` and `Lung.SinkClickHouse.Transport`:
* Reads `telemetry.otlp` and resolves optional `bearer_env` via `LungSpec.TelemetryOtlp.ioOpenWith` (absent or `false` is OFF; unset/empty `bearer_env` fails closed with `Refusal.unsetEnv`).
* Exports batch payloads via `LungSpec.TelemetryOtlp.exportBatchWithM`, posting non-empty requests over `tr` (`application/json`).
* Decides nothing (`deciding = 0` under G2): handle construction, profile parsing, bearer resolution, batch orchestration, URL construction, bearer header formatting, and OTLP JSON encoding live in `LungSpec.TelemetryOtlp`. -/
namespace Lung.SinkOtlp
open LeanJson.Compat LungSpec LungSpec.TelemetryOtlp

/-- OTLP HTTP/TLS sink handle: `exportBatch` posts a non-empty batch to `<endpoint>/v1/logs` and returns `.ok ()` on HTTP 2xx or `.error rawSubstrateTag` on failure (never throws). -/
abbrev Handle := LungSpec.TelemetryOtlp.Handle
abbrev Handle.exportBatch := LungSpec.TelemetryOtlp.Handle.exportBatch
abbrev Handle.cfg := LungSpec.TelemetryOtlp.Handle.cfg

/-- Build the batch-export boundary over `tr` with an already-resolved optional bearer token. -/
abbrev mkHandle : Lung.SinkClickHouse.Transport → Cfg → Option String → Handle :=
  ioMkHandle

/-- Open the OTLP sink from a host profile JSON: returns `.ok none` when `telemetry` or `telemetry.otlp` is absent/`false` (feature off by default), `.ok (some handle)` when configured (and any named `bearer_env` is set), or `.error refusal` (never containing a secret value). -/
abbrev openWith : Lung.SinkClickHouse.Transport → Json → IO (Except Refusal (Option Handle)) :=
  ioOpenWith

/-- Open the OTLP sink over the real HTTP/TLS substrate. -/
abbrev open? : Json → IO (Except Refusal (Option Handle)) :=
  ioOpen? Lung.SinkClickHouse.httpTransport

end Lung.SinkOtlp
