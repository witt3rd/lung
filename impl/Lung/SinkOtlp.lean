import LeanJson.Compat
import LungSpec.TelemetryOtlp
import LungSpec.TelemetryShip
import Lung.SinkClickHouse
/-! # `Lung.SinkOtlp`: the OTLP/HTTP JSON log sink adapter (decision 0070, 0054 principle 4)

A BOUNDARY over `LungSpec.TelemetryOtlp` and `Lung.SinkClickHouse.Transport`:
* Reads `telemetry.otlp` (`endpoint`, `service_name`, optional `bearer_env`, `timeout_ms`) via `LungSpec.TelemetryOtlp.Cfg.ofProfile`; absent or `false` is OFF (`ok none`).
* Resolves the optional `bearer_env` environment variable once in `openWith` (never embedding a secret value in `Cfg`, `Handle`, or `Refusal`, and failing closed with `Refusal.unsetEnv` when `bearer_env` is configured but unset/empty).
* Posts batches of `LungSpec.TelemetryEvent.Event` as OTLP/HTTP JSON (`application/json`) `ExportLogsServiceRequest` payloads (`TelemetryOtlp.encodeBatch`) to `TelemetryOtlp.logsUrl cfg` (`<endpoint>/v1/logs`) with `Authorization: Bearer <token>` when a token is configured.
* Decides nothing: profile parsing, URL construction, bearer header formatting, and OTLP JSON encoding live in `LungSpec.TelemetryOtlp`. -/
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
    if evs.isEmpty then
      pure (.ok ())
    else
      let url := logsUrl cfg
      let hdrs := match bearer with
        | some tok => bearerHeader tok
        | none => ""
      let body := encodeBatch cfg.serviceName evs
      try
        discard <| tr "POST" url hdrs "application/json" body cfg.timeoutMs.toUInt32
        pure (.ok ())
      catch e =>
        pure (.error (toString e))

/-- Open the OTLP sink from a host profile JSON: returns `.ok none` when `telemetry` or `telemetry.otlp` is absent/`false` (feature off by default), `.ok (some handle)` when configured (and any named `bearer_env` is set), or `.error refusal` (never containing a secret value). -/
def openWith (tr : Lung.SinkClickHouse.Transport) (prof : Json) : IO (Except Refusal (Option Handle)) := do
  match Cfg.ofProfile prof with
  | .error r => pure (.error r)
  | .ok none => pure (.ok none)
  | .ok (some cfg) =>
    match cfg.bearerEnv with
    | none => pure (.ok (some (mkHandle tr cfg none)))
    | some varName =>
      match ← IO.getEnv varName with
      | some tok =>
        if tok.isEmpty then
          pure (.error (.unsetEnv varName))
        else
          pure (.ok (some (mkHandle tr cfg (some tok))))
      | none =>
        pure (.error (.unsetEnv varName))

/-- Open the OTLP sink over the real HTTP/TLS substrate. -/
def open? (prof : Json) : IO (Except Refusal (Option Handle)) :=
  openWith Lung.SinkClickHouse.httpTransport prof

end Lung.SinkOtlp
