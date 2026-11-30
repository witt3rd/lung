import LeanJson.Compat
import LungSpec.TelemetryShip
import Lung.Http
/-! # `Lung.SinkClickHouse`: the ClickHouse HTTP sink adapter for the telemetry port (decision 0070 amendment B, V1-V9; 0054 principle 4)

A BOUNDARY: inserts batches of `LungSpec.TelemetryEvent.Event` as `JSONEachRow` over HTTP (`Lung.httpRequest`, TLS-verified `substrate/http.c`) using a synchronous `insert_deduplication_token` derived deterministically from `(run, seq range)` (`LungSpec.TelemetryShip.batchToken`).
* **Same adapter for local and cloud**: endpoint URL, database name, insert-only user, and the NAME of the environment variable holding the credential come from the host profile's `telemetry.sink` object (`SinkCfg.ofProfile`; absent or `false` is OFF, never a default address or credential).
* **Secrets stay out of files, logs and errors**: `connect` reads the credential from the named environment variable once and passes it only in the HTTP header (`X-ClickHouse-User` / `X-ClickHouse-Key`); `SinkCfg` and `Refusal` hold only the variable's NAME (`credOf_no_secret`).
* **Decides nothing**: URL construction, deduplication token derivation, `JSONEachRow` formatting and error classification live in `LungSpec.TelemetryShip`. -/
namespace Lung.SinkClickHouse
open LeanJson.Compat LungSpec LungSpec.TelemetryShip

/-- Transport seam (`method -> url -> headers -> ctype -> body -> timeoutMs -> IO String`) so offline suites and the Tier 2 live-server conformance suite exercise the exact same boundary. -/
abbrev Transport := String → String → String → String → String → UInt32 → IO String

/-- The real HTTP/1.1 + TLS transport (`substrate/http.c`). -/
def httpTransport : Transport := fun method url headers ctype body timeoutMs =>
  Lung.httpRequest method url "" headers ctype body timeoutMs

/-- ClickHouse HTTP `JSONEachRow` insert URL with synchronous `insert_deduplication_token` and MV block deduplication. -/
def insertUrl (cfg : SinkCfg) (token : String) : String :=
  let q := s!"INSERT INTO {cfg.database}.telemetry_events FORMAT JSONEachRow"
  s!"{trimSlash cfg.endpoint}/?database={pctEncode cfg.database}&insert_deduplication_token={pctEncode token}&deduplicate_blocks_in_dependent_materialized_views=1&query={pctEncode q}"

/-- ClickHouse HTTP authentication headers (`X-ClickHouse-User`, `X-ClickHouse-Key`). -/
def authHeaders (user password : String) : String :=
  authHeadersOf "X-ClickHouse-User" "X-ClickHouse-Key" user password

/-- The sink port boundary: `insertBatch` posts a non-empty batch idempotently and returns `.ok ()` on HTTP 2xx or `.error rawSubstrateTag` on failure (never throws). -/
structure Handle where
  cfg : SinkCfg
  insertBatch : List TelEvent → IO (Except String Unit)

/-- Build the batch-insert boundary over `tr` with an already-resolved credential. -/
def mkHandle (tr : Transport) (cfg : SinkCfg) (password : String) : Handle where
  cfg := cfg
  insertBatch := fun evs => do
    match batchToken evs with
    | none => pure (.ok ())
    | some tok =>
      let url := insertUrl cfg tok
      let hdrs := authHeaders cfg.user password
      let body := batchBody evs
      try
        discard <| tr "POST" url hdrs "application/x-ndjson" body cfg.timeoutMs.toUInt32
        pure (.ok ())
      catch e =>
        pure (.error (toString e))

/-- Open the sink from a host profile JSON: returns `.ok none` when `telemetry` or `telemetry.sink` is absent/`false` (feature off by default), `.ok (some handle)` when configured and the named credential variable is set, or `.error refusal` (naming the missing/bad key or unset variable, never a secret value). -/
def openWith (tr : Transport) (prof : Json) : IO (Except Refusal (Option Handle)) := do
  match SinkCfg.ofProfile prof with
  | .error r => pure (.error r)
  | .ok none => pure (.ok none)
  | .ok (some cfg) =>
    match credOf cfg.passwordEnv (← IO.getEnv cfg.passwordEnv) with
    | .error r => pure (.error r)
    | .ok pw => pure (.ok (some (mkHandle tr cfg pw)))

/-- Open the sink over the real HTTP/TLS substrate. -/
def open? (prof : Json) : IO (Except Refusal (Option Handle)) :=
  openWith httpTransport prof

end Lung.SinkClickHouse
