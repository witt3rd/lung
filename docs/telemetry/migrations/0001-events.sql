-- Telemetry analytical store DDL (decisions 0070 V1-V9, amendment B; 0054 principles 1, 2, 4, 7).
-- Adapter schema for the `TelemetrySink` port (`LungSpec.SinkLaws.TelemetryImpl`, `LungSpec.TelemetryEvent`).
-- Nothing outside this adapter and its DDL names this database engine; the same schema and adapter
-- serve a local instance and a cloud service alike.
--
-- Parameters supplied by the operator at apply time (`clickhouse-client --param_database=... --param_ttl_days=...`
-- or HTTP query parameters `param_database` / `param_ttl_days`):
--   {database:Identifier}   target database name (no default of ours)
--   {ttl_days:UInt32}       retention in whole days from thehost/deployment profile (decision 0070 D4:
--                           TTL is a profile value, never a constant baked into the schema)
--
-- Argument: typed columns per kind's fields vs one JSON column per kind
-- ---------------------------------------------------------------------
-- Chosen: ONE table (`telemetry_events`) holding the envelope columns PLUS explicit non-Nullable
-- typed columns with DEFAULTs for the closed `TelemetryEvent.Kind` union (`TelemetryEvent.lean`),
-- NOT a dynamic `JSON` column.
-- Why (against ClickHouse MergeTree mechanics and `clickhouse-best-practices`):
--   1. The event vocabulary is a CLOSED, proved sum of 17 constructors (`TelemetryEvent.Kind`,
--      version 1) with 22 distinct payload fields in total, many shared across kinds (`millis`,
--      `exit_code`, `name`, `n`). `schema-json-when-to-use` reserves the `JSON` type for
--      unpredictably varying dynamic schemas and mandates typed columns when the schema is fixed
--      and known.
--   2. Typed columns (`schema-types-native-types`, `schema-types-minimize-bitwidth`,
--      `schema-types-lowcardinality`, `schema-types-enum`) give 1-byte `Enum8` validation at
--      insert time for `kind`, `reason` and `stream`, dictionary-encoded `LowCardinality(String)`
--      for low-cardinality labels (`tenant`, `model`, `name`, `block_kind`, `loss_kind`), exact
--      128-bit `UInt128` arithmetic (`cost_pico` + `cost_known`, avoiding `Nullable` overhead per
--      `schema-types-avoid-nullable` while preserving `TelemetryEvent`'s distinction between an
--      unpriced call `null` and a zero-cost call `"0"`), and direct columnar compression (ZSTD /
--      Delta) with zero dynamic sub-column metadata overhead.
--   3. Incremental materialised views (`query-mv-incremental`) for the health report (V5,
--      `LungSpec.HealthReport`) aggregate directly over typed numeric columns (`cost_pico`,
--      `prompt_tokens`, `cached_tokens`, `millis`, `count`) without runtime JSON path extraction
--      or type coercion.
--   4. Inserts use `JSONEachRow` over HTTP with a Transform / `EPHEMERAL` mapping from the exact
--      wire keys of `TelemetryEvent.Event.line` (`camelCase`: `exitCode`, `resultBytes`,
--      `promptTokens`, `cachedTokens`, `outputTokens`, `costPico`, `memoryBytes`, `cpuMillis`,
--      `diskBytes`, `blockKind`, `lossKind`) so the adapter sends `Event.line` verbatim with zero
--      payload rewriting in boundary glue.
--
-- Sort key, partitioning, TTL and idempotent deduplication
-- --------------------------------------------------------
--   * `ORDER BY (tenant, toDate(at), run, seq)` (`schema-pk-plan-before-creation`,
--     `schema-pk-cardinality-order`, `schema-pk-prioritize-filters`):
--       1st `tenant` (lowest cardinality; decision 0054 principle 1 & 0070: tenant first),
--       2nd `toDate(at)` (coarse day granularity, 16-bit `Date` in the sparse primary index so
--           time-windowed fleet/health queries prune granules without high-cardinality ms timestamps
--           splitting every prefix),
--       3rd `run`, 4th `seq` (groups a run's flight record contiguously on disk in `seq` order for
--           `FlightRecord.reconstruct` V1 and makes `(tenant, toDate(at), run, seq)` the natural
--           `ReplacingMergeTree` deduplication key).
--     Note on cross-midnight runs: if a single run spans UTC midnight, `toDate(at)` places pre- and
--     post-midnight events in adjacent day prefixes, while a replay of the same event carries the
--     identical `at` (an immutable envelope field of `TelemetryEvent.Event`), so `(tenant, toDate(at),
--     run, seq)` is a deterministic function of the event and deduplicates every replay. Queries for
--     a single run with unknown date use the `bloom_filter` skipping index on `run` and `SELECT ... FINAL`
--     or `GROUP BY (run, seq)` (`insert-optimize-avoid-final`: never `OPTIMIZE TABLE ... FINAL`).
--   * `PARTITION BY toYYYYMM(at)` (`schema-partition-low-cardinality`, `schema-partition-lifecycle`):
--     12 partitions per year (well under the 100-1,000 ceiling) aligned with `TTL` drops.
--   * Two-layer idempotence (`SinkLaws.deliver_idempotent`, dedupe by `(run, seq)`):
--       Layer 1 (ingest time, synchronous): `Lung.SinkClickHouse` sends HTTP `insert_deduplication_token`
--         derived deterministically from `(tenant, run, first_seq, last_seq, payload_sha256)` with
--         `deduplicate_blocks_in_dependent_materialized_views = 1` (table/user setting below), so a
--         retried HTTP batch is dropped before writing a duplicate part AND without double-counting in
--         incremental materialised views.
--       Layer 2 (merge/query time, partial-batch overlap): `ENGINE = ReplacingMergeTree` deduplicates
--         any overlapping `(tenant, toDate(at), run, seq)` rows across differently-ranged batches
--         during background merges (`SELECT ... FINAL` or `argMin` / `GROUP BY (run, seq)` at read time).

CREATE DATABASE IF NOT EXISTS {database:Identifier};

-- 1. Schema version registry (`schema_version`): explicit version row so readers and migrations
--    check the deployed DDL deterministically (never by probing error prose).
CREATE TABLE IF NOT EXISTS {database:Identifier}.schema_version
(
    schema_version UInt32,
    applied_at     DateTime64(3, 'UTC') DEFAULT now64(3)
)
ENGINE = ReplacingMergeTree(applied_at)
ORDER BY schema_version;

INSERT INTO {database:Identifier}.schema_version (schema_version) VALUES (1);

-- 2. The event table: one row per `LungSpec.TelemetryEvent.Event`.
--    Wire JSON keys (`TelemetryEvent.Event.fields`) map directly: camelCase JSON fields land via
--    DEFAULT expressions from matching input columns so `FORMAT JSONEachRow` accepts `Event.line`
--    unchanged.
CREATE TABLE IF NOT EXISTS {database:Identifier}.telemetry_events
(
    -- Envelope (`TelemetryEvent.Envelope`, required on every event)
    version        UInt16,
    tenant         LowCardinality(String),
    run            String,
    item           String,
    `instance`     String,
    image          LowCardinality(String),
    commit         LowCardinality(String),
    seq            UInt64,
    `at`           DateTime64(3, 'UTC'),

    -- Discriminator (`TelemetryEvent.Kind.name`, 17 closed values, validated at insert)
    kind           Enum8(
                       'enqueued'       = 1,
                       'claimed'        = 2,
                       'prepared'       = 3,
                       'roundStarted'   = 4,
                       'roundEnded'     = 5,
                       'toolCall'       = 6,
                       'modelCall'      = 7,
                       'gateStep'       = 8,
                       'leaseBeat'      = 9,
                       'leaseLapsed'    = 10,
                       'reaped'         = 11,
                       'resourceSample' = 12,
                       'infraFailure'   = 13,
                       'landed'         = 14,
                       'blocked'        = 15,
                       'log'            = 16,
                       'loss'           = 17
                   ),

    -- Typed per-kind columns (`DEFAULT` avoids `Nullable` storage overhead; `kind` disambiguates).
    -- Wire camelCase fields are accepted via EPHEMERAL columns on `JSONEachRow` input.
    lease          UInt32                 DEFAULT 0,
    seconds        UInt32                 DEFAULT 0,
    n              UInt64                 DEFAULT 0,
    outcome        LowCardinality(String) DEFAULT '',
    name           LowCardinality(String) DEFAULT '',
    millis         UInt64                 DEFAULT 0,

    exitCode       Int32                  EPHEMERAL 0,
    exit_code      Int32                  DEFAULT exitCode,

    resultBytes    UInt64                 EPHEMERAL 0,
    result_bytes   UInt64                 DEFAULT resultBytes,

    model          LowCardinality(String) DEFAULT '',

    promptTokens   UInt64                 EPHEMERAL 0,
    prompt_tokens  UInt64                 DEFAULT promptTokens,

    cachedTokens   UInt64                 EPHEMERAL 0,
    cached_tokens  UInt64                 DEFAULT cachedTokens,

    outputTokens   UInt64                 EPHEMERAL 0,
    output_tokens  UInt64                 DEFAULT outputTokens,

    -- `costPico` on the wire is `null` (unpriced: `cost_known = false`, never conflated with zero)
    -- or a base-10 digit string (`TelemetryEvent.Kind.modelCall`: integers beyond 2^53).
    costPico       Nullable(String)       EPHEMERAL NULL,
    cost_known     Bool                   DEFAULT isNotNull(costPico),
    cost_pico      UInt128                DEFAULT ifNull(toUInt128OrZero(costPico), toUInt128(0)),

    summary        String                 DEFAULT '',
    scope          String                 DEFAULT '',

    memoryBytes    UInt64                 EPHEMERAL 0,
    memory_bytes   UInt64                 DEFAULT memoryBytes,

    cpuMillis      UInt64                 EPHEMERAL 0,
    cpu_millis     UInt64                 DEFAULT cpuMillis,

    diskBytes      UInt64                 EPHEMERAL 0,
    disk_bytes     UInt64                 DEFAULT diskBytes,

    `group`        LowCardinality(String) DEFAULT '',

    reason         Enum8(
                       'none'        = 0,
                       'outOfMemory' = 1,
                       'timedOut'    = 2,
                       'evicted'     = 3,
                       'exited'      = 4,
                       'unknown'     = 5
                   )                      DEFAULT 'none',
    status         Int32                  DEFAULT 0,

    sha            String                 DEFAULT '',

    blockKind      String                 EPHEMERAL '',
    block_kind     LowCardinality(String) DEFAULT blockKind,

    stream         Enum8(
                       'none'   = 0,
                       'stdout' = 1,
                       'stderr' = 2
                   )                      DEFAULT 'none',
    text           String                 DEFAULT '',

    `count`        UInt64                 DEFAULT 0,

    lossKind       String                 EPHEMERAL '',
    loss_kind      LowCardinality(String) DEFAULT lossKind,

    -- Secondary skipping indices for single-run (`lung-trace RUN`) and per-item lookups
    -- when the date is not supplied in `WHERE`.
    INDEX idx_run  run  TYPE bloom_filter(0.01) GRANULARITY 4,
    INDEX idx_item item TYPE bloom_filter(0.01) GRANULARITY 4
)
ENGINE = ReplacingMergeTree
PARTITION BY toYYYYMM(`at`)
ORDER BY (tenant, toDate(`at`), run, seq)
TTL toDateTime(`at`) + toIntervalDay({ttl_days:UInt32}) DELETE
SETTINGS
    non_replicated_deduplication_window = 10000,
    deduplicate_blocks_in_dependent_materialized_views = 1;

-- 3. Materialised views for the health report (decision 0070 V5; `LungSpec.HealthReport` & `Metrics`):
--    (a) `telemetry_run_rollups`: one state row per `(tenant, run)` maintained incrementally on insert
--        so health queries over a window read compact per-run rollups rather than scanning raw tool/log
--        events: enqueue/claim/prepare/first-model/end timestamps (enqueue-to-claim latency, wall time
--        quantiles, busy-worker area, start-to-first-model-call latency), rounds (`firstTry`), calls,
--        `spent_pico`, `prompt_tokens` and `cached_tokens` (`cacheShare`), terminal outcome (`landed`,
--        `blocked` with `block_kind`, `infraFailure` with `reason`), and `loss` counts.
--        Block-level insert deduplication (`deduplicate_blocks_in_dependent_materialized_views = 1`)
--        prevents retried HTTP batches from double-counting sums.
CREATE TABLE IF NOT EXISTS {database:Identifier}.telemetry_run_rollups
(
    tenant              LowCardinality(String),
    run                 String,
    item                SimpleAggregateFunction(anyLast, String),
    `instance`          SimpleAggregateFunction(anyLast, String),
    image               SimpleAggregateFunction(anyLast, String),
    commit              SimpleAggregateFunction(anyLast, String),
    first_at            SimpleAggregateFunction(min, DateTime64(3, 'UTC')),
    last_at             SimpleAggregateFunction(max, DateTime64(3, 'UTC')),
    enqueued_at         AggregateFunction(minIf, DateTime64(3, 'UTC'), UInt8),
    claimed_at          AggregateFunction(minIf, DateTime64(3, 'UTC'), UInt8),
    prepared_at         AggregateFunction(minIf, DateTime64(3, 'UTC'), UInt8),
    first_model_at      AggregateFunction(minIf, DateTime64(3, 'UTC'), UInt8),
    ended_at            AggregateFunction(maxIf, DateTime64(3, 'UTC'), UInt8),
    max_round           SimpleAggregateFunction(max, UInt64),
    model_calls         SimpleAggregateFunction(sum, UInt64),
    tool_calls          SimpleAggregateFunction(sum, UInt64),
    unpriced_calls      SimpleAggregateFunction(sum, UInt64),
    spent_pico          SimpleAggregateFunction(sum, UInt128),
    prompt_tokens       SimpleAggregateFunction(sum, UInt64),
    cached_tokens       SimpleAggregateFunction(sum, UInt64),
    output_tokens       SimpleAggregateFunction(sum, UInt64),
    landed_count        SimpleAggregateFunction(sum, UInt64),
    blocked_count       SimpleAggregateFunction(sum, UInt64),
    infra_fail_count    SimpleAggregateFunction(sum, UInt64),
    loss_events         SimpleAggregateFunction(sum, UInt64),
    landed_sha          SimpleAggregateFunction(anyLast, String),
    block_kind          SimpleAggregateFunction(anyLast, String),
    infra_reason        SimpleAggregateFunction(anyLast, String)
)
ENGINE = AggregatingMergeTree
PARTITION BY toYYYYMM(first_at)
ORDER BY (tenant, run)
TTL toDateTime(first_at) + toIntervalDay({ttl_days:UInt32}) DELETE;

CREATE MATERIALIZED VIEW IF NOT EXISTS {database:Identifier}.telemetry_run_rollups_mv
TO {database:Identifier}.telemetry_run_rollups
AS
SELECT
    tenant,
    run,
    anyLastSimpleState(item)                                                                      AS item,
    anyLastSimpleState(`instance`)                                                                AS `instance`,
    anyLastSimpleState(image)                                                                     AS image,
    anyLastSimpleState(commit)                                                                    AS commit,
    minSimpleState(`at`)                                                                          AS first_at,
    maxSimpleState(`at`)                                                                          AS last_at,
    minIfState(`at`, toUInt8(kind = 'enqueued'))                                                  AS enqueued_at,
    minIfState(`at`, toUInt8(kind = 'claimed'))                                                   AS claimed_at,
    minIfState(`at`, toUInt8(kind = 'prepared'))                                                  AS prepared_at,
    minIfState(`at`, toUInt8(kind = 'modelCall'))                                                 AS first_model_at,
    maxIfState(`at`, toUInt8(kind IN ('landed', 'blocked', 'infraFailure', 'reaped')))            AS ended_at,
    maxSimpleState(if(kind IN ('roundStarted', 'roundEnded'), n, toUInt64(0)))                    AS max_round,
    sumSimpleState(toUInt64(kind = 'modelCall'))                                                  AS model_calls,
    sumSimpleState(toUInt64(kind = 'toolCall'))                                                   AS tool_calls,
    sumSimpleState(toUInt64(kind = 'modelCall' AND NOT cost_known))                               AS unpriced_calls,
    sumSimpleState(if(kind = 'modelCall' AND cost_known, cost_pico, toUInt128(0)))                AS spent_pico,
    sumSimpleState(if(kind = 'modelCall', prompt_tokens, toUInt64(0)))                            AS prompt_tokens,
    sumSimpleState(if(kind = 'modelCall', cached_tokens, toUInt64(0)))                            AS cached_tokens,
    sumSimpleState(if(kind = 'modelCall', output_tokens, toUInt64(0)))                            AS output_tokens,
    sumSimpleState(toUInt64(kind = 'landed'))                                                     AS landed_count,
    sumSimpleState(toUInt64(kind = 'blocked'))                                                    AS blocked_count,
    sumSimpleState(toUInt64(kind = 'infraFailure'))                                               AS infra_fail_count,
    sumSimpleState(if(kind = 'loss', `count`, toUInt64(0)))                                       AS loss_events,
    anyLastSimpleState(if(kind = 'landed', sha, ''))                                              AS landed_sha,
    anyLastSimpleState(if(kind = 'blocked', toString(block_kind), ''))                            AS block_kind,
    anyLastSimpleState(if(kind = 'infraFailure', toString(reason), ''))                           AS infra_reason
FROM {database:Identifier}.telemetry_events
GROUP BY tenant, run;

--    (b) `telemetry_hourly_health`: hourly fleet aggregates by `(tenant, hour, kind, block_kind, reason)`
--        for fast time-windowed health reports (`landedPerDay`, failure taxonomy `notLanded`, cost per
--        hour, cache hit rate, gate step timings, and counted `loss` totals).
CREATE TABLE IF NOT EXISTS {database:Identifier}.telemetry_hourly_health
(
    tenant         LowCardinality(String),
    hour           DateTime('UTC'),
    kind           LowCardinality(String),
    subkind        LowCardinality(String),
    events         SimpleAggregateFunction(sum, UInt64),
    spent_pico     SimpleAggregateFunction(sum, UInt128),
    prompt_tokens  SimpleAggregateFunction(sum, UInt64),
    cached_tokens  SimpleAggregateFunction(sum, UInt64),
    output_tokens  SimpleAggregateFunction(sum, UInt64),
    millis_sum     SimpleAggregateFunction(sum, UInt64),
    loss_sum       SimpleAggregateFunction(sum, UInt64)
)
ENGINE = AggregatingMergeTree
PARTITION BY toYYYYMM(hour)
ORDER BY (tenant, hour, kind, subkind)
TTL hour + toIntervalDay({ttl_days:UInt32}) DELETE;

CREATE MATERIALIZED VIEW IF NOT EXISTS {database:Identifier}.telemetry_hourly_health_mv
TO {database:Identifier}.telemetry_hourly_health
AS
SELECT
    tenant,
    toStartOfHour(toDateTime(`at`), 'UTC') AS hour,
    toString(kind)                         AS kind,
    multiIf(
        kind = 'blocked',      toString(block_kind),
        kind = 'infraFailure', toString(reason),
        kind = 'gateStep',     toString(name),
        kind = 'modelCall',    toString(model),
        kind = 'loss',         toString(loss_kind),
        ''
    )                                      AS subkind,
    sumSimpleState(toUInt64(1))            AS events,
    sumSimpleState(if(kind = 'modelCall' AND cost_known, cost_pico, toUInt128(0))) AS spent_pico,
    sumSimpleState(if(kind = 'modelCall', prompt_tokens, toUInt64(0)))             AS prompt_tokens,
    sumSimpleState(if(kind = 'modelCall', cached_tokens, toUInt64(0)))             AS cached_tokens,
    sumSimpleState(if(kind = 'modelCall', output_tokens, toUInt64(0)))             AS output_tokens,
    sumSimpleState(millis)                                                         AS millis_sum,
    sumSimpleState(if(kind = 'loss', `count`, toUInt64(0)))                        AS loss_sum
FROM {database:Identifier}.telemetry_events
GROUP BY tenant, hour, kind, subkind;

-- 4. Least-privilege worker credential (credential rule: INSERT-only user; decision 0070 amendment C).
--    Applied by an administrator per environment with `{shipper_user:Identifier}` and secret store
--    password; workers never hold `SELECT`, `ALTER`, `DROP` or `CREATE`.
-- CREATE USER IF NOT EXISTS {shipper_user:Identifier} IDENTIFIED WITH sha256_password BY '{password}';
-- GRANT INSERT ON {database:Identifier}.telemetry_events TO {shipper_user:Identifier};
