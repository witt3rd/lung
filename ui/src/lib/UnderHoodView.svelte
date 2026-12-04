<script lang="ts">
  import { formatDuration, formatPicoUsd, type HealthGroup, type HealthViewData, type HealthzResult } from "./gateway";

  let {
    health,
    fleetHealth = null,
    asOfMs,
    freshness,
    lastViewName,
    rawPayload,
    onRefreshHealth,
  }: {
    health: HealthzResult | null;
    fleetHealth?: HealthViewData | null;
    asOfMs: number | null;
    freshness: string | null;
    lastViewName: string;
    rawPayload: unknown;
    onRefreshHealth: () => Promise<void>;
  } = $props();

  let showDiagnostics = $state(false);
  let showRawJson = $state(false);

  function formatMicroPct(micro: number | null): string {
    if (micro === null) return "—";
    const tenths = Math.round(micro / 1000);
    const whole = Math.floor(tenths / 10);
    const frac = Math.abs(tenths % 10);
    return `${whole}.${frac}%`;
  }

  function groupSpend(g: HealthGroup): string {
    return g.spent_usd ?? formatPicoUsd(g.spent_pico);
  }
</script>

<section class="panel">
  <div class="panel-head">
    <div>
      <h2>Under the hood</h2>
      <p class="muted">Fleet health metrics, gateway status, data freshness, and raw payload inspection.</p>
    </div>
    <div class="head-actions">
      <button type="button" class="btn-ghost btn-sm" onclick={onRefreshHealth}>Refresh health</button>
      <button type="button" class="btn-ghost btn-sm" onclick={() => (showDiagnostics = !showDiagnostics)}>
        {showDiagnostics ? "Hide diagnostics" : "Show diagnostics"}
      </button>
    </div>
  </div>

  {#if fleetHealth}
    <div class="hood-card">
      <div class="panel-head">
        <h3>Fleet health ({formatDuration(fleetHealth.window.length_seconds)} window)</h3>
        <span class="muted mono">
          {fleetHealth.rows} outcomes · {fleetHealth.calls} calls · {fleetHealth.spent_usd ?? formatPicoUsd(fleetHealth.spent_pico)}
        </span>
      </div>

      <div class="health-kpis">
        <div class="health-kpi">
          <span class="kpi-label">Landed / Blocked / Cancelled</span>
          <span class="kpi-val mono">
            {fleetHealth.landed} / {fleetHealth.blocked} / {fleetHealth.cancelled}
          </span>
          {#if fleetHealth.unreadable > 0}
            <span class="kpi-sub muted mono">{fleetHealth.unreadable} unreadable</span>
          {/if}
        </div>
        <div class="health-kpi">
          <span class="kpi-label">Wall time (p50 / p90)</span>
          <span class="kpi-val mono">
            {formatDuration(fleetHealth.wall_p50_s)} / {formatDuration(fleetHealth.wall_p90_s)}
          </span>
        </div>
        <div class="health-kpi">
          <span class="kpi-label">First-try share</span>
          <span class="kpi-val mono">{formatMicroPct(fleetHealth.first_try_micro)}</span>
        </div>
        <div class="health-kpi">
          <span class="kpi-label">Cache share</span>
          <span class="kpi-val mono">{formatMicroPct(fleetHealth.cache_micro)}</span>
        </div>
        <div class="health-kpi">
          <span class="kpi-label">Failure share</span>
          <span class="kpi-val mono">{formatMicroPct(fleetHealth.failure_micro)}</span>
        </div>
        <div class="health-kpi">
          <span class="kpi-label">Busy workers</span>
          <span class="kpi-val mono">{formatMicroPct(fleetHealth.busy_workers_micro)}</span>
        </div>
      </div>

      {#if fleetHealth.hosts.length > 0}
        <div class="group-block">
          <h4>By host</h4>
          <div class="table-wrap">
            <table>
              <thead>
                <tr>
                  <th>Host</th>
                  <th>Rows</th>
                  <th>Landed</th>
                  <th>Blocked</th>
                  <th>Cancelled</th>
                  <th>Calls</th>
                  <th>Spend</th>
                </tr>
              </thead>
              <tbody>
                {#each fleetHealth.hosts as row (row.key)}
                  <tr>
                    <td class="mono">{row.key}</td>
                    <td class="mono">{row.rows}</td>
                    <td class="mono">{row.landed}</td>
                    <td class="mono">{row.blocked}</td>
                    <td class="mono">{row.cancelled}</td>
                    <td class="mono">{row.calls}</td>
                    <td class="mono">{groupSpend(row)}</td>
                  </tr>
                {/each}
              </tbody>
            </table>
          </div>
        </div>
      {/if}

      {#if fleetHealth.projects.length > 0}
        <div class="group-block">
          <h4>By project</h4>
          <div class="table-wrap">
            <table>
              <thead>
                <tr>
                  <th>Project</th>
                  <th>Rows</th>
                  <th>Landed</th>
                  <th>Blocked</th>
                  <th>Cancelled</th>
                  <th>Calls</th>
                  <th>Spend</th>
                </tr>
              </thead>
              <tbody>
                {#each fleetHealth.projects as row (row.key)}
                  <tr>
                    <td class="mono">{row.key}</td>
                    <td class="mono">{row.rows}</td>
                    <td class="mono">{row.landed}</td>
                    <td class="mono">{row.blocked}</td>
                    <td class="mono">{row.cancelled}</td>
                    <td class="mono">{row.calls}</td>
                    <td class="mono">{groupSpend(row)}</td>
                  </tr>
                {/each}
              </tbody>
            </table>
          </div>
        </div>
      {/if}

      {#if fleetHealth.not_landed.length > 0}
        <div class="group-block">
          <h4>Not-landed causes</h4>
          <div class="table-wrap">
            <table>
              <thead>
                <tr>
                  <th>Cause</th>
                  <th>Rows</th>
                  <th>Blocked</th>
                  <th>Cancelled</th>
                  <th>Calls</th>
                  <th>Spend</th>
                </tr>
              </thead>
              <tbody>
                {#each fleetHealth.not_landed as row (row.key)}
                  <tr>
                    <td class="mono">{row.key}</td>
                    <td class="mono">{row.rows}</td>
                    <td class="mono">{row.blocked}</td>
                    <td class="mono">{row.cancelled}</td>
                    <td class="mono">{row.calls}</td>
                    <td class="mono">{groupSpend(row)}</td>
                  </tr>
                {/each}
              </tbody>
            </table>
          </div>
        </div>
      {/if}
    </div>
  {:else}
    <p class="muted">Fleet health metrics have not been loaded yet.</p>
  {/if}

  {#if !showDiagnostics}
    <p class="muted">Diagnostics are collapsed by default. Expand to inspect gateway status and raw JSON.</p>
  {:else}
    <div class="hood-grid">
      <div class="hood-card">
        <div class="panel-head">
          <h3>Gateway health</h3>
          <button type="button" class="btn-ghost btn-sm" onclick={onRefreshHealth}>Check now</button>
        </div>
        <dl class="kv">
          <dt>Status</dt>
          <dd>
            {#if health}
              <span class="badge" class:ready={health.ok} class:blocked={!health.ok}>{health.status}</span>
            {:else}
              <span class="muted">Not checked yet</span>
            {/if}
          </dd>
          <dt>Freshness</dt>
          <dd>{freshness ?? "—"}</dd>
          <dt>Last updated</dt>
          <dd>{asOfMs !== null ? new Date(asOfMs).toLocaleString() : "—"}</dd>
          <dt>Active view</dt>
          <dd class="mono">{lastViewName}</dd>
        </dl>
      </div>

      <div class="hood-card">
        <div class="panel-head">
          <h3>Raw JSON payload</h3>
          <button type="button" class="btn-ghost btn-sm" onclick={() => (showRawJson = !showRawJson)}>
            {showRawJson ? "Hide JSON" : "Show raw JSON"}
          </button>
        </div>
        {#if showRawJson}
          <pre class="raw-json mono">{JSON.stringify(rawPayload, null, 2)}</pre>
        {:else}
          <p class="muted">Toggle "Show raw JSON" to inspect the latest decoded response for {lastViewName}.</p>
        {/if}
      </div>
    </div>
  {/if}
</section>

<style>
  .head-actions {
    display: flex;
    gap: 8px;
    flex-wrap: wrap;
    align-items: center;
  }
  .hood-grid {
    display: grid;
    gap: 16px;
    min-width: 0;
  }
  .hood-card {
    background: var(--lung-surface-muted);
    border: 1px solid var(--lung-border);
    border-radius: 6px;
    padding: 14px 16px;
    display: grid;
    gap: 12px;
    min-width: 0;
    overflow-wrap: break-word;
    word-break: normal;
  }
  .hood-card h3 {
    margin: 0;
    font-size: 14px;
    color: var(--lung-text);
  }
  .group-block {
    display: grid;
    gap: 8px;
    min-width: 0;
  }
  .group-block h4 {
    margin: 0;
    font-size: 12px;
    font-weight: 600;
    color: var(--lung-text-muted);
    text-transform: uppercase;
    letter-spacing: 0.04em;
  }
  .health-kpis {
    display: grid;
    grid-template-columns: repeat(auto-fit, minmax(170px, 1fr));
    gap: 10px;
    min-width: 0;
  }
  .health-kpi {
    background: var(--lung-surface);
    border: 1px solid var(--lung-border);
    border-radius: 6px;
    padding: 10px 12px;
    display: grid;
    gap: 4px;
    min-width: 0;
  }
  .kpi-label {
    font-size: 12px;
    color: var(--lung-text-muted);
  }
  .kpi-val {
    font-size: 15px;
    font-weight: 600;
    color: var(--lung-text);
  }
  .kpi-sub {
    font-size: 11px;
  }
  .kv {
    display: grid;
    grid-template-columns: 120px 1fr;
    gap: 8px 12px;
    margin: 0;
    min-width: 0;
  }
  .kv dt {
    color: var(--lung-text-muted);
  }
  .kv dd {
    margin: 0;
    min-width: 0;
    overflow-wrap: break-word;
    word-break: normal;
  }
  .raw-json {
    margin: 0;
    padding: 12px;
    border-radius: 6px;
    background: var(--lung-bg);
    border: 1px solid var(--lung-border);
    max-height: 420px;
    overflow: auto;
    white-space: pre-wrap;
    overflow-wrap: anywhere;
    word-break: break-all;
  }
</style>
