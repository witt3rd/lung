<script lang="ts">
  import type { HealthzResult } from "./gateway";

  let {
    health,
    asOfMs,
    freshness,
    lastViewName,
    rawPayload,
    onRefreshHealth,
  }: {
    health: HealthzResult | null;
    asOfMs: number | null;
    freshness: string | null;
    lastViewName: string;
    rawPayload: unknown;
    onRefreshHealth: () => Promise<void>;
  } = $props();

  let showDiagnostics = $state(false);
  let showRawJson = $state(false);
</script>

<section class="panel">
  <div class="panel-head">
    <div>
      <h2>Under the hood</h2>
      <p class="muted">Gateway health, data freshness, and raw payload inspection.</p>
    </div>
    <button type="button" class="btn-ghost btn-sm" onclick={() => (showDiagnostics = !showDiagnostics)}>
      {showDiagnostics ? "Hide diagnostics" : "Show diagnostics"}
    </button>
  </div>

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
    gap: 10px;
    min-width: 0;
    overflow-wrap: anywhere;
    word-break: break-word;
  }
  .hood-card h3 {
    margin: 0;
    font-size: 14px;
    color: var(--lung-text);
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
    overflow-wrap: anywhere;
    word-break: break-word;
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
    word-break: break-word;
  }
</style>
