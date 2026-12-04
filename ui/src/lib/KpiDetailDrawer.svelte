<script lang="ts">
  import {
    formatDuration,
    formatPicoUsd,
    GatewayClient,
    GatewayError,
    type CostsViewData,
    type KpiDetailData,
    type KpiDetailItem,
    type KpiDetailKind,
  } from "./gateway";
  import { shortTaskTitle } from "./taskTitle";

  let {
    client,
    kind = null,
    onClose,
    onSelectItem,
    onSelectIncident,
    onSelectKind,
  }: {
    client: GatewayClient;
    kind: KpiDetailKind | null;
    onClose: () => void;
    onSelectItem: (itemId: string) => void;
    onSelectIncident: (incidentId: string) => void;
    onSelectKind?: (next: KpiDetailKind) => void;
  } = $props();

  let detail = $state.raw<KpiDetailData | null>(null);
  let costsData = $state.raw<CostsViewData | null>(null);
  let costsError = $state<string | null>(null);
  let loading = $state(false);
  let loadError = $state<string | null>(null);
  let selectedFailureKind = $state<string | null>(null);

  const isOpen = $derived(kind !== null);

  $effect(() => {
    const k = kind;
    detail = null;
    costsData = null;
    costsError = null;
    loadError = null;
    selectedFailureKind = null;
    if (!k) return;

    let cancelled = false;
    loading = true;
    const detailPromise = client.kpiDetail(k);
    const costsPromise = k === "cost" ? client.costs() : Promise.resolve(null);

    Promise.allSettled([detailPromise, costsPromise])
      .then(([detailRes, costsRes]) => {
        if (cancelled) return;
        if (detailRes.status === "fulfilled") {
          detail = detailRes.value.data;
        } else {
          const err = detailRes.reason;
          loadError = err instanceof GatewayError ? `${err.code}: ${err.message}` : String(err);
        }
        if (costsRes.status === "fulfilled" && costsRes.value) {
          costsData = costsRes.value.data;
        } else if (costsRes.status === "rejected") {
          const err = costsRes.reason;
          costsError = err instanceof GatewayError ? `${err.code}: ${err.message}` : String(err);
        }
      })
      .finally(() => {
        if (!cancelled) loading = false;
      });
    return () => {
      cancelled = true;
    };
  });

  const drawerTitle = $derived.by(() => {
    if (kind === "landed") return "Landed in Last 24 Hours";
    if (kind === "blocked") return "Blocked in Last 24 Hours";
    if (kind === "cost") return "Cost Breakdown (24h)";
    return "KPI Breakdown";
  });

  const drawerSubtitle = $derived.by(() => {
    if (kind === "landed") return "Completed work units that landed in the last 24h. Click any row to inspect.";
    if (kind === "blocked") return "Unresolved blocked outcomes in the last 24h grouped by failure kind. Click any row to open incident/item details.";
    if (kind === "cost") return "Exact pico-USD spend in the last 24h by project, goal, route class, and outcome kind.";
    return "";
  });

  const filteredItems = $derived.by((): KpiDetailItem[] => {
    if (!detail) return [];
    if (kind !== "blocked" || !selectedFailureKind) return detail.items;
    return detail.items.filter((it) => it.outcome_kind === selectedFailureKind);
  });

  function sharePct(bucket: { spent_pico: string }, totalPico: string): number {
    const total = BigInt(totalPico);
    if (total <= 0n) return 0;
    return Number((BigInt(bucket.spent_pico) * 100n) / total);
  }

  function formatEpoch(at: number): string {
    if (!at) return "—";
    return new Date(at * 1000).toLocaleTimeString();
  }

  function openRow(item: KpiDetailItem) {
    if (kind === "blocked" && item.incident_id) {
      onSelectIncident(item.incident_id);
      return;
    }
    onSelectItem(item.id);
  }
</script>

{#if isOpen}
  <div class="drawer-backdrop" role="dialog" aria-modal="true" aria-label={drawerTitle}>
    <div class="drawer">
      <div class="panel-head">
        <div>
          <div class="badge-row">
            <span class="badge {kind === 'landed' ? 'progress' : kind === 'blocked' ? 'failure' : 'cost'}">
              {kind}
            </span>
            {#if detail && kind !== "cost"}
              <span class="badge">{detail.items.length} {detail.items.length === 1 ? "item" : "items"}</span>
            {/if}
            {#if detail && kind === "cost"}
              <span class="badge cost mono">{detail.total_spend_usd}</span>
            {/if}
          </div>
          <h3>{drawerTitle}</h3>
          <p class="muted">{drawerSubtitle}</p>
        </div>
        <button type="button" class="btn-ghost btn-sm close-btn" onclick={onClose} aria-label="Close">Close</button>
      </div>

      {#if onSelectKind}
        <div class="kind-tabs" role="tablist" aria-label="KPI breakdown view">
          <button
            type="button"
            class="btn-ghost btn-sm"
            class:tab-active={kind === "landed"}
            onclick={() => onSelectKind("landed")}
          >
            Landed (24h)
          </button>
          <button
            type="button"
            class="btn-ghost btn-sm"
            class:tab-active={kind === "blocked"}
            onclick={() => onSelectKind("blocked")}
          >
            Blocked (24h)
          </button>
          <button
            type="button"
            class="btn-ghost btn-sm"
            class:tab-active={kind === "cost"}
            onclick={() => onSelectKind("cost")}
          >
            Cost (24h)
          </button>
        </div>
      {/if}

      {#if loading}
        <p class="muted">Loading 24h breakdown…</p>
      {:else if loadError}
        <div class="banner-error" role="alert">{loadError}</div>
      {:else if detail}
        {#if kind === "blocked"}
          <section class="drawer-section">
            <div class="section-label">Failure kinds</div>
            {#if detail.failure_kinds.length === 0}
              <p class="muted">No unresolved blocked items in the last 24h.</p>
            {:else}
              <div class="chip-row">
                <button
                  type="button"
                  class="btn-ghost btn-sm"
                  class:tab-active={selectedFailureKind === null}
                  onclick={() => (selectedFailureKind = null)}
                >
                  All ({detail.items.length})
                </button>
                {#each detail.failure_kinds as fk (fk.kind)}
                  <button
                    type="button"
                    class="btn-ghost btn-sm"
                    class:tab-active={selectedFailureKind === fk.kind}
                    onclick={() => (selectedFailureKind = selectedFailureKind === fk.kind ? null : fk.kind)}
                  >
                    <span class="badge failure">{fk.kind}</span>
                    <span>{fk.count}</span>
                  </button>
                {/each}
              </div>
            {/if}
          </section>
        {/if}

        {#if kind === "landed" || kind === "blocked"}
          <section class="drawer-section">
            <div class="section-label">
              {kind === "landed" ? "Landed items" : "Blocked items"} ({filteredItems.length})
            </div>
            {#if filteredItems.length === 0}
              <p class="muted">
                {kind === "landed" ? "No landed items in the last 24h." : "No matching blocked items in the last 24h."}
              </p>
            {:else}
              <ul class="detail-list">
                {#each filteredItems as item (`${item.id}:${item.at}`)}
                  <li>
                    <button type="button" class="detail-row" onclick={() => openRow(item)}>
                      <div class="row-top">
                        <span class="badge {kind === 'landed' ? 'progress' : 'failure'}">
                          {item.outcome_kind}
                        </span>
                        {#if item.project}
                          <span class="badge mono">{item.project}</span>
                        {/if}
                        {#if item.incident_id}
                          <span class="badge warn mono">incident</span>
                        {/if}
                        <span class="muted mono">{item.id}</span>
                      </div>
                      <div class="row-title">{shortTaskTitle(item.title) || item.id}</div>
                      <div class="row-meta muted">
                        <span class="mono">{item.host || "—"}</span>
                        {#if item.landed_sha}
                          <span class="mono">sha {item.landed_sha.slice(0, 8)}</span>
                        {/if}
                        <span>{formatDuration(item.wall_seconds)}</span>
                        <span class="mono">{item.spent_pico ? formatPicoUsd(item.spent_pico) : "—"}</span>
                        <span>{formatEpoch(item.at)}</span>
                      </div>
                    </button>
                  </li>
                {/each}
              </ul>
            {/if}
          </section>
        {:else if kind === "cost"}
          <section class="drawer-section">
            <div class="section-label">Total 24h Spend</div>
            <div class="cost-hero">
              <span class="kpi-cost mono cost-total">{detail.total_spend_usd}</span>
              <span class="muted mono">{detail.total_spend_pico} pico-USD</span>
            </div>
          </section>

          <section class="drawer-section">
            <div class="section-label">By Project</div>
            {#if detail.spend_by_project.length === 0}
              <p class="muted">No project spend recorded in the last 24h.</p>
            {:else}
              <div class="breakdown-list">
                {#each detail.spend_by_project as row (row.key)}
                  {@const pct = sharePct(row, detail.total_spend_pico)}
                  <div class="breakdown-row">
                    <div class="row-between">
                      <span class="mono">{row.key || "(unassigned)"}</span>
                      <span class="mono kpi-cost">{row.spent_usd} ({pct}% · {row.count} runs)</span>
                    </div>
                    <div class="share-bar">
                      <div class="share-fill" style={`width: ${Math.max(0, Math.min(100, pct))}%`}></div>
                    </div>
                  </div>
                {/each}
              </div>
            {/if}
          </section>

          <section class="drawer-section">
            <div class="section-label">By Goal</div>
            {#if detail.spend_by_goal.length === 0}
              <p class="muted">No goal spend recorded in the last 24h.</p>
            {:else}
              <div class="breakdown-list">
                {#each detail.spend_by_goal as row (row.key)}
                  {@const pct = sharePct(row, detail.total_spend_pico)}
                  <div class="breakdown-row">
                    <div class="row-between">
                      <span class="mono">{row.key || "unassigned"}</span>
                      <span class="mono kpi-cost">{row.spent_usd} ({pct}% · {row.count} runs)</span>
                    </div>
                    <div class="share-bar">
                      <div class="share-fill" style={`width: ${Math.max(0, Math.min(100, pct))}%`}></div>
                    </div>
                  </div>
                {/each}
              </div>
            {/if}
          </section>

          <section class="drawer-section">
            <div class="section-label">By Route Class</div>
            {#if costsError}
              <p class="muted">{costsError}</p>
            {:else if !costsData || costsData.by_route_class.length === 0}
              <p class="muted">No route class spend recorded in the last 24h.</p>
            {:else}
              <div class="breakdown-list">
                {#each costsData.by_route_class as row (row.route_class)}
                  {@const pct = sharePct(row, costsData.total_spend_pico)}
                  <div class="breakdown-row">
                    <div class="row-between">
                      <span class="mono">{row.route_class || "unrouted"}</span>
                      <span class="mono kpi-cost">{row.spent_usd} ({pct}% · {row.count} runs)</span>
                    </div>
                    <div class="share-bar">
                      <div class="share-fill" style={`width: ${Math.max(0, Math.min(100, pct))}%`}></div>
                    </div>
                  </div>
                {/each}
              </div>
            {/if}
          </section>

          <section class="drawer-section">
            <div class="section-label">By Outcome Kind</div>
            {#if detail.spend_by_outcome.length === 0}
              <p class="muted">No outcome spend recorded in the last 24h.</p>
            {:else}
              <div class="breakdown-list">
                {#each detail.spend_by_outcome as row (`${row.outcome ?? ""}:${row.key}`)}
                  {@const pct = sharePct(row, detail.total_spend_pico)}
                  <div class="breakdown-row">
                    <div class="row-between">
                      <span class="outcome-label">
                        <span class="badge {row.outcome === 'landed' ? 'progress' : row.outcome === 'blocked' || row.outcome === 'needsClarification' ? 'failure' : ''}">
                          {row.outcome || "unknown"}
                        </span>
                        <span class="mono">{row.key}</span>
                      </span>
                      <span class="mono kpi-cost">{row.spent_usd} ({pct}% · {row.count})</span>
                    </div>
                    <div class="share-bar">
                      <div class="share-fill" style={`width: ${Math.max(0, Math.min(100, pct))}%`}></div>
                    </div>
                  </div>
                {/each}
              </div>
            {/if}
          </section>
        {/if}
      {/if}
    </div>
  </div>
{/if}

<style>
  .drawer-backdrop {
    position: fixed;
    inset: 0;
    background: var(--lung-backdrop);
    display: flex;
    justify-content: flex-end;
    z-index: 40;
  }
  .drawer {
    width: min(560px, 100%);
    height: 100%;
    overflow-y: auto;
    background: var(--lung-surface);
    border-left: 1px solid var(--lung-border);
    padding: 22px;
    display: grid;
    align-content: start;
    gap: 16px;
  }
  .drawer h3 {
    margin: 6px 0 4px;
    font-size: 16px;
    color: var(--lung-text);
  }
  .badge-row {
    display: flex;
    flex-wrap: wrap;
    gap: 6px;
    align-items: center;
  }
  .kind-tabs,
  .chip-row {
    display: flex;
    flex-wrap: wrap;
    gap: 6px;
    align-items: center;
  }
  .tab-active {
    background: var(--lung-surface-muted);
    border-color: var(--lung-border-strong);
    color: var(--lung-text);
  }
  .drawer-section {
    display: grid;
    gap: 10px;
    padding-top: 12px;
    border-top: 1px solid var(--lung-border);
  }
  .section-label {
    font-size: 11px;
    font-weight: 650;
    text-transform: uppercase;
    letter-spacing: 0.05em;
    color: var(--lung-text-muted);
  }
  .detail-list {
    list-style: none;
    margin: 0;
    padding: 0;
    display: grid;
    gap: 8px;
  }
  .detail-row {
    width: 100%;
    display: grid;
    gap: 6px;
    text-align: left;
    background: var(--lung-surface-muted);
    color: var(--lung-text);
    border: 1px solid var(--lung-border);
    border-radius: var(--lung-radius-sm);
    padding: 10px 12px;
    font-weight: 500;
  }
  .detail-row:hover {
    border-color: var(--lung-border-strong);
    background: var(--lung-surface-muted);
  }
  .row-top {
    display: flex;
    flex-wrap: wrap;
    gap: 6px;
    align-items: center;
  }
  .row-title {
    font-size: 13px;
    font-weight: 600;
    overflow-wrap: break-word;
    word-break: normal;
  }
  .row-meta {
    display: flex;
    flex-wrap: wrap;
    gap: 10px;
    font-size: 12px;
  }
  .cost-hero {
    display: flex;
    align-items: baseline;
    justify-content: space-between;
    flex-wrap: wrap;
    gap: 8px;
    background: var(--lung-surface-muted);
    border: 1px solid var(--lung-border);
    border-radius: var(--lung-radius-sm);
    padding: 12px 14px;
  }
  .cost-total {
    font-size: 24px;
    font-weight: 700;
  }
  .kpi-cost {
    color: var(--lung-semantic-cost);
  }
  .breakdown-list {
    display: grid;
    gap: 10px;
  }
  .breakdown-row {
    display: grid;
    gap: 6px;
    background: var(--lung-surface-muted);
    border: 1px solid var(--lung-border);
    border-radius: var(--lung-radius-sm);
    padding: 10px 12px;
  }
  .outcome-label {
    display: inline-flex;
    align-items: center;
    gap: 6px;
    flex-wrap: wrap;
  }
  .share-bar {
    width: 100%;
    height: 4px;
    border-radius: 999px;
    background: var(--lung-bg);
    overflow: hidden;
  }
  .share-fill {
    height: 100%;
    background: var(--lung-semantic-cost);
  }
</style>
