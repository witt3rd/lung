<script lang="ts">
  import type { KpiDetailKind, TodayData } from "./gateway";

  let {
    todayData,
    onDrillFleet,
    onDrillNeedsYou,
    onSelectKpiDetail,
  }: {
    todayData: TodayData | null;
    onDrillFleet: () => void;
    onDrillNeedsYou: () => void;
    onSelectKpiDetail: (kind: KpiDetailKind) => void;
  } = $props();
</script>

{#if todayData}
  <section class="kpi-grid" aria-label="Fleet status summary">
    <button type="button" class="kpi-card kpi-interactive" onclick={onDrillFleet}>
      <div class="kpi-head-row">
        <span class="kpi-label">Fleet</span>
        <span class="kpi-drill-hint">In-Flight →</span>
      </div>
      <div class="kpi-value">
        {todayData.kpis.fleet.total_slots !== null
          ? `${todayData.kpis.fleet.active} / ${todayData.kpis.fleet.total_slots} slots`
          : `${todayData.kpis.fleet.active} active`}
      </div>
      <div class="kpi-context">{todayData.kpis.fleet.status}</div>
    </button>

    <div class="kpi-card kpi-progress-card">
      <div class="kpi-head-row">
        <span class="kpi-label">Progress (24h)</span>
        <span class="kpi-drill-hint">24h Breakdown</span>
      </div>
      <div class="kpi-split-actions">
        <button
          type="button"
          class="kpi-split-btn kpi-value kpi-progress"
          onclick={() => onSelectKpiDetail("landed")}
        >
          {todayData.kpis.finished_24h.landed} landed
        </button>
        <button
          type="button"
          class="kpi-split-btn kpi-context"
          class:kpi-failure-btn={todayData.kpis.finished_24h.blocked > 0}
          onclick={() => onSelectKpiDetail("blocked")}
        >
          <span class:kpi-failure={todayData.kpis.finished_24h.blocked > 0}>
            {todayData.kpis.finished_24h.blocked} blocked
          </span>
          <span class="kpi-inline-arrow">→</span>
        </button>
      </div>
    </div>

    <button
      type="button"
      class="kpi-card kpi-interactive"
      class:kpi-warn-card={todayData.kpis.needs_you > 0}
      onclick={onDrillNeedsYou}
    >
      <div class="kpi-head-row">
        <span class="kpi-label">Needs You</span>
        <span class="kpi-drill-hint">Decisions →</span>
      </div>
      <div class="kpi-value">{todayData.kpis.needs_you}</div>
      <div class="kpi-context">
        {todayData.kpis.needs_you === 1 ? "1 open decision" : `${todayData.kpis.needs_you} open decisions`}
      </div>
    </button>

    <button type="button" class="kpi-card kpi-interactive" onclick={() => onSelectKpiDetail("cost")}>
      <div class="kpi-head-row">
        <span class="kpi-label">Cost (24h)</span>
        <span class="kpi-drill-hint">Breakdown →</span>
      </div>
      <div class="kpi-value kpi-cost">{todayData.kpis.spend_24h_usd}</div>
      <div class="kpi-context">exact pico-USD spend</div>
    </button>
  </section>
{:else}
  <section class="panel"><p class="muted">Loading fleet overview…</p></section>
{/if}

<style>
  .kpi-grid {
    display: grid;
    grid-template-columns: repeat(auto-fit, minmax(200px, 1fr));
    gap: 14px;
  }
  @media (max-width: 640px) {
    .kpi-grid {
      grid-template-columns: repeat(2, minmax(0, 1fr));
      gap: 10px;
    }
    .kpi-card {
      padding: 12px 12px;
    }
  }
  .kpi-card {
    background: var(--lung-surface);
    border: 1px solid var(--lung-border);
    border-radius: var(--lung-radius);
    padding: 16px 18px;
    display: grid;
    gap: 4px;
    min-width: 0;
    text-align: left;
    font: inherit;
    color: var(--lung-text);
  }
  .kpi-interactive {
    cursor: pointer;
    transition: border-color 120ms ease, background-color 120ms ease;
  }
  .kpi-interactive:hover {
    background: var(--lung-surface-muted);
    border-color: var(--lung-border-strong);
    opacity: 1;
  }
  .kpi-interactive:hover .kpi-drill-hint {
    color: var(--lung-text);
  }
  .kpi-progress-card {
    gap: 6px;
  }
  .kpi-head-row {
    display: flex;
    align-items: center;
    justify-content: space-between;
    gap: 8px;
  }
  .kpi-drill-hint {
    font-size: 11px;
    font-weight: 500;
    color: var(--lung-text-subtle);
    white-space: nowrap;
  }
  .kpi-split-actions {
    display: grid;
    gap: 4px;
    min-width: 0;
  }
  .kpi-split-btn {
    background: transparent;
    border: 1px solid transparent;
    border-radius: var(--lung-radius-sm);
    padding: 2px 6px;
    margin: -2px -6px;
    text-align: left;
    display: inline-flex;
    align-items: center;
    justify-content: space-between;
    gap: 6px;
    width: calc(100% + 12px);
    min-width: 0;
  }
  .kpi-split-btn:hover {
    background: var(--lung-surface-muted);
    border-color: var(--lung-border-strong);
    opacity: 1;
  }
  .kpi-inline-arrow {
    font-size: 11px;
    color: var(--lung-text-subtle);
  }
  .kpi-split-btn:hover .kpi-inline-arrow {
    color: var(--lung-text);
  }
  .kpi-warn-card {
    border-color: var(--lung-semantic-cost);
    background: var(--lung-semantic-cost-bg);
  }
  .kpi-warn-card:hover {
    background: var(--lung-semantic-cost-bg);
    border-color: var(--lung-semantic-cost);
  }
  .kpi-label {
    font-size: 11px;
    font-weight: 650;
    color: var(--lung-text-muted);
    text-transform: uppercase;
    letter-spacing: 0.05em;
  }
  .kpi-value {
    font-size: 26px;
    font-weight: 650;
    line-height: 1.15;
    color: var(--lung-text);
  }
  .kpi-context {
    font-size: 12px;
    color: var(--lung-text-muted);
  }
  .kpi-progress { color: var(--lung-semantic-progress); }
  .kpi-cost { color: var(--lung-semantic-cost); }
  .kpi-failure { color: var(--lung-semantic-failure); }
</style>
