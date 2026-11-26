<script lang="ts">
  import { formatDuration, type TodayAttentionItem, type TodayData } from "./gateway";

  export type NavTarget = "needs-you" | "queue";

  let {
    data,
    cancellingId,
    onNavigate,
    onCancel,
  }: {
    data: TodayData | null;
    cancellingId: string | null;
    onNavigate: (tab: NavTarget) => void;
    onCancel: (id: string) => Promise<void>;
  } = $props();

  let confirmCancelId = $state<string | null>(null);

  function targetForAttention(item: TodayAttentionItem): NavTarget {
    return item.kind === "ask" ? "needs-you" : "queue";
  }

  function attentionLabel(item: TodayAttentionItem): string {
    if (item.kind === "ask") return item.reason_code || "open ask";
    if (item.kind === "alert") return item.alert_kind || "alert";
    return item.block_kind || "stuck";
  }

  function attentionMeta(item: TodayAttentionItem): string {
    if (item.kind === "ask") return `priority ${item.priority_rank}`;
    if (item.kind === "alert") return item.project;
    return item.project;
  }

  async function confirmCancel(id: string) {
    await onCancel(id);
    confirmCancelId = null;
  }
</script>

{#if !data}
  <section class="panel"><p class="muted">Loading fleet overview…</p></section>
{:else}
  <section class="kpi-grid" aria-label="Fleet status summary">
    <div class="kpi-card">
      <div class="kpi-label">Fleet</div>
      <div class="kpi-value">{data.kpis.fleet.active} active</div>
      <div class="kpi-context">{data.kpis.fleet.idle_paused} idle or paused</div>
    </div>

    <div class="kpi-card">
      <div class="kpi-label">Finished (24h)</div>
      <div class="kpi-value">{data.kpis.finished_24h.landed} landed</div>
      <div class="kpi-context">{data.kpis.finished_24h.blocked} stuck</div>
    </div>

    <button
      type="button"
      class="kpi-card kpi-interactive"
      class:kpi-accent={data.kpis.needs_you > 0}
      onclick={() => onNavigate("needs-you")}
    >
      <div class="kpi-label">Needs you</div>
      <div class="kpi-value">{data.kpis.needs_you}</div>
      <div class="kpi-context">
        {data.kpis.needs_you === 1 ? "1 open ask" : `${data.kpis.needs_you} open asks`}
      </div>
    </button>

    <div class="kpi-card">
      <div class="kpi-label">Spend (24h)</div>
      <div class="kpi-value">{data.kpis.spend_24h_usd}</div>
      <div class="kpi-context">dollars spent in last 24 hours</div>
    </div>
  </section>

  <section class="panel">
    <div class="panel-head">
      <h2>Needs attention</h2>
      <span class="muted">{data.needs_attention.length} top items</span>
    </div>
    {#if data.needs_attention.length === 0}
      <p class="muted">Nothing needs attention right now.</p>
    {:else}
      <ul class="attention-list">
        {#each data.needs_attention as item (`${item.kind}:${item.id}`)}
          <li>
            <button type="button" class="attention-row" onclick={() => onNavigate(targetForAttention(item))}>
              <span class="row-main">
                <span class="badge" class:warn={item.kind === "ask"} class:blocked={item.kind !== "ask"}>
                  {attentionLabel(item)}
                </span>
                <span class="attention-title">{item.title}</span>
              </span>
              <span class="muted mono">{item.id} · {attentionMeta(item)}</span>
            </button>
          </li>
        {/each}
      </ul>
    {/if}
  </section>

  <section class="panel">
    <div class="panel-head">
      <h2>In flight right now</h2>
      <span class="muted">{data.in_flight.length} running</span>
    </div>
    {#if data.in_flight.length === 0}
      <p class="muted">No tasks currently running.</p>
    {:else}
      <div class="table-wrap">
        <table>
        <thead>
          <tr><th>Host</th><th>Task</th><th>Age</th><th>Action</th></tr>
        </thead>
        <tbody>
          {#each data.in_flight as w (`${w.host}:${w.item}`)}
            <tr>
              <td class="mono">{w.host}</td>
              <td class="mono">{w.item}</td>
              <td>{formatDuration(w.age_seconds)}</td>
              <td>
                {#if confirmCancelId === w.item}
                  <span class="confirm-row">
                    <button
                      type="button"
                      class="btn-danger btn-sm"
                      onclick={() => confirmCancel(w.item)}
                      disabled={cancellingId === w.item}
                    >
                      {cancellingId === w.item ? "Cancelling…" : "Confirm"}
                    </button>
                    <button
                      type="button"
                      class="btn-ghost btn-sm"
                      onclick={() => (confirmCancelId = null)}
                      disabled={cancellingId === w.item}
                    >
                      Keep
                    </button>
                  </span>
                {:else}
                  <button type="button" class="btn-ghost btn-sm" onclick={() => (confirmCancelId = w.item)}>
                    Cancel
                  </button>
                {/if}
              </td>
            </tr>
          {/each}
        </tbody>
        </table>
      </div>
    {/if}
  </section>
{/if}

<style>
  .kpi-grid {
    display: grid;
    grid-template-columns: repeat(auto-fit, minmax(210px, 1fr));
    gap: 16px;
  }
  .kpi-card {
    background: var(--lung-surface);
    border: 1px solid var(--lung-border);
    border-radius: var(--lung-radius);
    padding: 18px 20px;
    text-align: left;
    display: grid;
    gap: 6px;
    min-width: 0;
    overflow-wrap: anywhere;
    word-break: break-word;
  }
  .kpi-interactive {
    cursor: pointer;
    color: inherit;
    font: inherit;
  }
  .kpi-interactive:hover {
    border-color: var(--lung-accent);
  }
  .kpi-accent {
    border-color: var(--lung-status-warn);
    background: rgba(251, 191, 36, 0.08);
  }
  .kpi-label {
    font-size: 12px;
    font-weight: 600;
    color: var(--lung-text-muted);
    text-transform: uppercase;
    letter-spacing: 0.04em;
  }
  .kpi-value {
    font-size: 28px;
    font-weight: 650;
    line-height: 1.15;
    color: var(--lung-text);
  }
  .kpi-context {
    font-size: 13px;
    color: var(--lung-text-muted);
  }
  .attention-list {
    list-style: none;
    margin: 0;
    padding: 0;
    display: grid;
    gap: 8px;
    min-width: 0;
  }
  .attention-row {
    width: 100%;
    display: flex;
    justify-content: space-between;
    align-items: center;
    flex-wrap: wrap;
    gap: 12px;
    text-align: left;
    background: var(--lung-surface-muted);
    color: var(--lung-text);
    border: 1px solid var(--lung-border);
    border-radius: 6px;
    padding: 10px 12px;
    cursor: pointer;
    font-weight: 500;
    min-width: 0;
    overflow-wrap: anywhere;
    word-break: break-word;
  }
  .attention-row:hover {
    border-color: var(--lung-accent);
  }
  .row-main {
    display: flex;
    align-items: center;
    flex-wrap: wrap;
    gap: 10px;
    min-width: 0;
    flex: 1 1 240px;
  }
  .attention-title {
    min-width: 0;
    overflow-wrap: anywhere;
    word-break: break-word;
  }
</style>
