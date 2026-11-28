<script lang="ts">
  import {
    formatDuration,
    formatPicoUsd,
    GatewayClient,
    type GoalOverviewRow,
    type GoalsViewData,
    type StewardMentionRef,
    type StewardUpdateData,
    type TodayAttentionItem,
    type TodayData,
    type TodaySelfHealingItem,
  } from "./gateway";
  import DecisionDrawer from "./DecisionDrawer.svelte";
  import IncidentDrawer from "./IncidentDrawer.svelte";
  import InitiativeDrawer from "./InitiativeDrawer.svelte";
  import Markdown from "./Markdown.svelte";
  import { shortTaskTitle } from "./taskTitle";

  export type NavTarget = "needs-you" | "queue" | "goals" | "decisions";

  let {
    client,
    data,
    goals = null,
    stewardUpdate = null,
    cancellingId,
    onNavigate,
    onCancel,
    onRefresh,
    onAskSteward,
    onSelectGoal,
  }: {
    client: GatewayClient;
    data: TodayData | null;
    goals?: GoalsViewData | null;
    stewardUpdate?: StewardUpdateData | null;
    cancellingId: string | null;
    onNavigate: (tab: NavTarget) => void;
    onCancel: (id: string) => Promise<void>;
    onRefresh: () => Promise<void>;
    onAskSteward: (ctx: { project?: string | null; prompt: string; label?: string }) => void;
    onSelectGoal?: (goal: GoalOverviewRow) => void;
  } = $props();

  const topGoals = $derived.by(() => {
    const list = [...(goals?.goals ?? [])];
    list.sort((a, b) => a.priority - b.priority || a.slug.localeCompare(b.slug));
    return list.slice(0, 4);
  });

  const goalTotals = $derived.by(() => {
    let workers = 0;
    let spend24h = 0n;
    for (const g of goals?.goals ?? []) {
      workers += g.allocation.active_workers;
      spend24h += BigInt(g.allocation.spend_24h_pico);
    }
    return { workers, spend24h };
  });

  function goalSharePct(g: GoalOverviewRow): number {
    if (goalTotals.workers > 0) {
      return Math.round((g.allocation.active_workers / goalTotals.workers) * 100);
    }
    if (goalTotals.spend24h > 0n) {
      return Number((BigInt(g.allocation.spend_24h_pico) * 100n) / goalTotals.spend24h);
    }
    const count = goals?.goals.length ?? 0;
    return count > 0 ? Math.round(100 / count) : 0;
  }

  let confirmCancelId = $state<string | null>(null);
  let selectedAsk = $state<{ id: string; title: string; reason_code: string; priority_rank?: number } | null>(null);
  let selectedIncidentId = $state<string | null>(null);
  let selectedItemId = $state<string | null>(null);
  let selectedInitiativeSlug = $state<string | null>(null);

  function openMention(ref: StewardMentionRef) {
    selectedAsk = null;
    selectedIncidentId = null;
    selectedItemId = null;
    selectedInitiativeSlug = null;
    if (ref.kind === "initiative") {
      selectedInitiativeSlug = ref.id;
    } else if (ref.kind === "incident") {
      selectedIncidentId = ref.id;
    } else if (ref.kind === "item") {
      selectedItemId = ref.id;
    } else {
      onNavigate("decisions");
    }
  }

  function formatReportTime(epochSec: number): string {
    if (!epochSec) return "";
    return new Date(epochSec * 1000).toLocaleString();
  }

  function openAttention(item: TodayAttentionItem) {
    if (item.kind === "ask") {
      selectedIncidentId = null;
      selectedItemId = null;
      selectedAsk = {
        id: item.id,
        title: item.title,
        reason_code: item.reason_code,
        priority_rank: item.priority_rank,
      };
      return;
    }
    selectedAsk = null;
    selectedIncidentId = null;
    selectedItemId = item.id;
  }

  function openSelfHealing(entry: TodaySelfHealingItem) {
    selectedAsk = null;
    if (entry.kind === "incident") {
      selectedItemId = null;
      selectedIncidentId = entry.incident_id;
    } else {
      selectedIncidentId = null;
      selectedItemId = entry.item_id;
    }
  }

  function openInFlightItem(itemId: string) {
    selectedAsk = null;
    selectedIncidentId = null;
    selectedItemId = itemId;
  }

  function attentionLabel(item: TodayAttentionItem): string {
    if (item.kind === "ask") return item.reason_code || "open ask";
    if (item.kind === "alert") return item.alert_kind || "alert";
    return item.block_kind || "escalation";
  }

  function attentionMeta(item: TodayAttentionItem): string {
    if (item.kind === "ask") return `priority ${item.priority_rank}`;
    return item.project;
  }

  function healingBadgeClass(status: string): string {
    if (status === "resolved" || status === "landed") return "ready";
    if (status === "investigating" || status === "fix_queued" || status === "claimed") return "running";
    return "warn";
  }

  function friendlyItemLabel(
    title: string | null | undefined,
    slug: string | null | undefined,
    id: string,
  ): string {
    const cleanTitle = shortTaskTitle(title);
    if (cleanTitle) return cleanTitle;
    if (slug && slug.trim()) return slug.trim();
    return id;
  }

  function healingTitle(entry: TodaySelfHealingItem): string {
    if (entry.kind === "incident") {
      const fix = entry.resolved_by_commit ? ` -> fixed in ${entry.resolved_by_commit}` : "";
      return `${shortTaskTitle(entry.title)} (${entry.occurrence_count}x)${fix}`;
    }
    const targetLabel = friendlyItemLabel(entry.item_title, entry.item_slug, entry.item_id);
    const fromLabel = entry.supersedes_item_id
      ? friendlyItemLabel(entry.supersedes_item_title, entry.supersedes_item_slug, entry.supersedes_item_id)
      : null;
    const lineage = fromLabel && fromLabel !== targetLabel ? `${fromLabel} -> ${targetLabel}` : targetLabel;
    const commit = entry.resolved_by_commit ? ` (${entry.resolved_by_commit})` : "";
    return `${lineage}${commit}: ${entry.remediation_note || "auto-remediated"}`;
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
      <div class="kpi-value">
        {data.kpis.fleet.total_slots !== null
          ? `${data.kpis.fleet.active} / ${data.kpis.fleet.total_slots} slots`
          : `${data.kpis.fleet.active} active`}
      </div>
      <div class="kpi-context">{data.kpis.fleet.status}</div>
    </div>

    <div class="kpi-card">
      <div class="kpi-label">Finished (24h)</div>
      <div class="kpi-value">{data.kpis.finished_24h.landed} landed</div>
      <div class="kpi-context">{data.kpis.finished_24h.blocked} unresolved</div>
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
        {data.kpis.needs_you === 1 ? "1 open decision" : `${data.kpis.needs_you} open decisions`}
      </div>
    </button>

    <div class="kpi-card">
      <div class="kpi-label">Spend (24h)</div>
      <div class="kpi-value">{data.kpis.spend_24h_usd}</div>
      <div class="kpi-context">dollars spent in last 24 hours</div>
    </div>
  </section>

  <section class="panel priorities-strip" aria-label="Active priorities and allocation">
    <div class="panel-head">
      <div>
        <h2>Active Priorities &amp; Allocation</h2>
        <p class="muted">Top priorities, horizon, and where active workers and 24h spend are going.</p>
      </div>
      <button type="button" class="link-btn" onclick={() => onNavigate("goals")}>
        Manage Priorities →
      </button>
    </div>
    {#if !goals}
      <p class="muted">Priority allocation unavailable.</p>
    {:else if topGoals.length === 0}
      <p class="muted">No goals configured yet.</p>
    {:else}
      <div class="priorities-grid">
        {#each topGoals as g (g.goal_id)}
          {@const pct = goalSharePct(g)}
          <button
            type="button"
            class="priority-pill"
            onclick={() => (onSelectGoal ? onSelectGoal(g) : onNavigate("goals"))}
          >
            <div class="row-between">
              <span class="prio-tag">P{g.priority}</span>
              <span class="muted">{g.horizon || "ongoing"}</span>
            </div>
            <div class="priority-title">{g.title}</div>
            <div class="priority-bar" aria-label={`${pct}% share`}>
              <div class="priority-fill" style={`width: ${Math.max(0, Math.min(100, pct))}%`}></div>
            </div>
            <div class="priority-meta muted">
              <span>{g.allocation.active_workers} workers</span>
              <span>· {formatPicoUsd(g.allocation.spend_24h_pico)} (24h)</span>
              <span>· {g.initiatives.total} init</span>
            </div>
          </button>
        {/each}
      </div>
    {/if}
  </section>

  <section class="panel steward-update-card" aria-label="Latest update from the steward">
    <div class="panel-head">
      <div>
        <h2>Latest Update from the Steward</h2>
        {#if stewardUpdate?.report}
          <p class="muted">
            {stewardUpdate.report.steward}
            {#if stewardUpdate.report.project}· {stewardUpdate.report.project}{/if}
            {#if stewardUpdate.report.reported_at}· {formatReportTime(stewardUpdate.report.reported_at)}{/if}
          </p>
        {:else}
          <p class="muted">Periodic synthesis of what moved, what stalled, and what is next.</p>
        {/if}
      </div>
      {#if stewardUpdate?.report}
        <button
          type="button"
          class="btn-ghost btn-sm"
          onclick={() =>
            onAskSteward({
              project: stewardUpdate?.report?.project ?? null,
              label: "Steward update",
              prompt: `Following up on the latest steward update: "${stewardUpdate?.report?.summary_text ?? ""}"`,
            })}
        >
          Ask Steward
        </button>
      {/if}
    </div>
    {#if !stewardUpdate || !stewardUpdate.report}
      <p class="muted">No steward update reported yet.</p>
    {:else}
      <div class="steward-narrative">
        <Markdown text={stewardUpdate.report.narrative} />
      </div>
      {#if stewardUpdate.report.mentioned_refs.length > 0}
        <div class="mention-strip">
          <span class="muted">Mentioned in this update:</span>
          <div class="mention-chips">
            {#each stewardUpdate.report.mentioned_refs as ref (`${ref.kind}:${ref.id}`)}
              <button type="button" class="mention-chip" onclick={() => openMention(ref)}>
                <span class="badge">{ref.kind}</span>
                <span>{ref.label}</span>
              </button>
            {/each}
          </div>
        </div>
      {/if}
    {/if}
  </section>

  <section class="panel" aria-label="Needs you">
    <div class="panel-head">
      <div>
        <h2>Needs You</h2>
        <p class="muted">Open asks and escalations requiring your decision.</p>
      </div>
      <span class="muted">{data.needs_attention.length} open</span>
    </div>
    {#if data.needs_attention.length === 0}
      <p class="muted">Nothing needs your decision right now.</p>
    {:else}
      <ul class="attention-list">
        {#each data.needs_attention as item (`${item.kind}:${item.id}`)}
          <li>
            <button type="button" class="attention-row" onclick={() => openAttention(item)}>
              <span class="row-main">
                <span class="badge" class:warn={item.kind === "ask"} class:blocked={item.kind !== "ask"}>
                  {attentionLabel(item)}
                </span>
                <span class="attention-title">{shortTaskTitle(item.title)}</span>
              </span>
              <span class="muted mono">{item.id} · {attentionMeta(item)}</span>
            </button>
          </li>
        {/each}
      </ul>
    {/if}
  </section>

  <section class="panel" aria-label="System self-healing and systemic fixes">
    <div class="panel-head">
      <div>
        <h2>System Self-Healing &amp; Systemic Fixes</h2>
        <p class="muted">Auto-remediated failures, linked retries, and systemic incident status.</p>
      </div>
      <span class="muted">{data.self_healing.length} recent</span>
    </div>
    {#if data.self_healing.length === 0}
      <p class="muted">No recent self-healing activity or systemic incidents.</p>
    {:else}
      <ul class="attention-list">
        {#each data.self_healing as entry (entry.kind === "incident" ? `inc:${entry.incident_id}` : `rem:${entry.item_id}:${entry.at}`)}
          <li>
            <button type="button" class="attention-row" onclick={() => openSelfHealing(entry)}>
              <span class="row-main">
                <span class="badge {healingBadgeClass(entry.status)}">
                  {entry.status}
                </span>
                <span class="attention-title">{healingTitle(entry)}</span>
              </span>
              <span class="muted mono">
                {entry.kind === "incident" ? entry.pattern_key : (entry.item_slug || "auto-retry")}
              </span>
            </button>
          </li>
        {/each}
      </ul>
    {/if}
  </section>

  <section class="panel" aria-label="In flight right now">
    <div class="panel-head">
      <h2>In Flight</h2>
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
                <td>
                  <button type="button" class="link-btn mono" onclick={() => openInFlightItem(w.item)}>
                    {w.item}
                  </button>
                </td>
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
                    <span class="confirm-row">
                      <button type="button" class="btn-ghost btn-sm" onclick={() => openInFlightItem(w.item)}>
                        Inspect
                      </button>
                      <button type="button" class="btn-ghost btn-sm" onclick={() => (confirmCancelId = w.item)}>
                        Cancel
                      </button>
                    </span>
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

<DecisionDrawer
  {client}
  askId={selectedAsk?.id ?? null}
  summary={selectedAsk}
  onClose={() => (selectedAsk = null)}
  onAnswered={async () => {
    await onRefresh();
  }}
  onAskSteward={(ctx) => {
    selectedAsk = null;
    onAskSteward(ctx);
  }}
/>

<IncidentDrawer
  {client}
  incidentId={selectedIncidentId}
  itemId={selectedItemId}
  {cancellingId}
  onClose={() => {
    selectedIncidentId = null;
    selectedItemId = null;
  }}
  {onCancel}
  onAskSteward={(ctx) => {
    selectedIncidentId = null;
    selectedItemId = null;
    onAskSteward(ctx);
  }}
/>

<InitiativeDrawer
  {client}
  slug={selectedInitiativeSlug}
  onClose={() => (selectedInitiativeSlug = null)}
  onSelectAsk={(askId) => {
    selectedInitiativeSlug = null;
    selectedAsk = { id: askId, title: "", reason_code: "" };
  }}
  onSelectItem={(itemId) => {
    selectedInitiativeSlug = null;
    selectedItemId = itemId;
  }}
  onAskSteward={(ctx) => {
    selectedInitiativeSlug = null;
    onAskSteward(ctx);
  }}
/>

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
    overflow-wrap: break-word;
    word-break: normal;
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
    background: var(--lung-status-warn-bg);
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
    overflow-wrap: break-word;
    word-break: normal;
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
    overflow-wrap: break-word;
    word-break: normal;
  }
  .link-btn {
    background: transparent;
    border: 0;
    padding: 0;
    color: var(--lung-accent);
    text-decoration: underline;
    cursor: pointer;
    font-weight: 500;
  }
  .link-btn:hover {
    color: var(--lung-text);
  }
  .priorities-grid {
    display: grid;
    grid-template-columns: repeat(auto-fit, minmax(220px, 1fr));
    gap: 12px;
  }
  .priority-pill {
    background: var(--lung-surface-muted);
    border: 1px solid var(--lung-border);
    border-radius: 6px;
    padding: 12px 14px;
    display: grid;
    gap: 6px;
    min-width: 0;
    width: 100%;
    text-align: left;
    color: var(--lung-text);
    font: inherit;
    font-weight: 500;
    cursor: pointer;
  }
  .priority-pill:hover {
    border-color: var(--lung-accent);
  }
  .prio-tag {
    font-size: 11px;
    font-weight: 700;
    color: var(--lung-accent);
  }
  .priority-title {
    font-weight: 600;
    font-size: 13px;
    line-height: 1.35;
    overflow: hidden;
    text-overflow: ellipsis;
    white-space: nowrap;
  }
  .priority-bar {
    width: 100%;
    height: 5px;
    border-radius: 999px;
    background: var(--lung-bg);
    border: 1px solid var(--lung-border);
    overflow: hidden;
  }
  .priority-fill {
    height: 100%;
    background: var(--lung-accent);
    border-radius: 999px;
  }
  .priority-meta {
    display: flex;
    gap: 6px;
    flex-wrap: wrap;
    font-size: 12px;
  }
  .steward-narrative {
    background: var(--lung-surface-muted);
    border: 1px solid var(--lung-border);
    border-radius: 6px;
    padding: 12px 14px;
  }
  .mention-strip {
    display: grid;
    gap: 8px;
    font-size: 12px;
  }
  .mention-chips {
    display: flex;
    flex-wrap: wrap;
    gap: 8px;
  }
  .mention-chip {
    display: inline-flex;
    align-items: center;
    gap: 6px;
    background: var(--lung-surface-muted);
    color: var(--lung-text);
    border: 1px solid var(--lung-border);
    border-radius: 999px;
    padding: 4px 10px;
    font-size: 12px;
    font-weight: 500;
    cursor: pointer;
  }
  .mention-chip:hover {
    border-color: var(--lung-accent);
  }
</style>
