<script lang="ts">
  import { GatewayClient, type GoalRow, type InitiativeRow, type RegisterData } from "./gateway";
  import InitiativeDrawer from "./InitiativeDrawer.svelte";
  import DecisionDrawer from "./DecisionDrawer.svelte";
  import IncidentDrawer from "./IncidentDrawer.svelte";

  let {
    client,
    data,
    onRefresh,
    onAskSteward,
  }: {
    client: GatewayClient;
    data: RegisterData | null;
    onRefresh: () => Promise<void>;
    onAskSteward: (ctx: { project?: string | null; prompt: string; label?: string }) => void;
  } = $props();

  let statusFilter = $state("");
  let goalFilter = $state("");
  let selectedInitiative = $state<InitiativeRow | null>(null);
  let selectedAskId = $state<string | null>(null);
  let selectedItemId = $state<string | null>(null);

  const goals = $derived(data?.goals ?? []);
  const initiatives = $derived(data?.initiatives ?? []);

  const statuses = $derived.by(() => {
    const set = new Set<string>();
    for (const i of initiatives) {
      if (i.status) set.add(i.status);
    }
    return [...set].sort();
  });

  const filtered = $derived(
    initiatives.filter((i) => {
      if (statusFilter && i.status !== statusFilter) return false;
      if (goalFilter && (i.goal_slug ?? "") !== goalFilter) return false;
      return true;
    }),
  );

  const grouped = $derived.by(() => {
    const goalBySlug = new Map<string, GoalRow>();
    for (const g of goals) goalBySlug.set(g.slug, g);

    const groups = new Map<string, { goal: GoalRow | null; label: string; items: InitiativeRow[] }>();
    for (const item of filtered) {
      const key = item.goal_slug ?? "__unassigned__";
      let entry = groups.get(key);
      if (!entry) {
        const g = item.goal_slug ? goalBySlug.get(item.goal_slug) ?? null : null;
        entry = {
          goal: g,
          label: g ? `${g.slug} — ${g.title}` : item.goal_slug ?? "Unassigned goal",
          items: [],
        };
        groups.set(key, entry);
      }
      entry.items.push(item);
    }
    return [...groups.values()].sort((a, b) => (a.goal?.priority ?? 999) - (b.goal?.priority ?? 999));
  });

  function openInitiative(item: InitiativeRow) {
    selectedAskId = null;
    selectedItemId = null;
    selectedInitiative = item;
  }

  function truncateOption(text: string, max = 48): string {
    return text.length > max ? `${text.slice(0, max - 1)}…` : text;
  }
</script>

<section class="panel">
  <div class="panel-head">
    <div>
      <h2>Initiatives</h2>
      <p class="muted">Register grouped by goal. Click a row to inspect details, linked items, and asks.</p>
    </div>
    <div class="filters">
      <label class="filter-field">
        <span class="muted">Goal</span>
        <select bind:value={goalFilter}>
          <option value="">All goals</option>
          {#each goals as g (g.slug)}
            <option value={g.slug} title={`${g.slug} — ${g.title}`}>{truncateOption(`${g.slug} — ${g.title}`)}</option>
          {/each}
        </select>
      </label>
      <label class="filter-field">
        <span class="muted">Status</span>
        <select bind:value={statusFilter}>
          <option value="">All statuses</option>
          {#each statuses as s (s)}
            <option value={s} title={s}>{truncateOption(s)}</option>
          {/each}
        </select>
      </label>
    </div>
  </div>

  {#if !data}
    <p class="muted">Loading register…</p>
  {:else if grouped.length === 0}
    <p class="muted">No initiatives match the selected filters.</p>
  {:else}
    <div class="group-stack">
      {#each grouped as group (group.label)}
        <div class="goal-group">
          <div class="goal-header">
            <h3>{group.label}</h3>
            <span class="muted">{group.items.length} initiatives</span>
          </div>
          <div class="table-wrap">
            <table>
            <thead>
              <tr>
                <th class="col-initiative">Initiative</th>
                <th class="col-status">Status</th>
                <th class="col-next">Next step</th>
                <th class="col-waits">Waiting on</th>
              </tr>
            </thead>
            <tbody>
              {#each group.items as item (item.slug)}
                <tr class="clickable-row" onclick={() => openInitiative(item)}>
                  <td class="col-initiative">
                    <div class="row-title">{item.title}</div>
                    <div class="muted mono">{item.slug}</div>
                  </td>
                  <td class="col-status">{item.status}</td>
                  <td class="col-next">{item.next_step}</td>
                  <td class="col-waits muted">{item.waits_on}</td>
                </tr>
              {/each}
            </tbody>
            </table>
          </div>
        </div>
      {/each}
    </div>
  {/if}
</section>

<InitiativeDrawer
  {client}
  slug={selectedInitiative?.slug ?? null}
  summary={selectedInitiative}
  onClose={() => (selectedInitiative = null)}
  onSelectAsk={(askId) => {
    selectedInitiative = null;
    selectedAskId = askId;
  }}
  onSelectItem={(itemId) => {
    selectedInitiative = null;
    selectedItemId = itemId;
  }}
  onAskSteward={(ctx) => {
    selectedInitiative = null;
    onAskSteward(ctx);
  }}
/>

<DecisionDrawer
  {client}
  askId={selectedAskId}
  onClose={() => (selectedAskId = null)}
  onAnswered={async () => {
    await onRefresh();
  }}
  onAskSteward={(ctx) => {
    selectedAskId = null;
    onAskSteward(ctx);
  }}
/>

<IncidentDrawer
  {client}
  itemId={selectedItemId}
  onClose={() => (selectedItemId = null)}
  onAskSteward={(ctx) => {
    selectedItemId = null;
    onAskSteward(ctx);
  }}
/>

<style>
  .group-stack {
    display: grid;
    gap: 20px;
    min-width: 0;
  }
  .goal-group {
    border: 1px solid var(--lung-border);
    border-radius: 6px;
    padding: 12px 14px;
    background: var(--lung-surface-muted);
    min-width: 0;
  }
  .goal-header {
    display: flex;
    justify-content: space-between;
    align-items: center;
    flex-wrap: wrap;
    gap: 8px;
    margin-bottom: 10px;
    min-width: 0;
    overflow-wrap: break-word;
    word-break: normal;
  }
  .goal-header h3 {
    margin: 0;
    font-size: 14px;
    color: var(--lung-text);
  }
  .col-initiative {
    min-width: 180px;
  }
  .col-status {
    min-width: 160px;
  }
  .col-next {
    min-width: 220px;
  }
  .col-waits {
    min-width: 140px;
  }
  .row-title {
    font-weight: 500;
  }
  .clickable-row {
    cursor: pointer;
  }
  .clickable-row:hover td {
    background: rgba(91, 156, 246, 0.06);
  }
</style>
