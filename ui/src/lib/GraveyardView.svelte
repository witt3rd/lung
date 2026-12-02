<script lang="ts">
  import { GatewayClient, type GraveyardData, type GraveyardEntry } from "./gateway";
  import IncidentCaseDrawer from "./IncidentCaseDrawer.svelte";
  import InitiativeDrawer from "./InitiativeDrawer.svelte";

  let {
    client,
    data,
    kindFilter,
    searchQuery,
    offset,
    limit,
    onFilterChange,
    onPageChange,
    onNavigateDecisions,
    onAskSteward,
  }: {
    client: GatewayClient;
    data: GraveyardData | null;
    kindFilter: string;
    searchQuery: string;
    offset: number;
    limit: number;
    onFilterChange: (kind: string, q: string) => void;
    onPageChange: (nextOffset: number) => void;
    onNavigateDecisions: (q: string) => void;
    onAskSteward: (ctx: { project?: string | null; prompt: string; label?: string }) => void;
  } = $props();

  let searchDraft = $state("");
  let selectedIncidentId = $state<string | null>(null);
  let selectedInitiativeSlug = $state<string | null>(null);

  $effect(() => {
    searchDraft = searchQuery;
  });

  const entries = $derived(data?.entries ?? []);
  const total = $derived(data?.total ?? 0);
  const startIdx = $derived(total === 0 ? 0 : offset + 1);
  const endIdx = $derived(Math.min(offset + entries.length, total));
  const hasPrev = $derived(offset > 0);
  const hasNext = $derived(offset + limit < total);

  function submitSearch(event: SubmitEvent) {
    event.preventDefault();
    onFilterChange(kindFilter, searchDraft.trim());
  }

  function formatDate(epochSec: number): string {
    if (!epochSec) return "—";
    return new Date(epochSec * 1000).toLocaleDateString();
  }

  function inspectEntry(entry: GraveyardEntry) {
    if (entry.kind === "incident") {
      selectedInitiativeSlug = null;
      selectedIncidentId = entry.id;
    } else if (entry.kind === "initiative") {
      selectedIncidentId = null;
      selectedInitiativeSlug = entry.ref || entry.id;
    } else {
      onNavigateDecisions(entry.ref.replace(/^#0*/, ""));
    }
  }
</script>

<section class="panel" aria-label="Graveyard">
  <div class="panel-head">
    <div>
      <h2>Graveyard</h2>
      <p class="muted">Every approach that died, was superseded, or resolved — and why.</p>
    </div>
    <div class="filters">
      <label class="filter-field">
        <span class="muted">Kind</span>
        <select
          value={kindFilter}
          onchange={(e) => onFilterChange((e.currentTarget as HTMLSelectElement).value, searchDraft.trim())}
        >
          <option value="">All kinds</option>
          <option value="initiative">Abandoned initiatives</option>
          <option value="decision">Rejected / superseded decisions</option>
          <option value="incident">Resolved systemic incidents</option>
        </select>
      </label>

      <form class="search-form" onsubmit={submitSearch}>
        <input
          type="search"
          placeholder="Search title, ref, or reason…"
          bind:value={searchDraft}
          aria-label="Search graveyard"
        />
        <button type="submit" class="btn-ghost btn-sm">Search</button>
      </form>
    </div>
  </div>

  {#if !data}
    <p class="muted">Loading graveyard…</p>
  {:else if entries.length === 0}
    <p class="muted">No archived approaches match the current filter.</p>
  {:else}
    <ul class="graveyard-list">
      {#each entries as entry (`${entry.kind}:${entry.id}`)}
        <li class="graveyard-card">
          <button type="button" class="graveyard-row" onclick={() => inspectEntry(entry)}>
            <div class="graveyard-head">
              <div class="graveyard-title-row">
                <span class="badge">{entry.kind}</span>
                <span class="badge">{entry.status}</span>
                <span class="mono muted">{entry.ref}</span>
                <span class="graveyard-title">{entry.title}</span>
              </div>
              <span class="muted">{formatDate(entry.died_at)}</span>
            </div>
            <p class="graveyard-why">{entry.why}</p>
            {#if entry.superseded_by || entry.project}
              <div class="graveyard-meta muted">
                {#if entry.project}<span>project: {entry.project}</span>{/if}
                {#if entry.superseded_by}<span>superseded / resolved by: <code class="mono">{entry.superseded_by}</code></span>{/if}
              </div>
            {/if}
          </button>
        </li>
      {/each}
    </ul>

    <div class="pager">
      <span class="muted">Showing {startIdx}–{endIdx} of {total}</span>
      <div class="pager-actions">
        <button type="button" class="btn-ghost btn-sm" disabled={!hasPrev} onclick={() => onPageChange(Math.max(0, offset - limit))}>
          Previous
        </button>
        <button type="button" class="btn-ghost btn-sm" disabled={!hasNext} onclick={() => onPageChange(offset + limit)}>
          Next
        </button>
      </div>
    </div>
  {/if}
</section>

<IncidentCaseDrawer
  {client}
  incidentId={selectedIncidentId}
  onClose={() => (selectedIncidentId = null)}
  onAskSteward={(ctx) => {
    selectedIncidentId = null;
    onAskSteward(ctx);
  }}
/>

<InitiativeDrawer
  {client}
  slug={selectedInitiativeSlug}
  onClose={() => (selectedInitiativeSlug = null)}
  onAskSteward={(ctx) => {
    selectedInitiativeSlug = null;
    onAskSteward(ctx);
  }}
/>

<style>
  .search-form {
    display: flex;
    gap: 6px;
    align-items: center;
    flex-wrap: wrap;
    min-width: 0;
  }
  .graveyard-list {
    list-style: none;
    margin: 0;
    padding: 0;
    display: grid;
    gap: 10px;
    min-width: 0;
  }
  .graveyard-card {
    border: 1px solid var(--lung-border);
    border-radius: 6px;
    background: var(--lung-surface-muted);
    overflow: hidden;
  }
  .graveyard-row {
    width: 100%;
    display: grid;
    gap: 6px;
    padding: 12px 14px;
    background: transparent;
    color: var(--lung-text);
    border: 0;
    text-align: left;
    font: inherit;
    cursor: pointer;
  }
  .graveyard-row:hover {
    background: var(--lung-hover-tint);
  }
  .graveyard-head {
    display: flex;
    justify-content: space-between;
    align-items: center;
    flex-wrap: wrap;
    gap: 10px;
  }
  .graveyard-title-row {
    display: flex;
    align-items: center;
    flex-wrap: wrap;
    gap: 8px;
    min-width: 0;
  }
  .graveyard-title {
    font-weight: 600;
  }
  .graveyard-why {
    margin: 0;
    color: var(--lung-text-muted);
    font-size: 13px;
    line-height: 1.45;
  }
  .graveyard-meta {
    display: flex;
    flex-wrap: wrap;
    gap: 12px;
    font-size: 12px;
  }
</style>
