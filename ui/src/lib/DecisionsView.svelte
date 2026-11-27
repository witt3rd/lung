<script lang="ts">
  import type { DecisionsLogData } from "./gateway";
  import Markdown from "./Markdown.svelte";

  let {
    data,
    statusFilter,
    searchQuery,
    offset,
    limit,
    onFilterChange,
    onPageChange,
  }: {
    data: DecisionsLogData | null;
    statusFilter: string;
    searchQuery: string;
    offset: number;
    limit: number;
    onFilterChange: (status: string, q: string) => void;
    onPageChange: (nextOffset: number) => void;
  } = $props();

  let expandedId = $state<string | null>(null);
  let searchDraft = $state("");

  $effect(() => {
    searchDraft = searchQuery;
  });

  const items = $derived(data?.items ?? []);
  const total = $derived(data?.total ?? 0);
  const startIdx = $derived(total === 0 ? 0 : offset + 1);
  const endIdx = $derived(Math.min(offset + items.length, total));
  const hasPrev = $derived(offset > 0);
  const hasNext = $derived(offset + limit < total);

  function toggleRow(id: string) {
    expandedId = expandedId === id ? null : id;
  }

  function submitSearch(event: SubmitEvent) {
    event.preventDefault();
    onFilterChange(statusFilter, searchDraft.trim());
  }
</script>

<section class="panel">
  <div class="panel-head">
    <div>
      <h2>Decisions</h2>
      <p class="muted">Click any decision to expand its full context, decision, and consequences.</p>
    </div>
    <div class="filters">
      <label class="filter-field">
        <span class="muted">Status</span>
        <select
          value={statusFilter}
          onchange={(e) => onFilterChange((e.currentTarget as HTMLSelectElement).value, searchDraft.trim())}
        >
          <option value="">All statuses</option>
          <option value="accepted">Accepted</option>
          <option value="proposed">Proposed</option>
          <option value="superseded">Superseded</option>
          <option value="retired">Retired</option>
        </select>
      </label>

      <form class="search-form" onsubmit={submitSearch}>
        <input
          type="search"
          placeholder="Search number, title, area…"
          bind:value={searchDraft}
          aria-label="Search decisions"
        />
        <button type="submit" class="btn-ghost btn-sm">Search</button>
      </form>
    </div>
  </div>

  {#if !data}
    <p class="muted">Loading decisions…</p>
  {:else if items.length === 0}
    <p class="muted">No decisions match the current filter.</p>
  {:else}
    <ul class="decision-list">
      {#each items as d (d.decision_id)}
        <li class="decision-item">
          <button
            type="button"
            class="decision-summary"
            aria-expanded={expandedId === d.decision_id}
            onclick={() => toggleRow(d.decision_id)}
          >
            <span class="decision-main">
              <span class="badge" class:ready={d.status === "accepted"} class:warn={d.status === "proposed"}>
                #{String(d.decision_number).padStart(4, "0")}
              </span>
              <span class="decision-title">{d.title}</span>
            </span>
            <span class="decision-meta">
              {#if d.areas.length > 0}
                <span class="muted mono">{d.areas.join(", ")}</span>
              {/if}
              <span class="badge">{d.status}</span>
            </span>
          </button>

          {#if expandedId === d.decision_id}
            <div class="decision-body">
              <div class="decision-facts muted">
                <span>Scope: <code class="mono">{d.scope_type}/{d.scope_id}</code></span>
                {#if d.decided_at}
                  <span>Decided: {d.decided_at}</span>
                {/if}
                {#if d.decided_by}
                  <span>By: <code class="mono">{d.decided_by}</code></span>
                {/if}
              </div>

              {#if d.sections.context}
                <div class="doc-section">
                  <h4>Context</h4>
                  <Markdown text={d.sections.context} />
                </div>
              {/if}
              {#if d.sections.decision}
                <div class="doc-section">
                  <h4>Decision</h4>
                  <Markdown text={d.sections.decision} />
                </div>
              {/if}
              {#if d.sections.consequences}
                <div class="doc-section">
                  <h4>Consequences</h4>
                  <Markdown text={d.sections.consequences} />
                </div>
              {/if}
              {#if d.sections.alternatives_considered}
                <div class="doc-section">
                  <h4>Alternatives considered</h4>
                  <Markdown text={d.sections.alternatives_considered} />
                </div>
              {/if}
              {#if d.sections.open_questions}
                <div class="doc-section">
                  <h4>Open questions</h4>
                  <Markdown text={d.sections.open_questions} />
                </div>
              {/if}
              {#if d.design_doc_refs.length > 0}
                <div class="doc-section">
                  <h4>Design docs</h4>
                  <p class="mono muted">{d.design_doc_refs.join(", ")}</p>
                </div>
              {/if}
            </div>
          {/if}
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

<style>
  .search-form {
    display: flex;
    gap: 6px;
    align-items: center;
    flex-wrap: wrap;
    min-width: 0;
  }
  .decision-list {
    list-style: none;
    margin: 0;
    padding: 0;
    display: grid;
    gap: 8px;
    min-width: 0;
  }
  .decision-item {
    border: 1px solid var(--lung-border);
    border-radius: 6px;
    background: var(--lung-surface-muted);
    overflow: hidden;
    min-width: 0;
  }
  .decision-summary {
    width: 100%;
    display: flex;
    justify-content: space-between;
    align-items: center;
    flex-wrap: wrap;
    gap: 12px;
    padding: 12px 14px;
    background: transparent;
    color: var(--lung-text);
    border: 0;
    text-align: left;
    cursor: pointer;
    font-weight: 500;
    min-width: 0;
    overflow-wrap: break-word;
    word-break: normal;
  }
  .decision-summary:hover {
    background: rgba(91, 156, 246, 0.06);
  }
  .decision-main {
    display: flex;
    align-items: center;
    flex-wrap: wrap;
    gap: 10px;
    min-width: 0;
    flex: 1 1 240px;
  }
  .decision-title {
    min-width: 0;
    overflow-wrap: break-word;
    word-break: normal;
  }
  .decision-meta {
    display: flex;
    align-items: center;
    flex-wrap: wrap;
    gap: 8px;
    min-width: 0;
  }
  .decision-body {
    border-top: 1px solid var(--lung-border);
    background: var(--lung-bg);
    padding: 14px 16px;
    display: grid;
    gap: 12px;
    min-width: 0;
    overflow-wrap: break-word;
    word-break: normal;
  }
  .decision-facts {
    display: flex;
    flex-wrap: wrap;
    gap: 14px;
    font-size: 12px;
  }
  .doc-section h4 {
    margin: 0 0 4px;
    font-size: 12px;
    text-transform: uppercase;
    letter-spacing: 0.04em;
    color: var(--lung-text-muted);
  }
  .doc-section p {
    margin: 0;
    white-space: pre-wrap;
    overflow-wrap: break-word;
    word-break: normal;
    line-height: 1.5;
  }
</style>
