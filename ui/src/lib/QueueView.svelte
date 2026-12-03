<script lang="ts">
  import { formatDuration, formatPicoUsd, type FleetData, type QueueRow } from "./gateway";
  import Markdown from "./Markdown.svelte";
  import { fullTaskTitle, shortTaskTitle, taskPromptBody } from "./taskTitle";

  let {
    data,
    statusFilter,
    searchQuery,
    offset,
    limit,
    cancellingId,
    onFilterChange,
    onPageChange,
    onCancel,
  }: {
    data: FleetData | null;
    statusFilter: string;
    searchQuery: string;
    offset: number;
    limit: number;
    cancellingId: string | null;
    onFilterChange: (status: string, q: string) => void;
    onPageChange: (nextOffset: number) => void;
    onCancel: (id: string) => Promise<void>;
  } = $props();

  let selectedItem = $state<QueueRow | null>(null);
  let confirmCancel = $state(false);
  let searchDraft = $state("");

  $effect(() => {
    searchDraft = searchQuery;
  });

  const rows = $derived(data?.items.map((entry) => entry.row) ?? []);
  const total = $derived(data?.total ?? 0);
  const startIdx = $derived(total === 0 ? 0 : offset + 1);
  const endIdx = $derived(Math.min(offset + rows.length, total));
  const hasPrev = $derived(offset > 0);
  const hasNext = $derived(offset + limit < total);

  function stateLabel(state: QueueRow["state"]): string {
    if (state === "ready" || state === "held") return "pending";
    if (state === "blocked") return "stuck";
    if (state === "landed") return "finished";
    return state;
  }

  function stateBadgeClass(state: QueueRow["state"]): string {
    if (state === "claimed") return "running";
    if (state === "blocked") return "blocked";
    if (state === "landed") return "ready";
    if (state === "held") return "warn";
    return "";
  }

  function isCancellable(state: QueueRow["state"]): boolean {
    return state === "ready" || state === "held" || state === "claimed";
  }

  function selectRow(row: QueueRow) {
    selectedItem = row;
    confirmCancel = false;
  }

  function submitSearch(event: SubmitEvent) {
    event.preventDefault();
    onFilterChange(statusFilter, searchDraft.trim());
  }

  async function confirmCancelSelected() {
    if (!selectedItem) return;
    await onCancel(selectedItem.id);
    confirmCancel = false;
    selectedItem = null;
  }
</script>

<section class="panel">
  <div class="panel-head">
    <div>
      <h2>Queue &amp; Outcomes</h2>
      <p class="muted">Click any task row to inspect details or cancel active work.</p>
    </div>
    <div class="filters">
      <label class="filter-field">
        <span class="muted">Status</span>
        <select
          value={statusFilter}
          onchange={(e) => onFilterChange((e.currentTarget as HTMLSelectElement).value, searchDraft.trim())}
        >
          <option value="">All statuses</option>
          <option value="claimed">Claimed</option>
          <option value="ready">Pending (ready)</option>
          <option value="held">Pending (held)</option>
          <option value="blocked">Stuck (blocked)</option>
          <option value="landed">Finished (landed)</option>
        </select>
      </label>

      <form class="search-form" onsubmit={submitSearch}>
        <input
          type="search"
          placeholder="Search id, title, project…"
          bind:value={searchDraft}
          aria-label="Search queue tasks"
        />
        <button type="submit" class="btn-ghost btn-sm">Search</button>
      </form>
    </div>
  </div>

  {#if !data}
    <p class="muted">Loading queue…</p>
  {:else if rows.length === 0}
    <p class="muted">No tasks match the current filter.</p>
  {:else}
    <div class="table-wrap">
      <table>
      <thead>
        <tr>
          <th>Task</th>
          <th>Project</th>
          <th>Status</th>
          <th>Class</th>
          <th>Duration</th>
          <th>Spend</th>
        </tr>
      </thead>
      <tbody>
        {#each rows as row (row.id)}
          <tr class="clickable-row" onclick={() => selectRow(row)}>
            <td>
              <div class="row-title">{shortTaskTitle(row.title, 100)}</div>
              <div class="muted mono">{row.id}</div>
            </td>
            <td class="mono">{row.project}</td>
            <td>
              <span class="badge {stateBadgeClass(row.state)}">
                {stateLabel(row.state)}
              </span>
            </td>
            <td class="mono">{row.class}</td>
            <td>{formatDuration(row.wall_seconds)}</td>
            <td class="mono">{formatPicoUsd(row.spent_pico)}</td>
          </tr>
        {/each}
      </tbody>
      </table>
    </div>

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

{#if selectedItem}
  <div class="drawer-backdrop" role="dialog" aria-modal="true" aria-label="Task details">
    <div class="drawer">
      <div class="panel-head">
        <div>
          <h3>{fullTaskTitle(selectedItem.title) || selectedItem.slug}</h3>
          <div class="muted mono">{selectedItem.id}</div>
        </div>
        <button type="button" class="btn-ghost btn-sm close-btn" onclick={() => (selectedItem = null)} aria-label="Close">Close</button>
      </div>

      {#if taskPromptBody(selectedItem.prompt, selectedItem.title)}
        <details class="brief-details">
          <summary class="brief-summary">Task prompt</summary>
          <div class="brief-body">
            <Markdown text={taskPromptBody(selectedItem.prompt, selectedItem.title)} />
          </div>
        </details>
      {/if}

      <dl class="detail-kv">
        <dt>Title</dt>
        <dd>{fullTaskTitle(selectedItem.title) || "—"}</dd>
        <dt>Status</dt>
        <dd><span class="badge {stateBadgeClass(selectedItem.state)}">{selectedItem.state} ({stateLabel(selectedItem.state)})</span></dd>
        <dt>Project</dt>
        <dd class="mono">{selectedItem.project}</dd>
        <dt>Class</dt>
        <dd class="mono">{selectedItem.class}</dd>
        <dt>Priority</dt>
        <dd>p{selectedItem.priority}</dd>
        <dt>Holder</dt>
        <dd class="mono">{selectedItem.holder ?? "—"}</dd>
        <dt>Block reason</dt>
        <dd>{selectedItem.block_kind ?? "—"}</dd>
        <dt>Dependencies</dt>
        <dd class="mono">{selectedItem.deps.length > 0 ? selectedItem.deps.join(", ") : "—"}</dd>
        <dt>Wall time</dt>
        <dd>{formatDuration(selectedItem.wall_seconds)}</dd>
        <dt>Spend</dt>
        <dd class="mono">{formatPicoUsd(selectedItem.spent_pico)}</dd>
        <dt>Landed commit</dt>
        <dd class="mono">{selectedItem.landed_sha ?? "—"}</dd>
      </dl>

      {#if isCancellable(selectedItem.state)}
        <div class="drawer-actions">
          {#if confirmCancel}
            <span class="confirm-row">
              <span class="muted">Cancel this task?</span>
              <button
                type="button"
                class="btn-danger btn-sm"
                onclick={confirmCancelSelected}
                disabled={cancellingId === selectedItem.id}
              >
                {cancellingId === selectedItem.id ? "Cancelling…" : "Confirm cancel"}
              </button>
              <button
                type="button"
                class="btn-ghost btn-sm"
                onclick={() => (confirmCancel = false)}
                disabled={cancellingId === selectedItem.id}
              >
                Keep
              </button>
            </span>
          {:else}
            <button type="button" class="btn-danger btn-sm" onclick={() => (confirmCancel = true)}>
              Cancel task
            </button>
          {/if}
        </div>
      {/if}
    </div>
  </div>
{/if}

<style>
  .row-title {
    font-weight: 500;
  }
  .clickable-row {
    cursor: pointer;
  }
  .clickable-row:hover td {
    background: var(--lung-hover-tint);
  }
  .search-form {
    display: flex;
    gap: 6px;
    align-items: center;
    flex-wrap: wrap;
    min-width: 0;
  }
  .drawer-backdrop {
    position: fixed;
    inset: 0;
    background: var(--lung-backdrop);
    display: flex;
    justify-content: flex-end;
    z-index: 40;
  }
  .drawer {
    width: min(480px, 100%);
    height: 100%;
    overflow-y: auto;
    background: var(--lung-surface);
    border-left: 1px solid var(--lung-border);
    padding: 22px;
    display: grid;
    align-content: start;
    gap: 18px;
  }
  .drawer h3 {
    margin: 0 0 4px;
    font-size: 16px;
    color: var(--lung-text);
  }
  .detail-kv {
    display: grid;
    grid-template-columns: 120px 1fr;
    gap: 10px 12px;
    margin: 0;
    font-size: 13px;
    min-width: 0;
  }
  .detail-kv dt {
    color: var(--lung-text-muted);
  }
  .detail-kv dd {
    margin: 0;
    min-width: 0;
    overflow-wrap: break-word;
    word-break: normal;
  }
  .brief-details {
    background: var(--lung-surface-muted);
    border: 1px solid var(--lung-border);
    border-radius: 6px;
    padding: 8px 12px;
  }
  .brief-summary {
    cursor: pointer;
    font-size: 12px;
    font-weight: 600;
    color: var(--lung-text-muted);
    user-select: none;
  }
  .brief-details[open] .brief-summary {
    color: var(--lung-text);
    margin-bottom: 10px;
  }
  .brief-body {
    font-size: 13px;
    overflow-wrap: break-word;
    word-break: normal;
  }
  .drawer-actions {
    padding-top: 12px;
    border-top: 1px solid var(--lung-border);
    display: flex;
    justify-content: flex-end;
  }
</style>
