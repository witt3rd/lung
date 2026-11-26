<script lang="ts">
  let {
    title,
    summary,
    project = null,
    intent = null,
    doneWhen = null,
    status = "pending",
    busy = false,
    onApprove,
    onReject,
  }: {
    title: string;
    summary: string;
    project?: string | null;
    intent?: string | null;
    doneWhen?: string | null;
    status?: "pending" | "approved" | "rejected";
    busy?: boolean;
    onApprove?: () => void;
    onReject?: () => void;
  } = $props();
</script>

<section class="ae-confirm" aria-label={title}>
  <div class="ae-confirm-head">
    <strong class="ae-confirm-title">{title}</strong>
    <span class="ae-confirm-badge ae-confirm-{status}">{status}</span>
  </div>

  <p class="ae-confirm-summary">{summary}</p>

  {#if project || intent || doneWhen}
    <dl class="ae-confirm-meta">
      {#if project}
        <div><dt>Project</dt><dd><code>{project}</code></dd></div>
      {/if}
      {#if intent}
        <div><dt>Intent</dt><dd>{intent}</dd></div>
      {/if}
      {#if doneWhen}
        <div><dt>Done when</dt><dd>{doneWhen}</dd></div>
      {/if}
    </dl>
  {/if}

  {#if status === "pending" && (onApprove || onReject)}
    <div class="ae-confirm-actions">
      {#if onReject}
        <button type="button" class="btn-ghost btn-sm" onclick={onReject} disabled={busy}>
          Dismiss
        </button>
      {/if}
      {#if onApprove}
        <button type="button" class="btn-sm" onclick={onApprove} disabled={busy}>
          {busy ? "Submitting…" : "Approve"}
        </button>
      {/if}
    </div>
  {/if}
</section>

<style>
  .ae-confirm {
    border: 1px solid var(--ui-status-warn, var(--lung-status-warn));
    background: var(--ui-surface-muted, var(--lung-surface-muted));
    border-radius: var(--ui-radius, var(--lung-radius));
    padding: 12px 14px;
    display: grid;
    gap: 10px;
    min-width: 0;
    overflow-wrap: break-word;
    word-break: normal;
  }
  .ae-confirm-head {
    display: flex;
    justify-content: space-between;
    align-items: center;
    flex-wrap: wrap;
    gap: 8px;
    min-width: 0;
  }
  .ae-confirm-title {
    font-size: 13px;
  }
  .ae-confirm-badge {
    padding: 1px 8px;
    border-radius: 999px;
    font-size: 11px;
    font-weight: 600;
    border: 1px solid var(--ui-border, var(--lung-border));
    white-space: nowrap;
  }
  .ae-confirm-pending {
    color: var(--ui-status-warn, var(--lung-status-warn));
    border-color: var(--ui-status-warn, var(--lung-status-warn));
  }
  .ae-confirm-approved {
    color: var(--ui-status-ok, var(--lung-status-ok));
    border-color: var(--ui-status-ok, var(--lung-status-ok));
  }
  .ae-confirm-rejected {
    color: var(--ui-text-muted, var(--lung-text-muted));
  }
  .ae-confirm-summary {
    margin: 0;
    font-size: 13px;
    white-space: pre-wrap;
    overflow-wrap: break-word;
    word-break: normal;
  }
  .ae-confirm-meta {
    margin: 0;
    display: grid;
    gap: 6px;
    font-size: 12px;
  }
  .ae-confirm-meta div {
    display: flex;
    gap: 8px;
  }
  .ae-confirm-meta dt {
    color: var(--ui-text-muted, var(--lung-text-muted));
    min-width: 78px;
  }
  .ae-confirm-meta dd {
    margin: 0;
    overflow-wrap: break-word;
    word-break: normal;
  }
  .ae-confirm-actions {
    display: flex;
    justify-content: flex-end;
    gap: 8px;
  }
</style>
