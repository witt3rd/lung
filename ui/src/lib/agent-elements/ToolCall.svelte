<script lang="ts">
  let {
    tool,
    input = "",
    status = "pending",
    output = null,
    size = null,
    pointer = null,
    defaultOpen = false,
  }: {
    tool: string;
    input?: string;
    status?: "pending" | "ok" | "error";
    output?: string | null;
    size?: number | null;
    pointer?: string | null;
    defaultOpen?: boolean;
  } = $props();

  let open = $state(defaultOpen);

  const statusLabel = $derived(
    status === "ok" ? "ok" : status === "error" ? "error" : "running",
  );
</script>

<div class="ae-tool">
  <button
    type="button"
    class="ae-tool-head"
    aria-expanded={open}
    onclick={() => (open = !open)}
  >
    <span class="ae-tool-title">
      <span class="ae-chevron">{open ? "▾" : "▸"}</span>
      <code class="ae-tool-name">{tool}</code>
    </span>
    <span class="ae-status ae-status-{status}">{statusLabel}</span>
  </button>

  {#if open}
    <div class="ae-tool-body">
      {#if input}
        <div class="ae-tool-section">
          <div class="ae-tool-label">Input</div>
          <pre class="ae-tool-pre">{input}</pre>
        </div>
      {/if}
      {#if output !== null && output !== undefined}
        <div class="ae-tool-section">
          <div class="ae-tool-label">
            <span>{status === "error" ? "Error" : "Output"}</span>
            {#if size !== null && size !== undefined}
              <span class="ae-muted">({size} bytes)</span>
            {/if}
          </div>
          <pre class="ae-tool-pre">{output}</pre>
        </div>
      {/if}
      {#if pointer}
        <div class="ae-tool-pointer">
          Handle: <code>{pointer}</code>
        </div>
      {/if}
    </div>
  {/if}
</div>

<style>
  .ae-tool {
    border: 1px solid var(--ui-border, var(--lung-border));
    border-radius: 6px;
    background: var(--ui-bg, var(--lung-bg));
    overflow: hidden;
    min-width: 0;
  }
  .ae-tool-head {
    width: 100%;
    display: flex;
    justify-content: space-between;
    align-items: center;
    gap: 8px;
    padding: 7px 10px;
    background: transparent;
    color: var(--ui-text, var(--lung-text));
    border: 0;
    border-radius: 0;
    font-size: 12px;
    text-align: left;
  }
  .ae-tool-title {
    display: inline-flex;
    align-items: center;
    gap: 6px;
    min-width: 0;
  }
  .ae-chevron {
    font-size: 10px;
    color: var(--ui-text-muted, var(--lung-text-muted));
  }
  .ae-tool-name {
    font-family: var(--ui-font-mono, var(--lung-font-mono));
    font-size: 12px;
  }
  .ae-status {
    padding: 1px 8px;
    border-radius: 999px;
    font-size: 11px;
    font-weight: 600;
    border: 1px solid var(--ui-border, var(--lung-border));
  }
  .ae-status-ok {
    color: var(--ui-status-ok, var(--lung-status-ok));
    border-color: var(--ui-status-ok, var(--lung-status-ok));
  }
  .ae-status-error {
    color: var(--ui-status-blocked, var(--lung-status-blocked));
    border-color: var(--ui-status-blocked, var(--lung-status-blocked));
  }
  .ae-status-pending {
    color: var(--ui-status-running, var(--lung-status-running));
    border-color: var(--ui-status-running, var(--lung-status-running));
  }
  .ae-tool-body {
    padding: 8px 10px 10px;
    border-top: 1px solid var(--ui-border, var(--lung-border));
    display: grid;
    gap: 8px;
    min-width: 0;
    overflow-wrap: anywhere;
    word-break: break-word;
  }
  .ae-tool-section {
    display: grid;
    gap: 4px;
    min-width: 0;
  }
  .ae-tool-label {
    display: flex;
    gap: 6px;
    font-size: 11px;
    font-weight: 600;
    text-transform: uppercase;
    letter-spacing: 0.04em;
    color: var(--ui-text-muted, var(--lung-text-muted));
  }
  .ae-tool-pre {
    margin: 0;
    padding: 8px;
    background: var(--ui-surface, var(--lung-surface));
    border: 1px solid var(--ui-border, var(--lung-border));
    border-radius: 4px;
    white-space: pre-wrap;
    overflow-wrap: anywhere;
    font-family: var(--ui-font-mono, var(--lung-font-mono));
    font-size: 12px;
    max-height: 220px;
    overflow-y: auto;
  }
  .ae-tool-pointer {
    font-size: 12px;
    color: var(--ui-text-muted, var(--lung-text-muted));
  }
  .ae-muted {
    text-transform: none;
    letter-spacing: 0;
    font-weight: 400;
  }
</style>
