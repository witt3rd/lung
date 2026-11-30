<script lang="ts">
  import { GatewayClient, type ChatSessionRow } from "./gateway";
  import StewardChat from "./StewardChat.svelte";

  let {
    client,
    open = false,
    sessions,
    scopes,
    activeScope,
    seedContext = null,
    scopeLabel = "Root Portfolio",
    onClose,
    onSessionsRefresh,
  }: {
    client: GatewayClient;
    open: boolean;
    sessions: ChatSessionRow[] | null;
    scopes: Array<{ slug: string; label: string }>;
    activeScope: string;
    seedContext?: { id: number; project?: string | null; prompt: string; label?: string } | null;
    scopeLabel?: string;
    onClose: () => void;
    onSessionsRefresh: () => Promise<void>;
  } = $props();
</script>

{#if open}
  <div class="drawer-backdrop" role="dialog" aria-modal="true" aria-label="Contextual Steward Chat">
    <div class="steward-drawer">
      <div class="panel-head">
        <div>
          <div class="badge-row">
            <span class="badge insight">Steward</span>
            <span class="badge mono">{scopeLabel}</span>
          </div>
          <h3>Contextual Steward Chat</h3>
        </div>
        <button type="button" class="btn-ghost btn-sm close-btn" onclick={onClose} aria-label="Close">Close</button>
      </div>

      <StewardChat
        {client}
        {sessions}
        {scopes}
        {activeScope}
        {seedContext}
        {onSessionsRefresh}
      />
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
    z-index: 50;
  }
  .steward-drawer {
    width: min(820px, 100%);
    height: 100%;
    overflow-y: auto;
    background: var(--lung-surface);
    border-left: 1px solid var(--lung-border);
    padding: 20px;
    display: grid;
    align-content: start;
    gap: 16px;
  }
  .steward-drawer h3 {
    margin: 6px 0 0;
    font-size: 16px;
    color: var(--lung-text);
  }
  .badge-row {
    display: flex;
    flex-wrap: wrap;
    gap: 6px;
    align-items: center;
  }
</style>
