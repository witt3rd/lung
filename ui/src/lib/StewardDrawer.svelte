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
  <div class="drawer-backdrop" role="dialog" aria-modal="true" aria-label="Contextual Steward Drawer">
    <div class="steward-drawer">
      <div class="panel-head">
        <div>
          <div class="badge-row">
            <span class="badge insight">Steward</span>
            <span class="badge mono">{scopeLabel}</span>
          </div>
          <h3>Contextual Steward Chat</h3>
        </div>
        <div class="drawer-head-actions">
          <button type="button" class="btn-ghost btn-sm close-btn" onclick={onClose} aria-label="Close">Close</button>
        </div>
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
    background: var(--backdrop);
    display: flex;
    justify-content: flex-end;
    z-index: 60;
  }
  .steward-drawer {
    width: min(640px, 100vw);
    height: 100%;
    background: var(--bg-panel);
    border-left: 1px solid var(--border);
    padding: 1rem 1.25rem;
    display: flex;
    flex-direction: column;
    gap: 0.75rem;
    overflow: hidden;
  }
  .drawer-head-actions {
    display: flex;
    align-items: center;
    gap: 0.5rem;
  }
</style>
