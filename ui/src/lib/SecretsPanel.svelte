<script lang="ts">
  import { onMount } from "svelte";
  import { GatewayClient, GatewayError, type VaultSecretMeta } from "./gateway";

  interface Props {
    client: GatewayClient;
  }

  let { client }: Props = $props();

  let loading = $state(true);
  let vaultAvailable = $state(true);
  let secrets = $state.raw<VaultSecretMeta[]>([]);
  let errorMsg = $state<string | null>(null);
  let successMsg = $state<string | null>(null);

  let formOpen = $state(false);
  let secretName = $state("");
  let secretValue = $state("");
  let secretDesc = $state("");
  let isRotate = $state(false);
  let saving = $state(false);

  let confirmDeleteName = $state<string | null>(null);
  let deletingName = $state<string | null>(null);

  async function load() {
    loading = true;
    errorMsg = null;
    try {
      const res = await client.listSecrets();
      vaultAvailable = res.vault_available;
      secrets = res.secrets;
    } catch (err) {
      errorMsg = err instanceof GatewayError ? `${err.code}: ${err.message}` : String(err);
    } finally {
      loading = false;
    }
  }

  function openCreate() {
    isRotate = false;
    secretName = "";
    secretValue = "";
    secretDesc = "";
    errorMsg = null;
    successMsg = null;
    formOpen = true;
  }

  function openRotate(s: VaultSecretMeta) {
    isRotate = true;
    secretName = s.name;
    secretValue = "";
    secretDesc = s.description;
    errorMsg = null;
    successMsg = null;
    formOpen = true;
  }

  async function handleSave(e: Event) {
    e.preventDefault();
    if (!secretName.trim() || !secretValue) return;
    saving = true;
    errorMsg = null;
    successMsg = null;
    try {
      const res = await client.depositSecret({
        secret_name: secretName.trim(),
        secret_value: secretValue,
        description: secretDesc.trim() || undefined,
      });
      secretValue = "";
      formOpen = false;
      successMsg = `${isRotate ? "Rotated" : "Stored"} ${res.secret_name} (write-only).`;
      await load();
    } catch (err) {
      errorMsg = err instanceof GatewayError ? `${err.code}: ${err.message}` : String(err);
    } finally {
      saving = false;
    }
  }

  async function handleDelete(name: string) {
    deletingName = name;
    errorMsg = null;
    successMsg = null;
    try {
      await client.deleteSecret(name);
      confirmDeleteName = null;
      secrets = secrets.filter((s) => s.name !== name);
      successMsg = `Deleted ${name}.`;
    } catch (err) {
      errorMsg = err instanceof GatewayError ? `${err.code}: ${err.message}` : String(err);
    } finally {
      deletingName = null;
    }
  }

  onMount(() => {
    void load();
  });
</script>

<section class="secrets-panel">
  <div class="secrets-head">
    <div>
      <h2 class="secrets-title">Vault secrets</h2>
      <p class="secrets-sub">
        Write-only encrypted credentials. Values are never revealed after saving; saving an existing
        name rotates it in place.
      </p>
    </div>
    <button type="button" class="btn-primary btn-sm" onclick={openCreate} disabled={!vaultAvailable}>
      + Add secret
    </button>
  </div>

  {#if errorMsg}
    <div class="banner-error" role="alert">{errorMsg}</div>
  {/if}
  {#if successMsg}
    <div class="banner-ok" role="status">{successMsg}</div>
  {/if}

  {#if formOpen}
    <form class="secret-editor" onsubmit={handleSave}>
      <div class="editor-head">
        <strong>{isRotate ? `Rotate secret: ${secretName}` : "Add write-only secret"}</strong>
        <button type="button" class="btn-ghost btn-sm" onclick={() => (formOpen = false)} disabled={saving}>
          Cancel
        </button>
      </div>
      <label class="field">
        <span class="field-label">Secret name</span>
        <input
          type="text"
          class="mono"
          placeholder="e.g. AGRESOURCE_MCP_API_KEY"
          bind:value={secretName}
          readonly={isRotate}
          required
          disabled={saving}
        />
      </label>
      <label class="field">
        <span class="field-label">New value (write-only, never shown again)</span>
        <input
          type="password"
          autocomplete="off"
          placeholder="Paste secret value…"
          bind:value={secretValue}
          required
          disabled={saving}
        />
      </label>
      <label class="field">
        <span class="field-label">Description (optional)</span>
        <input
          type="text"
          placeholder="What uses this key"
          bind:value={secretDesc}
          disabled={saving}
        />
      </label>
      <div class="editor-actions">
        <button type="submit" class="btn-primary btn-sm" disabled={saving || !secretName.trim() || !secretValue}>
          {saving ? "Saving…" : isRotate ? "Rotate secret" : "Save secret"}
        </button>
      </div>
    </form>
  {/if}

  {#if loading}
    <p class="secrets-muted">Loading secrets…</p>
  {:else if !vaultAvailable}
    <p class="secrets-muted">Vault storage is not enabled on this database.</p>
  {:else if secrets.length === 0}
    <p class="secrets-muted">No secrets stored yet.</p>
  {:else}
    <div class="secrets-table-wrap">
      <table class="secrets-table">
        <thead>
          <tr>
            <th>Name</th>
            <th>Description</th>
            <th>Updated</th>
            <th class="col-actions">Actions</th>
          </tr>
        </thead>
        <tbody>
          {#each secrets as s (s.id)}
            <tr>
              <td class="mono">{s.name}</td>
              <td class="secrets-muted">{s.description || "—"}</td>
              <td class="mono secrets-muted">
                {s.updated_at ? new Date(s.updated_at).toLocaleString() : "—"}
              </td>
              <td class="col-actions">
                {#if confirmDeleteName === s.name}
                  <span class="action-group">
                    <button
                      type="button"
                      class="btn-ghost btn-sm btn-danger"
                      onclick={() => handleDelete(s.name)}
                      disabled={deletingName === s.name}
                    >{deletingName === s.name ? "Deleting…" : "Confirm delete"}</button>
                    <button
                      type="button"
                      class="btn-ghost btn-sm"
                      onclick={() => (confirmDeleteName = null)}
                      disabled={deletingName === s.name}
                    >Cancel</button>
                  </span>
                {:else}
                  <span class="action-group">
                    <button type="button" class="btn-ghost btn-sm" onclick={() => openRotate(s)}>
                      Rotate
                    </button>
                    <button
                      type="button"
                      class="btn-ghost btn-sm btn-danger"
                      onclick={() => (confirmDeleteName = s.name)}
                    >Delete</button>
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

<style>
  .secrets-panel {
    display: grid;
    gap: 12px;
    padding: 16px;
    border: 1px solid var(--lung-border);
    border-radius: var(--lung-radius-md);
    background: var(--lung-surface);
  }
  .secrets-head {
    display: flex;
    flex-wrap: wrap;
    justify-content: space-between;
    align-items: flex-start;
    gap: 12px;
  }
  .secrets-title {
    margin: 0;
    font-size: 15px;
    font-weight: 600;
    color: var(--lung-text);
  }
  .secrets-sub {
    margin: 4px 0 0;
    font-size: 12px;
    color: var(--lung-text-muted);
  }
  .secrets-muted {
    margin: 0;
    font-size: 12px;
    color: var(--lung-text-muted);
  }
  .banner-ok {
    padding: 8px 10px;
    border-radius: var(--lung-radius-sm);
    border: 1px solid var(--lung-status-ok);
    background: var(--lung-status-ok-bg);
    color: var(--lung-text);
    font-size: 12px;
  }
  .secret-editor {
    display: grid;
    gap: 10px;
    padding: 12px;
    border: 1px dashed var(--lung-border-strong);
    border-radius: var(--lung-radius-sm);
    background: var(--lung-bg);
  }
  .editor-head {
    display: flex;
    justify-content: space-between;
    align-items: center;
    gap: 8px;
    font-size: 13px;
  }
  .field {
    display: grid;
    gap: 4px;
  }
  .field-label {
    font-size: 12px;
    color: var(--lung-text-muted);
  }
  .field input {
    width: 100%;
    padding: 7px 9px;
    font-size: 13px;
    border: 1px solid var(--lung-border);
    border-radius: var(--lung-radius-sm);
    background: var(--lung-surface);
    color: var(--lung-text);
  }
  .editor-actions {
    display: flex;
    justify-content: flex-end;
  }
  .secrets-table-wrap {
    overflow-x: auto;
  }
  .secrets-table {
    width: 100%;
    border-collapse: collapse;
    font-size: 12px;
  }
  .secrets-table th,
  .secrets-table td {
    text-align: left;
    padding: 8px 10px;
    border-bottom: 1px solid var(--lung-border);
  }
  .secrets-table th {
    color: var(--lung-text-muted);
    font-weight: 500;
  }
  .col-actions {
    text-align: right;
    white-space: nowrap;
  }
  .action-group {
    display: inline-flex;
    gap: 6px;
    justify-content: flex-end;
  }
  .btn-danger {
    color: var(--lung-status-err);
  }
</style>
