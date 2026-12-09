<script lang="ts">
  import {
    GatewayClient,
    GatewayError,
    type AuthPrincipalRow,
    type PrincipalKind,
    type PrincipalStatus,
    type ScopedRoleName,
    type UsersViewData,
  } from "./gateway";

  let {
    client,
    data,
    onRefresh,
  }: {
    client: GatewayClient;
    data: UsersViewData | null;
    onRefresh: () => Promise<void>;
  } = $props();

  const ROLES: ScopedRoleName[] = ["viewer", "operator", "admin", "owner"];
  const KINDS: PrincipalKind[] = ["human", "agent", "service"];

  let inviteName = $state("");
  let inviteEmail = $state("");
  let inviteKind = $state<PrincipalKind>("human");
  let inviteScopeId = $state("");
  let inviteRole = $state<ScopedRoleName>("viewer");
  let busy = $state(false);
  let formError = $state<string | null>(null);
  let formNotice = $state<string | null>(null);

  let roleDraftByPrincipal = $state<Record<string, { scope_id: string; role: ScopedRoleName }>>({});
  let confirmRevokeId = $state<string | null>(null);
  let tgDraftByPrincipal = $state<Record<string, string>>({});
  let phoneDraftByPrincipal = $state<Record<string, string>>({});
  let pinDraftByPrincipal = $state<Record<string, string>>({});

  const E164_RE = /^\+[1-9][0-9]{6,14}$/;
  const VOICE_PIN_RE = /^[0-9]{4,12}$/;

  async function handleLinkTelegram(p: AuthPrincipalRow) {
    const extId = (tgDraftByPrincipal[p.principal_id] ?? "").trim();
    if (!extId) {
      formError = "Enter a Telegram User ID (run /whoami in Telegram to get it).";
      return;
    }
    formError = null;
    formNotice = null;
    busy = true;
    try {
      await client.linkChannel({
        principal_id: p.principal_id,
        channel_kind: "telegram",
        external_user_id: extId,
        external_chat_id: extId,
        display_handle: p.display_name,
      });
      tgDraftByPrincipal = { ...tgDraftByPrincipal, [p.principal_id]: "" };
      formNotice = `Linked Telegram ID ${extId} to ${p.display_name}.`;
      await onRefresh();
    } catch (err) {
      formError = err instanceof GatewayError ? `${err.code}: ${err.message}` : String(err);
    } finally {
      busy = false;
    }
  }

  async function handleLinkPhone(p: AuthPrincipalRow) {
    const rawPhone = (phoneDraftByPrincipal[p.principal_id] ?? "").trim();
    const normalized = rawPhone.replace(/[\s\-().]+/g, "");
    if (!E164_RE.test(normalized)) {
      formError = "Enter a valid E.164 phone number (e.g. +14155550100).";
      return;
    }
    formError = null;
    formNotice = null;
    busy = true;
    try {
      await client.linkChannel({
        principal_id: p.principal_id,
        channel_kind: "phone",
        external_user_id: normalized,
        external_chat_id: normalized,
        display_handle: p.display_name,
      });
      phoneDraftByPrincipal = { ...phoneDraftByPrincipal, [p.principal_id]: "" };
      formNotice = `Linked phone ${normalized} to ${p.display_name}.`;
      await onRefresh();
    } catch (err) {
      formError = err instanceof GatewayError ? `${err.code}: ${err.message}` : String(err);
    } finally {
      busy = false;
    }
  }

  async function handleSetVoicePin(p: AuthPrincipalRow) {
    const pin = (pinDraftByPrincipal[p.principal_id] ?? "").trim();
    if (!VOICE_PIN_RE.test(pin)) {
      formError = "Voice DTMF PIN must be 4 to 12 digits.";
      return;
    }
    formError = null;
    formNotice = null;
    busy = true;
    try {
      await client.setVoicePin({
        principal_id: p.principal_id,
        pin,
      });
      pinDraftByPrincipal = { ...pinDraftByPrincipal, [p.principal_id]: "" };
      formNotice = `${p.has_voice_pin ? "Rotated" : "Set"} voice DTMF PIN for ${p.display_name}.`;
      await onRefresh();
    } catch (err) {
      formError = err instanceof GatewayError ? `${err.code}: ${err.message}` : String(err);
    } finally {
      busy = false;
    }
  }

  const scopes = $derived(data?.scopes ?? []);
  const principals = $derived(data?.principals ?? []);
  const audit = $derived(data?.audit ?? []);

  $effect(() => {
    if (!inviteScopeId && scopes.length > 0) {
      inviteScopeId = scopes[0].scope_id;
    }
  });

  function getRoleDraft(p: AuthPrincipalRow): { scope_id: string; role: ScopedRoleName } {
    const existing = roleDraftByPrincipal[p.principal_id];
    if (existing) return existing;
    const firstMem = p.memberships[0];
    return {
      scope_id: firstMem?.scope_id ?? scopes[0]?.scope_id ?? "",
      role: firstMem?.role ?? "viewer",
    };
  }

  function setRoleDraft(principalId: string, patch: Partial<{ scope_id: string; role: ScopedRoleName }>) {
    const cur = roleDraftByPrincipal[principalId] ?? {
      scope_id: scopes[0]?.scope_id ?? "",
      role: "viewer" as ScopedRoleName,
    };
    roleDraftByPrincipal = {
      ...roleDraftByPrincipal,
      [principalId]: { ...cur, ...patch },
    };
  }

  function statusBadgeClass(st: PrincipalStatus): string {
    if (st === "active") return "ready";
    if (st === "invited") return "warn";
    if (st === "suspended") return "cost";
    return "blocked";
  }

  async function handleInvite(ev: Event) {
    ev.preventDefault();
    formError = null;
    formNotice = null;
    if (!inviteName.trim()) {
      formError = "Display name is required.";
      return;
    }
    if (!inviteEmail.trim() && inviteKind === "human") {
      formError = "Email is required for human principals.";
      return;
    }
    busy = true;
    try {
      await client.inviteUser({
        display_name: inviteName.trim(),
        email: inviteEmail.trim(),
        kind: inviteKind,
        ...(inviteScopeId ? { scope_id: inviteScopeId, role: inviteRole } : {}),
      });
      inviteName = "";
      inviteEmail = "";
      formNotice = "Principal invited.";
      await onRefresh();
    } catch (err) {
      formError = err instanceof GatewayError ? `${err.code}: ${err.message}` : String(err);
    } finally {
      busy = false;
    }
  }

  async function handleSetRole(principalId: string) {
    const draft = roleDraftByPrincipal[principalId] ?? {
      scope_id: scopes[0]?.scope_id ?? "",
      role: "viewer" as ScopedRoleName,
    };
    if (!draft.scope_id) {
      formError = "Select a scope before assigning a role.";
      return;
    }
    formError = null;
    formNotice = null;
    busy = true;
    try {
      await client.setUserRole({
        principal_id: principalId,
        scope_id: draft.scope_id,
        role: draft.role,
      });
      formNotice = "Scoped role updated.";
      await onRefresh();
    } catch (err) {
      formError = err instanceof GatewayError ? `${err.code}: ${err.message}` : String(err);
    } finally {
      busy = false;
    }
  }

  async function handleSetStatus(principalId: string, status: PrincipalStatus) {
    formError = null;
    formNotice = null;
    busy = true;
    try {
      await client.setUserStatus({ principal_id: principalId, status });
      confirmRevokeId = null;
      formNotice = `Principal status set to ${status}.`;
      await onRefresh();
    } catch (err) {
      formError = err instanceof GatewayError ? `${err.code}: ${err.message}` : String(err);
    } finally {
      busy = false;
    }
  }
</script>

<section class="panel">
  <div class="panel-head">
    <div>
      <h2>Users &amp; Roles</h2>
      <p class="muted">Invite principals, assign scoped roles over the Scope DAG, and review the append-only audit log.</p>
    </div>
    <span class="badge mono">{principals.length} principals</span>
  </div>

  {#if formError}
    <div class="banner-error" role="alert">{formError}</div>
  {/if}
  {#if formNotice}
    <div class="banner-ok" role="status">{formNotice}</div>
  {/if}

  <form class="invite-form" onsubmit={handleInvite}>
    <label>
      <span>Name</span>
      <input type="text" placeholder="Ada Lovelace" bind:value={inviteName} disabled={busy} />
    </label>
    <label>
      <span>Email</span>
      <input type="email" placeholder="ada@example.com" bind:value={inviteEmail} disabled={busy} />
    </label>
    <label>
      <span>Kind</span>
      <select bind:value={inviteKind} disabled={busy}>
        {#each KINDS as k}
          <option value={k}>{k}</option>
        {/each}
      </select>
    </label>
    <label>
      <span>Initial scope</span>
      <select bind:value={inviteScopeId} disabled={busy || scopes.length === 0}>
        {#if scopes.length === 0}
          <option value="">No scopes</option>
        {/if}
        {#each scopes as sc}
          <option value={sc.scope_id}>{sc.slug} ({sc.kind})</option>
        {/each}
      </select>
    </label>
    <label>
      <span>Initial role</span>
      <select bind:value={inviteRole} disabled={busy}>
        {#each ROLES as r}
          <option value={r}>{r}</option>
        {/each}
      </select>
    </label>
    <div class="invite-submit">
      <button type="submit" disabled={busy}>Invite</button>
    </div>
  </form>

  {#if principals.length === 0}
    <p class="muted">No principals registered yet.</p>
  {:else}
    <div class="table-wrap">
      <table>
        <thead>
          <tr>
            <th>Principal</th>
            <th>Status</th>
            <th>Scoped memberships</th>
            <th>Assign role</th>
            <th>Telegram</th>
            <th>Phone (E.164)</th>
            <th>Voice PIN</th>
            <th>Lifecycle</th>
          </tr>
        </thead>
        <tbody>
          {#each principals as p (p.principal_id)}
            {@const draft = getRoleDraft(p)}
            {@const tgLinks = (p.channel_links ?? []).filter((l) => l.channel_kind === "telegram" && l.status === "active")}
            {@const phoneLinks = (p.channel_links ?? []).filter((l) => l.channel_kind === "phone" && l.status === "active")}
            <tr>
              <td>
                <div class="principal-name">{p.display_name}</div>
                <div class="muted mono">{p.email ?? p.principal_id}</div>
                <div class="muted">{p.kind}{p.provider ? ` · ${p.provider}` : ""}</div>
              </td>
              <td>
                <span class="badge {statusBadgeClass(p.status)}">{p.status}</span>
              </td>
              <td>
                {#if p.memberships.length === 0}
                  <span class="muted">No scopes</span>
                {:else}
                  <div class="membership-list">
                    {#each p.memberships as m (m.membership_id)}
                      <span class="badge mono">{m.scope_slug || m.scope_id}: {m.role}</span>
                    {/each}
                  </div>
                {/if}
              </td>
              <td>
                <div class="role-assign">
                  <select
                    aria-label="Scope for {p.display_name}"
                    value={draft.scope_id}
                    onchange={(e) => setRoleDraft(p.principal_id, { scope_id: (e.currentTarget as HTMLSelectElement).value })}
                    disabled={busy || scopes.length === 0}
                  >
                    {#each scopes as sc}
                      <option value={sc.scope_id}>{sc.slug}</option>
                    {/each}
                  </select>
                  <select
                    aria-label="Role for {p.display_name}"
                    value={draft.role}
                    onchange={(e) => setRoleDraft(p.principal_id, { role: (e.currentTarget as HTMLSelectElement).value as ScopedRoleName })}
                    disabled={busy}
                  >
                    {#each ROLES as r}
                      <option value={r}>{r}</option>
                    {/each}
                  </select>
                  <button type="button" class="btn-ghost btn-sm" onclick={() => handleSetRole(p.principal_id)} disabled={busy}>
                    Set
                  </button>
                </div>
              </td>
              <td>
                {#if tgLinks.length > 0}
                  <div class="membership-list" style="margin-bottom: 6px;">
                    {#each tgLinks as tl (tl.link_id || tl.external_user_id)}
                      <span class="badge ready mono" title={tl.display_handle || "Linked Telegram"}>tg:{tl.external_user_id}</span>
                    {/each}
                  </div>
                {/if}
                <div class="role-assign">
                  <input
                    type="text"
                    placeholder={tgLinks.length > 0 ? "Change ID" : "Telegram ID"}
                    aria-label="Telegram ID for {p.display_name}"
                    value={tgDraftByPrincipal[p.principal_id] ?? ""}
                    oninput={(e) => (tgDraftByPrincipal = { ...tgDraftByPrincipal, [p.principal_id]: (e.currentTarget as HTMLInputElement).value })}
                    disabled={busy}
                    style="width: 112px;"
                  />
                  <button type="button" class="btn-ghost btn-sm" onclick={() => handleLinkTelegram(p)} disabled={busy}>
                    {tgLinks.length > 0 ? "Update" : "Link"}
                  </button>
                </div>
              </td>
              <td>
                {#if phoneLinks.length > 0}
                  <div class="membership-list" style="margin-bottom: 6px;">
                    {#each phoneLinks as pl (pl.link_id || pl.external_user_id)}
                      <span class="badge ready mono" title={pl.display_handle || "Linked Phone"}>{pl.external_user_id}</span>
                    {/each}
                  </div>
                {/if}
                <div class="role-assign">
                  <input
                    type="tel"
                    placeholder={phoneLinks.length > 0 ? "Change E.164" : "+14155550100"}
                    aria-label="Phone (E.164) for {p.display_name}"
                    value={phoneDraftByPrincipal[p.principal_id] ?? ""}
                    oninput={(e) => (phoneDraftByPrincipal = { ...phoneDraftByPrincipal, [p.principal_id]: (e.currentTarget as HTMLInputElement).value })}
                    disabled={busy}
                    style="width: 126px;"
                  />
                  <button type="button" class="btn-ghost btn-sm" onclick={() => handleLinkPhone(p)} disabled={busy}>
                    {phoneLinks.length > 0 ? "Update" : "Link"}
                  </button>
                </div>
              </td>
              <td>
                <div class="membership-list" style="margin-bottom: 6px;">
                  {#if p.has_voice_pin}
                    <span class="badge ready mono">PIN set</span>
                  {:else}
                    <span class="badge mono">No PIN</span>
                  {/if}
                </div>
                <div class="role-assign">
                  <input
                    type="password"
                    inputmode="numeric"
                    pattern="[0-9]{4,12}"
                    maxlength="12"
                    autocomplete="new-password"
                    placeholder={p.has_voice_pin ? "Rotate PIN" : "4-12 digit PIN"}
                    aria-label="Voice DTMF PIN for {p.display_name}"
                    value={pinDraftByPrincipal[p.principal_id] ?? ""}
                    oninput={(e) => (pinDraftByPrincipal = { ...pinDraftByPrincipal, [p.principal_id]: (e.currentTarget as HTMLInputElement).value })}
                    disabled={busy}
                    style="width: 112px;"
                  />
                  <button type="button" class="btn-ghost btn-sm" onclick={() => handleSetVoicePin(p)} disabled={busy}>
                    {p.has_voice_pin ? "Rotate" : "Set PIN"}
                  </button>
                </div>
              </td>
              <td>
                <div class="confirm-row">
                  {#if p.status !== "active"}
                    <button type="button" class="btn-ghost btn-sm" onclick={() => handleSetStatus(p.principal_id, "active")} disabled={busy}>
                      Activate
                    </button>
                  {/if}
                  {#if p.status === "active"}
                    <button type="button" class="btn-ghost btn-sm" onclick={() => handleSetStatus(p.principal_id, "suspended")} disabled={busy}>
                      Suspend
                    </button>
                  {/if}
                  {#if p.status !== "revoked"}
                    {#if confirmRevokeId === p.principal_id}
                      <button type="button" class="btn-danger btn-sm" onclick={() => handleSetStatus(p.principal_id, "revoked")} disabled={busy}>
                        Confirm revoke
                      </button>
                      <button type="button" class="btn-ghost btn-sm" onclick={() => (confirmRevokeId = null)} disabled={busy}>
                        Cancel
                      </button>
                    {:else}
                      <button type="button" class="btn-ghost btn-sm" onclick={() => (confirmRevokeId = p.principal_id)} disabled={busy}>
                        Revoke
                      </button>
                    {/if}
                  {/if}
                </div>
              </td>
            </tr>
          {/each}
        </tbody>
      </table>
    </div>
  {/if}

  <div class="audit-section">
    <h3>Auth audit log</h3>
    {#if audit.length === 0}
      <p class="muted">No authorization audit events recorded yet.</p>
    {:else}
      <div class="table-wrap">
        <table>
          <thead>
            <tr>
              <th>Time</th>
              <th>Decision</th>
              <th>Action</th>
              <th>Actor</th>
              <th>Target</th>
              <th>Scope</th>
              <th>Reason</th>
            </tr>
          </thead>
          <tbody>
            {#each audit as ev (ev.audit_id)}
              <tr>
                <td class="mono">{ev.created_at}</td>
                <td>
                  <span class="badge" class:ready={ev.decision === "allow" || ev.decision === "grant"} class:blocked={ev.decision === "deny" || ev.decision === "revoke"}>
                    {ev.decision}
                  </span>
                </td>
                <td class="mono">{ev.action_kind}</td>
                <td>{ev.actor_name ?? ev.actor_id ?? "—"}</td>
                <td>{ev.target_name ?? ev.target_id ?? "—"}</td>
                <td class="mono">{ev.scope_slug ?? ev.scope_id ?? "—"}</td>
                <td class="muted">{ev.reason || "—"}</td>
              </tr>
            {/each}
          </tbody>
        </table>
      </div>
    {/if}
  </div>
</section>

<style>
  .invite-form {
    display: grid;
    grid-template-columns: repeat(auto-fit, minmax(150px, 1fr));
    gap: 10px;
    padding: 12px;
    border: 1px solid var(--lung-border);
    border-radius: var(--lung-radius-sm);
    background: var(--lung-surface-muted);
    align-items: end;
  }
  .invite-form label {
    display: grid;
    gap: 4px;
    font-size: 12px;
    color: var(--lung-text-muted);
  }
  .invite-submit {
    display: flex;
    align-items: end;
  }
  .principal-name {
    font-weight: 600;
    color: var(--lung-text);
  }
  .membership-list {
    display: flex;
    flex-wrap: wrap;
    gap: 4px;
  }
  .role-assign {
    display: inline-flex;
    flex-wrap: wrap;
    gap: 6px;
    align-items: center;
  }
  .audit-section {
    display: grid;
    gap: 8px;
    padding-top: 8px;
  }
  .audit-section h3 {
    margin: 0;
    font-size: 14px;
    color: var(--lung-text);
  }
</style>
