<script lang="ts">
  import {
    GatewayClient,
    GatewayError,
    type AskRow,
    type ChatSessionRow,
    type DecisionsLogData,
    type FleetData,
    type HealthzResult,
    type ProjectProviders,
    type RegisterData,
    type TodayData,
  } from "./lib/gateway";
  import TodayView from "./lib/TodayView.svelte";
  import NeedsYouView from "./lib/NeedsYouView.svelte";
  import InitiativesView from "./lib/InitiativesView.svelte";
  import QueueView from "./lib/QueueView.svelte";
  import DecisionsView from "./lib/DecisionsView.svelte";
  import ProvidersView from "./lib/ProvidersView.svelte";
  import UnderHoodView from "./lib/UnderHoodView.svelte";
  import StewardChat from "./lib/StewardChat.svelte";

  type NavTab =
    | "today"
    | "needs-you"
    | "chat"
    | "initiatives"
    | "queue"
    | "decisions"
    | "providers"
    | "under-hood";

  const PAGE_SIZE = 20;
  const baseUrl = (import.meta.env.VITE_GATEWAY_URL as string | undefined) ?? "";
  const client = new GatewayClient(baseUrl);

  let activeTab = $state<NavTab>("today");
  let autoRefresh = $state(true);
  let loading = $state(false);
  let errorMsg = $state<string | null>(null);
  let tenant = $state<string | null>(null);
  let asOfMs = $state<number | null>(null);
  let freshness = $state<string | null>(null);
  let lastViewName = $state("today.v1");
  let lastRawPayload = $state.raw<unknown>(null);

  let todayData = $state.raw<TodayData | null>(null);
  let asksData = $state.raw<AskRow[] | null>(null);
  let registerData = $state.raw<RegisterData | null>(null);
  let queueData = $state.raw<FleetData | null>(null);
  let decisionsLogData = $state.raw<DecisionsLogData | null>(null);
  let projectsData = $state.raw<ProjectProviders[] | null>(null);
  let healthData = $state.raw<HealthzResult | null>(null);
  let chatSessionsData = $state.raw<ChatSessionRow[] | null>(null);

  let queueStatus = $state("");
  let queueQuery = $state("");
  let queueOffset = $state(0);

  let decisionStatus = $state("");
  let decisionQuery = $state("");
  let decisionOffset = $state(0);

  let cancellingId = $state<string | null>(null);
  let chatSeedSeq = 0;
  let chatSeed = $state<{ id: number; project?: string | null; prompt: string; label?: string } | null>(null);
  let editingProject = $state<ProjectProviders | null>(null);
  let providerJsonText = $state("");
  let providerSaving = $state(false);
  let providerSaveError = $state<string | null>(null);

  const openAsksCount = $derived(asksData?.length ?? todayData?.kpis.needs_you ?? 0);
  const inFlightCount = $derived(todayData?.in_flight.length ?? 0);
  const knownProjects = $derived((projectsData ?? []).map((p) => p.project));

  function setEnvelopeMeta(view: string, t: string | null, asOf: number | null, fresh: string, payload: unknown) {
    lastViewName = view;
    if (t) tenant = t;
    asOfMs = asOf;
    freshness = fresh;
    lastRawPayload = payload;
  }

  async function loadActiveTab() {
    loading = true;
    errorMsg = null;
    try {
      if (activeTab === "today") {
        const res = await client.today();
        todayData = res.data;
        setEnvelopeMeta(res.view, res.tenant, res.as_of_ms, res.freshness, res);
      } else if (activeTab === "needs-you") {
        const res = await client.decisions();
        asksData = res.data.open_asks;
        setEnvelopeMeta(res.view, res.tenant, res.as_of_ms, res.freshness, res);
      } else if (activeTab === "initiatives") {
        const res = await client.register();
        registerData = res.data;
        setEnvelopeMeta(res.view, res.tenant, res.as_of_ms, res.freshness, res);
      } else if (activeTab === "queue") {
        const res = await client.fleet({
          limit: PAGE_SIZE,
          offset: queueOffset,
          status: queueStatus || undefined,
          q: queueQuery || undefined,
        });
        queueData = res.data;
        setEnvelopeMeta(res.view, res.tenant, res.as_of_ms, res.freshness, res);
      } else if (activeTab === "decisions") {
        const res = await client.decisionsLog({
          limit: PAGE_SIZE,
          offset: decisionOffset,
          status: decisionStatus || undefined,
          q: decisionQuery || undefined,
        });
        decisionsLogData = res.data;
        setEnvelopeMeta(res.view, res.tenant, res.as_of_ms, res.freshness, res);
      } else if (activeTab === "providers") {
        const res = await client.providers();
        projectsData = res.data.projects;
        setEnvelopeMeta(res.view, res.tenant, res.as_of_ms, res.freshness, res);
      } else if (activeTab === "chat") {
        const [sessRes, provRes] = await Promise.all([
          client.chatSessions(),
          projectsData ? Promise.resolve(null) : client.providers().catch(() => null),
        ]);
        chatSessionsData = sessRes.data.sessions;
        if (provRes) projectsData = provRes.data.projects;
        setEnvelopeMeta(sessRes.view, sessRes.tenant, sessRes.as_of_ms, sessRes.freshness, sessRes);
      } else if (activeTab === "under-hood") {
        healthData = await client.healthz();
        if (healthData.as_of_ms !== null) asOfMs = healthData.as_of_ms;
      }
    } catch (err) {
      errorMsg = err instanceof GatewayError ? `${err.code}: ${err.message}` : String(err);
    } finally {
      loading = false;
    }
  }

  async function refreshChatSessions() {
    try {
      const res = await client.chatSessions();
      chatSessionsData = res.data.sessions;
    } catch {
      // ignore transient refresh failure
    }
  }

  async function refreshHealth() {
    errorMsg = null;
    try {
      healthData = await client.healthz();
      if (healthData.as_of_ms !== null) asOfMs = healthData.as_of_ms;
    } catch (err) {
      errorMsg = err instanceof GatewayError ? `${err.code}: ${err.message}` : String(err);
    }
  }

  async function runCancel(id: string) {
    cancellingId = id;
    errorMsg = null;
    try {
      await client.cancelItem(id);
      await loadActiveTab();
    } catch (err) {
      errorMsg = err instanceof GatewayError ? `${err.code}: ${err.message}` : String(err);
    } finally {
      cancellingId = null;
    }
  }

  function handleQueueFilter(status: string, q: string) {
    queueStatus = status;
    queueQuery = q;
    queueOffset = 0;
  }

  function handleDecisionFilter(status: string, q: string) {
    decisionStatus = status;
    decisionQuery = q;
    decisionOffset = 0;
  }

  function openStewardWithContext(ctx: { project?: string | null; prompt: string; label?: string }) {
    chatSeedSeq += 1;
    chatSeed = { id: chatSeedSeq, ...ctx };
    activeTab = "chat";
  }

  function openProviderEditor(proj: ProjectProviders) {
    editingProject = proj;
    providerSaveError = null;
    const doc = {
      version: 1,
      projects: {
        [proj.project]: {
          providers: proj.providers.map((pr) => ({
            ref: pr.ref,
            kind: pr.kind,
            credential: pr.credential,
            allowance: {
              id: pr.allowance_id,
              unit: "credits",
              grant: { unlimited: true },
              period: "none",
              source: "counted",
              overage: "refused",
              check: ["claim"],
            },
          })),
          models: proj.models,
          defaults: { reasoning: null, cache: null },
          limits: { fusePico: 1000000000000, wallSeconds: 3600 },
        },
      },
    };
    providerJsonText = JSON.stringify(doc, null, 2);
  }

  async function saveProviderConfig() {
    providerSaving = true;
    providerSaveError = null;
    let parsed: unknown;
    try {
      parsed = JSON.parse(providerJsonText);
    } catch (err) {
      providerSaveError = `Invalid JSON: ${err instanceof Error ? err.message : String(err)}`;
      providerSaving = false;
      return;
    }
    try {
      const updated = await client.importProviders(parsed);
      projectsData = updated.data.projects;
      editingProject = null;
    } catch (err) {
      providerSaveError = err instanceof GatewayError ? `${err.code}: ${err.message}` : String(err);
    } finally {
      providerSaving = false;
    }
  }

  $effect(() => {
    void activeTab;
    void queueStatus;
    void queueQuery;
    void queueOffset;
    void decisionStatus;
    void decisionQuery;
    void decisionOffset;
    loadActiveTab();
    if (!autoRefresh) return;
    const id = setInterval(loadActiveTab, 5000);
    return () => clearInterval(id);
  });
</script>

<div class="workspace">
  <aside class="sidebar" aria-label="Primary navigation">
    <div class="brand">
      <div class="brand-title">Fleet Oversight</div>
      <div class="muted">{tenant ? `tenant: ${tenant}` : "local gateway"}</div>
    </div>

    <nav class="nav-groups">
      <div class="nav-section">
        <div class="nav-heading">Overview</div>
        <button
          type="button"
          class="nav-item"
          class:active={activeTab === "today"}
          onclick={() => (activeTab = "today")}
        >
          <span>Today</span>
          {#if inFlightCount > 0}
            <span class="nav-badge running">{inFlightCount}</span>
          {/if}
        </button>
        <button
          type="button"
          class="nav-item"
          class:active={activeTab === "needs-you"}
          onclick={() => (activeTab = "needs-you")}
        >
          <span>Needs you</span>
          {#if openAsksCount > 0}
            <span class="nav-badge warn">{openAsksCount}</span>
          {/if}
        </button>
        <button
          type="button"
          class="nav-item"
          class:active={activeTab === "chat"}
          onclick={() => (activeTab = "chat")}
        >
          <span>Chat</span>
          {#if chatSessionsData && chatSessionsData.length > 0}
            <span class="nav-badge">{chatSessionsData.length}</span>
          {/if}
        </button>
      </div>

      <div class="nav-section">
        <div class="nav-heading">Work</div>
        <button
          type="button"
          class="nav-item"
          class:active={activeTab === "initiatives"}
          onclick={() => (activeTab = "initiatives")}
        >
          <span>Initiatives</span>
          {#if registerData}
            <span class="nav-badge">{registerData.initiatives.length}</span>
          {/if}
        </button>
        <button
          type="button"
          class="nav-item"
          class:active={activeTab === "queue"}
          onclick={() => (activeTab = "queue")}
        >
          <span>Queue &amp; Outcomes</span>
          {#if queueData}
            <span class="nav-badge">{queueData.total}</span>
          {/if}
        </button>
        <button
          type="button"
          class="nav-item"
          class:active={activeTab === "decisions"}
          onclick={() => (activeTab = "decisions")}
        >
          <span>Decisions</span>
          {#if decisionsLogData}
            <span class="nav-badge">{decisionsLogData.total}</span>
          {/if}
        </button>
      </div>

      <div class="nav-section">
        <div class="nav-heading">System</div>
        <button
          type="button"
          class="nav-item"
          class:active={activeTab === "providers"}
          onclick={() => (activeTab = "providers")}
        >
          <span>Providers &amp; Models</span>
          {#if projectsData}
            <span class="nav-badge">{projectsData.length}</span>
          {/if}
        </button>
        <button
          type="button"
          class="nav-item"
          class:active={activeTab === "under-hood"}
          onclick={() => (activeTab = "under-hood")}
        >
          <span>Under the hood</span>
        </button>
      </div>
    </nav>
  </aside>

  <div class="main-column">
    <header class="topbar">
      <div class="freshness-line muted">
        {#if asOfMs !== null}
          <span>Updated {new Date(asOfMs).toLocaleTimeString()}</span>
        {:else}
          <span>Connecting…</span>
        {/if}
        {#if freshness}
          <span>· {freshness}</span>
        {/if}
      </div>
      <div class="controls">
        <label class="toggle">
          <input type="checkbox" bind:checked={autoRefresh} />
          Auto-refresh (5s)
        </label>
        <button type="button" onclick={loadActiveTab} disabled={loading}>
          {loading ? "Refreshing…" : "Refresh"}
        </button>
      </div>
    </header>

    {#if errorMsg}
      <div class="banner-error" role="alert">Gateway error: {errorMsg}</div>
    {/if}

    <main class="content">
      {#if activeTab === "today"}
        <TodayView
          {client}
          data={todayData}
          {cancellingId}
          onNavigate={(tab) => (activeTab = tab)}
          onCancel={runCancel}
          onRefresh={loadActiveTab}
          onAskSteward={openStewardWithContext}
        />
      {:else if activeTab === "needs-you"}
        <NeedsYouView asks={asksData} />
      {:else if activeTab === "chat"}
        <StewardChat
          {client}
          sessions={chatSessionsData}
          projects={knownProjects}
          seedContext={chatSeed}
          onSessionsRefresh={refreshChatSessions}
        />
      {:else if activeTab === "initiatives"}
        <InitiativesView data={registerData} />
      {:else if activeTab === "queue"}
        <QueueView
          data={queueData}
          statusFilter={queueStatus}
          searchQuery={queueQuery}
          offset={queueOffset}
          limit={PAGE_SIZE}
          {cancellingId}
          onFilterChange={handleQueueFilter}
          onPageChange={(nextOffset) => (queueOffset = nextOffset)}
          onCancel={runCancel}
        />
      {:else if activeTab === "decisions"}
        <DecisionsView
          data={decisionsLogData}
          statusFilter={decisionStatus}
          searchQuery={decisionQuery}
          offset={decisionOffset}
          limit={PAGE_SIZE}
          onFilterChange={handleDecisionFilter}
          onPageChange={(nextOffset) => (decisionOffset = nextOffset)}
        />
      {:else if activeTab === "providers"}
        <ProvidersView projects={projectsData} onEdit={openProviderEditor} />
      {:else}
        <UnderHoodView
          health={healthData}
          {asOfMs}
          {freshness}
          {lastViewName}
          rawPayload={lastRawPayload}
          onRefreshHealth={refreshHealth}
        />
      {/if}
    </main>
  </div>
</div>

{#if editingProject}
  <div class="modal-backdrop" role="dialog" aria-modal="true" aria-label="Edit provider config">
    <div class="modal">
      <div class="row-between">
        <h2>Edit provider config — {editingProject.project}</h2>
        <button type="button" class="btn-ghost btn-sm" onclick={() => (editingProject = null)} disabled={providerSaving}>
          Close
        </button>
      </div>
      <p class="muted">Validated via <code>lung-queue providers import</code> before saving.</p>
      {#if providerSaveError}
        <div class="banner-error" role="alert">{providerSaveError}</div>
      {/if}
      <textarea class="mono editor" bind:value={providerJsonText} rows="16" spellcheck="false"></textarea>
      <div class="modal-actions">
        <button type="button" class="btn-ghost" onclick={() => (editingProject = null)} disabled={providerSaving}>
          Cancel
        </button>
        <button type="button" onclick={saveProviderConfig} disabled={providerSaving}>
          {providerSaving ? "Saving…" : "Save"}
        </button>
      </div>
    </div>
  </div>
{/if}

<style>
  .workspace {
    min-height: 100vh;
    display: grid;
    grid-template-columns: 248px 1fr;
  }
  .sidebar {
    background: var(--lung-surface);
    border-right: 1px solid var(--lung-border);
    padding: 22px 14px;
    display: grid;
    align-content: start;
    gap: 24px;
  }
  .brand {
    padding: 0 10px;
    display: grid;
    gap: 4px;
  }
  .brand-title {
    font-size: 16px;
    font-weight: 650;
  }
  .nav-groups {
    display: grid;
    gap: 20px;
  }
  .nav-section {
    display: grid;
    gap: 4px;
  }
  .nav-heading {
    padding: 0 10px 4px;
    font-size: 11px;
    font-weight: 650;
    text-transform: uppercase;
    letter-spacing: 0.06em;
    color: var(--lung-text-muted);
  }
  .nav-item {
    width: 100%;
    display: flex;
    justify-content: space-between;
    align-items: center;
    gap: 8px;
    padding: 9px 10px;
    border-radius: 6px;
    border: 1px solid transparent;
    background: transparent;
    color: var(--lung-text);
    font-weight: 500;
    text-align: left;
    cursor: pointer;
  }
  .nav-item:hover {
    background: var(--lung-surface-muted);
  }
  .nav-item.active {
    background: var(--lung-surface-muted);
    border-color: var(--lung-accent);
  }
  .nav-badge {
    display: inline-block;
    min-width: 22px;
    text-align: center;
    padding: 1px 7px;
    border-radius: 999px;
    font-size: 11px;
    font-weight: 600;
    background: var(--lung-bg);
    border: 1px solid var(--lung-border);
    color: var(--lung-text-muted);
  }
  .nav-badge.warn {
    color: var(--lung-status-warn);
    border-color: var(--lung-status-warn);
  }
  .nav-badge.running {
    color: var(--lung-status-running);
    border-color: var(--lung-status-running);
  }
  .main-column {
    min-width: 0;
    max-width: 1180px;
    width: 100%;
    margin: 0 auto;
    padding: 24px 28px 40px;
    display: grid;
    align-content: start;
    gap: 20px;
  }
  .topbar {
    display: flex;
    justify-content: space-between;
    align-items: center;
    flex-wrap: wrap;
    gap: 16px;
    border-bottom: 1px solid var(--lung-border);
    padding-bottom: 14px;
    min-width: 0;
  }
  .freshness-line {
    display: flex;
    flex-wrap: wrap;
    gap: 8px;
    font-size: 13px;
    min-width: 0;
  }
  .controls {
    display: flex;
    flex-wrap: wrap;
    align-items: center;
    gap: 12px;
    min-width: 0;
  }
  .toggle {
    display: flex;
    align-items: center;
    gap: 6px;
    color: var(--lung-text-muted);
    cursor: pointer;
  }
  .content {
    display: grid;
    gap: 20px;
    min-width: 0;
  }
  .modal-backdrop {
    position: fixed;
    inset: 0;
    background: rgba(5, 8, 13, 0.78);
    display: grid;
    place-items: center;
    padding: 20px;
    z-index: 40;
  }
  .modal {
    width: min(760px, 100%);
    background: var(--lung-surface);
    border: 1px solid var(--lung-border);
    border-radius: var(--lung-radius);
    padding: 18px;
    display: grid;
    gap: 12px;
  }
  .editor {
    width: 100%;
    background: var(--lung-bg);
    color: var(--lung-text);
    border: 1px solid var(--lung-border);
    border-radius: 6px;
    padding: 10px;
    resize: vertical;
  }
  .modal-actions {
    display: flex;
    justify-content: flex-end;
    gap: 8px;
  }
  @media (max-width: 820px) {
    .workspace {
      grid-template-columns: 1fr;
    }
    .sidebar {
      border-right: 0;
      border-bottom: 1px solid var(--lung-border);
    }
  }
</style>
