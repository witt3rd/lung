<script lang="ts">
  import {
    GatewayClient,
    GatewayError,
    type AskRow,
    type CausalityData,
    type ChatSessionRow,
    type DecisionsLogData,
    type FleetData,
    type GoalOverviewRow,
    type GoalsViewData,
    type GraveyardData,
    type HealthzResult,
    type ProjectProviders,
    type RegisterData,
    type StewardUpdateData,
    type TodayData,
  } from "./lib/gateway";
  import TodayView from "./lib/TodayView.svelte";
  import GoalsView from "./lib/GoalsView.svelte";
  import GoalDetailView from "./lib/GoalDetailView.svelte";
  import MapRelView from "./lib/MapRelView.svelte";
  import NeedsYouView from "./lib/NeedsYouView.svelte";
  import InitiativesView from "./lib/InitiativesView.svelte";
  import QueueView from "./lib/QueueView.svelte";
  import DecisionsView from "./lib/DecisionsView.svelte";
  import GraveyardView from "./lib/GraveyardView.svelte";
  import ProvidersView from "./lib/ProvidersView.svelte";
  import UnderHoodView from "./lib/UnderHoodView.svelte";
  import StewardChat from "./lib/StewardChat.svelte";
  import NewProjectModal from "./lib/NewProjectModal.svelte";

  type NavTab =
    | "today"
    | "goals"
    | "map-rel"
    | "needs-you"
    | "chat"
    | "initiatives"
    | "queue"
    | "decisions"
    | "graveyard"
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
  let goalsData = $state.raw<GoalsViewData | null>(null);
  let causalityData = $state.raw<CausalityData | null>(null);
  let stewardUpdateData = $state.raw<StewardUpdateData | null>(null);
  let graveyardData = $state.raw<GraveyardData | null>(null);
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

  let graveyardKind = $state("");
  let graveyardQuery = $state("");
  let graveyardOffset = $state(0);

  let mapProject = $state("");
  let mapGoal = $state("");

  let cancellingId = $state<string | null>(null);
  let selectedGoal = $state<GoalOverviewRow | null>(null);
  let newProjectOpen = $state(false);
  let noticeMsg = $state<string | null>(null);
  let chatSeedSeq = 0;
  let chatSeed = $state<{ id: number; project?: string | null; prompt: string; label?: string } | null>(null);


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
        const [res, goalsRes, updateRes] = await Promise.all([
          client.today(),
          client.goals().catch(() => null),
          client.stewardUpdate().catch(() => null),
        ]);
        todayData = res.data;
        if (goalsRes) goalsData = goalsRes.data;
        if (updateRes) stewardUpdateData = updateRes.data;
        setEnvelopeMeta(res.view, res.tenant, res.as_of_ms, res.freshness, res);
      } else if (activeTab === "goals") {
        const res = await client.goals();
        goalsData = res.data;
        setEnvelopeMeta(res.view, res.tenant, res.as_of_ms, res.freshness, res);
      } else if (activeTab === "map-rel") {
        const res = await client.causality({
          project: mapProject || undefined,
          goal: mapGoal || undefined,
        });
        causalityData = res.data;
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
      } else if (activeTab === "graveyard") {
        const res = await client.graveyard({
          limit: PAGE_SIZE,
          offset: graveyardOffset,
          kind: graveyardKind || undefined,
          q: graveyardQuery || undefined,
        });
        graveyardData = res.data;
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

  function handleGraveyardFilter(kind: string, q: string) {
    graveyardKind = kind;
    graveyardQuery = q;
    graveyardOffset = 0;
  }

  function handleMapFilter(nextProject: string, nextGoal: string) {
    mapProject = nextProject;
    mapGoal = nextGoal;
  }

  function openStewardWithContext(ctx: { project?: string | null; prompt: string; label?: string }) {
    chatSeedSeq += 1;
    chatSeed = { id: chatSeedSeq, ...ctx };
    activeTab = "chat";
  }

  function openGoalDetail(goal: GoalOverviewRow) {
    selectedGoal = goal;
    activeTab = "goals";
  }

  function selectTab(tab: NavTab) {
    if (tab !== "goals") {
      selectedGoal = null;
    } else if (activeTab === "goals") {
      selectedGoal = null;
    }
    activeTab = tab;
  }

  $effect(() => {
    void activeTab;
    void queueStatus;
    void queueQuery;
    void queueOffset;
    void decisionStatus;
    void decisionQuery;
    void decisionOffset;
    void graveyardKind;
    void graveyardQuery;
    void graveyardOffset;
    void mapProject;
    void mapGoal;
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
          onclick={() => selectTab("today")}
        >
          <span>Today</span>
          {#if inFlightCount > 0}
            <span class="nav-badge running">{inFlightCount}</span>
          {/if}
        </button>
        <button
          type="button"
          class="nav-item"
          class:active={activeTab === "goals"}
          onclick={() => selectTab("goals")}
        >
          <span>Goals &amp; Priorities</span>
          {#if goalsData && goalsData.goals.length > 0}
            <span class="nav-badge">{goalsData.goals.length}</span>
          {/if}
        </button>
        <button
          type="button"
          class="nav-item"
          class:active={activeTab === "needs-you"}
          onclick={() => selectTab("needs-you")}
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
          onclick={() => selectTab("chat")}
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
          class:active={activeTab === "map-rel"}
          onclick={() => selectTab("map-rel")}
        >
          <span>Map / Rel</span>
          {#if causalityData}
            <span class="nav-badge">{causalityData.edges.length}</span>
          {/if}
        </button>
        <button
          type="button"
          class="nav-item"
          class:active={activeTab === "initiatives"}
          onclick={() => selectTab("initiatives")}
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
          onclick={() => selectTab("queue")}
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
          onclick={() => selectTab("decisions")}
        >
          <span>Decisions</span>
          {#if decisionsLogData}
            <span class="nav-badge">{decisionsLogData.total}</span>
          {/if}
        </button>
      </div>

      <div class="nav-section">
        <div class="nav-heading">Archive</div>
        <button
          type="button"
          class="nav-item"
          class:active={activeTab === "graveyard"}
          onclick={() => selectTab("graveyard")}
        >
          <span>Graveyard</span>
          {#if graveyardData}
            <span class="nav-badge">{graveyardData.total}</span>
          {/if}
        </button>
      </div>

      <div class="nav-section">
        <div class="nav-heading">System</div>
        <button
          type="button"
          class="nav-item"
          class:active={activeTab === "providers"}
          onclick={() => selectTab("providers")}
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
          onclick={() => selectTab("under-hood")}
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
        <button type="button" onclick={() => { noticeMsg = null; newProjectOpen = true; }}>
          + New Project
        </button>
        <label class="toggle">
          <input type="checkbox" bind:checked={autoRefresh} />
          Auto-refresh (5s)
        </label>
        <button type="button" class="btn-ghost" onclick={loadActiveTab} disabled={loading}>
          {loading ? "Refreshing…" : "Refresh"}
        </button>
      </div>
    </header>

    {#if noticeMsg}
      <div class="banner-ok" role="status">{noticeMsg}</div>
    {/if}
    {#if errorMsg}
      <div class="banner-error" role="alert">Gateway error: {errorMsg}</div>
    {/if}

    <main class="content">
      {#if activeTab === "today"}
        <TodayView
          {client}
          data={todayData}
          goals={goalsData}
          stewardUpdate={stewardUpdateData}
          {cancellingId}
          onNavigate={(tab) => selectTab(tab)}
          onCancel={runCancel}
          onRefresh={loadActiveTab}
          onAskSteward={openStewardWithContext}
          onSelectGoal={openGoalDetail}
        />
      {:else if activeTab === "goals"}
        {#if selectedGoal}
          <GoalDetailView
            {client}
            goalId={selectedGoal.goal_id}
            summary={selectedGoal}
            onBack={() => (selectedGoal = null)}
            onRefresh={loadActiveTab}
            onAskSteward={openStewardWithContext}
          />
        {:else}
          <GoalsView
            {client}
            data={goalsData}
            onRefresh={loadActiveTab}
            onAskSteward={openStewardWithContext}
            onSelectGoal={openGoalDetail}
          />
        {/if}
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
      {:else if activeTab === "map-rel"}
        <MapRelView
          {client}
          data={causalityData}
          projectFilter={mapProject}
          goalFilter={mapGoal}
          onFilterChange={handleMapFilter}
          onRefresh={loadActiveTab}
          onAskSteward={openStewardWithContext}
        />
      {:else if activeTab === "initiatives"}
        <InitiativesView
          {client}
          data={registerData}
          onRefresh={loadActiveTab}
          onAskSteward={openStewardWithContext}
        />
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
      {:else if activeTab === "graveyard"}
        <GraveyardView
          {client}
          data={graveyardData}
          kindFilter={graveyardKind}
          searchQuery={graveyardQuery}
          offset={graveyardOffset}
          limit={PAGE_SIZE}
          onFilterChange={handleGraveyardFilter}
          onPageChange={(nextOffset) => (graveyardOffset = nextOffset)}
          onNavigateDecisions={(q) => {
            decisionStatus = "";
            decisionQuery = q;
            decisionOffset = 0;
            selectTab("decisions");
          }}
          onAskSteward={openStewardWithContext}
        />
      {:else if activeTab === "providers"}
        <ProvidersView {client} projects={projectsData} onUpdated={(next) => (projectsData = next)} />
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

<NewProjectModal
  {client}
  open={newProjectOpen}
  onClose={() => (newProjectOpen = false)}
  onCreated={async (res) => {
    newProjectOpen = false;
    noticeMsg = `Admitted project ${res.slug} (${res.orientation.goal_count} goal, ${res.orientation.initiative_count} initiative).`;
    const [provRes] = await Promise.all([
      client.providers().catch(() => null),
      loadActiveTab(),
    ]);
    if (provRes) projectsData = provRes.data.projects;
  }}
/>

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
    border-color: var(--lung-border);
  }
  .nav-item.active {
    background: var(--lung-surface-muted);
    border-color: var(--lung-border-strong);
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
  .banner-ok {
    background: var(--lung-status-ok-bg);
    border: 1px solid var(--lung-status-ok);
    color: var(--lung-status-ok-text);
    padding: 10px 14px;
    border-radius: var(--lung-radius);
    min-width: 0;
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
