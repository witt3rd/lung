<script lang="ts">
  import {
    GatewayClient,
    GatewayError,
    isConfirmationRequired,
    type AskRow,
    type CausalityData,
    type ChatSessionRow,
    type CostsViewData,
    type DecisionsLogData,
    type FleetData,
    type GoalOverviewRow,
    type GoalsViewData,
    type GraveyardData,
    type HealthViewData,
    type HealthzResult,
    type OversightViewData,
    type ProjectProviders,
    type QueueViewData,
    type RegisterData,
    type ScopeViewData,
    type StewardUpdateData,
    type AuthMeResult,
    type TodayData,
    type UsersViewData,
  } from "./lib/gateway";
  import {
    clearStoredSession,
    exchangePkceCode,
    loadStoredSession,
    logoutSupabase,
    parseImplicitHash,
    refreshAuthSession,
    startOAuthLogin,
    type OAuthProvider,
  } from "./lib/auth";
  import AuthGateView from "./lib/AuthGateView.svelte";
  import UnfoldingCanvas, { type UtilitySection } from "./lib/UnfoldingCanvas.svelte";
  import StewardDrawer from "./lib/StewardDrawer.svelte";
  import NewProjectModal from "./lib/NewProjectModal.svelte";

  const PAGE_SIZE = 20;
  const baseUrl = (import.meta.env.VITE_GATEWAY_URL as string | undefined) ?? "";
  const client = new GatewayClient(baseUrl);

  let autoRefresh = $state(true);
  let loading = $state(false);
  let errorMsg = $state<string | null>(null);
  let tenant = $state<string | null>(null);
  let asOfMs = $state<number | null>(null);
  let freshness = $state<string | null>(null);
  let lastViewName = $state("scope.v1");
  let lastRawPayload = $state.raw<unknown>(null);

  let oversightData = $state.raw<OversightViewData | null>(null);
  let scopeData = $state.raw<ScopeViewData | null>(null);
  let todayData = $state.raw<TodayData | null>(null);
  let goalsData = $state.raw<GoalsViewData | null>(null);
  let causalityData = $state.raw<CausalityData | null>(null);
  let stewardUpdateData = $state.raw<StewardUpdateData | null>(null);
  let graveyardData = $state.raw<GraveyardData | null>(null);
  let asksData = $state.raw<AskRow[] | null>(null);
  let registerData = $state.raw<RegisterData | null>(null);
  let queueData = $state.raw<FleetData | QueueViewData | null>(null);
  let decisionsLogData = $state.raw<DecisionsLogData | null>(null);
  let projectsData = $state.raw<ProjectProviders[] | null>(null);
  let usersData = $state.raw<UsersViewData | null>(null);
  let healthData = $state.raw<HealthzResult | null>(null);
  let fleetHealthData = $state.raw<HealthViewData | null>(null);
  let costsData = $state.raw<CostsViewData | null>(null);
  let authState = $state<"checking" | "sign-in" | "not-approved" | "ready">("checking");
  let authMeData = $state.raw<AuthMeResult | null>(null);
  let authError = $state<string | null>(null);
  let authBusy = $state(false);
  let chatSessionsData = $state.raw<ChatSessionRow[] | null>(null);

  let selectedScopeId = $state<string | null>(null);
  let selectedGoal = $state<GoalOverviewRow | null>(null);
  let selectedInitiativeSlug = $state<string | null>(null);
  let selectedWorkUnitId = $state<string | null>(null);
  let activeUtility = $state<UtilitySection>("none");

  let queueStatus = $state("");
  let queueBlockKind = $state("");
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
  let newProjectOpen = $state(false);
  let stewardOpen = $state(false);
  let noticeMsg = $state<string | null>(null);
  let chatSeedSeq = 0;
  let chatSeed = $state<{ id: number; project?: string | null; prompt: string; label?: string } | null>(null);

  const openAsksCount = $derived(asksData?.length ?? todayData?.kpis.needs_you ?? 0);
  const inFlightCount = $derived(todayData?.in_flight.length ?? 0);
  const knownProjects = $derived((projectsData ?? []).map((p) => p.project));

  const activeScopeNode = $derived.by(() => {
    if (selectedScopeId) {
      return scopeData?.nodes.find((n) => n.scope_id === selectedScopeId || n.slug === selectedScopeId) ?? null;
    }
    return scopeData?.selected_scope ?? scopeData?.nodes[0] ?? null;
  });

  const activeScopeSlug = $derived.by(() => {
    if (activeScopeNode?.slug) return activeScopeNode.slug;
    if (knownProjects.length > 0) return knownProjects[0];
    return "fleet";
  });

  const scopeOptions = $derived.by(() => {
    const seen = new Set<string>();
    const out: Array<{ slug: string; label: string }> = [];
    for (const node of scopeData?.nodes ?? []) {
      if (!node.slug || seen.has(node.slug)) continue;
      seen.add(node.slug);
      out.push({ slug: node.slug, label: node.title && node.title !== node.slug ? `${node.title} (${node.slug})` : node.slug });
    }
    for (const proj of knownProjects) {
      if (!proj || seen.has(proj)) continue;
      seen.add(proj);
      out.push({ slug: proj, label: proj });
    }
    return out;
  });

  const scopeLabel = $derived.by(() => {
    const parts = ["Root Portfolio"];
    if (activeScopeNode && activeScopeNode.kind !== "portfolio") {
      parts.push(activeScopeNode.title || activeScopeNode.slug);
    }
    if (selectedGoal) parts.push(selectedGoal.slug);
    if (selectedInitiativeSlug) parts.push(selectedInitiativeSlug);
    if (selectedWorkUnitId) parts.push(selectedWorkUnitId);
    return parts.join(" → ");
  });

  function setEnvelopeMeta(view: string, t: string | null, asOf: number | null, fresh: string, payload: unknown) {
    lastViewName = view;
    if (t) tenant = t;
    asOfMs = asOf;
    freshness = fresh;
    lastRawPayload = payload;
  }

  async function loadCanvas() {
    loading = true;
    errorMsg = null;
    try {
      const [oversightRes, scopeRes, todayRes, goalsRes, updateRes, regRes, decRes] = await Promise.all([
        client.oversight(selectedScopeId ?? undefined).catch(() => null),
        client.scopeView(selectedScopeId ?? undefined).catch(() => null),
        client.today(),
        client.goals().catch(() => null),
        client.stewardUpdate().catch(() => null),
        client.register().catch(() => null),
        client.decisions().catch(() => null),
      ]);
      todayData = todayRes.data;
      if (oversightRes) oversightData = oversightRes.data;
      if (scopeRes) scopeData = scopeRes.data;
      if (goalsRes) goalsData = goalsRes.data;
      if (updateRes) stewardUpdateData = updateRes.data;
      if (regRes) registerData = regRes.data;
      if (decRes) asksData = decRes.data.open_asks;

      if (scopeRes) {
        setEnvelopeMeta(scopeRes.view, scopeRes.tenant, scopeRes.as_of_ms, scopeRes.freshness, scopeRes);
      } else {
        setEnvelopeMeta(todayRes.view, todayRes.tenant, todayRes.as_of_ms, todayRes.freshness, todayRes);
      }

      if (activeUtility === "causality") {
        const res = await client.causality({ project: mapProject || undefined, goal: mapGoal || undefined });
        causalityData = res.data;
        setEnvelopeMeta(res.view, res.tenant, res.as_of_ms, res.freshness, res);
      } else if (activeUtility === "queue") {
        const res = await client.queue({
          limit: PAGE_SIZE,
          offset: queueOffset,
          state: queueStatus || undefined,
          block_kind: queueBlockKind || undefined,
          q: queueQuery || undefined,
        });
        queueData = res.data;
        setEnvelopeMeta(res.view, res.tenant, res.as_of_ms, res.freshness, res);
      } else if (activeUtility === "decisions") {
        const res = await client.decisionsLog({
          limit: PAGE_SIZE,
          offset: decisionOffset,
          status: decisionStatus || undefined,
          q: decisionQuery || undefined,
        });
        decisionsLogData = res.data;
        setEnvelopeMeta(res.view, res.tenant, res.as_of_ms, res.freshness, res);
      } else if (activeUtility === "graveyard") {
        const res = await client.graveyard({
          limit: PAGE_SIZE,
          offset: graveyardOffset,
          kind: graveyardKind || undefined,
          q: graveyardQuery || undefined,
        });
        graveyardData = res.data;
        setEnvelopeMeta(res.view, res.tenant, res.as_of_ms, res.freshness, res);
      } else if (activeUtility === "providers") {
        const res = await client.providers();
        projectsData = res.data.projects;
        setEnvelopeMeta(res.view, res.tenant, res.as_of_ms, res.freshness, res);
      } else if (activeUtility === "users") {
        const res = await client.users();
        usersData = res.data;
        setEnvelopeMeta(res.view, res.tenant, res.as_of_ms, res.freshness, res);
      } else if (activeUtility === "under-hood") {
        const [hz, hv, cv] = await Promise.all([
          client.healthz(),
          client.health().catch(() => null),
          client.costs().catch(() => null),
        ]);
        healthData = hz;
        if (healthData.as_of_ms !== null) asOfMs = healthData.as_of_ms;
        if (hv) {
          fleetHealthData = hv.data;
          setEnvelopeMeta(hv.view, hv.tenant, hv.as_of_ms, hv.freshness, hv);
        }
        if (cv) {
          costsData = cv.data;
        }
      }
    } catch (err) {
      errorMsg = err instanceof GatewayError ? `${err.code}: ${err.message}` : String(err);
    } finally {
      loading = false;
    }
  }

  async function refreshChatSessions() {
    try {
      const [sessRes, provRes] = await Promise.all([
        client.chatSessions(),
        projectsData ? Promise.resolve(null) : client.providers().catch(() => null),
      ]);
      chatSessionsData = sessRes.data.sessions;
      if (provRes) projectsData = provRes.data.projects;
    } catch {
      // ignore transient refresh failure
    }
  }

  async function refreshHealth() {
    errorMsg = null;
    try {
      const [hz, hv, cv] = await Promise.all([
        client.healthz(),
        client.health().catch(() => null),
        client.costs().catch(() => null),
      ]);
      healthData = hz;
      if (healthData.as_of_ms !== null) asOfMs = healthData.as_of_ms;
      if (hv) {
        fleetHealthData = hv.data;
        setEnvelopeMeta(hv.view, hv.tenant, hv.as_of_ms, hv.freshness, hv);
      }
      if (cv) {
        costsData = cv.data;
      }
    } catch (err) {
      errorMsg = err instanceof GatewayError ? `${err.code}: ${err.message}` : String(err);
    }
  }

  async function runCancel(id: string) {
    cancellingId = id;
    errorMsg = null;
    try {
      await client.cancelItem(id);
      await loadCanvas();
    } catch (err) {
      if (isConfirmationRequired(err)) {
        throw err;
      }
      errorMsg = err instanceof GatewayError ? `${err.code}: ${err.message}` : String(err);
    } finally {
      cancellingId = null;
    }
  }

  function openStewardWithContext(ctx?: { project?: string | null; prompt: string; label?: string }) {
    if (ctx) {
      chatSeedSeq += 1;
      chatSeed = { id: chatSeedSeq, ...ctx };
    }
    stewardOpen = true;
    void refreshChatSessions();
  }

  async function bootstrapAuth() {
    authBusy = true;
    authError = null;
    try {
      const stored = loadStoredSession();
      if (stored) {
        client.setAccessToken(stored.access_token);
      }
      let me = await client.authMe();

      if (me.auth_required && me.supabase_url && me.supabase_anon_key && typeof window !== "undefined") {
        const params = new URLSearchParams(window.location.search);
        const code = params.get("code");
        if (code) {
          const exchanged = await exchangePkceCode(me.supabase_url, me.supabase_anon_key, code);
          client.setAccessToken(exchanged.access_token);
          window.history.replaceState({}, document.title, window.location.pathname);
          me = await client.authMe();
        } else if (window.location.hash.includes("access_token=")) {
          const parsed = parseImplicitHash(window.location.hash);
          if (parsed) {
            client.setAccessToken(parsed.access_token);
            window.history.replaceState({}, document.title, window.location.pathname + window.location.search);
            me = await client.authMe();
          }
        } else if (!me.approved && stored?.refresh_token) {
          const refreshed = await refreshAuthSession(me.supabase_url, me.supabase_anon_key, stored.refresh_token);
          if (refreshed) {
            client.setAccessToken(refreshed.access_token);
            me = await client.authMe();
          }
        }
      }

      authMeData = me;
      if (!me.auth_required) {
        authState = "ready";
      } else if (!client["accessToken"]) {
        authState = "sign-in";
      } else if (!me.approved) {
        authState = "not-approved";
      } else {
        authState = "ready";
      }
    } catch (err) {
      authError = err instanceof GatewayError ? `${err.code}: ${err.message}` : String(err);
      authState = "sign-in";
    } finally {
      authBusy = false;
    }
  }

  async function handleOAuthLogin(provider: OAuthProvider) {
    if (!authMeData?.supabase_url) {
      authError = "Supabase Auth URL is not configured.";
      return;
    }
    authBusy = true;
    authError = null;
    try {
      await startOAuthLogin(authMeData.supabase_url, provider, window.location.origin + window.location.pathname);
    } catch (err) {
      authError = err instanceof Error ? err.message : String(err);
      authBusy = false;
    }
  }

  async function handleLogout() {
    authBusy = true;
    const stored = loadStoredSession();
    await logoutSupabase(
      authMeData?.supabase_url ?? "",
      authMeData?.supabase_anon_key ?? "",
      stored?.access_token ?? null,
    );
    clearStoredSession();
    client.setAccessToken(null);
    authState = "sign-in";
    authBusy = false;
  }

  $effect(() => {
    void bootstrapAuth();
  });

  $effect(() => {
    if (authState !== "ready") return;
    void selectedScopeId;
    void activeUtility;
    void queueStatus;
    void queueBlockKind;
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
    loadCanvas();
    if (!autoRefresh) return;
    // A slow goals or oversight read must not start another wave of reads.
    const id = setInterval(() => { if (!loading) void loadCanvas(); }, 5000);
    return () => clearInterval(id);
  });
</script>

{#if authState === "checking"}
  <main class="auth-checking muted" style="min-height:100vh;display:grid;place-items:center;">Checking session…</main>
{:else if authState === "sign-in" || authState === "not-approved"}
  <AuthGateView
    mode={authState}
    reason={authMeData?.reason ?? null}
    supabaseUrl={authMeData?.supabase_url ?? null}
    busy={authBusy}
    {authError}
    onLogin={handleOAuthLogin}
    onLogout={handleLogout}
  />
{:else}
<div class="canvas-shell">
  <header class="topbar">
    <div class="brand-group">
      <div class="brand-title">Fleet Oversight</div>
      <span class="badge mono">{tenant ? `tenant: ${tenant}` : "local gateway"}</span>
      {#if inFlightCount > 0}
        <span class="badge running">{inFlightCount} running</span>
      {/if}
      {#if openAsksCount > 0}
        <span class="badge cost">{openAsksCount} needs you</span>
      {/if}
      <span class="freshness-line muted">
        {#if asOfMs !== null}
          Updated {new Date(asOfMs).toLocaleTimeString()}
        {:else}
          Connecting…
        {/if}
        {#if freshness}
          · {freshness}
        {/if}
      </span>
    </div>

    <div class="controls">
      {#if authMeData?.auth_required && authMeData.principal}
        <span class="badge mono">{authMeData.principal.display_name}</span>
        <button type="button" class="btn-ghost btn-sm" onclick={handleLogout}>Sign out</button>
      {/if}
      <button type="button" class="btn-ghost" onclick={() => openStewardWithContext()}>
        Steward Chat
      </button>
      <button type="button" onclick={() => { noticeMsg = null; newProjectOpen = true; }}>
        + New Project
      </button>
      <label class="toggle">
        <input type="checkbox" bind:checked={autoRefresh} />
        Auto-refresh (5s)
      </label>
      <button type="button" class="btn-ghost" onclick={loadCanvas} disabled={loading}>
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
    <UnfoldingCanvas
      {client}
      {oversightData}
      {scopeData}
      {todayData}
      {goalsData}
      stewardUpdate={stewardUpdateData}
      {registerData}
      {asksData}
      {queueData}
      {decisionsLogData}
      {graveyardData}
      {projectsData}
      {usersData}
      {causalityData}
      {healthData}
      {fleetHealthData}
      {costsData}
      {asOfMs}
      {freshness}
      {lastViewName}
      {lastRawPayload}
      {selectedScopeId}
      {selectedGoal}
      {selectedInitiativeSlug}
      {selectedWorkUnitId}
      {activeUtility}
      {cancellingId}
      {queueStatus}
      {queueBlockKind}
      {queueQuery}
      {queueOffset}
      {decisionStatus}
      {decisionQuery}
      {decisionOffset}
      {graveyardKind}
      {graveyardQuery}
      {graveyardOffset}
      {mapProject}
      {mapGoal}
      pageSize={PAGE_SIZE}
      onSelectScope={(id) => (selectedScopeId = id)}
      onSelectGoal={(g) => (selectedGoal = g)}
      onSelectInitiative={(slug) => (selectedInitiativeSlug = slug)}
      onSelectWorkUnit={(id) => (selectedWorkUnitId = id)}
      onSetUtility={(u) => (activeUtility = u)}
      onCancel={runCancel}
      onRefresh={loadCanvas}
      onAskSteward={openStewardWithContext}
      onQueueFilter={(status, q, blockKind = "") => {
        queueStatus = status;
        queueBlockKind = blockKind;
        queueQuery = q;
        queueOffset = 0;
      }}
      onQueuePage={(next) => (queueOffset = next)}
      onDecisionFilter={(status, q) => {
        decisionStatus = status;
        decisionQuery = q;
        decisionOffset = 0;
      }}
      onDecisionPage={(next) => (decisionOffset = next)}
      onGraveyardFilter={(kind, q) => {
        graveyardKind = kind;
        graveyardQuery = q;
        graveyardOffset = 0;
      }}
      onGraveyardPage={(next) => (graveyardOffset = next)}
      onMapFilter={(p, g) => {
        mapProject = p;
        mapGoal = g;
      }}
      onProjectsUpdated={(next) => (projectsData = next)}
      onRefreshHealth={refreshHealth}
    />
  </main>
</div>

<StewardDrawer
  {client}
  open={stewardOpen}
  sessions={chatSessionsData}
  scopes={scopeOptions}
  activeScope={activeScopeSlug}
  seedContext={chatSeed}
  {scopeLabel}
  onClose={() => (stewardOpen = false)}
  onSessionsRefresh={refreshChatSessions}
/>

<NewProjectModal
  {client}
  open={newProjectOpen}
  onClose={() => (newProjectOpen = false)}
  onCreated={async (res) => {
    newProjectOpen = false;
    noticeMsg = `Admitted project ${res.slug} (${res.orientation.goal_count} goal, ${res.orientation.initiative_count} initiative).`;
    const [provRes] = await Promise.all([
      client.providers().catch(() => null),
      loadCanvas(),
    ]);
    if (provRes) projectsData = provRes.data.projects;
  }}
/>

{/if}

<style>
  .canvas-shell {
    min-height: 100vh;
    max-width: 1280px;
    width: 100%;
    margin: 0 auto;
    padding: 20px 24px 44px;
    display: grid;
    align-content: start;
    gap: 18px;
  }
  .topbar {
    display: flex;
    justify-content: space-between;
    align-items: center;
    flex-wrap: wrap;
    gap: 14px;
    border-bottom: 1px solid var(--lung-border);
    padding-bottom: 14px;
    min-width: 0;
  }
  .brand-group {
    display: flex;
    align-items: center;
    flex-wrap: wrap;
    gap: 10px;
    min-width: 0;
  }
  .brand-title {
    font-size: 16px;
    font-weight: 650;
  }
  .freshness-line {
    font-size: 12px;
  }
  .controls {
    display: flex;
    flex-wrap: wrap;
    align-items: center;
    gap: 10px;
    min-width: 0;
  }
  .toggle {
    display: flex;
    align-items: center;
    gap: 6px;
    color: var(--lung-text-muted);
    cursor: pointer;
    font-size: 13px;
  }
  .content {
    display: grid;
    gap: 18px;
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
</style>
