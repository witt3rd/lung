<script lang="ts">
  import {
    formatDuration,
    formatPicoUsd,
    GatewayClient,
    type AskRow,
    type CausalityData,
    type DecisionsLogData,
    type FleetData,
    type GoalOverviewRow,
    type GoalsViewData,
    type GraveyardData,
    type HealthzResult,
    type InitiativeRow,
    type KpiDetailKind,
    type ProjectProviders,
    type QueueRow,
    type RegisterData,
    type ScopeNode,
    type ScopeSmell,
    type ScopeViewData,
    type StewardMentionRef,
    type StewardUpdateData,
    type TodayAttentionItem,
    type TodayData,
    type TodaySelfHealingItem,
    type UsersViewData,
  } from "./gateway";
  import DecisionDrawer from "./DecisionDrawer.svelte";
  import DeliverableViewer from "./DeliverableViewer.svelte";
  import GoalDetailView from "./GoalDetailView.svelte";
  import IncidentDrawer from "./IncidentDrawer.svelte";
  import InitiativeDrawer from "./InitiativeDrawer.svelte";
  import KpiDetailDrawer from "./KpiDetailDrawer.svelte";
  import Markdown from "./Markdown.svelte";
  import QueueView from "./QueueView.svelte";
  import DecisionsView from "./DecisionsView.svelte";
  import GraveyardView from "./GraveyardView.svelte";
  import ProvidersView from "./ProvidersView.svelte";
  import UnderHoodView from "./UnderHoodView.svelte";
  import UsersView from "./UsersView.svelte";
  import MapRelView from "./MapRelView.svelte";
  import WorkerTailViewer from "./WorkerTailViewer.svelte";
  import { shortTaskTitle } from "./taskTitle";
  import { completionPct, formatCompletionSummary, formatKrTarget, formatKrValue, krStatusClass, nextStepBadge } from "./okr";

  export type ZoomLevel = "portfolio" | "project" | "initiative" | "work-unit";
  export type UtilitySection =
    | "none"
    | "causality"
    | "queue"
    | "decisions"
    | "graveyard"
    | "providers"
    | "users"
    | "under-hood";

  let {
    client,
    scopeData,
    todayData,
    goalsData,
    stewardUpdate,
    registerData,
    asksData,
    queueData,
    decisionsLogData,
    graveyardData,
    projectsData,
    usersData,
    causalityData,
    healthData,
    asOfMs,
    freshness,
    lastViewName,
    lastRawPayload,
    selectedScopeId,
    selectedGoal,
    selectedInitiativeSlug,
    selectedWorkUnitId,
    activeUtility,
    cancellingId,
    queueStatus,
    queueQuery,
    queueOffset,
    decisionStatus,
    decisionQuery,
    decisionOffset,
    graveyardKind,
    graveyardQuery,
    graveyardOffset,
    mapProject,
    mapGoal,
    pageSize,
    onSelectScope,
    onSelectGoal,
    onSelectInitiative,
    onSelectWorkUnit,
    onSetUtility,
    onCancel,
    onRefresh,
    onAskSteward,
    onQueueFilter,
    onQueuePage,
    onDecisionFilter,
    onDecisionPage,
    onGraveyardFilter,
    onGraveyardPage,
    onMapFilter,
    onProjectsUpdated,
    onRefreshHealth,
  }: {
    client: GatewayClient;
    scopeData: ScopeViewData | null;
    todayData: TodayData | null;
    goalsData: GoalsViewData | null;
    stewardUpdate: StewardUpdateData | null;
    registerData: RegisterData | null;
    asksData: AskRow[] | null;
    queueData: FleetData | null;
    decisionsLogData: DecisionsLogData | null;
    graveyardData: GraveyardData | null;
    projectsData: ProjectProviders[] | null;
    usersData: UsersViewData | null;
    causalityData: CausalityData | null;
    healthData: HealthzResult | null;
    asOfMs: number | null;
    freshness: string | null;
    lastViewName: string;
    lastRawPayload: unknown;
    selectedScopeId: string | null;
    selectedGoal: GoalOverviewRow | null;
    selectedInitiativeSlug: string | null;
    selectedWorkUnitId: string | null;
    activeUtility: UtilitySection;
    cancellingId: string | null;
    queueStatus: string;
    queueQuery: string;
    queueOffset: number;
    decisionStatus: string;
    decisionQuery: string;
    decisionOffset: number;
    graveyardKind: string;
    graveyardQuery: string;
    graveyardOffset: number;
    mapProject: string;
    mapGoal: string;
    pageSize: number;
    onSelectScope: (scopeId: string | null) => void;
    onSelectGoal: (goal: GoalOverviewRow | null) => void;
    onSelectInitiative: (slug: string | null) => void;
    onSelectWorkUnit: (itemId: string | null) => void;
    onSetUtility: (section: UtilitySection) => void;
    onCancel: (id: string) => Promise<void>;
    onRefresh: () => Promise<void>;
    onAskSteward: (ctx: { project?: string | null; prompt: string; label?: string }) => void;
    onQueueFilter: (status: string, q: string) => void;
    onQueuePage: (offset: number) => void;
    onDecisionFilter: (status: string, q: string) => void;
    onDecisionPage: (offset: number) => void;
    onGraveyardFilter: (kind: string, q: string) => void;
    onGraveyardPage: (offset: number) => void;
    onMapFilter: (project: string, goal: string) => void;
    onProjectsUpdated: (next: ProjectProviders[]) => void;
    onRefreshHealth: () => Promise<void>;
  } = $props();

  let selectedAsk = $state<{ id: string; title: string; reason_code: string; priority_rank?: number } | null>(null);
  let selectedIncidentId = $state<string | null>(null);
  let selectedItemId = $state<string | null>(null);
  let drawerInitiative = $state<InitiativeRow | null>(null);
  let tailItem = $state<{ id: string; host: string | null } | null>(null);
  let confirmCancelId = $state<string | null>(null);
  let kpiDetailKind = $state<KpiDetailKind | null>(null);
  let inFlightSection = $state<HTMLElement | null>(null);
  let needsYouSection = $state<HTMLElement | null>(null);

  const scopeNodes = $derived(scopeData?.nodes ?? []);
  const scopeEdges = $derived(scopeData?.edges ?? []);
  const scopeSmells = $derived(scopeData?.smells ?? []);
  const deliverables = $derived(scopeData?.deliverables ?? []);
  const objectiveLinks = $derived(scopeData?.objective_links ?? []);

  const rollupByScope = $derived.by(() => {
    const map = new Map<string, { reachable: number; queued: number; active: number; deliverables: number }>();
    for (const r of scopeData?.rollups ?? []) {
      map.set(r.scope_id, {
        reachable: r.reachable_count,
        queued: r.queued_items,
        active: r.active_slots,
        deliverables: r.deliverables_count,
      });
    }
    return map;
  });

  const activeScopeNode = $derived.by((): ScopeNode | null => {
    if (selectedScopeId) {
      return scopeNodes.find((n) => n.scope_id === selectedScopeId || n.slug === selectedScopeId) ?? null;
    }
    if (scopeData?.selected_scope) return scopeData.selected_scope;
    if (scopeData?.root_scope_id) {
      return scopeNodes.find((n) => n.scope_id === scopeData.root_scope_id) ?? null;
    }
    return scopeNodes[0] ?? null;
  });

  const childScopes = $derived.by((): ScopeNode[] => {
    const curId = activeScopeNode?.scope_id ?? scopeData?.root_scope_id ?? null;
    if (!curId) return scopeNodes.filter((n) => n.kind === "project" || n.kind === "org_unit");
    const childIds = new Set(
      scopeEdges
        .filter((e) => e.parent_scope_id === curId && e.edge_kind === "contains")
        .map((e) => e.child_scope_id),
    );
    return scopeNodes.filter((n) => childIds.has(n.scope_id));
  });

  const scopePath = $derived.by((): ScopeNode[] => {
    if (!activeScopeNode) return [];
    const parentByChild = new Map<string, string>();
    for (const e of scopeEdges) {
      if (e.edge_kind === "contains") {
        parentByChild.set(e.child_scope_id, e.parent_scope_id);
      }
    }
    const byId = new Map(scopeNodes.map((n) => [n.scope_id, n]));
    const chain: ScopeNode[] = [];
    const seen = new Set<string>();
    let cur: ScopeNode | undefined = activeScopeNode;
    while (cur && !seen.has(cur.scope_id)) {
      seen.add(cur.scope_id);
      chain.unshift(cur);
      const pid = parentByChild.get(cur.scope_id);
      cur = pid ? byId.get(pid) : undefined;
    }
    return chain;
  });

  const zoomLevel = $derived.by((): ZoomLevel => {
    if (selectedWorkUnitId) return "work-unit";
    if (selectedInitiativeSlug) return "initiative";
    if (selectedScopeId && activeScopeNode && activeScopeNode.kind !== "portfolio") return "project";
    return "portfolio";
  });

  const sortedGoals = $derived.by(() => {
    const list = [...(goalsData?.goals ?? [])];
    list.sort((a, b) => a.priority - b.priority || a.slug.localeCompare(b.slug));
    if (activeScopeNode?.project_id) {
      const scoped = list.filter((g) => g.project_id === activeScopeNode.project_id);
      if (scoped.length > 0) return scoped;
    }
    return list;
  });

  const goalTotals = $derived.by(() => {
    let workers = 0;
    let spend24h = 0n;
    for (const g of sortedGoals) {
      workers += g.allocation.active_workers;
      spend24h += BigInt(g.allocation.spend_24h_pico);
    }
    return { workers, spend24h };
  });

  function goalSharePct(g: GoalOverviewRow): number {
    if (goalTotals.workers > 0) return Math.round((g.allocation.active_workers / goalTotals.workers) * 100);
    if (goalTotals.spend24h > 0n) return Number((BigInt(g.allocation.spend_24h_pico) * 100n) / goalTotals.spend24h);
    return sortedGoals.length > 0 ? Math.round(100 / sortedGoals.length) : 0;
  }

  function scopeDisplayName(id: string): string {
    const n = scopeNodes.find((x) => x.scope_id === id || x.slug === id);
    return n ? `${n.title} (${n.slug})` : id;
  }

  function smellLabel(s: ScopeSmell): string {
    const label = scopeDisplayName(s.scope_id);
    if (s.kind === "unlinked_scope") return `Unlinked scope: ${label}`;
    if (s.kind === "orphan_initiative") return `Orphan initiative: ${s.initiative_id ?? label}`;
    return `Misaligned allocation on ${label}${s.reason ? ` (${s.reason})` : ""}`;
  }

  function healingBadgeClass(status: string): string {
    if (status === "resolved" || status === "landed") return "progress";
    if (status === "investigating" || status === "fix_queued" || status === "claimed") return "running";
    return "cost";
  }

  function healingTitle(entry: TodaySelfHealingItem): string {
    if (entry.kind === "incident") {
      const fix = entry.resolved_by_commit ? ` -> fixed in ${entry.resolved_by_commit}` : "";
      return `${shortTaskTitle(entry.title)} (${entry.occurrence_count}x)${fix}`;
    }
    const target = shortTaskTitle(entry.item_title) || entry.item_slug || entry.item_id;
    const commit = entry.resolved_by_commit ? ` (${entry.resolved_by_commit})` : "";
    return `${target}${commit}: ${entry.remediation_note || "auto-remediated"}`;
  }

  function openAttention(item: TodayAttentionItem) {
    if (item.kind === "ask") {
      selectedIncidentId = null;
      selectedItemId = null;
      selectedAsk = {
        id: item.id,
        title: item.title,
        reason_code: item.reason_code,
        priority_rank: item.priority_rank,
      };
      return;
    }
    selectedAsk = null;
    selectedIncidentId = null;
    selectedItemId = item.id;
  }

  function openSelfHealing(entry: TodaySelfHealingItem) {
    selectedAsk = null;
    if (entry.kind === "incident") {
      selectedItemId = null;
      selectedIncidentId = entry.incident_id;
    } else {
      selectedIncidentId = null;
      selectedItemId = entry.item_id;
    }
  }

  function openMention(ref: StewardMentionRef) {
    if (ref.kind === "initiative") {
      onSelectInitiative(ref.id);
    } else if (ref.kind === "incident") {
      selectedIncidentId = ref.id;
    } else if (ref.kind === "item") {
      onSelectWorkUnit(ref.id);
    } else {
      onSetUtility("decisions");
    }
  }

  async function confirmCancel(id: string) {
    await onCancel(id);
    confirmCancelId = null;
  }

  function drillFleet() {
    if (todayData && todayData.in_flight.length > 0 && !tailItem) {
      const first = todayData.in_flight[0];
      tailItem = { id: first.item, host: first.host };
    }
    inFlightSection?.scrollIntoView({ behavior: "smooth", block: "start" });
  }

  function drillNeedsYou() {
    const firstAsk =
      todayData?.needs_attention.find((it) => it.kind === "ask") ??
      openAsks[0];
    if (firstAsk) {
      if ("ask_id" in firstAsk) {
        selectedIncidentId = null;
        selectedItemId = null;
        selectedAsk = {
          id: firstAsk.ask_id,
          title: firstAsk.question,
          reason_code: firstAsk.reason_code,
          priority_rank: firstAsk.priority_rank,
        };
      } else {
        openAttention(firstAsk);
      }
      return;
    }
    needsYouSection?.scrollIntoView({ behavior: "smooth", block: "start" });
  }

  const initiativesList = $derived(registerData?.initiatives ?? []);
  const openAsks = $derived(asksData ?? []);
  const needsYouCount = $derived(todayData ? todayData.needs_attention.length : openAsks.length);

  const stewardBriefs = $derived.by(() => {
    const all = stewardUpdate?.reports && stewardUpdate.reports.length > 0
      ? stewardUpdate.reports
      : stewardUpdate?.report
        ? [stewardUpdate.report]
        : [];
    if (all.length === 0) return [];
    const descendantProjects = new Set<string>();
    const curId = activeScopeNode?.scope_id ?? scopeData?.root_scope_id ?? null;
    if (curId && scopeNodes.length > 0) {
      const queue = [curId];
      const visited = new Set<string>();
      while (queue.length > 0) {
        const id = queue.shift()!;
        if (visited.has(id)) continue;
        visited.add(id);
        const node = scopeNodes.find((n) => n.scope_id === id);
        if (node?.project_id) descendantProjects.add(node.project_id);
        if (node?.slug) descendantProjects.add(node.slug);
        for (const edge of scopeEdges) {
          if (edge.parent_scope_id === id && !visited.has(edge.child_scope_id)) {
            queue.push(edge.child_scope_id);
          }
        }
      }
    }
    const filtered = descendantProjects.size > 0
      ? all.filter((r) => descendantProjects.has(r.project_id) || (r.project && descendantProjects.has(r.project)))
      : all;
    return filtered.length > 0 ? filtered : all;
  });

  function isCounterSummaryText(text: string): boolean {
    const t = text.trim();
    return t.startsWith("scoreboard:") && t.includes("|") && t.includes("changed:") && t.includes("open:");
  }

  function briefBodyMarkdown(rep: { narrative: string; summary_text: string; steward: string; project: string | null }): string {
    const narrative = rep.narrative.trim();
    if (narrative && !isCounterSummaryText(narrative)) return narrative;
    const summary = rep.summary_text.trim();
    if (summary && !isCounterSummaryText(summary)) return summary;
    const target = rep.project ? `project \`${rep.project}\`` : "this scope";
    return `Steward \`${rep.steward}\` is monitoring ${target}. No verbal plan assessment has been published for the latest cycle yet.`;
  }

  function formatBriefTime(ts: number): string {
    if (!ts) return "";
    return new Date(ts * 1000).toLocaleString();
  }
</script>

<div class="unfolding-canvas">
  <!-- Breadcrumb Scope Zoom Bar -->
  <nav class="scope-breadcrumbs" aria-label="Scope zoom breadcrumbs">
    <button
      type="button"
      class="crumb-btn"
      class:active={zoomLevel === "portfolio" && activeUtility === "none" && !selectedGoal}
      onclick={() => {
        onSelectScope(null);
        onSelectGoal(null);
        onSelectInitiative(null);
        onSelectWorkUnit(null);
        onSetUtility("none");
      }}
    >
      Root Portfolio
    </button>

    {#each scopePath as node (node.scope_id)}
      {#if node.kind !== "portfolio"}
        <span class="crumb-sep" aria-hidden="true">→</span>
        <button
          type="button"
          class="crumb-btn"
          class:active={zoomLevel === "project" && activeScopeNode?.scope_id === node.scope_id}
          onclick={() => {
            onSelectScope(node.scope_id);
            onSelectGoal(null);
            onSelectInitiative(null);
            onSelectWorkUnit(null);
            onSetUtility("none");
          }}
        >
          {node.title || node.slug}
        </button>
      {/if}
    {/each}

    {#if selectedGoal}
      <span class="crumb-sep" aria-hidden="true">→</span>
      <button
        type="button"
        class="crumb-btn"
        class:active={!selectedInitiativeSlug && !selectedWorkUnitId}
        onclick={() => {
          onSelectInitiative(null);
          onSelectWorkUnit(null);
        }}
      >
        {selectedGoal.slug}
      </button>
    {/if}

    {#if selectedInitiativeSlug}
      <span class="crumb-sep" aria-hidden="true">→</span>
      <button
        type="button"
        class="crumb-btn"
        class:active={zoomLevel === "initiative"}
        onclick={() => onSelectWorkUnit(null)}
      >
        {selectedInitiativeSlug}
      </button>
    {/if}

    {#if selectedWorkUnitId}
      <span class="crumb-sep" aria-hidden="true">→</span>
      <span class="crumb-btn active mono">{selectedWorkUnitId}</span>
    {/if}

    <div class="utility-pills">
      <button type="button" class="btn-ghost btn-sm" class:pill-active={activeUtility === "causality"} onclick={() => onSetUtility(activeUtility === "causality" ? "none" : "causality")}>
        Causality
      </button>
      <button type="button" class="btn-ghost btn-sm" class:pill-active={activeUtility === "queue"} onclick={() => onSetUtility(activeUtility === "queue" ? "none" : "queue")}>
        Queue ({queueData?.total ?? 0})
      </button>
      <button type="button" class="btn-ghost btn-sm" class:pill-active={activeUtility === "decisions"} onclick={() => onSetUtility(activeUtility === "decisions" ? "none" : "decisions")}>
        Decisions
      </button>
      <button type="button" class="btn-ghost btn-sm" class:pill-active={activeUtility === "graveyard"} onclick={() => onSetUtility(activeUtility === "graveyard" ? "none" : "graveyard")}>
        Graveyard
      </button>
      <button type="button" class="btn-ghost btn-sm" class:pill-active={activeUtility === "providers"} onclick={() => onSetUtility(activeUtility === "providers" ? "none" : "providers")}>
        Providers
      </button>
      <button type="button" class="btn-ghost btn-sm" class:pill-active={activeUtility === "users"} onclick={() => onSetUtility(activeUtility === "users" ? "none" : "users")}>
        Users
      </button>
      <button type="button" class="btn-ghost btn-sm" class:pill-active={activeUtility === "under-hood"} onclick={() => onSetUtility(activeUtility === "under-hood" ? "none" : "under-hood")}>
        Hood
      </button>
    </div>
  </nav>

  <!-- Selective Utility Lens (when toggled) -->
  {#if activeUtility === "causality"}
    <MapRelView
      {client}
      data={causalityData}
      projectFilter={mapProject}
      goalFilter={mapGoal}
      onFilterChange={onMapFilter}
      {onRefresh}
      {onAskSteward}
    />
  {:else if activeUtility === "queue"}
    <QueueView
      data={queueData}
      statusFilter={queueStatus}
      searchQuery={queueQuery}
      offset={queueOffset}
      limit={pageSize}
      {cancellingId}
      onFilterChange={onQueueFilter}
      onPageChange={onQueuePage}
      {onCancel}
    />
  {:else if activeUtility === "decisions"}
    <DecisionsView
      data={decisionsLogData}
      statusFilter={decisionStatus}
      searchQuery={decisionQuery}
      offset={decisionOffset}
      limit={pageSize}
      onFilterChange={onDecisionFilter}
      onPageChange={onDecisionPage}
    />
  {:else if activeUtility === "graveyard"}
    <GraveyardView
      {client}
      data={graveyardData}
      kindFilter={graveyardKind}
      searchQuery={graveyardQuery}
      offset={graveyardOffset}
      limit={pageSize}
      onFilterChange={onGraveyardFilter}
      onPageChange={onGraveyardPage}
      onNavigateDecisions={(q) => {
        onDecisionFilter("", q);
        onSetUtility("decisions");
      }}
      {onAskSteward}
    />
  {:else if activeUtility === "providers"}
    <ProvidersView {client} projects={projectsData} onUpdated={onProjectsUpdated} />
  {:else if activeUtility === "users"}
    <UsersView {client} data={usersData} {onRefresh} />
  {:else if activeUtility === "under-hood"}
    <UnderHoodView
      health={healthData}
      {asOfMs}
      {freshness}
      {lastViewName}
      rawPayload={lastRawPayload}
      onRefreshHealth={onRefreshHealth}
    />
  {:else if selectedGoal}
    <GoalDetailView
      {client}
      goalId={selectedGoal.goal_id}
      summary={selectedGoal}
      onBack={() => onSelectGoal(null)}
      {onRefresh}
      {onAskSteward}
    />
  {:else}
    <!-- Primary Unfolding Canvas -->

    <!-- 1. 5-Second Telemetry Strip -->
    {#if todayData}
      <section class="kpi-grid" aria-label="Fleet status summary">
        <button type="button" class="kpi-card kpi-interactive" onclick={drillFleet}>
          <div class="kpi-head-row">
            <span class="kpi-label">Fleet</span>
            <span class="kpi-drill-hint">In-Flight →</span>
          </div>
          <div class="kpi-value">
            {todayData.kpis.fleet.total_slots !== null
              ? `${todayData.kpis.fleet.active} / ${todayData.kpis.fleet.total_slots} slots`
              : `${todayData.kpis.fleet.active} active`}
          </div>
          <div class="kpi-context">{todayData.kpis.fleet.status}</div>
        </button>

        <div class="kpi-card kpi-progress-card">
          <div class="kpi-head-row">
            <span class="kpi-label">Progress (24h)</span>
            <span class="kpi-drill-hint">24h Breakdown</span>
          </div>
          <div class="kpi-split-actions">
            <button
              type="button"
              class="kpi-split-btn kpi-value kpi-progress"
              onclick={() => (kpiDetailKind = "landed")}
            >
              {todayData.kpis.finished_24h.landed} landed
            </button>
            <button
              type="button"
              class="kpi-split-btn kpi-context"
              class:kpi-failure-btn={todayData.kpis.finished_24h.blocked > 0}
              onclick={() => (kpiDetailKind = "blocked")}
            >
              <span class:kpi-failure={todayData.kpis.finished_24h.blocked > 0}>
                {todayData.kpis.finished_24h.blocked} blocked
              </span>
              <span class="kpi-inline-arrow">→</span>
            </button>
          </div>
        </div>

        <button
          type="button"
          class="kpi-card kpi-interactive"
          class:kpi-warn-card={todayData.kpis.needs_you > 0}
          onclick={drillNeedsYou}
        >
          <div class="kpi-head-row">
            <span class="kpi-label">Needs You</span>
            <span class="kpi-drill-hint">Decisions →</span>
          </div>
          <div class="kpi-value">{todayData.kpis.needs_you}</div>
          <div class="kpi-context">
            {todayData.kpis.needs_you === 1 ? "1 open decision" : `${todayData.kpis.needs_you} open decisions`}
          </div>
        </button>

        <button type="button" class="kpi-card kpi-interactive" onclick={() => (kpiDetailKind = "cost")}>
          <div class="kpi-head-row">
            <span class="kpi-label">Cost (24h)</span>
            <span class="kpi-drill-hint">Breakdown →</span>
          </div>
          <div class="kpi-value kpi-cost">{todayData.kpis.spend_24h_usd}</div>
          <div class="kpi-context">exact pico-USD spend</div>
        </button>
      </section>
    {:else}
      <section class="panel"><p class="muted">Loading fleet overview…</p></section>
    {/if}

    <!-- 2. Scope Zoom Grid & Structural Smells -->
    {#if scopeNodes.length > 0 || scopeSmells.length > 0}
      <section class="panel" aria-label="Scope hierarchy and structural smells">
        <div class="panel-head">
          <div>
            <h2>{activeScopeNode ? activeScopeNode.title : "Portfolio Scope"}</h2>
            <p class="muted">
              Zoom into a project or library scope, inspect OKR objective links, and resolve structural smells.
            </p>
          </div>
          <div class="scope-meta-badges">
            {#if scopeData?.pgmq_attached}
              <span class="badge progress">pgmq attached</span>
            {/if}
            {#if scopeSmells.length > 0}
              <span class="badge failure">{scopeSmells.length} structural smells</span>
            {:else}
              <span class="badge progress">0 smells</span>
            {/if}
          </div>
        </div>

        {#if scopeSmells.length > 0}
          <div class="smells-strip" role="region" aria-label="Structural smells">
            {#each scopeSmells as smell, idx (`${smell.kind}-${smell.scope_id}-${idx}`)}
              <button
                type="button"
                class="smell-chip"
                onclick={() => onSelectScope(smell.scope_id)}
              >
                <span class="badge failure">{smell.kind}</span>
                <span>{smellLabel(smell)}</span>
              </button>
            {/each}
          </div>
        {/if}

        {#if childScopes.length > 0}
          <div class="scope-grid">
            {#each childScopes as node (node.scope_id)}
              {@const rollup = rollupByScope.get(node.scope_id)}
              <button
                type="button"
                class="scope-card"
                onclick={() => onSelectScope(node.scope_id)}
              >
                <div class="row-between">
                  <span class="badge">{node.kind}</span>
                  <span class="muted mono">{node.slug}</span>
                </div>
                <div class="scope-title">{node.title}</div>
                <div class="scope-stats muted">
                  <span>{rollup?.active ?? 0} active</span>
                  <span>· {rollup?.queued ?? 0} queued</span>
                  <span class="kpi-progress">· {rollup?.deliverables ?? 0} deliverables</span>
                </div>
                {#if node.budget_pico}
                  <div class="muted mono">Budget: {formatPicoUsd(node.budget_pico)}</div>
                {/if}
              </button>
            {/each}
          </div>
        {/if}
      </section>
    {/if}

    <!-- 3. OKR Ladder (Goals + Objective Links + Initiatives) -->
    <section class="panel" aria-label="OKR ladder">
      <div class="panel-head">
        <div>
          <h2>OKR Ladder</h2>
          <p class="muted">
            Prioritized objectives, resource share, and linked initiatives. Click any goal or initiative to zoom in.
          </p>
        </div>
        <span class="muted">{sortedGoals.length} goals · {objectiveLinks.length} links</span>
      </div>

      {#if sortedGoals.length === 0}
        <p class="muted">No goals configured in this scope.</p>
      {:else}
        <div class="okr-ladder">
          {#each sortedGoals as g (g.goal_id)}
            {@const pct = goalSharePct(g)}
            {@const donePct = completionPct(g.items_split)}
            {@const linkedInis = initiativesList.filter((i) => i.goal_slug === g.slug)}
            <div class="okr-node">
              <div class="okr-goal-head">
                <button type="button" class="okr-goal-btn" onclick={() => onSelectGoal(g)}>
                  <span class="badge">P{g.priority}</span>
                  <span class="mono muted">{g.slug}</span>
                  <span class="okr-goal-title">{g.title}</span>
                </button>
                <div class="okr-goal-metrics muted">
                  <span class="kpi-progress mono">{formatCompletionSummary(g.items_split)}</span>
                  <span>{g.allocation.active_workers} workers ({pct}%)</span>
                  <span class="kpi-cost mono">{formatPicoUsd(g.allocation.spend_24h_pico)} (24h)</span>
                  <span>{g.horizon || "ongoing"}</span>
                </div>
              </div>
              {#if g.key_results.length > 0}
                <div class="kr-pills" aria-label="Key Results">
                  {#each g.key_results as kr (kr.kr_id)}
                    <span
                      class="badge kr-pill {krStatusClass(kr.status)}"
                      title={`${kr.label}: ${formatKrValue(kr.current, kr.unit)} vs target ${formatKrTarget(kr)} (${kr.status})`}
                    >
                      <span class="kr-label">{kr.label}</span>
                      <strong class="mono">{formatKrValue(kr.current, kr.unit)}</strong>
                      <span class="kr-sep">/</span>
                      <span class="mono">{formatKrTarget(kr)}</span>
                    </span>
                  {/each}
                </div>
              {/if}
              <div class="okr-bar" aria-label={`${formatCompletionSummary(g.items_split)} (${donePct}%)`}>
                <div class="okr-bar-fill" style={`width: ${donePct}%`}></div>
              </div>
              {#if g.initiatives.items.length > 0 || linkedInis.length > 0}
                <div class="okr-children">
                  {#each g.initiatives.items as ini (ini.initiative_id)}
                    {@const iniPct = completionPct(ini.items_split)}
                    {@const nextBadge = nextStepBadge(ini.next_step)}
                    <button
                      type="button"
                      class="okr-ini-chip"
                      title={`${ini.title} — ${formatCompletionSummary(ini.items_split)}${nextBadge?.label ? ` · Next: ${nextBadge?.label}` : ""}`}
                      onclick={() => {
                        onSelectInitiative(ini.slug);
                        drawerInitiative = {
                          slug: ini.slug,
                          goal_slug: g.slug,
                          title: ini.title,
                          status: ini.status,
                          next_step: ini.next_step,
                          waits_on: "",
                          priority: ini.priority,
                        };
                      }}
                    >
                      <span class="badge {ini.status === 'active' ? 'running' : ini.status === 'completed' ? 'progress' : 'cost'}">
                        {ini.status}
                      </span>
                      <span class="okr-ini-main">
                        <span class="okr-ini-top">
                          <span>{ini.title}</span>
                          <span class="muted mono">{ini.slug}</span>
                        </span>
                        <span class="okr-ini-meta muted">
                          {#if ini.items_split}
                            <span class="mono">{formatCompletionSummary(ini.items_split)}</span>
                          {:else}
                            <span class="mono muted">p{ini.priority}</span>
                          {/if}
                          {#if nextBadge}
                            <span class="badge {nextBadge.tone}">{nextBadge.label}</span>
                          {/if}
                        </span>
                        <span class="okr-ini-bar" aria-hidden="true">
                          <span class="okr-ini-bar-fill" style={`width: ${iniPct}%`}></span>
                        </span>
                      </span>
                    </button>
                  {/each}
                </div>
              {/if}
            </div>
          {/each}
        </div>
      {/if}
    </section>

    <!-- 4a. Needs You (full-width band, hidden when 0) -->
    {#if needsYouCount > 0}
      <section class="panel" aria-label="Needs you" bind:this={needsYouSection}>
        <div class="panel-head">
          <div>
            <h2>Needs You</h2>
            <p class="muted">Open operator decisions.</p>
          </div>
          <span class="badge cost">{needsYouCount} open</span>
        </div>
        {#if todayData && todayData.needs_attention.length > 0}
          <ul class="attention-list">
            {#each todayData.needs_attention as item (`${item.kind}:${item.id}`)}
              <li>
                <button type="button" class="attention-row" onclick={() => openAttention(item)}>
                  <span class="row-main">
                    <span class="badge" class:cost={item.kind === "ask"} class:failure={item.kind !== "ask"}>
                      {item.kind === "ask" ? item.reason_code || "ask" : item.kind}
                    </span>
                    <span class="attention-title">{shortTaskTitle(item.title)}</span>
                  </span>
                  <span class="muted mono">{item.id}</span>
                </button>
              </li>
            {/each}
          </ul>
        {:else}
          <ul class="attention-list">
            {#each openAsks as ask (ask.ask_id)}
              <li>
                <button
                  type="button"
                  class="attention-row"
                  onclick={() => (selectedAsk = { id: ask.ask_id, title: ask.question, reason_code: ask.reason_code, priority_rank: ask.priority_rank })}
                >
                  <span class="row-main">
                    <span class="badge cost">{ask.reason_code || "ask"}</span>
                    <span class="attention-title">{ask.question}</span>
                  </span>
                  <span class="muted mono">{ask.ask_id}</span>
                </button>
              </li>
            {/each}
          </ul>
        {/if}
      </section>
    {/if}

    <!-- 4b. Steward Briefs (full-width band, one card per descendant steward) -->
    <section class="panel" aria-label="Steward briefs">
      <div class="panel-head">
        <div>
          <h2>Steward Briefs</h2>
          <p class="muted">Verbal assessment, rationale, and priorities from descendant stewards.</p>
        </div>
        <span class="badge insight">{stewardBriefs.length} {stewardBriefs.length === 1 ? "steward" : "stewards"}</span>
      </div>
      {#if stewardBriefs.length === 0}
        <p class="muted">No steward briefs reported yet.</p>
      {:else}
        <div class="briefs-grid">
          {#each stewardBriefs as brief (brief.report_id)}
            <article class="brief-card">
              <div class="panel-head">
                <div>
                  <div class="brief-meta">
                    <span class="badge insight mono">{brief.steward}</span>
                    {#if brief.project}
                      <span class="badge mono">{brief.project}</span>
                    {/if}
                    {#if brief.reported_at}
                      <span class="muted">{formatBriefTime(brief.reported_at)}</span>
                    {/if}
                  </div>
                </div>
                <button
                  type="button"
                  class="btn-ghost btn-sm"
                  onclick={() =>
                    onAskSteward({
                      project: brief.project ?? null,
                      label: `Brief · ${brief.steward}`,
                      prompt: `Following up on the latest brief from ${brief.steward}: "${briefBodyMarkdown(brief)}"`,
                    })}
                >
                  Ask Steward
                </button>
              </div>
              <div class="insight-box">
                <Markdown text={briefBodyMarkdown(brief)} />
              </div>
              {#if brief.mentioned_refs.length > 0}
                <div class="mention-chips">
                  {#each brief.mentioned_refs as ref (`${ref.kind}:${ref.id}`)}
                    <button type="button" class="btn-ghost btn-sm" onclick={() => openMention(ref)}>
                      <span class="badge insight">{ref.kind}</span>
                      <span>{ref.label}</span>
                    </button>
                  {/each}
                </div>
              {/if}
            </article>
          {/each}
        </div>
      {/if}
    </section>

    <!-- 5. In-Flight Work & Live Worker Tail -->
    {#if todayData}
      <section class="panel" aria-label="In flight right now" bind:this={inFlightSection}>
        <div class="panel-head">
          <div>
            <h2>In Flight &amp; Live Worker Tail</h2>
            <p class="muted">Active worker leases. Click Tail to stream live journal events.</p>
          </div>
          <span class="badge running">{todayData.in_flight.length} running</span>
        </div>

        {#if todayData.in_flight.length === 0}
          <p class="muted">No tasks currently running.</p>
        {:else}
          <div class="table-wrap">
            <table>
              <thead>
                <tr><th>Host</th><th>Work Unit</th><th>Age</th><th>Actions</th></tr>
              </thead>
              <tbody>
                {#each todayData.in_flight as w (`${w.host}:${w.item}`)}
                  <tr>
                    <td class="mono">{w.host}</td>
                    <td>
                      <button type="button" class="link-btn mono" onclick={() => { selectedItemId = w.item; onSelectWorkUnit(w.item); }}>
                        {w.item}
                      </button>
                    </td>
                    <td>{formatDuration(w.age_seconds)}</td>
                    <td>
                      <span class="confirm-row">
                        <button
                          type="button"
                          class="btn-ghost btn-sm"
                          onclick={() => (tailItem = tailItem?.id === w.item ? null : { id: w.item, host: w.host })}
                        >
                          {tailItem?.id === w.item ? "Hide Tail" : "Live Tail"}
                        </button>
                        <button type="button" class="btn-ghost btn-sm" onclick={() => { selectedItemId = w.item; onSelectWorkUnit(w.item); }}>
                          Inspect
                        </button>
                        {#if confirmCancelId === w.item}
                          <button type="button" class="btn-danger btn-sm" onclick={() => confirmCancel(w.item)} disabled={cancellingId === w.item}>
                            {cancellingId === w.item ? "Cancelling…" : "Confirm"}
                          </button>
                          <button type="button" class="btn-ghost btn-sm" onclick={() => (confirmCancelId = null)}>Keep</button>
                        {:else}
                          <button type="button" class="btn-ghost btn-sm" onclick={() => (confirmCancelId = w.item)}>Cancel</button>
                        {/if}
                      </span>
                    </td>
                  </tr>
                {/each}
              </tbody>
            </table>
          </div>
        {/if}

        {#if tailItem}
          <WorkerTailViewer
            {client}
            itemId={tailItem.id}
            host={tailItem.host}
            onClose={() => (tailItem = null)}
          />
        {/if}
      </section>
    {/if}

    <!-- 6. Self-Healing Narrative Cases (collapsed by default so main story stays focused) -->
    {#if todayData && todayData.self_healing.length > 0}
      <details class="story-disclosure">
        <summary class="story-disclosure-summary">
          <span><strong>System Self-Healing</strong> · {todayData.self_healing.length} recent cases handled automatically</span>
          <span class="muted">Click to inspect</span>
        </summary>
      <section class="panel" aria-label="Self-healing narrative cases">
        <div class="panel-head">
          <div>
            <h2>Self-Healing Cases</h2>
            <p class="muted">Symptom → Root Cause → Action → Prevention. Click any case to inspect full narrative.</p>
          </div>
          <span class="badge insight">{todayData.self_healing.length} cases</span>
        </div>
        <ul class="attention-list">
          {#each todayData.self_healing as entry (entry.kind === "incident" ? `inc:${entry.incident_id}` : `rem:${entry.item_id}:${entry.at}`)}
            <li>
              <button type="button" class="attention-row" onclick={() => openSelfHealing(entry)}>
                <span class="row-main">
                  <span class="badge {healingBadgeClass(entry.status)}">{entry.status}</span>
                  <span class="attention-title">{healingTitle(entry)}</span>
                </span>
                <span class="muted mono">{entry.kind === "incident" ? entry.pattern_key : (entry.item_slug || "auto-retry")}</span>
              </button>
            </li>
          {/each}
        </ul>
      </section>
      </details>
    {/if}

    <!-- 7. Deliverable Viewer (collapsed by default) -->
    {#if deliverables.length > 0}
      <details class="story-disclosure">
        <summary class="story-disclosure-summary">
          <span><strong>Completed Work &amp; Deliverables</strong> · {deliverables.length} recent verified commits</span>
          <span class="muted">Click to browse</span>
        </summary>
        <DeliverableViewer
          {deliverables}
          onSelectItem={(id) => {
            selectedItemId = id;
            onSelectWorkUnit(id);
          }}
          {onAskSteward}
        />
      </details>
    {/if}
  {/if}
</div>

<DecisionDrawer
  {client}
  askId={selectedAsk?.id ?? null}
  summary={selectedAsk}
  onClose={() => (selectedAsk = null)}
  onAnswered={onRefresh}
  onAskSteward={(ctx) => {
    selectedAsk = null;
    onAskSteward(ctx);
  }}
/>

<IncidentDrawer
  {client}
  incidentId={selectedIncidentId}
  itemId={selectedItemId}
  {cancellingId}
  onClose={() => {
    selectedIncidentId = null;
    selectedItemId = null;
    onSelectWorkUnit(null);
  }}
  {onCancel}
  onAskSteward={(ctx) => {
    selectedIncidentId = null;
    selectedItemId = null;
    onAskSteward(ctx);
  }}
/>

<InitiativeDrawer
  {client}
  slug={selectedInitiativeSlug}
  summary={drawerInitiative}
  onClose={() => {
    drawerInitiative = null;
    onSelectInitiative(null);
  }}
  onSelectAsk={(askId) => {
    drawerInitiative = null;
    onSelectInitiative(null);
    selectedAsk = { id: askId, title: "", reason_code: "" };
  }}
  onSelectItem={(itemId) => {
    drawerInitiative = null;
    onSelectInitiative(null);
    selectedItemId = itemId;
    onSelectWorkUnit(itemId);
  }}
  onAskSteward={(ctx) => {
    drawerInitiative = null;
    onSelectInitiative(null);
    onAskSteward(ctx);
  }}
/>

<KpiDetailDrawer
  {client}
  kind={kpiDetailKind}
  onClose={() => (kpiDetailKind = null)}
  onSelectKind={(next) => (kpiDetailKind = next)}
  onSelectItem={(itemId) => {
    kpiDetailKind = null;
    selectedIncidentId = null;
    selectedItemId = itemId;
    onSelectWorkUnit(itemId);
  }}
  onSelectIncident={(incidentId) => {
    kpiDetailKind = null;
    selectedItemId = null;
    selectedIncidentId = incidentId;
  }}
/>

<style>
  .unfolding-canvas {
    display: grid;
    gap: 18px;
    min-width: 0;
  }
  .scope-breadcrumbs {
    display: flex;
    align-items: center;
    flex-wrap: wrap;
    gap: 6px;
    padding: 10px 14px;
    background: var(--lung-surface);
    border: 1px solid var(--lung-border);
    border-radius: var(--lung-radius);
    min-width: 0;
  }
  .crumb-btn {
    background: transparent;
    color: var(--lung-text-muted);
    border: 1px solid transparent;
    padding: 4px 8px;
    border-radius: var(--lung-radius-sm);
    font-size: 13px;
    font-weight: 500;
  }
  .crumb-btn:hover {
    background: var(--lung-surface-muted);
    color: var(--lung-text);
  }
  .crumb-btn.active {
    background: var(--lung-surface-muted);
    border-color: var(--lung-border-strong);
    color: var(--lung-text);
    font-weight: 600;
  }
  .crumb-sep {
    color: var(--lung-text-subtle);
    font-size: 12px;
  }
  .utility-pills {
    margin-left: auto;
    display: flex;
    flex-wrap: wrap;
    gap: 6px;
    align-items: center;
  }
  .pill-active {
    background: var(--lung-surface-muted);
    border-color: var(--lung-border-strong);
    color: var(--lung-text);
  }
  .kpi-grid {
    display: grid;
    grid-template-columns: repeat(auto-fit, minmax(200px, 1fr));
    gap: 14px;
  }
  .kpi-card {
    background: var(--lung-surface);
    border: 1px solid var(--lung-border);
    border-radius: var(--lung-radius);
    padding: 16px 18px;
    display: grid;
    gap: 4px;
    min-width: 0;
    text-align: left;
    font: inherit;
    color: var(--lung-text);
  }
  .kpi-interactive {
    cursor: pointer;
    transition: border-color 120ms ease, background-color 120ms ease;
  }
  .kpi-interactive:hover {
    background: var(--lung-surface-muted);
    border-color: var(--lung-border-strong);
    opacity: 1;
  }
  .kpi-interactive:hover .kpi-drill-hint {
    color: var(--lung-text);
  }
  .kpi-progress-card {
    gap: 6px;
  }
  .kpi-head-row {
    display: flex;
    align-items: center;
    justify-content: space-between;
    gap: 8px;
  }
  .kpi-drill-hint {
    font-size: 11px;
    font-weight: 500;
    color: var(--lung-text-subtle);
    white-space: nowrap;
  }
  .kpi-split-actions {
    display: grid;
    gap: 4px;
    min-width: 0;
  }
  .kpi-split-btn {
    background: transparent;
    border: 1px solid transparent;
    border-radius: var(--lung-radius-sm);
    padding: 2px 6px;
    margin: -2px -6px;
    text-align: left;
    display: inline-flex;
    align-items: center;
    justify-content: space-between;
    gap: 6px;
    width: calc(100% + 12px);
    min-width: 0;
  }
  .kpi-split-btn:hover {
    background: var(--lung-surface-muted);
    border-color: var(--lung-border-strong);
    opacity: 1;
  }
  .kpi-inline-arrow {
    font-size: 11px;
    color: var(--lung-text-subtle);
  }
  .kpi-split-btn:hover .kpi-inline-arrow {
    color: var(--lung-text);
  }
  .kpi-warn-card {
    border-color: var(--lung-semantic-cost);
    background: var(--lung-semantic-cost-bg);
  }
  .kpi-warn-card:hover {
    background: var(--lung-semantic-cost-bg);
    border-color: var(--lung-semantic-cost);
  }
  .kpi-label {
    font-size: 11px;
    font-weight: 650;
    color: var(--lung-text-muted);
    text-transform: uppercase;
    letter-spacing: 0.05em;
  }
  .kpi-value {
    font-size: 26px;
    font-weight: 650;
    line-height: 1.15;
    color: var(--lung-text);
  }
  .kpi-context {
    font-size: 12px;
    color: var(--lung-text-muted);
  }
  .kpi-progress { color: var(--lung-semantic-progress); }
  .kpi-cost { color: var(--lung-semantic-cost); }
  .kpi-failure { color: var(--lung-semantic-failure); }
  .scope-meta-badges {
    display: flex;
    flex-wrap: wrap;
    gap: 6px;
    align-items: center;
  }
  .smells-strip {
    display: flex;
    flex-wrap: wrap;
    gap: 8px;
  }
  .smell-chip {
    display: inline-flex;
    align-items: center;
    gap: 8px;
    background: var(--lung-semantic-failure-bg);
    color: var(--lung-text);
    border: 1px solid var(--lung-semantic-failure);
    border-radius: var(--lung-radius-sm);
    padding: 6px 10px;
    font-size: 12px;
    font-weight: 500;
  }
  .scope-grid {
    display: grid;
    grid-template-columns: repeat(auto-fit, minmax(220px, 1fr));
    gap: 10px;
  }
  .scope-card {
    background: var(--lung-surface-muted);
    border: 1px solid var(--lung-border);
    border-radius: var(--lung-radius-sm);
    padding: 12px 14px;
    display: grid;
    gap: 6px;
    text-align: left;
    color: var(--lung-text);
    font: inherit;
    font-weight: 500;
  }
  .scope-card:hover {
    border-color: var(--lung-border-strong);
  }
  .scope-title {
    font-size: 14px;
    font-weight: 600;
  }
  .scope-stats {
    display: flex;
    flex-wrap: wrap;
    gap: 6px;
    font-size: 12px;
  }
  .okr-ladder {
    display: grid;
    gap: 10px;
  }
  .okr-node {
    background: var(--lung-surface-muted);
    border: 1px solid var(--lung-border);
    border-radius: var(--lung-radius-sm);
    padding: 12px 14px;
    display: grid;
    gap: 8px;
  }
  .okr-goal-head {
    display: flex;
    flex-direction: column;
    align-items: flex-start;
    gap: 6px;
  }
  .okr-goal-btn {
    background: transparent;
    border: 0;
    padding: 0;
    color: var(--lung-text);
    display: inline-flex;
    align-items: center;
    flex-wrap: wrap;
    gap: 8px;
    text-align: left;
    font: inherit;
    font-weight: 600;
  }
  .okr-goal-title {
    font-size: 14px;
  }
  .okr-goal-metrics {
    display: flex;
    flex-wrap: wrap;
    gap: 10px;
    font-size: 12px;
  }
  .okr-bar {
    width: 100%;
    height: 4px;
    border-radius: 999px;
    background: var(--lung-bg);
    overflow: hidden;
  }
  .okr-bar-fill {
    height: 100%;
    background: var(--lung-semantic-progress);
  }
  .okr-children {
    display: grid;
    grid-template-columns: repeat(auto-fill, minmax(290px, 1fr));
    gap: 8px;
  }
  .okr-ini-chip {
    display: flex;
    align-items: flex-start;
    gap: 8px;
    width: 100%;
    background: var(--lung-bg);
    color: var(--lung-text);
    border: 1px solid var(--lung-border);
    border-radius: var(--lung-radius-sm);
    padding: 8px 10px;
    font-size: 12px;
    font-weight: 500;
  }
  .okr-ini-chip:hover {
    border-color: var(--lung-border-strong);
  }
  .kr-pills {
    display: flex;
    flex-wrap: wrap;
    gap: 6px;
  }
  .kr-pill {
    display: inline-flex;
    align-items: center;
    gap: 5px;
    font-size: 11px;
    padding: 3px 9px;
  }
  .kr-label {
    font-weight: 500;
  }
  .kr-sep {
    opacity: 0.65;
  }
  .okr-ini-main {
    display: grid;
    gap: 4px;
    text-align: left;
    min-width: 0;
    flex: 1 1 auto;
  }
  .okr-ini-top {
    display: flex;
    justify-content: space-between;
    align-items: baseline;
    gap: 8px;
    min-width: 0;
  }
  .okr-ini-meta {
    display: flex;
    justify-content: space-between;
    align-items: center;
    gap: 8px;
    font-size: 11px;
    flex-wrap: wrap;
  }
  .okr-ini-bar {
    width: 100%;
    height: 3px;
    border-radius: 999px;
    background: var(--lung-surface-muted);
    overflow: hidden;
  }
  .okr-ini-bar-fill {
    display: block;
    height: 100%;
    background: var(--lung-semantic-progress);
  }
  .briefs-grid {
    display: grid;
    grid-template-columns: repeat(auto-fit, minmax(min(100%, 340px), 1fr));
    gap: 14px;
    min-width: 0;
  }
  .brief-card {
    background: var(--lung-surface-muted);
    border: 1px solid var(--lung-border);
    border-radius: var(--lung-radius-sm);
    padding: 14px;
    display: grid;
    gap: 10px;
    min-width: 0;
  }
  .brief-meta {
    display: flex;
    flex-wrap: wrap;
    align-items: center;
    gap: 6px;
    font-size: 12px;
  }
  .attention-list {
    list-style: none;
    margin: 0;
    padding: 0;
    display: grid;
    gap: 8px;
  }
  .attention-row {
    width: 100%;
    display: flex;
    justify-content: space-between;
    align-items: center;
    flex-wrap: wrap;
    gap: 10px;
    text-align: left;
    background: var(--lung-surface-muted);
    color: var(--lung-text);
    border: 1px solid var(--lung-border);
    border-radius: var(--lung-radius-sm);
    padding: 10px 12px;
    font-weight: 500;
  }
  .attention-row:hover {
    border-color: var(--lung-border-strong);
  }
  .row-main {
    display: flex;
    align-items: center;
    flex-wrap: wrap;
    gap: 8px;
    min-width: 0;
    flex: 1 1 200px;
  }
  .attention-title {
    min-width: 0;
    overflow-wrap: break-word;
  }
  .insight-box {
    background: var(--lung-surface-muted);
    border: 1px solid var(--lung-border);
    border-radius: var(--lung-radius-sm);
    padding: 10px 12px;
  }
  .mention-chips {
    display: flex;
    flex-wrap: wrap;
    gap: 6px;
  }
  .link-btn {
    background: transparent;
    border: 0;
    padding: 0;
    color: var(--lung-text);
    text-decoration: underline;
    font-weight: 500;
  }
  .story-disclosure {
    display: grid;
    gap: 10px;
  }
  .story-disclosure-summary {
    cursor: pointer;
    display: flex;
    justify-content: space-between;
    align-items: center;
    gap: 12px;
    padding: 12px 16px;
    background: var(--lung-surface);
    border: 1px solid var(--lung-border);
    border-radius: var(--lung-radius);
    font-size: 13px;
    color: var(--lung-text);
    list-style: none;
  }
  .story-disclosure-summary:hover {
    border-color: var(--lung-border-strong);
  }
</style>
