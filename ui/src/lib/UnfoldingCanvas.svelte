<script lang="ts">
  import {
    formatDuration,
    formatPicoUsd,
    GatewayClient,
    GatewayError,
    isConfirmationRequired,
    resolveCanonicalScopeId,
    type ConfirmationChallenge,
    type SetHoldPayload,
    type TodayInFlightItem,
    type AskRow,
    type CausalityData,
    type CostsViewData,
    type DecisionsLogData,
    type FleetData,
    type GoalOverviewRow,
    type GoalsViewData,
    type GraveyardData,
    type HealthViewData,
    type HealthzResult,
    type HoldsViewData,
    type InitiativeRow,
    type KpiDetailKind,
    type OversightDrawerModel,
    type OversightScopeCrumb,
    type OversightViewData,
    type ProjectProviders,
    type QueueViewData,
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
  import AccordionPanel from "./AccordionPanel.svelte";
  import Confirmation from "./agent-elements/Confirmation.svelte";
  import DeliverableViewer from "./DeliverableViewer.svelte";
  import GoalDetailView from "./GoalDetailView.svelte";
  import Markdown from "./Markdown.svelte";
  import OversightBreadcrumbs, { type UtilitySection } from "./OversightBreadcrumbs.svelte";
  import OversightDrawers from "./OversightDrawers.svelte";
  import OversightKpiStrip from "./OversightKpiStrip.svelte";
  import QueueView from "./QueueView.svelte";
  import DecisionsView from "./DecisionsView.svelte";
  import GraveyardView from "./GraveyardView.svelte";
  import ProvidersView from "./ProvidersView.svelte";
  import UnderHoodView from "./UnderHoodView.svelte";
  import UsersView from "./UsersView.svelte";
  import CausalityGraphView from "./CausalityGraphView.svelte";
  import MapRelView from "./MapRelView.svelte";
  import SubmitWorkModal from "./SubmitWorkModal.svelte";
  import WorkerTailViewer from "./WorkerTailViewer.svelte";
  import { shortTaskTitle } from "./taskTitle";
  import { completionPct, formatCompletionCounts, formatCompletionSummary, formatKrTarget, formatKrValue, initiativeBadge, krStatusClass } from "./okr";

  export type ZoomLevel = "portfolio" | "project" | "initiative" | "work-unit";
  export type { UtilitySection };

  let {
    client,
    oversightData = null,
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
    fleetHealthData = null,
    costsData = null,
    holdsData = null,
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
    queueBlockKind = "",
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
    oversightData?: OversightViewData | null;
    scopeData: ScopeViewData | null;
    todayData: TodayData | null;
    goalsData: GoalsViewData | null;
    stewardUpdate: StewardUpdateData | null;
    registerData: RegisterData | null;
    asksData: AskRow[] | null;
    queueData: FleetData | QueueViewData | null;
    decisionsLogData: DecisionsLogData | null;
    graveyardData: GraveyardData | null;
    projectsData: ProjectProviders[] | null;
    usersData: UsersViewData | null;
    causalityData: CausalityData | null;
    healthData: HealthzResult | null;
    fleetHealthData?: HealthViewData | null;
    costsData?: CostsViewData | null;
    holdsData?: HoldsViewData | null;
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
    queueBlockKind?: string;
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
    onQueueFilter: (status: string, q: string, blockKind?: string) => void;
    onQueuePage: (offset: number) => void;
    onDecisionFilter: (status: string, q: string) => void;
    onDecisionPage: (offset: number) => void;
    onGraveyardFilter: (kind: string, q: string) => void;
    onGraveyardPage: (offset: number) => void;
    onMapFilter: (project: string, goal: string) => void;
    onProjectsUpdated: (next: ProjectProviders[]) => void;
    onRefreshHealth: () => Promise<void>;
  } = $props();

  let causalityViewMode = $state<"graph" | "map-rel">("graph");
  let selectedAsk = $state<{ id: string; title: string; reason_code: string; priority_rank?: number } | null>(null);
  let selectedIncidentId = $state<string | null>(null);
  let selectedItemId = $state<string | null>(null);
  let drawerInitiative = $state<InitiativeRow | null>(null);
  let tailItem = $state<{ id: string; host: string | null } | null>(null);
  let newGoalOpen = $state(false);
  let newGoalSlug = $state("");
  let newGoalTitle = $state("");
  let newGoalHorizon = $state("");
  let newGoalPriority = $state(0);
  let newIniOpen = $state(false);
  let newIniSlug = $state("");
  let newIniTitle = $state("");
  let newIniSummary = $state("");
  let newIniGoalId = $state("");
  let newIniPriority = $state(0);
  let authoringBusy = $state(false);
  let authoringError = $state<string | null>(null);
  let submitWorkOpen = $state(false);
  let submitWorkNotice = $state<string | null>(null);
  let localHoldsData = $state.raw<HoldsViewData | null>(null);
  let holdBusy = $state(false);
  let holdError = $state<string | null>(null);
  let pendingHoldConfirmation = $state<{
    payload: SetHoldPayload;
    challenge: ConfirmationChallenge;
    title: string;
  } | null>(null);

  const effectiveHolds = $derived(localHoldsData ?? holdsData);

  async function refreshHolds() {
    try {
      const res = await client.holds();
      localHoldsData = res.data;
    } catch {
      // keep prior holds state if transient fetch fails
    }
  }

  $effect(() => {
    void client;
    void holdsData;
    if (holdsData !== null) {
      localHoldsData = holdsData;
      return;
    }
    if (!todayData && !scopeData) return;
    void refreshHolds();
  });

  function canonicalNodeProjectId(node: ScopeNode | null | undefined): string | null {
    if (!node) return null;
    if (node.kind === "project") {
      return resolveCanonicalScopeId(node.scope_id, node.project_id);
    }
    return resolveCanonicalScopeId(node.project_id);
  }

  function scopeMatchesId(node: ScopeNode, candidate: string | null | undefined): boolean {
    const id = candidate?.trim();
    if (!id) return false;
    return (
      node.scope_id === id ||
      node.slug === id ||
      (node.kind === "project" && canonicalNodeProjectId(node) === id) ||
      node.project_id === id
    );
  }

  const activeCanonicalProjectId = $derived(canonicalNodeProjectId(activeScopeNode));

  const scopedProjectSlug = $derived.by((): string | null => {
    if (!activeScopeNode || activeScopeNode.kind === "portfolio") return null;
    return activeScopeNode.slug || activeCanonicalProjectId || null;
  });

  const submitProjectOptions = $derived.by((): { slug: string; label?: string }[] => {
    const seen = new Set<string>();
    const out: { slug: string; label?: string }[] = [];
    for (const p of projectsData ?? []) {
      const s = p.project?.trim();
      if (s && !seen.has(s)) {
        seen.add(s);
        out.push({ slug: s });
      }
    }
    for (const n of scopeNodes) {
      if (n.kind === "portfolio") continue;
      const s = (n.slug || n.project_id || "").trim();
      if (s && !seen.has(s)) {
        seen.add(s);
        out.push({ slug: s, label: n.title && n.title !== s ? n.title : undefined });
      }
    }
    return out;
  });

  const awayActive = $derived(Boolean(effectiveHolds?.away));
  const fleetHeld = $derived(Boolean(effectiveHolds?.fleet_held));
  const projectHeld = $derived.by(() => {
    const slug = scopedProjectSlug;
    if (!slug || !effectiveHolds) return false;
    const pid = activeCanonicalProjectId;
    return effectiveHolds.holds.some(
      (h) => h.active && h.scope_type === "project" && (h.target_id === slug || (pid !== null && h.target_id === pid)),
    );
  });

  async function toggleAway() {
    if (holdBusy) return;
    holdBusy = true;
    holdError = null;
    pendingHoldConfirmation = null;
    const next = !awayActive;
    const payload: SetHoldPayload = {
      scope: "away",
      target_id: "owner",
      active: next,
      reason: next ? "Away mode enabled from Oversight UI" : "Away mode disabled from Oversight UI",
    };
    try {
      await client.setHold(payload);
      await refreshHolds();
      await onRefresh();
    } catch (err) {
      if (isConfirmationRequired(err)) {
        pendingHoldConfirmation = {
          payload,
          challenge: err.confirmation,
          title: next ? "Confirm enabling Away mode" : "Confirm disabling Away mode",
        };
      } else {
        holdError = err instanceof GatewayError ? `${err.code}: ${err.message}` : String(err);
      }
    } finally {
      holdBusy = false;
    }
  }

  async function toggleHold() {
    if (holdBusy) return;
    holdBusy = true;
    holdError = null;
    pendingHoldConfirmation = null;
    const slug = scopedProjectSlug;
    const scope = slug ? "project" : "fleet";
    const targetId = slug ?? "fleet";
    const next = slug ? !projectHeld : !fleetHeld;
    const payload: SetHoldPayload = {
      scope,
      target_id: targetId,
      active: next,
      reason: next
        ? `${scope === "project" ? `Project ${targetId}` : "Fleet"} hold placed from Oversight UI`
        : `${scope === "project" ? `Project ${targetId}` : "Fleet"} hold released from Oversight UI`,
    };
    try {
      await client.setHold(payload);
      await refreshHolds();
      await onRefresh();
    } catch (err) {
      if (isConfirmationRequired(err)) {
        pendingHoldConfirmation = {
          payload,
          challenge: err.confirmation,
          title: next
            ? (slug ? `Confirm hold on ${slug}` : "Confirm fleet hold")
            : (slug ? `Confirm releasing hold on ${slug}` : "Confirm releasing fleet hold"),
        };
      } else {
        holdError = err instanceof GatewayError ? `${err.code}: ${err.message}` : String(err);
      }
    } finally {
      holdBusy = false;
    }
  }

  async function handleApproveHoldConfirmation() {
    if (!pendingHoldConfirmation || holdBusy) return;
    const current = pendingHoldConfirmation;
    holdBusy = true;
    holdError = null;
    try {
      const approved = await client.approveConfirmation({
        confirmation_id: current.challenge.confirmation_id,
        approved: true,
        nonce: current.challenge.nonce,
      });
      if (approved.confirmation_token && !approved.result) {
        await client.setHold({
          ...current.payload,
          confirmation_token: approved.confirmation_token,
        });
      }
      pendingHoldConfirmation = null;
      await refreshHolds();
      await onRefresh();
    } catch (err) {
      holdError = err instanceof GatewayError ? `${err.code}: ${err.message}` : String(err);
    } finally {
      holdBusy = false;
    }
  }

  async function handleRejectHoldConfirmation() {
    if (!pendingHoldConfirmation || holdBusy) return;
    const current = pendingHoldConfirmation;
    holdBusy = true;
    holdError = null;
    try {
      await client.approveConfirmation({
        confirmation_id: current.challenge.confirmation_id,
        approved: false,
        nonce: current.challenge.nonce,
      });
    } catch {
      // Dismiss locally even if the challenge already expired.
    } finally {
      pendingHoldConfirmation = null;
      holdBusy = false;
    }
  }

  async function submitNewGoal() {
    authoringBusy = true;
    authoringError = null;
    try {
      await client.upsertGoal({
        slug: newGoalSlug.trim(),
        title: newGoalTitle.trim(),
        horizon: newGoalHorizon.trim(),
        priority: Number(newGoalPriority) || 0,
        project_id: activeCanonicalProjectId ?? undefined,
      });
      newGoalOpen = false;
      newGoalSlug = "";
      newGoalTitle = "";
      newGoalHorizon = "";
      await onRefresh();
    } catch (err) {
      authoringError = err instanceof GatewayError ? `${err.code}: ${err.message}` : String(err);
    } finally {
      authoringBusy = false;
    }
  }

  async function submitNewInitiative() {
    authoringBusy = true;
    authoringError = null;
    try {
      const targetGoal = newIniGoalId || sortedGoals[0]?.goal_id || "";
      await client.upsertInitiative({
        slug: newIniSlug.trim(),
        title: newIniTitle.trim(),
        goal_id: targetGoal,
        summary: newIniSummary.trim(),
        status: "active",
        priority: Number(newIniPriority) || 0,
      });
      newIniOpen = false;
      newIniSlug = "";
      newIniTitle = "";
      newIniSummary = "";
      await onRefresh();
    } catch (err) {
      authoringError = err instanceof GatewayError ? `${err.code}: ${err.message}` : String(err);
    } finally {
      authoringBusy = false;
    }
  }
  let confirmCancelItem = $state<TodayInFlightItem | null>(null);
  let pendingCancelConfirmation = $state<{ item: TodayInFlightItem; challenge: ConfirmationChallenge } | null>(null);
  let cancelConfirmBusy = $state(false);
  let cancelError = $state<string | null>(null);
  let kpiDetailKind = $state<KpiDetailKind | null>(null);
  let inFlightSection = $state<HTMLElement | null>(null);
  let inFlightOpen = $state(true);
  let needsYouSection = $state<HTMLElement | null>(null);
  let needsYouOpen = $state(true);

  const scopeNodes = $derived(scopeData?.nodes ?? []);
  const scopeEdges = $derived(scopeData?.edges ?? []);
  const scopeSmells = $derived(scopeData?.smells ?? []);
  const deliverables = $derived(scopeData?.deliverables ?? []);
  const objectiveLinks = $derived(scopeData?.objective_links ?? []);

  const rollupByScope = $derived.by(() => {
    const map = new Map<string, { reachable: number; queued: number; active: number; deliverables: number }>();
    const nodeByAnyId = new Map<string, ScopeNode>();
    for (const n of scopeNodes) {
      nodeByAnyId.set(n.scope_id, n);
      const pid = canonicalNodeProjectId(n);
      if (pid) nodeByAnyId.set(pid, n);
    }
    for (const r of scopeData?.rollups ?? []) {
      const entry = {
        reachable: r.reachable_count,
        queued: r.queued_items,
        active: r.active_slots,
        deliverables: r.deliverables_count,
      };
      map.set(r.scope_id, entry);
      const node = nodeByAnyId.get(r.scope_id);
      if (node) {
        map.set(node.scope_id, entry);
        const pid = canonicalNodeProjectId(node);
        if (pid) map.set(pid, entry);
      }
    }
    return map;
  });

  function rollupForScope(node: ScopeNode) {
    return (
      rollupByScope.get(node.scope_id) ??
      (canonicalNodeProjectId(node) ? rollupByScope.get(canonicalNodeProjectId(node)!) : undefined)
    );
  }

  const activeScopeNode = $derived.by((): ScopeNode | null => {
    if (selectedScopeId) {
      return scopeNodes.find((n) => scopeMatchesId(n, selectedScopeId)) ?? null;
    }
    if (scopeData?.selected_scope) return scopeData.selected_scope;
    if (scopeData?.root_scope_id) {
      return scopeNodes.find((n) => scopeMatchesId(n, scopeData.root_scope_id)) ?? null;
    }
    return scopeNodes[0] ?? null;
  });

  const childScopes = $derived.by((): ScopeNode[] => {
    const curNode = activeScopeNode;
    const curIds = new Set<string>();
    if (curNode) {
      curIds.add(curNode.scope_id);
      const pid = canonicalNodeProjectId(curNode);
      if (pid) curIds.add(pid);
    } else if (scopeData?.root_scope_id) {
      curIds.add(scopeData.root_scope_id);
    }
    if (curIds.size === 0) return scopeNodes.filter((n) => n.kind === "project" || n.kind === "org_unit");
    const childIds = new Set(
      scopeEdges
        .filter((e) => curIds.has(e.parent_scope_id) && e.edge_kind === "contains")
        .map((e) => e.child_scope_id),
    );
    return scopeNodes.filter((n) => {
      if (childIds.has(n.scope_id)) return true;
      const pid = canonicalNodeProjectId(n);
      return pid !== null && childIds.has(pid);
    });
  });

  const breadcrumbs = $derived.by((): OversightScopeCrumb[] => {
    if (oversightData?.breadcrumbs && oversightData.breadcrumbs.length > 0) {
      return oversightData.breadcrumbs;
    }
    if (!activeScopeNode) return [];
    return [{
      scope_id: activeScopeNode.scope_id,
      slug: activeScopeNode.slug,
      title: activeScopeNode.title,
      kind: activeScopeNode.kind,
      active: true,
    }];
  });

  function isEmptyUnassignedGoal(g: GoalOverviewRow): boolean {
    if (g.slug !== "unassigned") return false;
    const split = g.items_split;
    const totalItems = (split?.landed ?? 0) + (split?.running ?? 0) + (split?.remaining ?? 0) + (split?.blocked ?? 0);
    return g.initiatives.items.length === 0 && totalItems === 0;
  }

  const sortedGoals = $derived.by(() => {
    const list = [...(goalsData?.goals ?? [])].filter((g) => !isEmptyUnassignedGoal(g));
    list.sort((a, b) => a.priority - b.priority || a.slug.localeCompare(b.slug));
    if (activeCanonicalProjectId) {
      const scoped = list.filter(
        (g) => g.project_id === activeCanonicalProjectId || g.project_id === activeScopeNode?.scope_id,
      );
      if (scoped.length > 0) return scoped;
    }
    return list;
  });

  function isGoalCompleted(g: GoalOverviewRow): boolean {
    const inis = g.initiatives.items;
    if (inis.length === 0) return false;
    const allClosed = inis.every((i) => i.status === "completed" || i.status === "done" || i.status === "abandoned");
    const hasCompleted = inis.some((i) => i.status === "completed" || i.status === "done");
    if (!allClosed || !hasCompleted) return false;
    // Ignore historical `blocked` or stale `remaining` counts once every initiative under the goal
    // is explicitly marked completed/done/abandoned; only keep the goal active if work is actively running.
    const running = g.items_split?.running ?? 0;
    return running === 0;
  }

  const activeGoals = $derived(sortedGoals.filter((g) => !isGoalCompleted(g)));
  const completedGoals = $derived(sortedGoals.filter((g) => isGoalCompleted(g)));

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
    const n = scopeNodes.find((x) => scopeMatchesId(x, id));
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

  function closeAllDrawers() {
    selectedAsk = null;
    selectedIncidentId = null;
    selectedItemId = null;
    drawerInitiative = null;
    kpiDetailKind = null;
    onSelectInitiative(null);
    onSelectWorkUnit(null);
  }

  function openAttention(item: TodayAttentionItem) {
    closeAllDrawers();
    if (item.kind === "ask") {
      selectedAsk = {
        id: item.id,
        title: item.title,
        reason_code: item.reason_code,
        priority_rank: item.priority_rank,
      };
      return;
    }
    selectedItemId = item.id;
  }

  function openSelfHealing(entry: TodaySelfHealingItem) {
    closeAllDrawers();
    if (entry.kind === "incident") {
      selectedIncidentId = entry.incident_id;
    } else {
      selectedItemId = entry.item_id;
    }
  }

  function openMention(ref: StewardMentionRef) {
    closeAllDrawers();
    if (ref.kind === "initiative") {
      onSelectInitiative(ref.id);
    } else if (ref.kind === "incident") {
      selectedIncidentId = ref.id;
    } else if (ref.kind === "item") {
      selectedItemId = ref.id;
      onSelectWorkUnit(ref.id);
    } else {
      onSetUtility("decisions");
    }
  }

  async function confirmCancel(item: TodayInFlightItem) {
    if (cancelConfirmBusy) return;
    cancelConfirmBusy = true;
    cancelError = null;
    try {
      await onCancel(item.item);
      confirmCancelItem = null;
      pendingCancelConfirmation = null;
    } catch (err) {
      if (isConfirmationRequired(err)) {
        pendingCancelConfirmation = { item, challenge: err.confirmation };
        confirmCancelItem = null;
      } else {
        cancelError = err instanceof GatewayError ? `${err.code}: ${err.message}` : String(err);
      }
    } finally {
      cancelConfirmBusy = false;
    }
  }

  async function handleApproveCancelConfirmation() {
    if (!pendingCancelConfirmation || cancelConfirmBusy) return;
    const current = pendingCancelConfirmation;
    cancelConfirmBusy = true;
    cancelError = null;
    try {
      const approved = await client.approveConfirmation({
        confirmation_id: current.challenge.confirmation_id,
        approved: true,
        nonce: current.challenge.nonce,
      });
      if (approved.confirmation_token && !approved.result) {
        await client.cancelItem(current.item.item, "pool", {
          confirmation_token: approved.confirmation_token,
        });
      }
      pendingCancelConfirmation = null;
      confirmCancelItem = null;
      await onRefresh();
    } catch (err) {
      cancelError = err instanceof GatewayError ? `${err.code}: ${err.message}` : String(err);
    } finally {
      cancelConfirmBusy = false;
    }
  }

  async function handleRejectCancelConfirmation() {
    if (!pendingCancelConfirmation || cancelConfirmBusy) return;
    const current = pendingCancelConfirmation;
    cancelConfirmBusy = true;
    cancelError = null;
    try {
      await client.approveConfirmation({
        confirmation_id: current.challenge.confirmation_id,
        approved: false,
        nonce: current.challenge.nonce,
      });
    } catch {
      // Dismiss locally even if the challenge already expired.
    } finally {
      pendingCancelConfirmation = null;
      cancelConfirmBusy = false;
    }
  }

  function drillFleet() {
    if (todayData && todayData.in_flight.length > 0 && !tailItem) {
      const first = todayData.in_flight[0];
      tailItem = { id: first.item, host: first.host };
    }
    inFlightOpen = true;
    requestAnimationFrame(() => inFlightSection?.scrollIntoView({ behavior: "smooth", block: "start" }));
  }

  function drillNeedsYou() {
    if (activeUtility !== "none") {
      onSetUtility("none");
    }
    if (selectedGoal) {
      onSelectGoal(null);
    }
    closeAllDrawers();
    needsYouOpen = true;
    requestAnimationFrame(() => {
      needsYouSection?.scrollIntoView({ behavior: "smooth", block: "start" });
    });
  }

  const initiativesList = $derived(registerData?.initiatives ?? []);
  const openAsks = $derived(asksData ?? []);
  const needsYouCount = $derived(todayData ? todayData.needs_attention.length : openAsks.length);
  const activeDrawer = $derived<OversightDrawerModel>(oversightData?.drawer ?? { drawer: "closed" });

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
        const node = scopeNodes.find((n) => scopeMatchesId(n, id));
        const pid = canonicalNodeProjectId(node);
        if (pid) descendantProjects.add(pid);
        if (node?.scope_id) descendantProjects.add(node.scope_id);
        if (node?.slug) descendantProjects.add(node.slug);
        for (const edge of scopeEdges) {
          const parentMatch =
            edge.parent_scope_id === id ||
            (node !== undefined && scopeMatchesId(node, edge.parent_scope_id));
          if (parentMatch && !visited.has(edge.child_scope_id)) {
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

  let selectedBriefId = $state<string | null>(null);
  let expandedBriefs = $state<Record<string, boolean>>({});

  const activeBrief = $derived.by(() => {
    if (stewardBriefs.length === 0) return null;
    if (selectedBriefId) {
      const found = stewardBriefs.find((b) => b.report_id === selectedBriefId);
      if (found) return found;
    }
    return stewardBriefs[0];
  });

  function briefNeedsFold(text: string): boolean {
    return text.length > 420 || text.split("\n").length > 6;
  }

  function isBriefExpanded(reportId: string): boolean {
    return Boolean(expandedBriefs[reportId]);
  }

  function toggleBriefExpanded(reportId: string) {
    expandedBriefs = { ...expandedBriefs, [reportId]: !expandedBriefs[reportId] };
  }
</script>

<div class="unfolding-canvas">
  <OversightBreadcrumbs
    {breadcrumbs}
    queueTotal={queueData?.total ?? 0}
    {activeUtility}
    selectedGoalSlug={selectedGoal?.slug ?? null}
    {selectedInitiativeSlug}
    {selectedWorkUnitId}
    {awayActive}
    {fleetHeld}
    {projectHeld}
    {scopedProjectSlug}
    {holdBusy}
    onSelectRoot={() => {
      onSelectScope(null);
      onSelectGoal(null);
      onSelectInitiative(null);
      onSelectWorkUnit(null);
      onSetUtility("none");
    }}
    onSelectCrumb={(scopeId) => {
      onSelectScope(scopeId);
      onSelectGoal(null);
      onSelectInitiative(null);
      onSelectWorkUnit(null);
      onSetUtility("none");
    }}
    onClearInitiative={() => {
      onSelectInitiative(null);
      onSelectWorkUnit(null);
    }}
    {onSetUtility}
    onToggleAway={toggleAway}
    onToggleHold={toggleHold}
  />

  {#if submitWorkNotice}
    <div class="banner-ok" role="status">{submitWorkNotice}</div>
  {/if}

  {#if holdError}
    <div class="banner-error" role="alert">{holdError}</div>
  {/if}

  {#if pendingHoldConfirmation}
    <Confirmation
      title={pendingHoldConfirmation.title}
      summary={pendingHoldConfirmation.challenge.summary}
      project={pendingHoldConfirmation.payload.scope === "project" ? pendingHoldConfirmation.payload.target_id : null}
      intent={pendingHoldConfirmation.payload.reason}
      status="pending"
      busy={holdBusy}
      onApprove={handleApproveHoldConfirmation}
      onReject={handleRejectHoldConfirmation}
    />
  {/if}

  {#if activeUtility === "causality"}
    <div class="causality-view-bar">
      <div class="causality-mode-toggle" role="group" aria-label="Causality view mode">
        <button
          type="button"
          class="causality-mode-btn"
          class:active={causalityViewMode === "graph"}
          aria-pressed={causalityViewMode === "graph"}
          onclick={() => (causalityViewMode = "graph")}
        >
          Causality Graph
        </button>
        <button
          type="button"
          class="causality-mode-btn"
          class:active={causalityViewMode === "map-rel"}
          aria-pressed={causalityViewMode === "map-rel"}
          onclick={() => (causalityViewMode = "map-rel")}
        >
          Map / Rel
        </button>
      </div>
    </div>
    {#if causalityViewMode === "graph"}
      <CausalityGraphView
        {client}
        data={causalityData}
        projectFilter={mapProject}
        goalFilter={mapGoal}
        onFilterChange={onMapFilter}
        {onRefresh}
        {onAskSteward}
      />
    {:else}
      <MapRelView
        {client}
        data={causalityData}
        projectFilter={mapProject}
        goalFilter={mapGoal}
        onFilterChange={onMapFilter}
        {onRefresh}
        {onAskSteward}
      />
    {/if}
  {:else if activeUtility === "queue"}
    <QueueView
      {client}
      data={queueData}
      statusFilter={queueStatus}
      blockKindFilter={queueBlockKind}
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
      {client}
      activeScope={activeScopeNode?.kind === "project" ? activeScopeNode.slug : "all"}
      scopes={(projectsData ?? []).map((p) => ({ slug: p.slug, label: p.slug }))}
      health={healthData}
      fleetHealth={fleetHealthData}
      costs={costsData}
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
    <OversightKpiStrip
      {todayData}
      onDrillFleet={drillFleet}
      onDrillNeedsYou={drillNeedsYou}
      onSelectKpiDetail={(kind) => (kpiDetailKind = kind)}
    />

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
              <button type="button" class="smell-chip" onclick={() => onSelectScope(smell.scope_id)}>
                <span class="badge failure">{smell.kind}</span>
                <span>{smellLabel(smell)}</span>
              </button>
            {/each}
          </div>
        {/if}

        {#if childScopes.length > 0}
          <div class="scope-grid">
            {#each childScopes as node (node.scope_id)}
              {@const rollup = rollupForScope(node)}
              <button type="button" class="scope-card" onclick={() => onSelectScope(node.scope_id)}>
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

    <AccordionPanel
      title="OKR Ladder"
      subtitle="Prioritized objectives, resource share, and linked initiatives"
      badgeLabel={`${sortedGoals.length} ${sortedGoals.length === 1 ? "goal" : "goals"}`}
      open={true}
      ariaLabel="OKR ladder"
    >
      {#snippet actions()}
        <button type="button" class="btn-sm" onclick={() => { submitWorkNotice = null; submitWorkOpen = true; }}>+ Submit Work</button>
        <button type="button" class="btn-ghost btn-sm" onclick={() => { authoringError = null; newGoalOpen = !newGoalOpen; newIniOpen = false; }}>+ Goal</button>
        {#if sortedGoals.length > 0}
          <button type="button" class="btn-ghost btn-sm" onclick={() => { authoringError = null; newIniGoalId = sortedGoals[0]?.goal_id ?? ""; newIniOpen = !newIniOpen; newGoalOpen = false; }}>+ Initiative</button>
        {/if}
      {/snippet}

      {#if authoringError}
        <div class="banner-error" role="alert">{authoringError}</div>
      {/if}

      {#if newGoalOpen}
        <form class="inline-author-form" onsubmit={(e) => { e.preventDefault(); void submitNewGoal(); }}>
          <div class="author-row">
            <input type="text" placeholder="Slug (e.g. G6)" bind:value={newGoalSlug} required disabled={authoringBusy} />
            <input type="text" placeholder="Goal title" bind:value={newGoalTitle} required disabled={authoringBusy} class="grow" />
            <input type="text" placeholder="Horizon (optional)" bind:value={newGoalHorizon} disabled={authoringBusy} />
            <input type="number" min="0" placeholder="Prio" bind:value={newGoalPriority} disabled={authoringBusy} class="prio-in" />
            <button type="submit" class="btn-sm" disabled={authoringBusy || !newGoalSlug.trim() || !newGoalTitle.trim()}>{authoringBusy ? "Saving…" : "Create Goal"}</button>
            <button type="button" class="btn-ghost btn-sm" onclick={() => (newGoalOpen = false)} disabled={authoringBusy}>Cancel</button>
          </div>
        </form>
      {/if}

      {#if newIniOpen}
        <form class="inline-author-form" onsubmit={(e) => { e.preventDefault(); void submitNewInitiative(); }}>
          <div class="author-row">
            <select bind:value={newIniGoalId} disabled={authoringBusy}>
              {#each sortedGoals as g (g.goal_id)}
                <option value={g.goal_id}>{g.slug}: {g.title}</option>
              {/each}
            </select>
            <input type="text" placeholder="Slug (e.g. L-F4)" bind:value={newIniSlug} required disabled={authoringBusy} />
            <input type="text" placeholder="Initiative title" bind:value={newIniTitle} required disabled={authoringBusy} class="grow" />
            <input type="number" min="0" placeholder="Prio" bind:value={newIniPriority} disabled={authoringBusy} class="prio-in" />
          </div>
          <div class="author-row">
            <input type="text" placeholder="Summary / scope (optional)" bind:value={newIniSummary} disabled={authoringBusy} class="grow" />
            <button type="submit" class="btn-sm" disabled={authoringBusy || !newIniSlug.trim() || !newIniTitle.trim()}>{authoringBusy ? "Saving…" : "Create Initiative"}</button>
            <button type="button" class="btn-ghost btn-sm" onclick={() => (newIniOpen = false)} disabled={authoringBusy}>Cancel</button>
          </div>
        </form>
      {/if}

      {#snippet goalCard(g: GoalOverviewRow)}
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
                {@const badge = initiativeBadge(ini.status, ini.next_step, ini.items_split)}
                <button
                  type="button"
                  class="okr-ini-chip"
                  title={`${ini.title} — ${formatCompletionSummary(ini.items_split)} · ${badge.label}`}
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
                  <span class="okr-ini-head">
                    <span class="badge {badge.tone} okr-ini-badge">{badge.label}</span>
                    <span class="muted mono okr-ini-id">{ini.slug}</span>
                  </span>
                  <span class="okr-ini-title">{ini.title}</span>
                  <span class="okr-ini-foot">
                    <span class="okr-ini-meta muted">
                      {#if ini.items_split}
                        <span class="mono">{formatCompletionCounts(ini.items_split)}</span>
                        <span class="mono okr-ini-pct">{iniPct}%</span>
                      {:else}
                        <span class="mono muted">p{ini.priority}</span>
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
      {/snippet}

      {#if sortedGoals.length === 0}
        <p class="muted">No goals configured in this scope.</p>
      {:else}
        {#if activeGoals.length > 0}
          <div class="okr-ladder">
            {#each activeGoals as g (g.goal_id)}
              {@render goalCard(g)}
            {/each}
          </div>
        {/if}

        {#if completedGoals.length > 0}
          <details class="okr-completed-fold">
            <summary class="okr-completed-summary">
              <span class="badge progress">Completed</span>
              <span>{completedGoals.length} completed {completedGoals.length === 1 ? "goal" : "goals"}</span>
              <span class="muted mono">{completedGoals.map((g) => g.slug).join(" · ")}</span>
            </summary>
            <div class="okr-ladder okr-completed-body">
              {#each completedGoals as g (g.goal_id)}
                {@render goalCard(g)}
              {/each}
            </div>
          </details>
        {/if}
      {/if}
    </AccordionPanel>

    {#if needsYouCount > 0}
      <AccordionPanel
        title="Needs You"
        subtitle="Open operator decisions"
        badgeLabel={`${needsYouCount} open`}
        badgeTone="cost"
        bind:open={needsYouOpen}
        bind:el={needsYouSection}
        ariaLabel="Needs you"
      >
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
      </AccordionPanel>
    {/if}

    <AccordionPanel
      title="Steward Briefs"
      subtitle="Verbal assessment, rationale, and priorities from descendant stewards"
      badgeLabel={`${stewardBriefs.length} ${stewardBriefs.length === 1 ? "steward" : "stewards"}`}
      badgeTone="insight"
      open={true}
      ariaLabel="Steward briefs"
    >
      {#if stewardBriefs.length === 0}
        <p class="muted">No steward briefs reported yet.</p>
      {:else if activeBrief}
        {@const bodyMd = briefBodyMarkdown(activeBrief)}
        {@const foldable = briefNeedsFold(bodyMd)}
        {@const expanded = isBriefExpanded(activeBrief.report_id)}
        {#if stewardBriefs.length > 1}
          <div class="brief-tabs" role="tablist" aria-label="Select steward brief">
            {#each stewardBriefs as brief (brief.report_id)}
              {@const isActive = brief.report_id === activeBrief.report_id}
              <button
                type="button"
                role="tab"
                aria-selected={isActive}
                class="brief-tab"
                class:active={isActive}
                onclick={() => { selectedBriefId = brief.report_id; }}
              >
                <span class="mono">{brief.project || brief.steward}</span>
                {#if brief.project && brief.steward && brief.steward !== brief.project}
                  <span class="brief-tab-sub mono">{brief.steward}</span>
                {/if}
              </button>
            {/each}
          </div>
        {/if}
        <article class="brief-card">
          <div class="panel-head">
            <div class="brief-meta">
              <span class="badge insight mono">{activeBrief.steward}</span>
              {#if activeBrief.project}
                <span class="badge mono">{activeBrief.project}</span>
              {/if}
              {#if activeBrief.reported_at}
                <span class="muted">{formatBriefTime(activeBrief.reported_at)}</span>
              {/if}
            </div>
            <button
              type="button"
              class="btn-ghost btn-sm"
              onclick={() =>
                onAskSteward({
                  project: activeBrief.project ?? null,
                  label: `Brief · ${activeBrief.steward}`,
                  prompt: `Following up on the latest brief from ${activeBrief.steward}: "${bodyMd}"`,
                })}
            >
              Ask Steward
            </button>
          </div>
          <div class="insight-box brief-body" class:folded={foldable && !expanded}>
            <Markdown text={bodyMd} />
            {#if foldable && !expanded}
              <div class="brief-fade" aria-hidden="true"></div>
            {/if}
          </div>
          {#if foldable}
            <div class="brief-fold-row">
              <button
                type="button"
                class="btn-ghost btn-sm"
                aria-expanded={expanded}
                onclick={() => toggleBriefExpanded(activeBrief.report_id)}
              >
                {expanded ? "Show less" : "Show more"}
              </button>
            </div>
          {/if}
          {#if activeBrief.mentioned_refs.length > 0}
            <div class="mention-chips">
              {#each activeBrief.mentioned_refs as ref (`${ref.kind}:${ref.id}`)}
                <button type="button" class="btn-ghost btn-sm" onclick={() => openMention(ref)}>
                  <span class="badge insight">{ref.kind}</span>
                  <span>{ref.label}</span>
                </button>
              {/each}
            </div>
          {/if}
        </article>
      {/if}
    </AccordionPanel>

    {#if todayData}
      <AccordionPanel
        title="In Flight & Live Worker Tail"
        subtitle="Active worker leases — click Live Tail to stream journal events"
        badgeLabel={`${todayData.in_flight.length} running`}
        badgeTone="running"
        bind:open={inFlightOpen}
        bind:el={inFlightSection}
        ariaLabel="In flight right now"
      >
        {#snippet actions()}
          <button type="button" class="btn-ghost btn-sm" onclick={() => { submitWorkNotice = null; submitWorkOpen = true; }}>+ Submit Work</button>
        {/snippet}

        {#if todayData.in_flight.length === 0}
          <p class="muted">No tasks currently running.</p>
        {:else}
          <div class="table-wrap">
            <table>
              <thead>
                <tr><th>Host</th><th>Project</th><th>Work Unit</th><th>Age</th><th>Actions</th></tr>
              </thead>
              <tbody>
                {#each todayData.in_flight as w (`${w.host}:${w.item}`)}
                  <tr>
                    <td class="mono">{w.host}</td>
                    <td>
                      {#if w.project}
                        <span class="badge mono">{w.project}</span>
                      {:else}
                        <span class="muted">—</span>
                      {/if}
                    </td>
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
                        <button
                          type="button"
                          class="btn-ghost btn-sm"
                          disabled={cancellingId === w.item || cancelConfirmBusy || Boolean(pendingCancelConfirmation)}
                          onclick={() => {
                            cancelError = null;
                            pendingCancelConfirmation = null;
                            confirmCancelItem = w;
                          }}
                        >
                          Cancel
                        </button>
                      </span>
                    </td>
                  </tr>
                {/each}
              </tbody>
            </table>
          </div>
        {/if}

        {#if cancelError}
          <div class="banner-error" role="alert">{cancelError}</div>
        {/if}

        {#if confirmCancelItem}
          <Confirmation
            title="Cancel running work unit?"
            summary={`Cancel work unit ${confirmCancelItem.item} on host ${confirmCancelItem.host}?`}
            intent={confirmCancelItem.item}
            status="pending"
            busy={cancelConfirmBusy || cancellingId === confirmCancelItem.item}
            onApprove={() => confirmCancelItem && confirmCancel(confirmCancelItem)}
            onReject={() => {
              confirmCancelItem = null;
              cancelError = null;
            }}
          />
        {:else if pendingCancelConfirmation}
          <Confirmation
            title="Confirm task cancellation"
            summary={pendingCancelConfirmation.challenge.summary}
            intent={pendingCancelConfirmation.item.item}
            status="pending"
            busy={cancelConfirmBusy || cancellingId === pendingCancelConfirmation.item.item}
            onApprove={handleApproveCancelConfirmation}
            onReject={handleRejectCancelConfirmation}
          />
        {/if}

        {#if tailItem}
          <WorkerTailViewer
            {client}
            itemId={tailItem.id}
            host={tailItem.host}
            onClose={() => (tailItem = null)}
          />
        {/if}
      </AccordionPanel>
    {/if}

    {#if todayData && todayData.self_healing.length > 0}
      <AccordionPanel
        title="System Self-Healing"
        subtitle={`${todayData.self_healing.length} recent cases handled automatically`}
        badgeLabel={`${todayData.self_healing.length} ${todayData.self_healing.length === 1 ? "case" : "cases"}`}
        badgeTone="insight"
        open={false}
        ariaLabel="Self-healing narrative cases"
      >
        <p class="muted" style="margin: 0 0 10px; font-size: 12px;">
          Symptom → Root Cause → Action → Prevention. Click any case to inspect full narrative.
        </p>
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
      </AccordionPanel>
    {/if}

    {#if deliverables.length > 0}
      <AccordionPanel
        title="Completed Work & Deliverables"
        subtitle={`${deliverables.length} recent verified commits`}
        badgeLabel={`${deliverables.length} ${deliverables.length === 1 ? "commit" : "commits"}`}
        badgeTone="progress"
        open={false}
        ariaLabel="Completed work and deliverables"
      >
        <DeliverableViewer
          {deliverables}
          embedded={true}
          onSelectItem={(id) => {
            selectedItemId = id;
            onSelectWorkUnit(id);
          }}
          {onAskSteward}
        />
      </AccordionPanel>
    {/if}
  {/if}
</div>

<SubmitWorkModal
  {client}
  open={submitWorkOpen}
  projects={submitProjectOptions}
  defaultProject={scopedProjectSlug ?? ""}
  onClose={() => (submitWorkOpen = false)}
  onSubmitted={async (res) => {
    submitWorkOpen = false;
    submitWorkNotice = `Submitted ${res.id} to ${res.queue} queue${res.project ? ` (${res.project})` : ""}.`;
    await onRefresh();
  }}
/>

<OversightDrawers
  {client}
  drawer={activeDrawer}
  {selectedAsk}
  {selectedIncidentId}
  {selectedItemId}
  {selectedInitiativeSlug}
  {drawerInitiative}
  {kpiDetailKind}
  {cancellingId}
  onCloseDrawer={closeAllDrawers}
  {onRefresh}
  {onCancel}
  {onAskSteward}
  onSelectProject={(projectSlug) => {
    closeAllDrawers();
    const match = scopeNodes.find((n) => scopeMatchesId(n, projectSlug));
    onSelectScope(match ? match.scope_id : projectSlug);
  }}
  onSelectInitiative={(slug) => {
    closeAllDrawers();
    onSelectInitiative(slug);
    const found = initiativesList.find((i) => i.slug === slug) ?? null;
    drawerInitiative = found;
  }}
  onSelectWorkUnit={(itemId) => {
    closeAllDrawers();
    selectedItemId = itemId;
    onSelectWorkUnit(itemId);
  }}
  onSelectIncident={(incidentId) => {
    closeAllDrawers();
    selectedIncidentId = incidentId;
  }}
  onSelectAsk={(askId) => {
    closeAllDrawers();
    selectedAsk = { id: askId, title: "", reason_code: "" };
  }}
  onSelectKpiKind={(kind) => (kpiDetailKind = kind)}
/>

<style>
  .unfolding-canvas {
    display: grid;
    gap: 18px;
    min-width: 0;
  }
  .causality-view-bar {
    display: flex;
    justify-content: flex-end;
    align-items: center;
  }
  .causality-mode-toggle {
    display: inline-flex;
    border: 1px solid var(--lung-border);
    border-radius: var(--lung-radius-sm);
    overflow: hidden;
    background: var(--lung-bg);
  }
  .causality-mode-btn {
    background: transparent;
    color: var(--lung-text-muted);
    border: 0;
    border-radius: 0;
    padding: 6px 12px;
    font-size: 12px;
    font-weight: 500;
    white-space: nowrap;
  }
  .causality-mode-btn:hover {
    background: var(--lung-hover-tint);
    color: var(--lung-text);
  }
  .causality-mode-btn.active {
    background: var(--lung-surface-muted);
    color: var(--lung-text);
    font-weight: 600;
  }
  .kpi-progress { color: var(--lung-semantic-progress); }
  .kpi-cost { color: var(--lung-semantic-cost); }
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
    flex-direction: column;
    align-items: stretch;
    gap: 10px;
    width: 100%;
    height: 100%;
    text-align: left;
    background: var(--lung-bg);
    color: var(--lung-text);
    border: 1px solid var(--lung-border);
    border-radius: var(--lung-radius-sm);
    padding: 12px 14px;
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
  .okr-ini-head {
    display: flex;
    justify-content: space-between;
    align-items: center;
    gap: 8px;
    width: 100%;
  }
  .okr-ini-badge,
  .okr-ini-id {
    white-space: nowrap;
    flex-shrink: 0;
  }
  .okr-ini-title {
    display: block;
    line-height: 1.4;
    overflow-wrap: break-word;
  }
  .okr-ini-foot {
    margin-top: auto;
    display: flex;
    flex-direction: column;
    gap: 6px;
    width: 100%;
  }
  .okr-ini-meta {
    display: flex;
    justify-content: space-between;
    align-items: baseline;
    gap: 8px;
    white-space: nowrap;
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
  .brief-tabs {
    display: flex;
    flex-wrap: wrap;
    gap: 6px;
    margin-bottom: 10px;
    border-bottom: 1px solid var(--lung-border);
    padding-bottom: 8px;
  }
  .brief-tab {
    display: inline-flex;
    align-items: center;
    gap: 6px;
    padding: 5px 10px;
    border-radius: var(--lung-radius-sm);
    border: 1px solid var(--lung-border);
    background: var(--lung-surface-muted);
    color: var(--lung-text-muted);
    font-size: 12px;
    font-weight: 500;
    cursor: pointer;
    transition: border-color 120ms ease, background 120ms ease, color 120ms ease;
  }
  .brief-tab:hover {
    border-color: var(--lung-border-strong);
    color: var(--lung-text);
  }
  .brief-tab.active {
    background: var(--lung-surface);
    border-color: var(--lung-accent, var(--lung-border-strong));
    color: var(--lung-text);
    font-weight: 600;
  }
  .brief-tab-sub {
    font-size: 11px;
    opacity: 0.7;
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
  .brief-body {
    position: relative;
  }
  .brief-body.folded {
    max-height: 11.5rem;
    overflow: hidden;
  }
  .brief-fade {
    position: absolute;
    left: 0;
    right: 0;
    bottom: 0;
    height: 3rem;
    pointer-events: none;
    background: linear-gradient(to bottom, transparent, var(--lung-surface-muted));
  }
  .brief-fold-row {
    display: flex;
    justify-content: flex-start;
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
  .story-disclosure-head {
    display: flex;
    align-items: center;
    justify-content: space-between;
    gap: 12px;
    cursor: pointer;
    list-style: none;
    outline: none;
  }
  .story-disclosure-head::-webkit-details-marker {
    display: none;
  }
  .story-disclosure-body {
    margin-top: 12px;
    padding-top: 12px;
    border-top: 1px solid var(--lung-border);
  }
  .okr-head-actions {
    display: flex;
    align-items: center;
    gap: 8px;
    flex-wrap: wrap;
  }
  .inline-author-form {
    display: grid;
    gap: 8px;
    padding: 10px 12px;
    background: var(--lung-bg);
    border: 1px solid var(--lung-border);
    border-radius: var(--lung-radius-sm);
    margin-bottom: 10px;
  }
  .author-row {
    display: flex;
    flex-wrap: wrap;
    gap: 8px;
    align-items: center;
  }
  .author-row .grow {
    flex: 1 1 220px;
  }
  .author-row .prio-in {
    width: 72px;
  }
  .okr-completed-fold {
    margin-top: 12px;
    border: 1px solid var(--lung-border);
    border-radius: var(--lung-radius-sm);
    background: var(--lung-bg);
    padding: 8px 12px;
  }
  .okr-completed-summary {
    display: flex;
    align-items: center;
    gap: 8px;
    flex-wrap: wrap;
    cursor: pointer;
    font-size: 12px;
    font-weight: 500;
    color: var(--lung-text-muted);
    list-style: none;
  }
  .okr-completed-summary::-webkit-details-marker {
    display: none;
  }
  .okr-completed-summary::before {
    content: "▸";
    display: inline-block;
    transition: transform 0.15s ease;
  }
  .okr-completed-fold[open] > .okr-completed-summary::before {
    transform: rotate(90deg);
  }
  .okr-completed-body {
    margin-top: 10px;
  }
</style>
