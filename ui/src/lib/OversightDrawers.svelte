<script lang="ts">
  import {
    GatewayClient,
    type InitiativeRow,
    type KpiDetailKind,
    type OversightDrawerModel,
  } from "./gateway";
  import DecisionDrawer from "./DecisionDrawer.svelte";
  import IncidentCaseDrawer from "./IncidentCaseDrawer.svelte";
  import InitiativeDrawer from "./InitiativeDrawer.svelte";
  import KpiDetailDrawer from "./KpiDetailDrawer.svelte";
  import WorkUnitDrawer from "./WorkUnitDrawer.svelte";

  let {
    client,
    drawer,
    selectedAsk = null,
    selectedIncidentId = null,
    selectedItemId = null,
    selectedInitiativeSlug = null,
    drawerInitiative = null,
    kpiDetailKind = null,
    cancellingId = null,
    onCloseDrawer,
    onRefresh,
    onCancel,
    onAskSteward,
    onSelectWorkUnit,
    onSelectIncident,
    onSelectProject,
    onSelectInitiative,
    onSelectAsk,
    onSelectKpiKind,
  }: {
    client: GatewayClient;
    drawer: OversightDrawerModel;
    selectedAsk?: { id: string; title: string; reason_code: string; priority_rank?: number } | null;
    selectedIncidentId?: string | null;
    selectedItemId?: string | null;
    selectedInitiativeSlug?: string | null;
    drawerInitiative?: InitiativeRow | null;
    kpiDetailKind?: KpiDetailKind | null;
    cancellingId?: string | null;
    onCloseDrawer: () => void;
    onRefresh: () => Promise<void>;
    onCancel: (id: string) => Promise<void>;
    onAskSteward: (ctx: { project?: string | null; prompt: string; label?: string }) => void;
    onSelectWorkUnit: (itemId: string) => void;
    onSelectIncident: (incidentId: string) => void;
    onSelectProject?: (projectSlug: string) => void;
    onSelectInitiative?: (initiativeSlug: string) => void;
    onSelectAsk: (askId: string) => void;
    onSelectKpiKind: (kind: KpiDetailKind) => void;
  } = $props();

  const workUnitPayload = $derived(drawer.drawer === "work_unit" ? drawer.payload : null);
  const incidentCasePayload = $derived(drawer.drawer === "incident_case" ? drawer.payload : null);
</script>

<DecisionDrawer
  {client}
  askId={selectedAsk?.id ?? (drawer.drawer === "decision_ask" ? drawer.payload.ask_id : null)}
  summary={selectedAsk}
  onClose={onCloseDrawer}
  onAnswered={onRefresh}
  onAskSteward={(ctx) => {
    onCloseDrawer();
    onAskSteward(ctx);
  }}
/>

<WorkUnitDrawer
  {client}
  itemId={selectedItemId}
  workUnit={workUnitPayload}
  {cancellingId}
  onClose={onCloseDrawer}
  {onCancel}
  onMutated={onRefresh}
  {onSelectIncident}
  {onSelectProject}
  {onSelectInitiative}
  onAskSteward={(ctx) => {
    onCloseDrawer();
    onAskSteward(ctx);
  }}
/>

<IncidentCaseDrawer
  {client}
  incidentId={selectedIncidentId}
  incidentCase={incidentCasePayload}
  onClose={onCloseDrawer}
  {onSelectWorkUnit}
  onAskSteward={(ctx) => {
    onCloseDrawer();
    onAskSteward(ctx);
  }}
/>

<InitiativeDrawer
    onMutated={onRefresh}
  {client}
  slug={selectedInitiativeSlug}
  summary={drawerInitiative}
  onClose={onCloseDrawer}
  {onSelectAsk}
  onSelectItem={onSelectWorkUnit}
  onAskSteward={(ctx) => {
    onCloseDrawer();
    onAskSteward(ctx);
  }}
/>

<KpiDetailDrawer
  {client}
  kind={kpiDetailKind}
  onClose={onCloseDrawer}
  onSelectKind={onSelectKpiKind}
  onSelectItem={onSelectWorkUnit}
  onSelectIncident={onSelectIncident}
/>
