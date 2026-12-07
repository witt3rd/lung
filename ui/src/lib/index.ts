// Public entry point for @lung/ui — Lung App Framework UI components, agent elements, and typed gateway client.

// Core framework shell & primary views
export { default as UnfoldingCanvas } from "./UnfoldingCanvas.svelte";
export type { UtilitySection, ZoomLevel } from "./gateway";
export { default as OversightBreadcrumbs } from "./OversightBreadcrumbs.svelte";
export { default as OversightKpiStrip } from "./OversightKpiStrip.svelte";
export { default as OversightDrawers } from "./OversightDrawers.svelte";
export { default as GoalDetailView } from "./GoalDetailView.svelte";
export { default as QueueView } from "./QueueView.svelte";
export { default as DecisionsView } from "./DecisionsView.svelte";
export { default as GraveyardView } from "./GraveyardView.svelte";
export { default as ProvidersView } from "./ProvidersView.svelte";
export { default as UnderHoodView } from "./UnderHoodView.svelte";
export { default as UsersView } from "./UsersView.svelte";
export { default as AuthGateView } from "./AuthGateView.svelte";
export { default as CausalityGraphView } from "./CausalityGraphView.svelte";
export { default as MapRelView } from "./MapRelView.svelte";

// Drawers, viewers, modals & shared display primitives
export { default as DeliverableViewer } from "./DeliverableViewer.svelte";
export { default as WorkerTailViewer } from "./WorkerTailViewer.svelte";
export { default as StewardDrawer } from "./StewardDrawer.svelte";
export { default as StewardChat } from "./StewardChat.svelte";
export { default as VoiceCallDrawer } from "./VoiceCallDrawer.svelte";
export { default as KpiDetailDrawer } from "./KpiDetailDrawer.svelte";
export { default as DecisionDrawer } from "./DecisionDrawer.svelte";
export { default as WorkUnitDrawer } from "./WorkUnitDrawer.svelte";
export { default as IncidentCaseDrawer } from "./IncidentCaseDrawer.svelte";
export { default as InitiativeDrawer } from "./InitiativeDrawer.svelte";
export { default as CaseNarrativeCard } from "./CaseNarrativeCard.svelte";
export { default as NewProjectModal } from "./NewProjectModal.svelte";
export { default as SubmitWorkModal } from "./SubmitWorkModal.svelte";
export { default as SecretsPanel } from "./SecretsPanel.svelte";
export { default as AnnotationsPanel } from "./AnnotationsPanel.svelte";
export { default as AccordionPanel } from "./AccordionPanel.svelte";
export { default as Markdown } from "./Markdown.svelte";

// Agent elements
export { default as Confirmation } from "./agent-elements/Confirmation.svelte";
export { default as ContextMeter } from "./agent-elements/ContextMeter.svelte";
export { default as Conversation } from "./agent-elements/Conversation.svelte";
export { default as Message } from "./agent-elements/Message.svelte";
export { default as Reasoning } from "./agent-elements/Reasoning.svelte";
export { default as ToolCall } from "./agent-elements/ToolCall.svelte";

// Gateway client, types & helpers
export * from "./auth";
export * from "./gateway";
export * from "./markdown";
export * from "./okr";
export * from "./taskTitle";
