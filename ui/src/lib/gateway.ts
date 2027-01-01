// Typed fail-closed client for the local read-only gateway (fleet.v1, register.v1, decisions.v1, providers.v1).
// Exact pico-dollar integers are decoded as strings/bigint; missing measurements stay null, never 0.

export type ViewName =
  | "today.v1"
  | "fleet.v1"
  | "register.v1"
  | "decisions.v1"
  | "decisions-log.v1"
  | "providers.v1"
  | "chat-sessions.v1"
  | "chat.v1"
  | "item.v1"
  | "incident.v1"
  | "initiative.v1"
  | "ask.v1"
  | "goals.v1"
  | "goal.v1"
  | "story.v1"
  | "steward-update.v1"
  | "graveyard.v1"
  | "causality.v1"
  | "scope.v1"
  | "oversight.v1"
  | "worker-tail.v1"
  | "kpi-detail.v1"
  | "costs.v1"
  | "health.v1"
  | "reports.v1"
  | "flight.v1"
  | "queue.v1"
  | "holds.v1"
  | "backlog.v1"
  | "users.v1"
  | "presence.v1";

export type DomainViewName = `domain.${string}.${string}.v${number}`;

export const DOMAIN_VIEW_RE = /^domain\.[a-z][a-z0-9_]*\.[a-z][a-z0-9_]*\.v[1-9]\d*$/;

export function isDomainViewName(viewId: string): viewId is DomainViewName {
  return DOMAIN_VIEW_RE.test(viewId);
}

export type DomainViewQueryParams = Record<string, string | number | boolean | null | undefined>;

export interface ViewEnvelope<V extends ViewName | DomainViewName, D> {
  view: V;
  tenant: string | null;
  project: string | null;
  as_of_ms: number | null;
  freshness: string;
  data: D;
}

export interface KeyedRow<R> {
  key: string;
  row: R;
}

export type InitiativeStatus =
  | "proposed"
  | "active"
  | "waiting_decision"
  | "blocked"
  | "paused"
  | "completed"
  | "abandoned";

export type NextStep =
  | "plan_items"
  | "dispatch_ready"
  | "wait_for_ask"
  | "wait_for_upstream"
  | "verify_outcome"
  | "close"
  | "none";

export type WaitingOnKind =
  | "none"
  | "ask"
  | "upstream_project"
  | "item_block"
  | "capacity"
  | "hold";

export type ItemStatus =
  | "draft"
  | "ready"
  | "queued"
  | "claimed"
  | "landed"
  | "blocked"
  | "cancelled";

export type DeliverableStatus = "open" | "in_progress" | "landed" | "waived";

export type ChannelKind = "telegram" | "slack" | "sms" | "email" | "phone" | "webrtc";

export type ScopeAssignmentType = "tenant" | "organisation" | "portfolio" | "project";

export type ChatEventKind =
  | "user"
  | "status"
  | "thinking"
  | "toolCall"
  | "toolResult"
  | "assistant"
  | "usage"
  | "turnEnd"
  | "refusal";

export interface PortfolioRow {
  project: string;
  ready: number;
  held: number;
  blocked: number;
  running: number;
  spent_pico: string;
  budget_pico: string | null;
  alerts: number;
}

export interface WorkerRow {
  host: string;
  instance: string;
  item: string;
  phase: string;
  spent_pico: string | null;
  since_seconds: number;
  idle_seconds: number | null;
}

export interface AlertRow {
  kind: string;
  subject: string;
  since: number;
  title: string;
  project: string;
}

export interface QueueRow {
  id: string;
  project: string;
  title: string;
  prompt?: string | null;
  state: "ready" | "held" | "claimed" | "landed" | "blocked" | "cancelled";
  priority: number;
  class: string;
  holder: string | null;
  deps: string[];
  block_kind: string | null;
  at: number;
  spent_pico: string | null;
  wall_seconds: number | null;
  landed_sha: string | null;
}

export interface FleetData {
  tenant: string;
  sections: {
    portfolio: KeyedRow<PortfolioRow>[];
    workers: KeyedRow<WorkerRow>[];
    alerts: KeyedRow<AlertRow>[];
    queue: KeyedRow<QueueRow>[];
  };
  items: KeyedRow<QueueRow>[];
  total: number;
  limit: number;
  offset: number;
}

export interface QueueQueryParams {
  tenant?: string;
  project?: string;
  state?: QueueRow["state"] | string;
  status?: string;
  block_kind?: string;
  cursor?: string | null;
  limit?: number;
  offset?: number;
  q?: string;
}

export interface QueueBlockKindCount {
  block_kind: string;
  count: number;
}

export interface QueueBlockDigest {
  blocked: number;
  landed: number;
  other: number;
  skipped: number;
  by_kind: QueueBlockKindCount[];
}

export interface QueueViewCounts {
  total: number;
  ready: number;
  held: number;
  claimed: number;
  blocked: number;
  landed: number;
  cancelled: number;
}

export interface QueueViewData {
  items: KeyedRow<QueueRow>[];
  total: number;
  limit: number;
  offset: number;
  cursor: string | null;
  next_cursor: string | null;
  block_digest: QueueBlockDigest;
  counts: QueueViewCounts;
}

export interface TodayAttentionAsk {
  kind: "ask";
  id: string;
  title: string;
  reason_code: string;
  priority_rank: number;
}

export interface TodayAttentionAlert {
  kind: "alert";
  id: string;
  title: string;
  project: string;
  alert_kind: string;
  since: number;
}

export interface TodayAttentionBlock {
  kind: "block";
  id: string;
  title: string;
  project: string;
  at: number;
  block_kind: string | null;
}

export type TodayAttentionItem = TodayAttentionAsk | TodayAttentionAlert | TodayAttentionBlock;

export interface TodaySelfHealingIncident {
  kind: "incident";
  incident_id: string;
  pattern_key: string;
  title: string;
  status: string;
  occurrence_count: number;
  fix_item_id: string | null;
  resolved_by_commit: string | null;
  at: number;
}

export interface TodaySelfHealingAutoRemediation {
  kind: "auto_remediation";
  item_id: string;
  item_slug: string | null;
  item_title: string | null;
  supersedes_item_id: string | null;
  supersedes_item_slug: string | null;
  supersedes_item_title: string | null;
  resolved_by_item_id: string | null;
  resolved_by_commit: string | null;
  remediation_note: string;
  status: string;
  at: number;
}

export type TodaySelfHealingItem = TodaySelfHealingIncident | TodaySelfHealingAutoRemediation;

export interface TodayInFlightItem {
  host: string;
  project?: string | null;
  item: string;
  age_seconds: number;
}

export type FleetStatus = "Running" | "Hosts paused" | "Blocked on dependencies" | "Queue empty";

export type KpiDetailKind = "landed" | "blocked" | "cost";

export interface KpiDetailItem {
  id: string;
  project: string;
  goal: string;
  title: string;
  host: string;
  outcome: string;
  outcome_kind: string;
  landed_sha: string | null;
  spent_pico: string | null;
  spent_usd: string;
  wall_seconds: number | null;
  at: number;
  incident_id: string | null;
}

export interface KpiFailureKindCount {
  kind: string;
  count: number;
}

export interface KpiSpendBucket {
  key: string;
  outcome?: string;
  count: number;
  spent_pico: string;
  spent_usd: string;
}

export interface KpiDetailData {
  kind: KpiDetailKind;
  items: KpiDetailItem[];
  failure_kinds: KpiFailureKindCount[];
  total_spend_pico: string;
  total_spend_usd: string;
  spend_by_project: KpiSpendBucket[];
  spend_by_goal: KpiSpendBucket[];
  spend_by_outcome: KpiSpendBucket[];
}

export interface TodayData {
  kpis: {
    fleet: { active: number; idle_paused: number; total_slots: number | null; status: FleetStatus };
    finished_24h: { landed: number; blocked: number };
    needs_you: number;
    spend_24h_usd: string;
    spend_24h_pico: string;
  };
  needs_attention: TodayAttentionItem[];
  self_healing: TodaySelfHealingItem[];
  in_flight: TodayInFlightItem[];
}

export interface HealthzResult {
  ok: boolean;
  status: string;
  as_of_ms: number | null;
}

export interface GoalRow {
  slug: string;
  title: string;
  priority: number;
}

export interface InitiativeRow {
  slug: string;
  goal_slug: string | null;
  title: string;
  status: InitiativeStatus;
  next_step: NextStep;
  waits_on: string;
  priority: number;
}

export interface AskRow {
  ask_id: string;
  question: string;
  reason_code: string;
  status: "open" | "answered" | "changed" | "withdrawn";
  priority_rank: number;
}

export interface RegisterData {
  goals: GoalRow[];
  initiatives: InitiativeRow[];
  open_asks: AskRow[];
}

export interface DecisionsData {
  open_asks: AskRow[];
}

export interface DecisionRecord {
  decision_id: string;
  decision_number: number;
  scope_type: ScopeAssignmentType;
  scope_id: string;
  areas: string[];
  title: string;
  status: string;
  decided_at: string | null;
  decided_by: string | null;
  sections: {
    context: string;
    decision: string;
    consequences: string;
    open_questions: string;
    alternatives_considered: string;
  };
  design_doc_refs: string[];
}

export interface AttachmentRow {
  attachment_id: string;
  ask_id: string | null;
  scope_id?: string | null;
  project_id?: string | null;
  scope_slug?: string | null;
  filename: string;
  content_type: string;
  byte_size: number;
  sha256: string;
  storage_key: string;
  uploaded_by_name: string | null;
  created_at: string;
}

export interface VaultSecretMeta {
  id: string;
  name: string;
  description: string;
  created_at: string;
  updated_at: string;
}

export type AnnotationKind = "note" | "rationale" | "blocker" | "handoff";

export interface AnnotationRow {
  annotation_id: string;
  target_kind: "goal" | "initiative" | "scope" | "item";
  target_id: string;
  kind: AnnotationKind;
  body: string;
  author_name: string;
  author_email: string;
  pinned: boolean;
  created_at: string;
  updated_at: string;
}

export interface AnsweredAskRecord {
  ask_id: string;
  question: string;
  reason_code: string;
  choice: string;
  note: string;
  responder_name: string | null;
  answered_at: string;
}

export interface DecisionsLogData {
  decisions: DecisionRecord[];
  items: DecisionRecord[];
  answered_asks?: AnsweredAskRecord[];
  total: number;
  limit: number;
  offset: number;
}

export interface ListQueryParams {
  tenant?: string;
  project?: string;
  limit?: number;
  offset?: number;
  status?: string;
  q?: string;
}

export interface ConfirmationChallenge {
  status: "confirmation_required";
  confirmation_id: string;
  nonce: string;
  summary: string;
  expires_at_ms: number | null;
  confirmation_token?: string | null;
  command?: string | null;
}

export interface ApproveConfirmationPayload {
  confirmation_id: string;
  approved: boolean;
  nonce: string;
  idempotency_key?: string;
}

export interface ApproveConfirmationResult {
  ok: boolean;
  accepted: boolean;
  confirmation_id: string;
  status: "approved" | "rejected" | string;
  confirmation_token: string | null;
  command_kind: string | null;
  message_id: number | null;
  idempotency_key: string | null;
  result?: unknown;
}

export interface CancelResult {
  ok: boolean;
  id: string;
  queue: string;
  idempotency_key?: string | null;
}

export interface RetryResult {
  ok: boolean;
  id: string;
  retry_id: string;
  queue: string;
  idempotency_key?: string | null;
}

export interface SteerResult {
  ok: boolean;
  id: string;
  steer_id: string;
  queue: string;
  idempotency_key?: string | null;
}

export interface ResubmitPayload {
  intent?: string;
  done_when?: string;
  files?: string[];
  profile?: string;
  queue?: string;
  confirmation_token?: string | null;
  idempotency_key?: string;
}

export interface ResubmitResult {
  ok: boolean;
  id: string;
  resubmit_id: string;
  supersedes: string;
  queue: string;
  status: string;
  message_id: number | null;
  idempotency_key?: string | null;
}

export type HoldScope = "fleet" | "project" | "item" | "away";

export interface SetHoldPayload {
  scope: HoldScope;
  target_id: string;
  active: boolean;
  reason: string;
  ttl_seconds?: number | null;
  confirmation_token?: string | null;
  idempotency_key?: string;
}

export interface SetHoldResult {
  ok: boolean;
  scope: HoldScope;
  target_id: string;
  active: boolean;
  reason: string;
  ttl_seconds: number | null;
  idempotency_key?: string | null;
}

export type HoldEntryScope = HoldScope | "host";

export interface HoldEntry {
  hold_id: string;
  tenant_id: string | null;
  scope_type: HoldEntryScope;
  target_id: string;
  active: boolean;
  reason: string;
  expires_at_epoch_s: number | null;
  created_by: string | null;
  created_at: string | null;
  updated_at: string | null;
}

export interface HoldsViewData {
  away: boolean;
  fleet_held: boolean;
  holds: HoldEntry[];
}

export type BacklogItemState =
  | "draft"
  | "ready"
  | "queued"
  | "claimed"
  | "landed"
  | "blocked"
  | "cancelled"
  | "held";

export interface BacklogDepRef {
  item_id: string;
  slug: string;
  title: string;
  status: ItemStatus;
}

export interface BacklogEntry {
  item_id: string;
  slug: string;
  title: string;
  status: BacklogItemState;
  priority: number;
  files: string[];
  deps: string[];
  unmet_deps: string[];
  dependents: string[];
  ready_to_dispatch: boolean;
  initiative_id: string | null;
  initiative_slug: string | null;
  initiative_title: string | null;
  holder: string | null;
  queue_state: string | null;
  rests_on?: BacklogDepRef[];
  unlocks?: BacklogDepRef[];
}

export interface BacklogDepEdge {
  item_id: string;
  depends_on_item_id: string;
}

export interface BacklogViewData {
  project: string | null;
  items: BacklogEntry[];
  edges: BacklogDepEdge[];
  counts: {
    total: number;
    ready: number;
    queued: number;
    claimed: number;
    landed: number;
    blocked: number;
    waiting_deps: number;
  };
}

export interface SubmitItemPayload {
  project: string;
  intent: string;
  done_when: string;
  to?: string | null;
  profile?: string | null;
  files?: string[];
  keys?: string[];
  depends_on?: string[];
  reply_to?: string | null;
  thread?: string | null;
  priority?: number;
  queue?: string;
  confirmation_token?: string | null;
  idempotency_key?: string;
}

export interface SubmitItemResult {
  ok: boolean;
  accepted: boolean;
  status: string;
  id: string;
  queue: string;
  project: string | null;
  message_id: number | null;
  idempotency_key?: string | null;
}

export type FlightTimelineTone = "ready" | "running" | "warn" | "blocked" | "neutral";

export interface FlightQueryParams {
  tenant?: string;
  project?: string;
  run_id?: string;
  include_logs?: boolean;
}

export interface FlightTimelineEvent {
  seq: number;
  at: number | null;
  phase: string;
  kind: string;
  title: string;
  detail: string | null;
  host: string | null;
  tone: FlightTimelineTone;
  spent_pico: string | null;
  wall_seconds: number | null;
  pointer: string | null;
}

export interface FlightPhaseSpan {
  phase: string;
  start: number | null;
  finish: number | null;
  event_count: number;
}

export interface FlightGap {
  kind: string;
  seq?: number | null;
  phase?: string | null;
  label?: string | null;
}

export interface FlightLogPointer {
  kind: string;
  label: string;
  url: string | null;
  pointer: string | null;
  size_bytes: number | null;
}

export interface FlightViewData {
  run_id: string;
  item_id: string | null;
  slug: string | null;
  project: string | null;
  status: string;
  host: string | null;
  complete: boolean;
  dead: boolean;
  event_count: number;
  spent_pico: string | null;
  wall_seconds: number | null;
  landed_sha: string | null;
  phases: FlightPhaseSpan[];
  events: FlightTimelineEvent[];
  gaps: FlightGap[];
  log_pointers: FlightLogPointer[];
}

export interface CostsQueryParams {
  tenant?: string;
  project?: string;
  window_start_s?: number;
  window_len_s?: number;
}

export interface CostsProjectBucket {
  project: string;
  count: number;
  spent_pico: string;
  spent_usd: string;
  budget_pico: string | null;
}

export interface CostsRouteClassBucket {
  route_class: string;
  count: number;
  spent_pico: string;
  spent_usd: string;
}

export interface CostsViewData {
  window_start_s: number;
  window_len_s: number;
  total_spend_pico: string;
  total_spend_usd: string;
  by_project: CostsProjectBucket[];
  by_route_class: CostsRouteClassBucket[];
}

export interface HealthQueryParams {
  tenant?: string;
  project?: string;
  window_start_s?: number;
  window_len_s?: number;
}

export interface HealthWindow {
  start: number;
  length_seconds: number;
}

export interface HealthGroup {
  spend_summary?: string;
  key: string;
  rows: number;
  landed: number;
  blocked: number;
  cancelled: number;
  spent_pico: string;
  spent_usd?: string;
  calls: number;
}

export interface HealthViewData {
  spend_summary?: string;
  findings?: number;
  window: HealthWindow;
  unreadable: number;
  rows: number;
  landed: number;
  blocked: number;
  cancelled: number;
  landed_per_day: number[];
  wall_p50_s: number | null;
  wall_p90_s: number | null;
  first_try_micro: number | null;
  calls: number;
  spent_pico: string;
  spent_usd?: string;
  cache_micro: number | null;
  busy_workers_micro: number | null;
  failure_micro: number | null;
  hosts: HealthGroup[];
  projects: HealthGroup[];
  not_landed: HealthGroup[];
}

export interface ReportsQueryParams extends ListQueryParams {
  steward_id?: string;
}

export interface StewardCursorRow {
  project_id: string;
  project: string | null;
  steward_identity_id: string;
  steward: string | null;
  last_seen_outcome_at: string | null;
  last_seen_outcome_msg_id: number;
  last_seen_ask_at: string | null;
  last_reported_at: string | null;
  last_reported_status: string;
  updated_at: string | null;
}

export interface StewardReportItem {
  report_id: string;
  project_id: string;
  project: string | null;
  steward: string;
  steward_identity_id: string;
  recipient: string;
  summary_text: string;
  narrative: string;
  report_body: Record<string, unknown>;
  cursor_outcome_at_us: number;
  cursor_outcome_msg_id: number;
  reported_at: number;
  mentioned_refs: StewardMentionRef[];
}

export interface ReportsViewData {
  reports: StewardReportItem[];
  cursors: StewardCursorRow[];
  total: number;
  limit: number;
  offset: number;
}

export interface ProviderEntry {
  ref: string;
  kind: string;
  priority: number;
  allowance_id: string;
  credential: { ref: string; source: string };
}

export interface RouteHop {
  model: string;
  providerRef: string;
  cache: string | null;
}

export interface ProjectLimits {
  soft_budget_pico?: string | null;
  fuse_pico?: string | null;
  wall_seconds?: number | null;
}

export interface ProjectProviders {
  project: string;
  project_id: string;
  providers: ProviderEntry[];
  models: Record<string, RouteHop[] | string>;
  limits?: ProjectLimits | null;
}

export interface ProvidersData {
  projects: ProjectProviders[];
}

export interface ChatUsage {
  prompt_tokens: number;
  cached_tokens: number;
  output_tokens: number;
  spent_pico: string | null;
  cache_share_millionths: number | null;
}

export interface ChatSessionRow {
  session_id: string;
  steward: string | null;
  project: string | null;
  title?: string | null;
  created_at_ms: number | null;
  updated_at_ms: number;
  message_count: number;
  last_seq: number;
  in_flight: boolean;
  usage: ChatUsage;
}

export interface ChatSessionsData {
  sessions: ChatSessionRow[];
}

export interface ChatTraceEvent {
  seq: number;
  turn: number;
  kind: ChatEventKind;
  text?: string | null;
  tokens?: number | null;
  id?: string;
  tool?: string;
  input?: string;
  ok?: boolean;
  output?: string;
  size?: number;
  pointer?: string | null;
  promptTokens?: number;
  cachedTokens?: number;
  outputTokens?: number;
  spentPico?: string | null;
  outcome?: string;
  reason?: string | null;
}

export interface ChatViewData {
  session_id: string;
  steward: string | null;
  project: string | null;
  status: "idle" | "in_flight";
  after_seq: number;
  last_seq: number;
  events: ChatTraceEvent[];
  usage: ChatUsage;
}

export type PresenceSessionStatus = "active" | "idle" | "paused" | "ended";
export type PresenceSessionMode = "companion" | "steward" | "worker" | "observer";
export type BlackboardEntryKind = "note" | "focus" | "status" | "context" | "handoff" | "alert" | "artifact";

export interface PresenceSessionRow {
  presence_id: string;
  session_id: string;
  actor_key: string;
  project: string | null;
  channel: string;
  status: PresenceSessionStatus;
  mode: PresenceSessionMode;
  summary: string;
  metadata: Record<string, unknown>;
  last_heartbeat_at_ms: number;
  expires_at_ms: number | null;
}

export interface BlackboardEntryRow {
  entry_id: string;
  scope_key: string;
  entry_key: string;
  kind: BlackboardEntryKind;
  value: Record<string, unknown>;
  summary: string;
  author: string;
  session_id: string | null;
  project: string | null;
  version: number;
  expires_at_ms: number | null;
  updated_at_ms: number;
}

export interface PresenceViewData {
  ok: boolean;
  sessions: PresenceSessionRow[];
  blackboard: BlackboardEntryRow[];
}

export interface PresenceQueryParams {
  project?: string;
  scope_key?: string;
  session_id?: string;
  limit?: number;
}

export interface PresenceUpdatePayload {
  session_id: string;
  actor_key?: string;
  status?: PresenceSessionStatus;
  mode?: PresenceSessionMode;
  channel?: string;
  project?: string | null;
  summary?: string;
  metadata?: Record<string, unknown>;
  ttl_seconds?: number;
}

export interface BlackboardWritePayload {
  scope_key: string;
  entry_key: string;
  kind?: BlackboardEntryKind;
  value?: Record<string, unknown>;
  summary?: string;
  author?: string;
  session_id?: string | null;
  project?: string | null;
  expected_version?: number | null;
  ttl_seconds?: number | null;
}

export interface SendChatResult {
  accepted: boolean;
  status: string;
  session_id: string;
  steward: string;
  project: string | null;
  mode: "new" | "continue";
}

export interface ChatStreamFrame {
  type: "chat-event" | "idle";
  event?: ChatTraceEvent;
  last_seq?: number;
}

export interface ItemLineageEntry {
  lineage_id: string;
  item_id: string;
  supersedes_item_id: string | null;
  resolved_by_item_id: string | null;
  resolved_by_commit: string | null;
  remediation_note: string;
  created_at: number;
}

export interface ItemOutcomeDetail {
  msg_id: number;
  host: string;
  at: number;
  outcome: string | null;
  kind: string | null;
  what: string | null;
  landed_sha: string | null;
  spent_pico: string | null;
  spent_exact: boolean | null;
  observed_agent_pico: string | null;
  wall_seconds: number | null;
  cause: unknown;
}

export interface ItemFollowUpDetail {
  msg_id: number;
  kind: string | null;
  item_id: string | null;
  project: string | null;
  generation: string | null;
  enqueued_at: number | null;
  archived_at: number | null;
  host: string | null;
  at: number | null;
  outcome: string | null;
  what: string | null;
  cause: unknown;
}

export interface ItemLinkedIncident {
  incident_id: string;
  pattern_key: string;
  title: string;
  status: string;
  fix_item_id: string | null;
  resolved_by_commit: string | null;
}

export interface CaseNarrativeStage {
  stage: string;
  tone: "ready" | "running" | "warn" | "blocked" | "neutral";
  title: string;
  detail: string;
  at: number | null;
}

export interface CaseNarrativeMention {
  kind: "initiative" | "incident" | "item" | "commit";
  id: string;
  label: string;
}

export interface CaseNarrative {
  headline: string;
  summary: string;
  stages: CaseNarrativeStage[];
  mentions: CaseNarrativeMention[];
}

export type ItemDetailStatus =
  | ItemStatus
  | "pending"
  | "finding"
  | "done"
  | "needsClarification"
  | "unknown";

export interface ItemDetailData {
  item: {
    id: string;
    slug: string;
    title: string;
    prompt?: string | null;
    intent?: string | null;
    status: ItemDetailStatus;
    priority: number;
    files: string[];
    project: string | null;
    initiative_slug: string | null;
    initiative_title: string | null;
    created_at: number;
    updated_at: number;
    host?: string | null;
    holder?: string | null;
    lease_age_seconds?: number | null;
  };
  outcome: ItemOutcomeDetail | null;
  follow_up?: ItemFollowUpDetail | null;
  lineage: ItemLineageEntry[];
  incident: ItemLinkedIncident | null;
  case_narrative?: CaseNarrative | null;
}

export interface IncidentOccurrenceRow {
  occurrence_id: string;
  q: string;
  msg_id: number | null;
  item_id: string;
  created_at: number;
}

export interface IncidentDetailData {
  incident: {
    incident_id: string;
    pattern_key: string;
    title: string;
    status: "open" | "investigating" | "fix_queued" | "resolved";
    fix_item_id: string | null;
    resolved_by_commit: string | null;
    created_at: number;
    resolved_at: number | null;
  };
  occurrences: IncidentOccurrenceRow[];
  fix_item: {
    item_id: string;
    slug: string;
    title: string;
    status: ItemStatus;
  } | null;
  case_narrative?: CaseNarrative | null;
}

export interface InitiativeAskDetail {
  ask_id: string;
  question: string;
  reason_code: string;
  why_yours: string;
  worst_consequence: Record<string, unknown>;
  options: unknown[];
  silence_default: "wait" | "decline_and_park";
  status: AskRow["status"];
  stage: "proposed" | "authorized" | "executed" | "verified";
  floored: boolean;
  priority_rank: number;
}

export interface InitiativeDetailData {
  initiative: {
    initiative_id: string;
    slug: string;
    goal_slug: string | null;
    title: string;
    summary: string;
    status: InitiativeStatus;
    next_step: NextStep;
    next_step_note: string;
    waiting_on_kind: WaitingOnKind;
    waiting_on_ref: string;
    waiting_ask_id: string | null;
    priority: number;
    progress_evidence: unknown[];
  };
  items: Array<{
    item_id: string;
    slug: string;
    title: string;
    status: ItemStatus;
    priority: number;
  }>;
  open_asks: InitiativeAskDetail[];
}

export interface AskDetailOption {
  id: string;
  label: string;
  description?: string;
  recommended?: boolean;
}

export interface AskDetailData {
  ask_id: string;
  question: string;
  reason_code: string;
  why_yours: string;
  worst_consequence: Record<string, unknown>;
  options: AskDetailOption[];
  silence_default: "wait" | "decline_and_park";
  evidence_refs: Record<string, unknown>;
  status: AskRow["status"];
  stage: "proposed" | "authorized" | "executed" | "verified";
  floored: boolean;
  priority_rank: number;
  version: number;
  created_at: number;
  updated_at: number;
}

export type KeyResultComparator = "<=" | ">=" | "==";
export type KeyResultStatus = "met" | "on_track" | "at_risk" | "red";

export interface GoalKeyResult {
  kr_id: string;
  metric_key: string;
  label: string;
  comparator: KeyResultComparator;
  target: number;
  current: number;
  unit: string;
  status: KeyResultStatus;
  priority: number;
}

export interface ItemsCompletionSplit {
  landed: number;
  running?: number;
  left?: number;
  remaining: number;
  blocked: number;
}

export interface GoalInitiativeSummary {
  initiative_id: string;
  slug: string;
  title: string;
  status: InitiativeStatus;
  next_step: NextStep;
  items_split: ItemsCompletionSplit;
  priority: number;
}

export interface GoalOverviewRow {
  verdicts?: string[];
  goal_id: string;
  project_id: string;
  slug: string;
  title: string;
  metric: string;
  horizon: string;
  priority: number;
  key_results: GoalKeyResult[];
  items_split: ItemsCompletionSplit;
  initiatives: {
    total: number;
    by_status: Record<string, number>;
    items: GoalInitiativeSummary[];
  };
  allocation: {
    active_workers: number;
    queued_items: number;
    spend_24h_pico: string;
    spend_7d_pico: string;
  };
}

export interface GoalsViewData {
  goals: GoalOverviewRow[];
}

export interface GoalDetailDependencyRef {
  item_id: string;
  slug: string;
  title: string;
  status: ItemStatus;
}

export interface GoalDetailInitiative {
  initiative_id: string;
  slug: string;
  title: string;
  status: InitiativeStatus;
  next_step: NextStep;
  items_split: ItemsCompletionSplit;
  waiting_on_kind: WaitingOnKind;
  waiting_ask_id: string | null;
  priority: number;
}

export interface GoalDetailInFlightItem {
  item_id: string;
  slug: string;
  title: string;
  host: string;
  age_seconds: number;
  initiative_slug: string | null;
}

export interface GoalDetailWaitingItem {
  item_id: string;
  slug: string;
  title: string;
  status: ItemStatus;
  priority: number;
  initiative_slug: string | null;
  rests_on: GoalDetailDependencyRef[];
  unlocks: GoalDetailDependencyRef[];
}

export interface GoalDetailData {
  scorecard?: ReturnType<typeof decodeScorecard>;
  goal: {
    goal_id: string;
    project_id: string;
    slug: string;
    title: string;
    metric: string;
    horizon: string;
    priority: number;
  };
  key_results: GoalKeyResult[];
  items_split: ItemsCompletionSplit;
  allocation: {
    active_workers: number;
    queued_items: number;
    spend_24h_pico: string;
    spend_7d_pico: string;
  };
  initiatives: GoalDetailInitiative[];
  in_flight: GoalDetailInFlightItem[];
  waiting_items: GoalDetailWaitingItem[];
  blocked_items: GoalDetailWaitingItem[];
}

export interface CausalityNodeRef {
  kind: "item" | "initiative";
  id: string;
  slug: string;
  title: string;
  status: string;
}

export interface CausalityGoal {
  goal_id: string;
  slug: string;
  title: string;
  priority: number;
  project: string | null;
}

export interface CausalityInitiative {
  initiative_id: string;
  slug: string;
  title: string;
  status: InitiativeStatus;
  next_step: NextStep;
  waiting_on_kind: WaitingOnKind;
  waiting_on_ref: string;
  waiting_ask_id: string | null;
  priority: number;
  goal_slug: string;
  goal_title: string;
  project: string | null;
  rests_on: CausalityNodeRef[];
  unlocks: CausalityNodeRef[];
}

export interface CausalityItem {
  item_id: string;
  slug: string;
  title: string;
  status: ItemStatus;
  priority: number;
  initiative_id: string | null;
  initiative_slug: string;
  goal_slug: string;
  project: string | null;
  holder: string | null;
  lease_age_seconds: number | null;
  rests_on: CausalityNodeRef[];
  unlocks: CausalityNodeRef[];
}

export interface CausalityEdge {
  from_id: string;
  to_id: string;
  kind: string;
  blocking?: boolean;
  from_status?: string | null;
  to_status?: string | null;
  cross_initiative?: boolean;
  standalone?: boolean;
}

export interface CausalityInitiativeEdge {
  from_id: string;
  to_id: string;
  kind: string;
  blocking: boolean;
  from_status: string | null;
  to_status: string | null;
  edge_count: number;
}

export interface CausalityGoalEdge {
  from_id: string;
  to_id: string;
  kind: string;
  weight: number;
  blocking: boolean;
  child_scope_id: string | null;
  parent_scope_id: string | null;
}

export interface CausalityEdgeSupply {
  item_edges: number;
  initiative_edges: number;
  goal_edges: number;
  blocking_item_edges: number;
  blocking_initiative_edges: number;
  blocking_goal_edges: number;
  cross_initiative_edges: number;
  standalone_items: number;
  standalone_edges: number;
}


export interface ScopeNode {
  scope_id: string;
  kind: "portfolio" | "org_unit" | "project" | "shared_lib";
  slug: string;
  title: string;
  project_id: string | null;
  budget_pico: string | null;
  slot_cap: number | null;
  status: "active" | "paused" | "archived";
}

export interface ScopeEdge {
  parent_scope_id: string;
  child_scope_id: string;
  edge_kind: string;
}

export interface ScopeObjectiveLink {
  child_goal_id: string;
  parent_goal_id: string;
  child_scope_id: string | null;
  parent_scope_id: string | null;
  link_kind: string;
  weight: number;
}

export interface ScopeRollup {
  scope_id: string;
  reachable_count: number;
  queued_items: number;
  active_slots: number;
  deliverables_count: number;
}

export interface WorkDeliverable {
  deliverable_id: string;
  item_id: string | null;
  scope_id: string | null;
  project_id: string | null;
  commit_sha: string;
  commit_summary: string;
  files_changed: string[];
  docs_updated: string[];
  unlocked_items: string[];
  recorded_at: string;
}

export interface ScopeSmell {
  kind: "unlinked_scope" | "orphan_initiative" | "misaligned_allocation";
  scope_id: string;
  initiative_id?: string;
  reason?: string;
}


export type OversightWorkUnitState = "running" | "queued" | "landed" | "planning";
export type OversightIncidentSlot = "symptom" | "root_cause" | "action" | "prevention";
export type OversightIncidentCaseStatus = "open" | "investigating" | "remediated" | "blocked" | "resolved";
export type OversightNextStepTone = "insight" | "running" | "cost" | "progress";

export interface OversightWorkUnit {
  kind: "work_unit";
  item_id: string;
  slug: string;
  title: string;
  state: OversightWorkUnitState;
  state_label: string;
  priority: number;
  initiative_slug?: string;
  host?: string;
  landed_sha?: string;
  spent_pico?: number;
}

export interface OversightIncidentStage {
  slot: OversightIncidentSlot;
  slot_label: string;
  title: string;
  detail: string;
}

export interface OversightIncidentCase {
  kind: "incident_case";
  incident_id: string;
  pattern_key: string;
  title: string;
  status: OversightIncidentCaseStatus;
  occurrence_count: number;
  symptom: string;
  root_cause: string;
  action: string;
  prevention: string;
  stages: OversightIncidentStage[];
  fix_item_id?: string;
  resolved_commit?: string;
}

export type OversightRecord = OversightWorkUnit | OversightIncidentCase;

export interface OversightScopeCrumb {
  scope_id: string;
  slug: string;
  title: string;
  kind: "portfolio" | "org_unit" | "project" | "shared_lib";
  active: boolean;
}

export interface OversightNextStepBadge {
  step: string;
  label: string;
  tone: OversightNextStepTone;
}

export interface OversightObjectiveScorecard {
  objective_id: string;
  scope_id: string;
  slug: string;
  title: string;
  priority: number;
  krs: Array<{
    metric_key: string;
    label: string;
    comparator: "<=" | ">=" | "==";
    target: number;
    current: number;
    unit: string;
    status: "met" | "on_track" | "at_risk" | "red";
  }>;
  kr_counts: { total: number; met: number; on_track: number; at_risk: number; red: number };
  items_split: { landed: number; remaining: number; total: number };
  total_items: number;
}

export type OversightDrawerModel =
  | { drawer: "closed" }
  | { drawer: "work_unit"; payload: OversightWorkUnit }
  | { drawer: "incident_case"; payload: OversightIncidentCase }
  | { drawer: "initiative"; payload: { initiative_id: string; slug: string; title: string; next_step: string; badge?: OversightNextStepBadge } }
  | { drawer: "decision_ask"; payload: { ask_id: string; title: string; reason_code: string; priority_rank: number } }
  | { drawer: "kpi_detail"; payload: { kpi: "fleet" | "finished_24h" | "needs_you" | "spend_24h" } };

export interface OversightViewData {
  breadcrumbs: OversightScopeCrumb[];
  scorecards: OversightObjectiveScorecard[];
  records: OversightRecord[];
  next_badges: OversightNextStepBadge[];
  drawer: OversightDrawerModel;
}

export interface ScopeViewData {
  root_scope_id: string | null;
  selected_scope_id: string | null;
  selected_scope: ScopeNode | null;
  nodes: ScopeNode[];
  edges: ScopeEdge[];
  objective_links: ScopeObjectiveLink[];
  rollups: ScopeRollup[];
  deliverables: WorkDeliverable[];
  smells: ScopeSmell[];
  pgmq_attached: boolean;
}

export interface WorkerTailSpend {
  prompt_tokens: number;
  cached_tokens: number;
  output_tokens: number;
  spent_pico: string | null;
  spent_usd: string | null;
}

export interface WorkerTailFrame {
  item_id: string;
  host: string;
  event?: ChatTraceEvent;
  chunks?: Array<Record<string, unknown>>;
  spend?: WorkerTailSpend;
  status?: string;
  last_seq?: number;
  detail?: string;
}

export interface CausalityData {
  goals: CausalityGoal[];
  initiatives: CausalityInitiative[];
  items: CausalityItem[];
  edges: CausalityEdge[];
  initiative_edges: CausalityInitiativeEdge[];
  goal_edges: CausalityGoalEdge[];
  edge_supply: CausalityEdgeSupply;
}

export interface KeyResultUpsertPayload {
  goal_id: string;
  metric_key: string;
  label: string;
  comparator: "<=" | ">=" | "==";
  target: number;
  unit?: string;
  priority?: number;
}

export interface InitiativeUpsertPayload {
  slug: string;
  title: string;
  goal_id: string;
  summary?: string;
  status?: "proposed" | "active" | "paused" | "completed" | "abandoned";
  priority?: number;
  project_id?: string | null;
}

export interface InitiativeMutationResult {
  ok: boolean;
  initiative_id: string;
  slug: string;
  status: string;
  version: number;
}

export interface GoalUpsertPayload {
  slug: string;
  title: string;
  metric?: string;
  horizon?: string;
  priority: number;
  project_id?: string;
}

export interface GoalUpsertResult {
  ok: boolean;
  goal_id: string;
  project_id: string;
  slug: string;
  title: string;
  metric: string;
  horizon: string;
  priority: number;
}

export interface GoalReorderResult {
  ok: boolean;
  goal_id: string;
  project_id: string;
  slug: string;
  title: string;
  priority: number;
}

export interface GoalDeleteResult {
  ok: boolean;
  goal_id: string;
  slug: string;
}

export type StewardMentionKind = "initiative" | "decision" | "incident" | "item";

export interface StewardMentionRef {
  kind: StewardMentionKind;
  id: string;
  label: string;
}

export interface StewardUpdateReport {
  report_id: string;
  project_id: string;
  project: string | null;
  steward: string;
  steward_identity_id: string;
  recipient: string;
  summary_text: string;
  narrative: string;
  reported_at: number;
  mentioned_refs: StewardMentionRef[];
}

export interface StewardUpdateData {
  report: StewardUpdateReport | null;
  reports: StewardUpdateReport[];
}

export type GraveyardKind = "initiative" | "decision" | "incident";

export interface GraveyardEntry {
  kind: GraveyardKind;
  id: string;
  ref: string;
  title: string;
  status: string;
  why: string;
  superseded_by: string | null;
  project: string | null;
  died_at: number;
}

export interface GraveyardData {
  entries: GraveyardEntry[];
  total: number;
  limit: number;
  offset: number;
}

export interface AnswerAskResult {
  ok: boolean;
  ask_id: string;
  answer_id: string;
  status: string;
  stage: string;
  choice: string;
  note: string;
  version: number;
  idempotency_key?: string | null;
}

export interface ProjectInitPayload {
  slug: string;
  name?: string;
  repo_url?: string;
  problem_statement: string;
  goals: Array<{
    slug: string;
    title: string;
    metric: string;
    target?: number | null;
    priority?: number;
    horizon?: string;
  }>;
  initiatives?: Array<{
    slug: string;
    goal_slug: string;
    title: string;
    priority?: number;
  }>;
  causal_links?: Array<{
    from_id: string;
    to_id: string;
    kind: "rests_on" | "unlocks";
  }>;
  provider_profile?: {
    providers: Array<{
      ref: string;
      kind: string;
      credential: { source: "scope" | "login" | "broker"; ref: string };
      allowance: {
        id: string;
        unit: string;
        grant: { unlimited: true };
        period: string;
        source: string;
        overage: string;
        check: string[];
      };
    }>;
    models: Record<string, unknown>;
    defaults?: { reasoning: null; cache: null };
    limits: { fusePico: number; softBudgetPico?: number; wallSeconds: number };
  };
}

export interface ProjectInitResult {
  ok: boolean;
  project_id: string;
  slug: string;
  name: string;
  repo_url: string;
  has_provider_profile: boolean;
  orientation: {
    problem_statement: string;
    goal_count: number;
    initiative_count: number;
    causal_links: Array<{ from_id: string; to_id: string; kind: string }>;
  };
}

export class GatewayError extends Error {
  readonly status: number;
  readonly code: string;
  readonly confirmation?: ConfirmationChallenge;
  constructor(status: number, code: string, message: string, confirmation?: ConfirmationChallenge) {
    super(message);
    this.status = status;
    this.code = code;
    this.confirmation = confirmation;
  }
}

export function isConfirmationRequired(err: unknown): err is GatewayError & { confirmation: ConfirmationChallenge } {
  return err instanceof GatewayError && err.confirmation !== undefined;
}

export function generateIdempotencyKey(channel = "web"): string {
  const id =
    typeof globalThis.crypto?.randomUUID === "function"
      ? globalThis.crypto.randomUUID()
      : `${Date.now().toString(36)}-${Math.random().toString(36).slice(2, 10)}`;
  return `${channel}:${id}`;
}

const isObj = (v: unknown): v is Record<string, unknown> => typeof v === "object" && v !== null && !Array.isArray(v);
const asStr = (v: unknown, f: string): string => {
  if (typeof v !== "string") throw new GatewayError(502, "decode_error", `expected string for ${f}`);
  return v;
};
const asOptStr = (v: unknown, f: string): string | null => (v == null ? null : asStr(v, f));
const asNum = (v: unknown, f: string): number => {
  if (typeof v !== "number" || !Number.isFinite(v)) throw new GatewayError(502, "decode_error", `expected number for ${f}`);
  return v;
};
const asOptNum = (v: unknown, f: string): number | null => (v == null ? null : asNum(v, f));
const asPico = (v: unknown, f: string): string => {
  if (typeof v === "string" && /^\d+$/.test(v)) return v;
  if (typeof v === "number" && Number.isInteger(v) && v >= 0) return String(v);
  throw new GatewayError(502, "decode_error", `expected pico integer for ${f}`);
};
const asOptPico = (v: unknown, f: string): string | null => (v == null ? null : asPico(v, f));
const asArr = (v: unknown, f: string): unknown[] => {
  if (!Array.isArray(v)) throw new GatewayError(502, "decode_error", `expected array for ${f}`);
  return v;
};

const INITIATIVE_STATUSES: readonly InitiativeStatus[] = [
  "proposed",
  "active",
  "waiting_decision",
  "blocked",
  "paused",
  "completed",
  "abandoned",
];
const NEXT_STEPS: readonly NextStep[] = [
  "plan_items",
  "dispatch_ready",
  "wait_for_ask",
  "wait_for_upstream",
  "verify_outcome",
  "close",
  "none",
];
const WAITING_ON_KINDS: readonly WaitingOnKind[] = [
  "none",
  "ask",
  "upstream_project",
  "item_block",
  "capacity",
  "hold",
];
const ITEM_STATUSES: readonly ItemStatus[] = [
  "draft",
  "ready",
  "queued",
  "claimed",
  "landed",
  "blocked",
  "cancelled",
];
const BACKLOG_ITEM_STATES: readonly BacklogItemState[] = [
  ...ITEM_STATUSES,
  "held",
];
const ITEM_DETAIL_STATUSES: readonly ItemDetailStatus[] = [
  ...ITEM_STATUSES,
  "pending",
  "finding",
  "done",
  "needsClarification",
  "unknown",
];
const CHANNEL_KINDS: readonly ChannelKind[] = [
  "telegram",
  "slack",
  "sms",
  "email",
  "phone",
  "webrtc",
];
const SCOPE_ASSIGNMENT_TYPES: readonly ScopeAssignmentType[] = [
  "tenant",
  "organisation",
  "portfolio",
  "project",
];
const CHAT_EVENT_KINDS: readonly ChatEventKind[] = [
  "user",
  "status",
  "thinking",
  "toolCall",
  "toolResult",
  "assistant",
  "usage",
  "turnEnd",
  "refusal",
];

function asEnum<T extends string>(v: unknown, allowed: readonly T[], f: string): T {
  const s = asStr(v, f);
  if (!(allowed as readonly string[]).includes(s)) {
    throw new GatewayError(502, "decode_error", `invalid ${f}: ${s}`);
  }
  return s as T;
}

export const asInitiativeStatus = (v: unknown, f = "status"): InitiativeStatus =>
  asEnum(v, INITIATIVE_STATUSES, f);
export const asNextStep = (v: unknown, f = "next_step"): NextStep =>
  asEnum(v, NEXT_STEPS, f);
export const asWaitingOnKind = (v: unknown, f = "waiting_on_kind"): WaitingOnKind =>
  asEnum(v, WAITING_ON_KINDS, f);
export const asItemStatus = (v: unknown, f = "status"): ItemStatus =>
  asEnum(v, ITEM_STATUSES, f);
export const asBacklogItemState = (v: unknown, f = "status"): BacklogItemState =>
  asEnum(v, BACKLOG_ITEM_STATES, f);
export const asItemDetailStatus = (v: unknown, f = "status"): ItemDetailStatus =>
  asEnum(v, ITEM_DETAIL_STATUSES, f);
export const asChannelKind = (v: unknown, f = "channel_kind"): ChannelKind =>
  asEnum(v, CHANNEL_KINDS, f);
export const asScopeAssignmentType = (v: unknown, f = "scope_type"): ScopeAssignmentType =>
  asEnum(v, SCOPE_ASSIGNMENT_TYPES, f);
export const asChatEventKind = (v: unknown, f = "kind"): ChatEventKind =>
  asEnum(v, CHAT_EVENT_KINDS, f);

function decodeEnvelope<V extends ViewName | DomainViewName, D>(raw: unknown, view: V, decodeData: (d: unknown) => D): ViewEnvelope<V, D> {
  if (!isObj(raw)) throw new GatewayError(502, "decode_error", "envelope must be an object");
  if (raw.view !== view) throw new GatewayError(502, "decode_error", `expected view ${view}, got ${String(raw.view)}`);
  return {
    view,
    tenant: asOptStr(raw.tenant, "tenant"),
    project: asOptStr(raw.project, "project"),
    as_of_ms: asOptNum(raw.as_of_ms, "as_of_ms"),
    freshness: asStr(raw.freshness, "freshness"),
    data: decodeData(raw.data),
  };
}

function decodeSection<R>(raw: unknown, name: string, decodeRow: (r: Record<string, unknown>) => R): KeyedRow<R>[] {
  return asArr(raw, name).map((item, i) => {
    if (!isObj(item) || !isObj(item.row)) throw new GatewayError(502, "decode_error", `${name}[${i}] invalid`);
    return { key: asStr(item.key, `${name}[${i}].key`), row: decodeRow(item.row) };
  });
}

function decodeQueueRow(r: Record<string, unknown>): QueueRow {
  const state = asStr(r.state, "state");
  if (
    state !== "ready" &&
    state !== "held" &&
    state !== "claimed" &&
    state !== "landed" &&
    state !== "blocked" &&
    state !== "cancelled"
  ) {
    throw new GatewayError(502, "decode_error", `unknown queue state: ${state}`);
  }
  return {
    id: asStr(r.id, "id"),
    project: asStr(r.project, "project"),
    title: asStr(r.title, "title"),
    prompt: r.prompt === undefined ? null : asOptStr(r.prompt, "prompt"),
    state,
    priority: asNum(r.priority, "priority"),
    class: asStr(r.class, "class"),
    holder: asOptStr(r.holder, "holder"),
    deps: asArr(r.deps, "deps").map((d, idx) => asStr(d, `deps[${idx}]`)),
    block_kind: asOptStr(r.block_kind, "block_kind"),
    at: asNum(r.at, "at"),
    spent_pico: asOptPico(r.spent_pico, "spent_pico"),
    wall_seconds: asOptNum(r.wall_seconds, "wall_seconds"),
    landed_sha: asOptStr(r.landed_sha, "landed_sha"),
  };
}

export function decodeQueueViewData(raw: unknown): QueueViewData {
  if (!isObj(raw)) throw new GatewayError(502, "decode_error", "queue.v1 data must be object");
  const items = decodeSection(raw.items, "items", decodeQueueRow);
  const rawDigest = raw.block_digest ?? raw.digest;
  if (!isObj(rawDigest)) throw new GatewayError(502, "decode_error", "queue.v1 missing block_digest");
  const by_kind: QueueBlockKindCount[] = asArr(rawDigest.by_kind ?? [], "block_digest.by_kind").map((entry, i) => {
    if (!isObj(entry)) throw new GatewayError(502, "decode_error", `block_digest.by_kind[${i}] invalid`);
    return {
      block_kind: asStr(entry.block_kind ?? entry.kind, `block_digest.by_kind[${i}].block_kind`),
      count: asNum(entry.count, `block_digest.by_kind[${i}].count`),
    };
  });
  const block_digest: QueueBlockDigest = {
    blocked: asNum(rawDigest.blocked, "block_digest.blocked"),
    landed: asNum(rawDigest.landed, "block_digest.landed"),
    other: asNum(rawDigest.other, "block_digest.other"),
    skipped: asNum(rawDigest.skipped, "block_digest.skipped"),
    by_kind,
  };
  const rawCounts = raw.counts;
  if (!isObj(rawCounts)) throw new GatewayError(502, "decode_error", "queue.v1 missing counts");
  const counts: QueueViewCounts = {
    total: asNum(rawCounts.total, "counts.total"),
    ready: asNum(rawCounts.ready, "counts.ready"),
    held: asNum(rawCounts.held, "counts.held"),
    claimed: asNum(rawCounts.claimed, "counts.claimed"),
    blocked: asNum(rawCounts.blocked, "counts.blocked"),
    landed: asNum(rawCounts.landed, "counts.landed"),
    cancelled: asNum(rawCounts.cancelled, "counts.cancelled"),
  };
  return {
    items,
    total: asNum(raw.total, "total"),
    limit: asNum(raw.limit, "limit"),
    offset: asNum(raw.offset, "offset"),
    cursor: raw.cursor === undefined ? null : asOptStr(raw.cursor, "cursor"),
    next_cursor: raw.next_cursor === undefined ? null : asOptStr(raw.next_cursor, "next_cursor"),
    block_digest,
    counts,
  };
}

function decodeFleetData(raw: unknown): FleetData {
  if (!isObj(raw) || !isObj(raw.sections)) throw new GatewayError(502, "decode_error", "fleet.v1 missing sections");
  const s = raw.sections;
  const queue = decodeSection(s.queue, "queue", decodeQueueRow);
  const items = Array.isArray(raw.items) ? decodeSection(raw.items, "items", decodeQueueRow) : queue;
  return {
    tenant: asStr(raw.tenant, "data.tenant"),
    sections: {
      portfolio: decodeSection(s.portfolio, "portfolio", (r) => ({
        project: asStr(r.project, "project"),
        ready: asNum(r.ready, "ready"),
        held: asNum(r.held, "held"),
        blocked: asNum(r.blocked, "blocked"),
        running: asNum(r.running, "running"),
        spent_pico: asPico(r.spent_pico, "spent_pico"),
        budget_pico: asOptPico(r.budget_pico, "budget_pico"),
        alerts: asNum(r.alerts, "alerts"),
      })),
      workers: decodeSection(s.workers, "workers", (r) => ({
        host: asStr(r.host, "host"),
        instance: asStr(r.instance, "instance"),
        item: asStr(r.item, "item"),
        phase: asStr(r.phase, "phase"),
        spent_pico: asOptPico(r.spent_pico, "spent_pico"),
        since_seconds: asNum(r.since_seconds, "since_seconds"),
        idle_seconds: asOptNum(r.idle_seconds, "idle_seconds"),
      })),
      alerts: decodeSection(s.alerts, "alerts", (r) => ({
        kind: asStr(r.kind, "kind"),
        subject: asStr(r.subject, "subject"),
        since: asNum(r.since, "since"),
        title: asStr(r.title, "title"),
        project: asStr(r.project, "project"),
      })),
      queue,
    },
    items,
    total: typeof raw.total === "number" ? raw.total : queue.length,
    limit: typeof raw.limit === "number" ? raw.limit : 20,
    offset: typeof raw.offset === "number" ? raw.offset : 0,
  };
}

function decodeKpiSpendBuckets(raw: unknown, label: string): KpiSpendBucket[] {
  return asArr(raw, label).map((entry, i) => {
    if (!isObj(entry)) throw new GatewayError(502, "decode_error", `${label}[${i}] invalid`);
    return {
      key: asStr(entry.key, `${label}[${i}].key`),
      outcome: entry.outcome === undefined ? undefined : asStr(entry.outcome, `${label}[${i}].outcome`),
      count: asNum(entry.count, `${label}[${i}].count`),
      spent_pico: asPico(entry.spent_pico, `${label}[${i}].spent_pico`),
      spent_usd: asStr(entry.spent_usd, `${label}[${i}].spent_usd`),
    };
  });
}

export function decodeFlightViewData(raw: unknown): FlightViewData {
  if (!isObj(raw)) throw new GatewayError(502, "decode_error", "flight.v1 data must be object");
  const phases = asArr(raw.phases ?? [], "phases").map((entry, i) => {
    if (!isObj(entry)) throw new GatewayError(502, "decode_error", `phases[${i}] invalid`);
    const event_count =
      typeof entry.event_count === "number"
        ? asNum(entry.event_count, `phases[${i}].event_count`)
        : typeof entry.events === "number"
          ? asNum(entry.events, `phases[${i}].events`)
          : Array.isArray(entry.events)
            ? entry.events.length
            : 0;
    return {
      phase: asStr(entry.phase, `phases[${i}].phase`),
      start: entry.start === undefined ? null : asOptNum(entry.start, `phases[${i}].start`),
      finish: entry.finish === undefined ? null : asOptNum(entry.finish, `phases[${i}].finish`),
      event_count,
    };
  });
  const events = asArr(raw.events ?? [], "events").map((entry, i) => {
    if (!isObj(entry)) throw new GatewayError(502, "decode_error", `events[${i}] invalid`);
    const t = typeof entry.tone === "string" ? entry.tone : "neutral";
    const tone: FlightTimelineTone =
      t === "ready" || t === "running" || t === "warn" || t === "blocked" ? t : "neutral";
    return {
      seq: asNum(entry.seq, `events[${i}].seq`),
      at: entry.at === undefined ? null : asOptNum(entry.at, `events[${i}].at`),
      phase: asStr(entry.phase, `events[${i}].phase`),
      kind: asStr(entry.kind, `events[${i}].kind`),
      title: asStr(entry.title, `events[${i}].title`),
      detail: entry.detail === undefined ? null : asOptStr(entry.detail, `events[${i}].detail`),
      host: entry.host === undefined ? null : asOptStr(entry.host, `events[${i}].host`),
      tone,
      spent_pico: entry.spent_pico === undefined ? null : asOptPico(entry.spent_pico, `events[${i}].spent_pico`),
      wall_seconds: entry.wall_seconds === undefined ? null : asOptNum(entry.wall_seconds, `events[${i}].wall_seconds`),
      pointer: entry.pointer === undefined ? null : asOptStr(entry.pointer, `events[${i}].pointer`),
    };
  });
  const gaps = asArr(raw.gaps ?? [], "gaps").map((entry, i) => {
    if (!isObj(entry)) throw new GatewayError(502, "decode_error", `gaps[${i}] invalid`);
    return {
      kind: asStr(entry.kind, `gaps[${i}].kind`),
      seq: entry.seq === undefined ? null : asOptNum(entry.seq, `gaps[${i}].seq`),
      phase: entry.phase === undefined ? null : asOptStr(entry.phase, `gaps[${i}].phase`),
      label: entry.label === undefined ? null : asOptStr(entry.label, `gaps[${i}].label`),
    };
  });
  const log_pointers = asArr(raw.log_pointers ?? [], "log_pointers").map((entry, i) => {
    if (!isObj(entry)) throw new GatewayError(502, "decode_error", `log_pointers[${i}] invalid`);
    return {
      kind: asStr(entry.kind, `log_pointers[${i}].kind`),
      label: asStr(entry.label, `log_pointers[${i}].label`),
      url: entry.url === undefined ? null : asOptStr(entry.url, `log_pointers[${i}].url`),
      pointer: entry.pointer === undefined ? null : asOptStr(entry.pointer, `log_pointers[${i}].pointer`),
      size_bytes: entry.size_bytes === undefined ? null : asOptNum(entry.size_bytes, `log_pointers[${i}].size_bytes`),
    };
  });
  return {
    run_id: asStr(raw.run_id ?? raw.run ?? raw.item_id, "run_id"),
    item_id: raw.item_id === undefined ? null : asOptStr(raw.item_id, "item_id"),
    slug: raw.slug === undefined ? null : asOptStr(raw.slug, "slug"),
    project: raw.project === undefined ? null : asOptStr(raw.project, "project"),
    status: asStr(raw.status, "status"),
    host: raw.host === undefined ? null : asOptStr(raw.host, "host"),
    complete: Boolean(raw.complete),
    dead: Boolean(raw.dead),
    event_count: typeof raw.event_count === "number" ? asNum(raw.event_count, "event_count") : events.length,
    spent_pico: raw.spent_pico === undefined ? null : asOptPico(raw.spent_pico, "spent_pico"),
    wall_seconds: raw.wall_seconds === undefined ? null : asOptNum(raw.wall_seconds, "wall_seconds"),
    landed_sha: raw.landed_sha === undefined ? null : asOptStr(raw.landed_sha, "landed_sha"),
    phases,
    events,
    gaps,
    log_pointers,
  };
}

function decodeBacklogDepRef(raw: unknown, label: string): BacklogDepRef {
  if (!isObj(raw)) throw new GatewayError(502, "decode_error", `${label} invalid`);
  return {
    item_id: asStr(raw.item_id, `${label}.item_id`),
    slug: asStr(raw.slug, `${label}.slug`),
    title: typeof raw.title === "string" ? raw.title : "",
    status: asItemStatus(raw.status, `${label}.status`),
  };
}

export function decodeBacklogViewData(raw: unknown): BacklogViewData {
  if (!isObj(raw)) throw new GatewayError(502, "decode_error", "backlog.v1 data must be object");
  const items: BacklogEntry[] = asArr(raw.items ?? [], "items").map((entry, i) => {
    if (!isObj(entry)) throw new GatewayError(502, "decode_error", `items[${i}] invalid`);
    const itemId = asStr(entry.item_id ?? entry.id, `items[${i}].item_id`);
    const slug = typeof entry.slug === "string" ? entry.slug : itemId;
    const status = asBacklogItemState(entry.status, `items[${i}].status`);
    const deps = asArr(entry.deps ?? [], `items[${i}].deps`).map((d, j) => asStr(d, `items[${i}].deps[${j}]`));
    const unmet_deps = asArr(entry.unmet_deps ?? [], `items[${i}].unmet_deps`).map((d, j) =>
      asStr(d, `items[${i}].unmet_deps[${j}]`),
    );
    const dependents = asArr(entry.dependents ?? [], `items[${i}].dependents`).map((d, j) =>
      asStr(d, `items[${i}].dependents[${j}]`),
    );
    return {
      item_id: itemId,
      slug,
      title: typeof entry.title === "string" ? entry.title : "",
      status,
      priority: asNum(entry.priority, `items[${i}].priority`),
      files: asArr(entry.files ?? [], `items[${i}].files`).map((f, j) => asStr(f, `items[${i}].files[${j}]`)),
      deps,
      unmet_deps,
      dependents,
      ready_to_dispatch:
        typeof entry.ready_to_dispatch === "boolean"
          ? entry.ready_to_dispatch
          : (status === "ready" || status === "draft") && unmet_deps.length === 0,
      initiative_id: entry.initiative_id === undefined ? null : asOptStr(entry.initiative_id, `items[${i}].initiative_id`),
      initiative_slug:
        entry.initiative_slug === undefined ? null : asOptStr(entry.initiative_slug, `items[${i}].initiative_slug`),
      initiative_title:
        entry.initiative_title === undefined ? null : asOptStr(entry.initiative_title, `items[${i}].initiative_title`),
      holder: entry.holder === undefined ? null : asOptStr(entry.holder, `items[${i}].holder`),
      queue_state: entry.queue_state === undefined ? null : asOptStr(entry.queue_state, `items[${i}].queue_state`),
      rests_on: Array.isArray(entry.rests_on)
        ? entry.rests_on.map((r, j) => decodeBacklogDepRef(r, `items[${i}].rests_on[${j}]`))
        : undefined,
      unlocks: Array.isArray(entry.unlocks)
        ? entry.unlocks.map((r, j) => decodeBacklogDepRef(r, `items[${i}].unlocks[${j}]`))
        : undefined,
    };
  });
  const edges: BacklogDepEdge[] = asArr(raw.edges ?? [], "edges").map((e, i) => {
    if (!isObj(e)) throw new GatewayError(502, "decode_error", `edges[${i}] invalid`);
    return {
      item_id: asStr(e.item_id, `edges[${i}].item_id`),
      depends_on_item_id: asStr(e.depends_on_item_id, `edges[${i}].depends_on_item_id`),
    };
  });
  const rawCounts = isObj(raw.counts) ? raw.counts : null;
  const counts = {
    total: rawCounts && typeof rawCounts.total === "number" ? rawCounts.total : items.length,
    ready:
      rawCounts && typeof rawCounts.ready === "number"
        ? rawCounts.ready
        : items.filter((it) => it.ready_to_dispatch).length,
    queued:
      rawCounts && typeof rawCounts.queued === "number"
        ? rawCounts.queued
        : items.filter((it) => it.status === "queued").length,
    claimed:
      rawCounts && typeof rawCounts.claimed === "number"
        ? rawCounts.claimed
        : items.filter((it) => it.status === "claimed").length,
    landed:
      rawCounts && typeof rawCounts.landed === "number"
        ? rawCounts.landed
        : items.filter((it) => it.status === "landed").length,
    blocked:
      rawCounts && typeof rawCounts.blocked === "number"
        ? rawCounts.blocked
        : items.filter((it) => it.status === "blocked").length,
    waiting_deps:
      rawCounts && typeof rawCounts.waiting_deps === "number"
        ? rawCounts.waiting_deps
        : items.filter((it) => it.unmet_deps.length > 0 && it.status !== "landed" && it.status !== "cancelled").length,
  };
  return {
    project: raw.project === undefined ? null : asOptStr(raw.project, "project"),
    items,
    edges,
    counts,
  };
}

export function decodeHoldsViewData(raw: unknown): HoldsViewData {
  if (!isObj(raw)) throw new GatewayError(502, "decode_error", "holds.v1 data must be object");
  const holds: HoldEntry[] = asArr(raw.holds ?? [], "holds").map((entry, i) => {
    if (!isObj(entry)) throw new GatewayError(502, "decode_error", `holds[${i}] invalid`);
    const scope = asStr(entry.scope_type ?? entry.scope, `holds[${i}].scope_type`);
    if (scope !== "host" && scope !== "fleet" && scope !== "project" && scope !== "item" && scope !== "away") {
      throw new GatewayError(502, "decode_error", `unknown hold scope_type: ${scope}`);
    }
    const scope_type: HoldEntryScope = scope;
    return {
      hold_id: asStr(entry.hold_id, `holds[${i}].hold_id`),
      tenant_id: entry.tenant_id === undefined ? null : asOptStr(entry.tenant_id, `holds[${i}].tenant_id`),
      scope_type,
      target_id: asStr(entry.target_id, `holds[${i}].target_id`),
      active: entry.active === undefined ? true : Boolean(entry.active),
      reason: asStr(entry.reason, `holds[${i}].reason`),
      expires_at_epoch_s: entry.expires_at_epoch_s === undefined ? null : asOptNum(entry.expires_at_epoch_s, `holds[${i}].expires_at_epoch_s`),
      created_by: entry.created_by === undefined ? null : asOptStr(entry.created_by, `holds[${i}].created_by`),
      created_at: entry.created_at === undefined ? null : asOptStr(entry.created_at, `holds[${i}].created_at`),
      updated_at: entry.updated_at === undefined ? null : asOptStr(entry.updated_at, `holds[${i}].updated_at`),
    };
  });
  return {
    away: typeof raw.away === "boolean" ? raw.away : holds.some((h) => h.active && h.scope_type === "away"),
    fleet_held: typeof raw.fleet_held === "boolean" ? raw.fleet_held : holds.some((h) => h.active && h.scope_type === "fleet"),
    holds,
  };
}

export function decodeCostsViewData(raw: unknown): CostsViewData {
  if (!isObj(raw)) throw new GatewayError(502, "decode_error", "costs.v1 data must be object");
  const by_project = asArr(raw.by_project, "by_project").map((entry, i) => {
    if (!isObj(entry)) throw new GatewayError(502, "decode_error", `by_project[${i}] invalid`);
    return {
      project: asStr(entry.project, `by_project[${i}].project`),
      count: asNum(entry.count, `by_project[${i}].count`),
      spent_pico: asPico(entry.spent_pico, `by_project[${i}].spent_pico`),
      spent_usd: asStr(entry.spent_usd, `by_project[${i}].spent_usd`),
      budget_pico: entry.budget_pico === undefined ? null : asOptPico(entry.budget_pico, `by_project[${i}].budget_pico`),
    };
  });
  const by_route_class = asArr(raw.by_route_class, "by_route_class").map((entry, i) => {
    if (!isObj(entry)) throw new GatewayError(502, "decode_error", `by_route_class[${i}] invalid`);
    return {
      route_class: asStr(entry.route_class, `by_route_class[${i}].route_class`),
      count: asNum(entry.count, `by_route_class[${i}].count`),
      spent_pico: asPico(entry.spent_pico, `by_route_class[${i}].spent_pico`),
      spent_usd: asStr(entry.spent_usd, `by_route_class[${i}].spent_usd`),
    };
  });
  return {
    window_start_s: asNum(raw.window_start_s, "window_start_s"),
    window_len_s: asNum(raw.window_len_s, "window_len_s"),
    total_spend_pico: asPico(raw.total_spend_pico, "total_spend_pico"),
    total_spend_usd: asStr(raw.total_spend_usd, "total_spend_usd"),
    by_project,
    by_route_class,
  };
}

function decodeHealthGroups(raw: unknown, label: string): HealthGroup[] {
  return asArr(raw, label).map((entry, i) => {
    if (!isObj(entry)) throw new GatewayError(502, "decode_error", `${label}[${i}] invalid`);
    const spent_pico = asPico(entry.spent_pico, `${label}[${i}].spent_pico`);
    const spent_usd = entry.spent_usd === undefined ? formatPicoUsd(spent_pico) : asStr(entry.spent_usd, `${label}[${i}].spent_usd`);
    return {
      key: asStr(entry.key, `${label}[${i}].key`),
      spend_summary: entry.spend_summary === undefined ? undefined : asStr(entry.spend_summary, "spend_summary"),
      rows: asNum(entry.rows, `${label}[${i}].rows`),
      landed: asNum(entry.landed, `${label}[${i}].landed`),
      blocked: asNum(entry.blocked, `${label}[${i}].blocked`),
      cancelled: asNum(entry.cancelled, `${label}[${i}].cancelled`),
      spent_pico,
      spent_usd,
      calls: asNum(entry.calls, `${label}[${i}].calls`),
    };
  });
}

export function decodeHealthViewData(raw: unknown): HealthViewData {
  if (!isObj(raw)) throw new GatewayError(502, "decode_error", "health.v1 data must be object");
  if (!isObj(raw.window)) throw new GatewayError(502, "decode_error", "health.v1 window must be object");
  const spent_pico = asPico(raw.spent_pico, "spent_pico");
  const spent_usd = raw.spent_usd === undefined ? formatPicoUsd(spent_pico) : asStr(raw.spent_usd, "spent_usd");
  return {
    window: {
      start: asNum(raw.window.start, "window.start"),
      length_seconds: asNum(raw.window.length_seconds, "window.length_seconds"),
    },
    unreadable: raw.unreadable === undefined ? 0 : asNum(raw.unreadable, "unreadable"),
    spend_summary: raw.spend_summary === undefined ? undefined : asStr(raw.spend_summary, "spend_summary"),
    findings: raw.findings === undefined ? undefined : asNum(raw.findings, "findings"),
    rows: asNum(raw.rows, "rows"),
    landed: asNum(raw.landed, "landed"),
    blocked: asNum(raw.blocked, "blocked"),
    cancelled: asNum(raw.cancelled, "cancelled"),
    landed_per_day: asArr(raw.landed_per_day ?? [], "landed_per_day").map((n, i) => asNum(n, `landed_per_day[${i}]`)),
    wall_p50_s: raw.wall_p50_s === undefined ? null : asOptNum(raw.wall_p50_s, "wall_p50_s"),
    wall_p90_s: raw.wall_p90_s === undefined ? null : asOptNum(raw.wall_p90_s, "wall_p90_s"),
    first_try_micro: raw.first_try_micro === undefined ? null : asOptNum(raw.first_try_micro, "first_try_micro"),
    calls: asNum(raw.calls, "calls"),
    spent_pico,
    spent_usd,
    cache_micro: raw.cache_micro === undefined ? null : asOptNum(raw.cache_micro, "cache_micro"),
    busy_workers_micro: raw.busy_workers_micro === undefined ? null : asOptNum(raw.busy_workers_micro, "busy_workers_micro"),
    failure_micro: raw.failure_micro === undefined ? null : asOptNum(raw.failure_micro, "failure_micro"),
    hosts: decodeHealthGroups(raw.hosts ?? [], "hosts"),
    projects: decodeHealthGroups(raw.projects ?? [], "projects"),
    not_landed: decodeHealthGroups(raw.not_landed ?? [], "not_landed"),
  };
}

function decodeMentionRefs(raw: unknown, label: string): StewardMentionRef[] {
  return asArr(raw ?? [], label).map((entry, idx) => {
    if (!isObj(entry)) throw new GatewayError(502, "decode_error", `${label}[${idx}] invalid`);
    const rawKind = asStr(entry.kind, `${label}[${idx}].kind`);
    if (rawKind !== "initiative" && rawKind !== "decision" && rawKind !== "incident" && rawKind !== "item") {
      throw new GatewayError(502, "decode_error", `unknown mentioned_refs kind: ${rawKind}`);
    }
    const kind: StewardMentionKind = rawKind;
    return {
      kind,
      id: asStr(entry.id, `${label}[${idx}].id`),
      label: asStr(entry.label, `${label}[${idx}].label`),
    };
  });
}

export function decodeReportsViewData(raw: unknown): ReportsViewData {
  if (!isObj(raw)) throw new GatewayError(502, "decode_error", "reports.v1 data must be object");
  const reports: StewardReportItem[] = asArr(raw.reports ?? [], "reports").map((entry, i) => {
    if (!isObj(entry)) throw new GatewayError(502, "decode_error", `reports[${i}] invalid`);
    return {
      report_id: asStr(entry.report_id, `reports[${i}].report_id`),
      project_id: asStr(entry.project_id, `reports[${i}].project_id`),
      project: entry.project === undefined ? null : asOptStr(entry.project, `reports[${i}].project`),
      steward: asStr(entry.steward, `reports[${i}].steward`),
      steward_identity_id: asStr(entry.steward_identity_id, `reports[${i}].steward_identity_id`),
      recipient: asStr(entry.recipient, `reports[${i}].recipient`),
      summary_text: asStr(entry.summary_text, `reports[${i}].summary_text`),
      narrative: typeof entry.narrative === "string" ? entry.narrative : asStr(entry.summary_text, `reports[${i}].summary_text`),
      report_body: isObj(entry.report_body) ? entry.report_body : {},
      cursor_outcome_at_us: entry.cursor_outcome_at_us === undefined ? 0 : asNum(entry.cursor_outcome_at_us, `reports[${i}].cursor_outcome_at_us`),
      cursor_outcome_msg_id: entry.cursor_outcome_msg_id === undefined ? 0 : asNum(entry.cursor_outcome_msg_id, `reports[${i}].cursor_outcome_msg_id`),
      reported_at: asNum(entry.reported_at, `reports[${i}].reported_at`),
      mentioned_refs: decodeMentionRefs(entry.mentioned_refs, `reports[${i}].mentioned_refs`),
    };
  });
  const cursors: StewardCursorRow[] = asArr(raw.cursors ?? [], "cursors").map((entry, i) => {
    if (!isObj(entry)) throw new GatewayError(502, "decode_error", `cursors[${i}] invalid`);
    return {
      project_id: asStr(entry.project_id, `cursors[${i}].project_id`),
      project: entry.project === undefined ? null : asOptStr(entry.project, `cursors[${i}].project`),
      steward_identity_id: asStr(entry.steward_identity_id, `cursors[${i}].steward_identity_id`),
      steward: entry.steward === undefined ? null : asOptStr(entry.steward, `cursors[${i}].steward`),
      last_seen_outcome_at: entry.last_seen_outcome_at === undefined ? null : asOptStr(entry.last_seen_outcome_at, `cursors[${i}].last_seen_outcome_at`),
      last_seen_outcome_msg_id: entry.last_seen_outcome_msg_id === undefined ? 0 : asNum(entry.last_seen_outcome_msg_id, `cursors[${i}].last_seen_outcome_msg_id`),
      last_seen_ask_at: entry.last_seen_ask_at === undefined ? null : asOptStr(entry.last_seen_ask_at, `cursors[${i}].last_seen_ask_at`),
      last_reported_at: entry.last_reported_at === undefined ? null : asOptStr(entry.last_reported_at, `cursors[${i}].last_reported_at`),
      last_reported_status: typeof entry.last_reported_status === "string" ? entry.last_reported_status : "",
      updated_at: entry.updated_at === undefined ? null : asOptStr(entry.updated_at, `cursors[${i}].updated_at`),
    };
  });
  return {
    reports,
    cursors,
    total: typeof raw.total === "number" ? raw.total : reports.length,
    limit: typeof raw.limit === "number" ? raw.limit : 20,
    offset: typeof raw.offset === "number" ? raw.offset : 0,
  };
}

function decodeKpiDetailData(raw: unknown): KpiDetailData {
  if (!isObj(raw)) throw new GatewayError(502, "decode_error", "kpi-detail.v1 data must be object");
  const kind = asStr(raw.kind, "kind");
  if (kind !== "landed" && kind !== "blocked" && kind !== "cost") {
    throw new GatewayError(502, "decode_error", `unknown kpi-detail kind: ${kind}`);
  }
  const items = asArr(raw.items ?? [], "items").map((entry, i) => {
    if (!isObj(entry)) throw new GatewayError(502, "decode_error", `items[${i}] invalid`);
    return {
      id: asStr(entry.id, `items[${i}].id`),
      project: asStr(entry.project, `items[${i}].project`),
      goal: asStr(entry.goal, `items[${i}].goal`),
      title: asStr(entry.title, `items[${i}].title`),
      host: asStr(entry.host, `items[${i}].host`),
      outcome: asStr(entry.outcome, `items[${i}].outcome`),
      outcome_kind: asStr(entry.outcome_kind, `items[${i}].outcome_kind`),
      landed_sha: entry.landed_sha === undefined ? null : asOptStr(entry.landed_sha, `items[${i}].landed_sha`),
      spent_pico: entry.spent_pico === undefined ? null : asOptPico(entry.spent_pico, `items[${i}].spent_pico`),
      spent_usd: asStr(entry.spent_usd, `items[${i}].spent_usd`),
      wall_seconds: entry.wall_seconds === undefined ? null : asOptNum(entry.wall_seconds, `items[${i}].wall_seconds`),
      at: asNum(entry.at, `items[${i}].at`),
      incident_id: entry.incident_id === undefined ? null : asOptStr(entry.incident_id, `items[${i}].incident_id`),
    };
  });
  const failure_kinds = asArr(raw.failure_kinds ?? [], "failure_kinds").map((entry, i) => {
    if (!isObj(entry)) throw new GatewayError(502, "decode_error", `failure_kinds[${i}] invalid`);
    return {
      kind: asStr(entry.kind, `failure_kinds[${i}].kind`),
      count: asNum(entry.count, `failure_kinds[${i}].count`),
    };
  });
  return {
    kind,
    items,
    failure_kinds,
    total_spend_pico: asPico(raw.total_spend_pico, "total_spend_pico"),
    total_spend_usd: asStr(raw.total_spend_usd, "total_spend_usd"),
    spend_by_project: decodeKpiSpendBuckets(raw.spend_by_project ?? [], "spend_by_project"),
    spend_by_goal: decodeKpiSpendBuckets(raw.spend_by_goal ?? [], "spend_by_goal"),
    spend_by_outcome: decodeKpiSpendBuckets(raw.spend_by_outcome ?? [], "spend_by_outcome"),
  };
}

function decodeTodayData(raw: unknown): TodayData {
  if (!isObj(raw) || !isObj(raw.kpis)) throw new GatewayError(502, "decode_error", "today.v1 missing kpis");
  const k = raw.kpis;
  if (!isObj(k.fleet) || !isObj(k.finished_24h)) throw new GatewayError(502, "decode_error", "today.v1 kpis malformed");
  const needs_attention = asArr(raw.needs_attention, "needs_attention").map((item, i) => {
    if (!isObj(item)) throw new GatewayError(502, "decode_error", `needs_attention[${i}] invalid`);
    const kind = asStr(item.kind, `needs_attention[${i}].kind`);
    if (kind === "ask") {
      return {
        kind: "ask" as const,
        id: asStr(item.id, "id"),
        title: asStr(item.title, "title"),
        reason_code: asStr(item.reason_code, "reason_code"),
        priority_rank: asNum(item.priority_rank, "priority_rank"),
      };
    }
    if (kind === "alert") {
      return {
        kind: "alert" as const,
        id: asStr(item.id, "id"),
        title: asStr(item.title, "title"),
        project: asStr(item.project, "project"),
        alert_kind: asStr(item.alert_kind, "alert_kind"),
        since: asNum(item.since, "since"),
      };
    }
    if (kind === "block") {
      return {
        kind: "block" as const,
        id: asStr(item.id, "id"),
        title: asStr(item.title, "title"),
        project: asStr(item.project, "project"),
        at: asNum(item.at, "at"),
        block_kind: asOptStr(item.block_kind, "block_kind"),
      };
    }
    throw new GatewayError(502, "decode_error", `unknown needs_attention kind: ${kind}`);
  });
  const self_healing: TodaySelfHealingItem[] = Array.isArray(raw.self_healing)
    ? raw.self_healing.map((item, i) => {
        if (!isObj(item)) throw new GatewayError(502, "decode_error", `self_healing[${i}] invalid`);
        const kind = asStr(item.kind, `self_healing[${i}].kind`);
        if (kind === "auto_remediation") {
          return {
            kind: "auto_remediation" as const,
            item_id: asStr(item.item_id, "item_id"),
            item_slug: asOptStr(item.item_slug, "item_slug"),
            item_title: asOptStr(item.item_title, "item_title"),
            supersedes_item_id: asOptStr(item.supersedes_item_id, "supersedes_item_id"),
            supersedes_item_slug: asOptStr(item.supersedes_item_slug, "supersedes_item_slug"),
            supersedes_item_title: asOptStr(item.supersedes_item_title, "supersedes_item_title"),
            resolved_by_item_id: asOptStr(item.resolved_by_item_id, "resolved_by_item_id"),
            resolved_by_commit: asOptStr(item.resolved_by_commit, "resolved_by_commit"),
            remediation_note: typeof item.remediation_note === "string" ? item.remediation_note : "",
            status: asStr(item.status, "status"),
            at: asNum(item.at, "at"),
          };
        }
        return {
          kind: "incident" as const,
          incident_id: asStr(item.incident_id, "incident_id"),
          pattern_key: asStr(item.pattern_key, "pattern_key"),
          title: asStr(item.title, "title"),
          status: asStr(item.status, "status"),
          occurrence_count: asNum(item.occurrence_count, "occurrence_count"),
          fix_item_id: asOptStr(item.fix_item_id, "fix_item_id"),
          resolved_by_commit: asOptStr(item.resolved_by_commit, "resolved_by_commit"),
          at: asNum(item.at, "at"),
        };
      })
    : [];
  const in_flight = asArr(raw.in_flight, "in_flight").map((item, i) => {
    if (!isObj(item)) throw new GatewayError(502, "decode_error", `in_flight[${i}] invalid`);
    return {
      host: asStr(item.host, "host"),
      project: asOptStr(item.project, "project"),
      item: asStr(item.item, "item"),
      age_seconds: asNum(item.age_seconds, "age_seconds"),
    };
  });
  const active = asNum(k.fleet.active, "fleet.active");
  const idlePaused = asNum(k.fleet.idle_paused, "fleet.idle_paused");
  const totalSlots = k.fleet.total_slots === undefined ? null : asOptNum(k.fleet.total_slots, "fleet.total_slots");
  const rawFleetStatus = typeof k.fleet.status === "string" ? k.fleet.status : "";
  const fleetStatus: FleetStatus =
    rawFleetStatus === "Running" ||
    rawFleetStatus === "Hosts paused" ||
    rawFleetStatus === "Blocked on dependencies" ||
    rawFleetStatus === "Queue empty"
      ? rawFleetStatus
      : active > 0
        ? "Running"
        : idlePaused > 0
          ? "Hosts paused"
          : "Queue empty";
  return {
    kpis: {
      fleet: { active, idle_paused: idlePaused, total_slots: totalSlots, status: fleetStatus },
      finished_24h: { landed: asNum(k.finished_24h.landed, "finished_24h.landed"), blocked: asNum(k.finished_24h.blocked, "finished_24h.blocked") },
      needs_you: asNum(k.needs_you, "needs_you"),
      spend_24h_usd: asStr(k.spend_24h_usd, "spend_24h_usd"),
      spend_24h_pico: asPico(k.spend_24h_pico, "spend_24h_pico"),
    },
    needs_attention,
    self_healing,
    in_flight,
  };
}

const decodeGoal = (r: unknown): GoalRow => {
  if (!isObj(r)) throw new GatewayError(502, "decode_error", "goal must be object");
  return { slug: asStr(r.slug, "slug"), title: asStr(r.title, "title"), priority: asNum(r.priority, "priority") };
};
const decodeInitiative = (r: unknown): InitiativeRow => {
  if (!isObj(r)) throw new GatewayError(502, "decode_error", "initiative must be object");
  return {
    slug: asStr(r.slug, "slug"),
    goal_slug: asOptStr(r.goal_slug, "goal_slug"),
    title: asStr(r.title, "title"),
    status: asInitiativeStatus(r.status, "initiative.status"),
    next_step: asNextStep(r.next_step, "initiative.next_step"),
    waits_on: asStr(r.waits_on, "waits_on"),
    priority: asNum(r.priority, "priority"),
  };
};
const decodeAsk = (r: unknown): AskRow => {
  if (!isObj(r)) throw new GatewayError(502, "decode_error", "ask must be object");
  return {
    ask_id: asStr(r.ask_id, "ask_id"),
    question: asStr(r.question, "question"),
    reason_code: asStr(r.reason_code, "reason_code"),
    status: asStr(r.status, "status") as AskRow["status"],
    priority_rank: asNum(r.priority_rank, "priority_rank"),
  };
};

function decodeRegisterData(raw: unknown): RegisterData {
  if (!isObj(raw)) throw new GatewayError(502, "decode_error", "register.v1 data must be object");
  return {
    goals: asArr(raw.goals, "goals").map(decodeGoal),
    initiatives: asArr(raw.initiatives, "initiatives").map(decodeInitiative),
    open_asks: asArr(raw.open_asks, "open_asks").map(decodeAsk),
  };
}

function decodeDecisionsData(raw: unknown): DecisionsData {
  if (!isObj(raw)) throw new GatewayError(502, "decode_error", "decisions.v1 data must be object");
  return { open_asks: asArr(raw.open_asks, "open_asks").map(decodeAsk) };
}

function decodeDecisionRecord(r: unknown): DecisionRecord {
  if (!isObj(r) || !isObj(r.sections)) throw new GatewayError(502, "decode_error", "decision must be object");
  return {
    decision_id: asStr(r.decision_id, "decision_id"),
    decision_number: asNum(r.decision_number, "decision_number"),
    scope_type: asScopeAssignmentType(r.scope_type, "decision.scope_type"),
    scope_id: asStr(r.scope_id, "scope_id"),
    areas: asArr(r.areas, "areas").map((a, i) => asStr(a, `areas[${i}]`)),
    title: asStr(r.title, "title"),
    status: asStr(r.status, "status"),
    decided_at: asOptStr(r.decided_at, "decided_at"),
    decided_by: asOptStr(r.decided_by, "decided_by"),
    sections: {
      context: asStr(r.sections.context, "sections.context"),
      decision: asStr(r.sections.decision, "sections.decision"),
      consequences: asStr(r.sections.consequences, "sections.consequences"),
      open_questions: asStr(r.sections.open_questions, "sections.open_questions"),
      alternatives_considered: asStr(r.sections.alternatives_considered, "sections.alternatives_considered"),
    },
    design_doc_refs: asArr(r.design_doc_refs, "design_doc_refs").map((d, i) => asStr(d, `design_doc_refs[${i}]`)),
  };
}

function decodeAnsweredAskRecord(raw: unknown): AnsweredAskRecord | null {
  if (!isObj(raw) || typeof raw.ask_id !== "string") return null;
  return {
    ask_id: raw.ask_id,
    question: typeof raw.question === "string" ? raw.question : raw.ask_id,
    reason_code: typeof raw.reason_code === "string" ? raw.reason_code : "ask",
    choice: typeof raw.choice === "string" ? raw.choice : "",
    note: typeof raw.note === "string" ? raw.note : "",
    responder_name: typeof raw.responder_name === "string" ? raw.responder_name : null,
    answered_at: typeof raw.answered_at === "string" ? raw.answered_at : "",
  };
}

function decodeDecisionsLogData(raw: unknown): DecisionsLogData {
  if (!isObj(raw)) throw new GatewayError(502, "decode_error", "decisions-log.v1 data must be object");
  const decisions = asArr(raw.decisions, "decisions").map(decodeDecisionRecord);
  const items = Array.isArray(raw.items) ? raw.items.map(decodeDecisionRecord) : decisions;
  const answered_asks = Array.isArray(raw.answered_asks)
    ? raw.answered_asks.map(decodeAnsweredAskRecord).filter((x): x is AnsweredAskRecord => x !== null)
    : [];
  return {
    decisions,
    items,
    answered_asks,
    total: typeof raw.total === "number" ? raw.total : items.length,
    limit: typeof raw.limit === "number" ? raw.limit : 20,
    offset: typeof raw.offset === "number" ? raw.offset : 0,
  };
}

function decodeProvidersData(raw: unknown): ProvidersData {
  if (!isObj(raw)) throw new GatewayError(502, "decode_error", "providers.v1 data must be object");
  const projects = asArr(raw.projects, "projects").map((p) => {
    if (!isObj(p) || !isObj(p.models)) throw new GatewayError(502, "decode_error", "project entry invalid");
    const providers = asArr(p.providers, "providers").map((pr) => {
      if (!isObj(pr) || !isObj(pr.credential)) throw new GatewayError(502, "decode_error", "provider entry invalid");
      return {
        ref: asStr(pr.ref, "ref"),
        kind: asStr(pr.kind, "kind"),
        priority: asNum(pr.priority, "priority"),
        allowance_id: asStr(pr.allowance_id, "allowance_id"),
        credential: { ref: asStr(pr.credential.ref, "credential.ref"), source: asStr(pr.credential.source, "credential.source") },
      };
    });
    const rawLimits = isObj(p.limits) ? p.limits : null;
    const limits: ProjectLimits | null = rawLimits
      ? {
          soft_budget_pico: asOptPico(rawLimits.soft_budget_pico ?? rawLimits.softBudgetPico, "limits.soft_budget_pico"),
          fuse_pico: asOptPico(rawLimits.fuse_pico ?? rawLimits.fusePico, "limits.fuse_pico"),
          wall_seconds: asOptNum(rawLimits.wall_seconds ?? rawLimits.wallSeconds, "limits.wall_seconds"),
        }
      : null;
    return {
      project: asStr(p.project, "project"),
      project_id: asStr(p.project_id, "project_id"),
      providers,
      models: p.models as Record<string, RouteHop[] | string>,
      limits,
    };
  });
  return { projects };
}

function decodeChatUsage(raw: unknown): ChatUsage {
  if (!isObj(raw)) throw new GatewayError(502, "decode_error", "chat usage must be object");
  return {
    prompt_tokens: asNum(raw.prompt_tokens, "usage.prompt_tokens"),
    cached_tokens: asNum(raw.cached_tokens, "usage.cached_tokens"),
    output_tokens: asNum(raw.output_tokens, "usage.output_tokens"),
    spent_pico: asOptPico(raw.spent_pico, "usage.spent_pico"),
    cache_share_millionths: asOptNum(raw.cache_share_millionths, "usage.cache_share_millionths"),
  };
}

function decodeChatSessionsData(raw: unknown): ChatSessionsData {
  if (!isObj(raw)) throw new GatewayError(502, "decode_error", "chat-sessions.v1 data must be object");
  const sessions = asArr(raw.sessions, "sessions").map((s, i) => {
    if (!isObj(s)) throw new GatewayError(502, "decode_error", `sessions[${i}] invalid`);
    return {
      session_id: asStr(s.session_id, "session_id"),
      steward: asOptStr(s.steward, "steward"),
      project: asOptStr(s.project, "project"),
      title: asOptStr(s.title, "title"),
      created_at_ms: asOptNum(s.created_at_ms, "created_at_ms"),
      updated_at_ms: asNum(s.updated_at_ms, "updated_at_ms"),
      message_count: asNum(s.message_count, "message_count"),
      last_seq: asNum(s.last_seq, "last_seq"),
      in_flight: Boolean(s.in_flight),
      usage: decodeChatUsage(s.usage),
    };
  });
  return { sessions };
}

function decodeChatEvent(raw: unknown, idx: number): ChatTraceEvent {
  if (!isObj(raw)) throw new GatewayError(502, "decode_error", `events[${idx}] invalid`);
  return {
    seq: asNum(raw.seq, `events[${idx}].seq`),
    turn: asNum(raw.turn, `events[${idx}].turn`),
    kind: asChatEventKind(raw.kind, `events[${idx}].kind`),
    text: raw.text === undefined ? undefined : asOptStr(raw.text, `events[${idx}].text`),
    tokens: raw.tokens === undefined ? undefined : asOptNum(raw.tokens, `events[${idx}].tokens`),
    id: raw.id === undefined ? undefined : asStr(raw.id, `events[${idx}].id`),
    tool: raw.tool === undefined ? undefined : asStr(raw.tool, `events[${idx}].tool`),
    input: raw.input === undefined ? undefined : asStr(raw.input, `events[${idx}].input`),
    ok: raw.ok === undefined ? undefined : Boolean(raw.ok),
    output: raw.output === undefined ? undefined : asStr(raw.output, `events[${idx}].output`),
    size: raw.size === undefined ? undefined : asNum(raw.size, `events[${idx}].size`),
    pointer: raw.pointer === undefined ? undefined : asOptStr(raw.pointer, `events[${idx}].pointer`),
    promptTokens: raw.promptTokens === undefined ? undefined : asNum(raw.promptTokens, `events[${idx}].promptTokens`),
    cachedTokens: raw.cachedTokens === undefined ? undefined : asNum(raw.cachedTokens, `events[${idx}].cachedTokens`),
    outputTokens: raw.outputTokens === undefined ? undefined : asNum(raw.outputTokens, `events[${idx}].outputTokens`),
    spentPico: raw.spentPico === undefined ? undefined : asOptPico(raw.spentPico, `events[${idx}].spentPico`),
    outcome: raw.outcome === undefined ? undefined : asStr(raw.outcome, `events[${idx}].outcome`),
    reason: raw.reason === undefined ? undefined : asOptStr(raw.reason, `events[${idx}].reason`),
  };
}

function decodeItemDetailData(raw: unknown): ItemDetailData {
  if (!isObj(raw) || !isObj(raw.item)) throw new GatewayError(502, "decode_error", "item.v1 data must be object");
  const it = raw.item;
  const outcome = raw.outcome == null
    ? null
    : (() => {
        if (!isObj(raw.outcome)) throw new GatewayError(502, "decode_error", "item.v1 outcome invalid");
        const o = raw.outcome;
        return {
          msg_id: asOptNum(o.msg_id, "outcome.msg_id") ?? 0,
          host: asStr(o.host, "outcome.host"),
          at: asNum(o.at, "outcome.at"),
          outcome: asOptStr(o.outcome, "outcome.outcome"),
          kind: asOptStr(o.kind, "outcome.kind"),
          what: asOptStr(o.what, "outcome.what"),
          landed_sha: asOptStr(o.landed_sha, "outcome.landed_sha"),
          spent_pico: asOptPico(o.spent_pico, "outcome.spent_pico"),
          spent_exact: o.spent_exact == null ? null : typeof o.spent_exact === "boolean" ? o.spent_exact : (() => { throw new GatewayError(502, "decode_error", "expected boolean for outcome.spent_exact"); })(),
          observed_agent_pico: o.observed_agent_pico === undefined ? null : asOptPico(o.observed_agent_pico, "outcome.observed_agent_pico"),
          wall_seconds: o.wall_seconds == null ? null : typeof o.wall_seconds === "string" ? Number(o.wall_seconds) : asNum(o.wall_seconds, "outcome.wall_seconds"),
          cause: o.cause ?? null,
        };
      })();
  const lineage = asArr(raw.lineage, "lineage").map((entry, idx) => {
    if (!isObj(entry)) throw new GatewayError(502, "decode_error", `lineage[${idx}] invalid`);
    return {
      lineage_id: asStr(entry.lineage_id, `lineage[${idx}].lineage_id`),
      item_id: asStr(entry.item_id, `lineage[${idx}].item_id`),
      supersedes_item_id: asOptStr(entry.supersedes_item_id, `lineage[${idx}].supersedes_item_id`),
      resolved_by_item_id: asOptStr(entry.resolved_by_item_id, `lineage[${idx}].resolved_by_item_id`),
      resolved_by_commit: asOptStr(entry.resolved_by_commit, `lineage[${idx}].resolved_by_commit`),
      remediation_note: asStr(entry.remediation_note, `lineage[${idx}].remediation_note`),
      created_at: asNum(entry.created_at, `lineage[${idx}].created_at`),
    };
  });
  const follow_up: ItemFollowUpDetail | null = raw.follow_up == null
    ? null
    : (() => {
        if (!isObj(raw.follow_up)) throw new GatewayError(502, "decode_error", "item.v1 follow_up invalid");
        const fw = raw.follow_up;
        return {
          msg_id: fw.msg_id === undefined ? 0 : (asOptNum(fw.msg_id, "follow_up.msg_id") ?? 0),
          kind: fw.kind === undefined ? null : asOptStr(fw.kind, "follow_up.kind"),
          item_id: fw.item_id === undefined ? null : asOptStr(fw.item_id, "follow_up.item_id"),
          project: fw.project === undefined ? null : asOptStr(fw.project, "follow_up.project"),
          generation: fw.generation === undefined ? null : asOptStr(fw.generation, "follow_up.generation"),
          enqueued_at: fw.enqueued_at === undefined ? null : asOptNum(fw.enqueued_at, "follow_up.enqueued_at"),
          archived_at: fw.archived_at === undefined ? null : asOptNum(fw.archived_at, "follow_up.archived_at"),
          host: fw.host === undefined ? null : asOptStr(fw.host, "follow_up.host"),
          at: fw.at === undefined ? null : asOptNum(fw.at, "follow_up.at"),
          outcome: fw.outcome === undefined ? null : asOptStr(fw.outcome, "follow_up.outcome"),
          what: fw.what === undefined ? null : asOptStr(fw.what, "follow_up.what"),
          cause: fw.cause ?? null,
        };
      })();
  const incident = raw.incident == null
    ? null
    : (() => {
        if (!isObj(raw.incident)) throw new GatewayError(502, "decode_error", "item.v1 incident invalid");
        const inc = raw.incident;
        return {
          incident_id: asStr(inc.incident_id, "incident.incident_id"),
          pattern_key: asStr(inc.pattern_key, "incident.pattern_key"),
          title: asStr(inc.title, "incident.title"),
          status: asStr(inc.status, "incident.status"),
          fix_item_id: asOptStr(inc.fix_item_id, "incident.fix_item_id"),
          resolved_by_commit: asOptStr(inc.resolved_by_commit, "incident.resolved_by_commit"),
        };
      })();
  return {
    item: {
      id: asStr(it.id, "item.id"),
      slug: asStr(it.slug, "item.slug"),
      title: asStr(it.title, "item.title"),
      prompt: it.prompt === undefined ? null : asOptStr(it.prompt, "item.prompt"),
      intent: it.intent === undefined ? null : asOptStr(it.intent, "item.intent"),
      status: asItemDetailStatus(it.status, "item.status"),
      priority: asNum(it.priority, "item.priority"),
      files: asArr(it.files, "item.files").map((f, idx) => asStr(f, `item.files[${idx}]`)),
      project: asOptStr(it.project, "item.project"),
      initiative_slug: asOptStr(it.initiative_slug, "item.initiative_slug"),
      initiative_title: asOptStr(it.initiative_title, "item.initiative_title"),
      created_at: asNum(it.created_at, "item.created_at"),
      updated_at: asNum(it.updated_at, "item.updated_at"),
      host: it.host === undefined ? null : asOptStr(it.host, "item.host"),
      holder: it.holder === undefined ? null : asOptStr(it.holder, "item.holder"),
      lease_age_seconds: it.lease_age_seconds === undefined ? null : asOptNum(it.lease_age_seconds, "item.lease_age_seconds"),
    },
    outcome,
    follow_up,
    lineage,
    incident,
    case_narrative: raw.case_narrative === undefined || raw.case_narrative === null ? null : decodeCaseNarrative(raw.case_narrative),
  };
}

function decodeCaseNarrative(raw: unknown): CaseNarrative {
  if (!isObj(raw)) throw new GatewayError(502, "decode_error", "case_narrative invalid");
  const stages = asArr(raw.stages ?? [], "case_narrative.stages").map((s, idx) => {
    if (!isObj(s)) throw new GatewayError(502, "decode_error", `case_narrative.stages[${idx}] invalid`);
    const t = asStr(s.tone, `case_narrative.stages[${idx}].tone`);
    const tone: CaseNarrativeStage["tone"] =
      t === "ready" || t === "running" || t === "warn" || t === "blocked" ? t : "neutral";
    return {
      stage: asStr(s.stage, `case_narrative.stages[${idx}].stage`),
      tone,
      title: asStr(s.title, `case_narrative.stages[${idx}].title`),
      detail: typeof s.detail === "string" ? s.detail : "",
      at: asOptNum(s.at, `case_narrative.stages[${idx}].at`),
    };
  });
  const mentions: CaseNarrativeMention[] = asArr(raw.mentions ?? [], "case_narrative.mentions").map((m, idx) => {
    if (!isObj(m)) throw new GatewayError(502, "decode_error", `case_narrative.mentions[${idx}] invalid`);
    const rawKind = asStr(m.kind, `case_narrative.mentions[${idx}].kind`);
    if (rawKind !== "initiative" && rawKind !== "incident" && rawKind !== "item" && rawKind !== "commit") {
      throw new GatewayError(502, "decode_error", `unknown case_narrative mention kind: ${rawKind}`);
    }
    const kind: CaseNarrativeMention["kind"] = rawKind;
    return {
      kind,
      id: asStr(m.id, `case_narrative.mentions[${idx}].id`),
      label: asStr(m.label, `case_narrative.mentions[${idx}].label`),
    };
  });
  return {
    headline: asStr(raw.headline, "case_narrative.headline"),
    summary: asStr(raw.summary, "case_narrative.summary"),
    stages,
    mentions,
  };
}

function decodeIncidentDetailData(raw: unknown): IncidentDetailData {
  if (!isObj(raw) || !isObj(raw.incident)) throw new GatewayError(502, "decode_error", "incident.v1 data must be object");
  const inc = raw.incident;
  const occurrences = asArr(raw.occurrences, "occurrences").map((entry, idx) => {
    if (!isObj(entry)) throw new GatewayError(502, "decode_error", `occurrences[${idx}] invalid`);
    return {
      occurrence_id: asStr(entry.occurrence_id, `occurrences[${idx}].occurrence_id`),
      q: asStr(entry.q, `occurrences[${idx}].q`),
      msg_id: asOptNum(entry.msg_id, `occurrences[${idx}].msg_id`),
      item_id: asStr(entry.item_id, `occurrences[${idx}].item_id`),
      created_at: asNum(entry.created_at, `occurrences[${idx}].created_at`),
    };
  });
  const fix_item = raw.fix_item == null
    ? null
    : (() => {
        if (!isObj(raw.fix_item)) throw new GatewayError(502, "decode_error", "incident.v1 fix_item invalid");
        return {
          item_id: asStr(raw.fix_item.item_id, "fix_item.item_id"),
          slug: asStr(raw.fix_item.slug, "fix_item.slug"),
          title: asStr(raw.fix_item.title, "fix_item.title"),
          status: asItemStatus(raw.fix_item.status, "fix_item.status"),
        };
      })();
  return {
    incident: {
      incident_id: asStr(inc.incident_id, "incident.incident_id"),
      pattern_key: asStr(inc.pattern_key, "incident.pattern_key"),
      title: asStr(inc.title, "incident.title"),
      status: asStr(inc.status, "incident.status") as IncidentDetailData["incident"]["status"],
      fix_item_id: asOptStr(inc.fix_item_id, "incident.fix_item_id"),
      resolved_by_commit: asOptStr(inc.resolved_by_commit, "incident.resolved_by_commit"),
      created_at: asNum(inc.created_at, "incident.created_at"),
      resolved_at: asOptNum(inc.resolved_at, "incident.resolved_at"),
    },
    occurrences,
    fix_item,
    case_narrative: raw.case_narrative === undefined || raw.case_narrative === null ? null : decodeCaseNarrative(raw.case_narrative),
  };
}

function decodeInitiativeDetailData(raw: unknown): InitiativeDetailData {
  if (!isObj(raw) || !isObj(raw.initiative)) throw new GatewayError(502, "decode_error", "initiative.v1 data must be object");
  const ini = raw.initiative;
  const items = asArr(raw.items, "items").map((entry, idx) => {
    if (!isObj(entry)) throw new GatewayError(502, "decode_error", `items[${idx}] invalid`);
    return {
      item_id: asStr(entry.item_id, `items[${idx}].item_id`),
      slug: asStr(entry.slug, `items[${idx}].slug`),
      title: asStr(entry.title, `items[${idx}].title`),
      status: asItemStatus(entry.status, `items[${idx}].status`),
      priority: asNum(entry.priority, `items[${idx}].priority`),
    };
  });
  const open_asks = asArr(raw.open_asks, "open_asks").map((entry, idx) => {
    if (!isObj(entry)) throw new GatewayError(502, "decode_error", `open_asks[${idx}] invalid`);
    return {
      ask_id: asStr(entry.ask_id, `open_asks[${idx}].ask_id`),
      question: asStr(entry.question, `open_asks[${idx}].question`),
      reason_code: asStr(entry.reason_code, `open_asks[${idx}].reason_code`),
      why_yours: asStr(entry.why_yours, `open_asks[${idx}].why_yours`),
      worst_consequence: isObj(entry.worst_consequence) ? entry.worst_consequence : {},
      options: asArr(entry.options, `open_asks[${idx}].options`),
      silence_default: asStr(entry.silence_default, `open_asks[${idx}].silence_default`) as InitiativeAskDetail["silence_default"],
      status: asStr(entry.status, `open_asks[${idx}].status`) as AskRow["status"],
      stage: asStr(entry.stage, `open_asks[${idx}].stage`) as InitiativeAskDetail["stage"],
      floored: Boolean(entry.floored),
      priority_rank: asNum(entry.priority_rank, `open_asks[${idx}].priority_rank`),
    };
  });
  return {
    initiative: {
      initiative_id: asStr(ini.initiative_id, "initiative.initiative_id"),
      slug: asStr(ini.slug, "initiative.slug"),
      goal_slug: asOptStr(ini.goal_slug, "initiative.goal_slug"),
      title: asStr(ini.title, "initiative.title"),
      summary: asStr(ini.summary, "initiative.summary"),
      status: asInitiativeStatus(ini.status, "initiative.status"),
      next_step: asNextStep(ini.next_step, "initiative.next_step"),
      next_step_note: asStr(ini.next_step_note, "initiative.next_step_note"),
      waiting_on_kind: asWaitingOnKind(ini.waiting_on_kind, "initiative.waiting_on_kind"),
      waiting_on_ref: asStr(ini.waiting_on_ref, "initiative.waiting_on_ref"),
      waiting_ask_id: asOptStr(ini.waiting_ask_id, "initiative.waiting_ask_id"),
      priority: asNum(ini.priority, "initiative.priority"),
      progress_evidence: asArr(ini.progress_evidence, "initiative.progress_evidence"),
    },
    items,
    open_asks,
  };
}

function decodeAskOptions(raw: unknown): AskDetailOption[] {
  return asArr(raw, "options").map((entry, idx) => {
    if (typeof entry === "string") return { id: entry, label: entry };
    if (!isObj(entry)) throw new GatewayError(502, "decode_error", `options[${idx}] invalid`);
    const id = typeof entry.id === "string" ? entry.id : asStr(entry.value ?? entry.label, `options[${idx}].id`);
    const label = typeof entry.label === "string" ? entry.label : id;
    return {
      id,
      label,
      description: typeof entry.description === "string" ? entry.description : undefined,
      recommended: typeof entry.recommended === "boolean" ? entry.recommended : undefined,
    };
  });
}

function decodeKeyResult(raw: unknown, label: string): GoalKeyResult {
  if (!isObj(raw)) throw new GatewayError(502, "decode_error", `${label} invalid`);
  const cmp = raw.comparator === ">=" || raw.comparator === "==" ? raw.comparator : "<=";
  const st: KeyResultStatus =
    raw.status === "met" || raw.status === "on_track" || raw.status === "at_risk" || raw.status === "red"
      ? raw.status
      : "at_risk";
  return {
    kr_id: typeof raw.kr_id === "string" ? raw.kr_id : asStr(raw.metric_key, `${label}.kr_id`),
    metric_key: asStr(raw.metric_key, `${label}.metric_key`),
    label: asStr(raw.label, `${label}.label`),
    comparator: cmp,
    target: asNum(raw.target, `${label}.target`),
    current: asNum(raw.current, `${label}.current`),
    unit: typeof raw.unit === "string" ? raw.unit : "",
    status: st,
    priority: typeof raw.priority === "number" ? raw.priority : 0,
  };
}

function decodeItemsSplit(raw: unknown): ItemsCompletionSplit {
  if (!isObj(raw)) return { landed: 0, running: 0, left: 0, remaining: 0, blocked: 0 };
  const landed = typeof raw.landed === "number" && Number.isFinite(raw.landed) ? raw.landed : 0;
  const remaining = typeof raw.remaining === "number" && Number.isFinite(raw.remaining) ? raw.remaining : 0;
  const running = typeof raw.running === "number" && Number.isFinite(raw.running) ? raw.running : 0;
  const left = typeof raw.left === "number" && Number.isFinite(raw.left) ? raw.left : Math.max(0, remaining - running);
  const blocked = typeof raw.blocked === "number" && Number.isFinite(raw.blocked) ? raw.blocked : 0;
  return { landed, running, left, remaining, blocked };
}

function decodeGoalsViewData(raw: unknown): GoalsViewData {
  if (!isObj(raw)) throw new GatewayError(502, "decode_error", "goals.v1 data must be object");
  const goals = asArr(raw.goals, "goals").map((entry, idx) => {
    if (!isObj(entry)) throw new GatewayError(502, "decode_error", `goals[${idx}] invalid`);
    if (!isObj(entry.initiatives) || !isObj(entry.allocation)) {
      throw new GatewayError(502, "decode_error", `goals[${idx}] missing initiatives or allocation`);
    }
    const ini = entry.initiatives;
    const byStatusRaw = isObj(ini.by_status) ? ini.by_status : {};
    const by_status: Record<string, number> = {};
    for (const [k, v] of Object.entries(byStatusRaw)) {
      by_status[k] = asNum(v, `goals[${idx}].initiatives.by_status.${k}`);
    }
    const items = asArr(ini.items, `goals[${idx}].initiatives.items`).map((it, j) => {
      if (!isObj(it)) throw new GatewayError(502, "decode_error", `goals[${idx}].initiatives.items[${j}] invalid`);
      return {
        initiative_id: asStr(it.initiative_id, "initiative_id"),
        slug: asStr(it.slug, "slug"),
        title: asStr(it.title, "title"),
        status: asInitiativeStatus(it.status, `goals[${idx}].initiatives.items[${j}].status`),
        next_step: asNextStep(it.next_step, `goals[${idx}].initiatives.items[${j}].next_step`),
        items_split: decodeItemsSplit(it.items_split),
        priority: asNum(it.priority, "priority"),
      };
    });
    const key_results = Array.isArray(entry.key_results)
      ? entry.key_results.map((kr, j) => decodeKeyResult(kr, `goals[${idx}].key_results[${j}]`))
      : [];
    const alloc = entry.allocation;
    return {
      verdicts: entry.verdicts == null ? undefined : asArr(entry.verdicts,'verdicts').map(v =>
        asEnum(v, ['Satisfied','Partial','Missing','Unverified','Deferred'], 'verdict')),
      goal_id: asStr(entry.goal_id, `goals[${idx}].goal_id`),
      project_id: asStr(entry.project_id, `goals[${idx}].project_id`),
      slug: asStr(entry.slug, `goals[${idx}].slug`),
      title: asStr(entry.title, `goals[${idx}].title`),
      metric: typeof entry.metric === "string" ? entry.metric : "",
      horizon: typeof entry.horizon === "string" ? entry.horizon : "",
      priority: asNum(entry.priority, `goals[${idx}].priority`),
      key_results,
      items_split: decodeItemsSplit(entry.items_split),
      initiatives: {
        total: asNum(ini.total, `goals[${idx}].initiatives.total`),
        by_status,
        items,
      },
      allocation: {
        active_workers: asNum(alloc.active_workers, `goals[${idx}].allocation.active_workers`),
        queued_items: asNum(alloc.queued_items, `goals[${idx}].allocation.queued_items`),
        spend_24h_pico: asPico(alloc.spend_24h_pico, `goals[${idx}].allocation.spend_24h_pico`),
        spend_7d_pico: asPico(alloc.spend_7d_pico, `goals[${idx}].allocation.spend_7d_pico`),
      },
    };
  });
  return { goals };
}

function decodeGoalDepRef(raw: unknown, label: string): GoalDetailDependencyRef {
  if (!isObj(raw)) throw new GatewayError(502, "decode_error", `${label} invalid`);
  return {
    item_id: asStr(raw.item_id, `${label}.item_id`),
    slug: asStr(raw.slug, `${label}.slug`),
    title: asStr(raw.title, `${label}.title`),
    status: asItemStatus(raw.status, `${label}.status`),
  };
}

function decodeGoalDetailItem(entry: unknown, label: string): GoalDetailWaitingItem {
  if (!isObj(entry)) throw new GatewayError(502, "decode_error", `${label} invalid`);
  return {
    item_id: asStr(entry.item_id, `${label}.item_id`),
    slug: asStr(entry.slug, `${label}.slug`),
    title: typeof entry.title === "string" ? entry.title : "",
    status: asItemStatus(entry.status, `${label}.status`),
    priority: asNum(entry.priority, `${label}.priority`),
    initiative_slug: asOptStr(entry.initiative_slug, `${label}.initiative_slug`),
    rests_on: asArr(entry.rests_on, `${label}.rests_on`).map((d, j) =>
      decodeGoalDepRef(d, `${label}.rests_on[${j}]`),
    ),
    unlocks: asArr(entry.unlocks, `${label}.unlocks`).map((d, j) =>
      decodeGoalDepRef(d, `${label}.unlocks[${j}]`),
    ),
  };
}

// Published obligations are not numerical measurements or instructions to queue work.
function decodeStory(raw: unknown, id: string) {
  const record = (v: unknown) => {
    if (!isObj(v)) throw new GatewayError(502, "decode_error", "Expected story evidence");
    return v;
  };
  const row = record(raw);
  const publications = asArr(row.publications, 'publications').map((value, generation) => {
    const p = record(value);
    if (p.generation !== generation) throw new GatewayError(502, 'decode_error', 'Publication sequence changed');
    const revision = asStr(p.revision, 'revision');
    if (p.record === null) return { generation, revision, story: null };
    const r = record(p.record), s = record(r.story);
    const declared = asEnum(r.attribution, ['declared','unattributed'], 'attribution') === 'declared';
    if (s.id !== id || declared !== ('assessment' in s)) throw new GatewayError(502, 'decode_error', 'Assessment mismatch');
    const a = declared ? record(s.assessment) : null;
    return { generation, revision, story: {
      verdict: asEnum(s.verdict, ['Satisfied','Partial','Missing','Unverified','Deferred'], 'verdict'),
      evidence: asStr(s.evidence,'evidence'), done: asStr(s.done_when,'done_when'), scope: asStr(r.scope,'scope'),
      qualification: asStr(s.qualification,'qualification'), title: asStr(s.story,'story'),
      assessment: a && { assessor: asStr(a.assessor,'assessor'), producer: asStr(a.producer,'producer'),
        date: asStr(a.assessed_at,'assessed_at'), product: asStr(a.product_revision,'product_revision'),
        observation: asStr(a.observation,'observation'), control: asStr(a.control,'control'),
        basis: asStr(a.independence_basis,'independence_basis'), ref: asStr(a.evidence_ref,'evidence_ref'),
        result: asEnum(a.result,['passed','failed','unknown'],'result') }
    }};
  });
  const work = asArr(row.work,'work').map(value => {
    const w = record(value);
    return { item: asStr(w.item,'item'), id: asStr(w.item_id,'item_id'), status: asStr(w.item_status,'item_status'),
      initiative: asStr(w.initiative,'initiative'), initiativeId: asStr(w.initiative_id,'initiative_id'),
      link: asEnum(w.link,['explicit','same_id_only'],'link'), criterion: asStr(record(w.criterion).done_when,'criterion'),
      attempts: asArr(w.attempts,'attempts').map(value => {
        const a = record(value);
        const spend = typeof a.spent_pico === 'number' && !Number.isSafeInteger(a.spent_pico) ? null : asOptPico(a.spent_pico,'spent_pico');
        return { message: asNum(a.message,'message'), generation: asNum(a.generation,'generation'),
          outcome: asOptStr(a.outcome,'outcome'), kind: asOptStr(a.kind,'kind'), commit: asOptStr(a.commit,'commit'),
          spend, exact: a.spent_exact === true };
      }) };
  });
  return { goal: asStr(row.goal,'goal'), epic: asStr(row.epic,'epic'), revision: asStr(row.revision,'revision'), publications, work };
}

function decodeScorecard(raw: unknown) {
  if (raw == null) return null;
  function record(value: unknown) {
    if (!isObj(value)) throw new GatewayError(502, 'decode_error', 'invalid scorecard record');
    return value;
  }
  const card = record(raw);
  const objective = record(card.objective);
  const text = (row: Record<string, unknown>, key: string) => asStr(row[key], `scorecard.${key}`);
  return {
    mission: text(card, 'mission'), revision: text(card, 'revision'), generation: asOptNum(card.generation, 'generation'),
    objective: text(objective, 'objective'),
    results: asArr(objective.results, 'results').map(record).map(r => ({
      id: text(r, 'id'), label: text(r, 'label'), kpi: text(r, 'kpi'),
      baseline: text(r, 'baseline'), target: text(r, 'target'),
    })),
    epics: asArr(objective.epics, 'epics').map(record).map(e => ({
      id: text(e, 'id'), title: text(e, 'title'), scope: text(e, 'scope'),
      results: asArr(e.results, 'results').map(id => asStr(id, 'result id')),
      history: asArr(e.history, 'history').map(record).map(h => ({
        slug: text(h, 'slug'), id: text(h, 'initiative_id'),
      })),
      stories: asArr(e.stories, 'stories').map(record).map(s => ({
        id: text(s, 'id'), story: text(s, 'story'), done: text(s, 'done_when'),
        verdict: asEnum(s.verdict, ['Satisfied','Partial','Unverified','Missing','Deferred'], 'verdict'),
        evidence: text(s, 'evidence'), qualification: text(s, 'qualification'), line: asNum(s.line, 'line'),
      })),
    })),
  };
}

function decodeGoalDetailData(raw: unknown): GoalDetailData {
  if (!isObj(raw) || !isObj(raw.goal) || !isObj(raw.allocation)) {
    throw new GatewayError(502, "decode_error", "goal.v1 data malformed");
  }
  const g = raw.goal;
  const alloc = raw.allocation;
  const key_results = Array.isArray(raw.key_results)
    ? raw.key_results.map((kr, idx) => decodeKeyResult(kr, `key_results[${idx}]`))
    : [];
  const initiatives = asArr(raw.initiatives, "initiatives").map((entry, idx) => {
    if (!isObj(entry)) throw new GatewayError(502, "decode_error", `initiatives[${idx}] invalid`);
    return {
      initiative_id: asStr(entry.initiative_id, `initiatives[${idx}].initiative_id`),
      slug: asStr(entry.slug, `initiatives[${idx}].slug`),
      title: asStr(entry.title, `initiatives[${idx}].title`),
      status: asInitiativeStatus(entry.status, `initiatives[${idx}].status`),
      next_step: asNextStep(entry.next_step === undefined || entry.next_step === null ? "none" : entry.next_step, `initiatives[${idx}].next_step`),
      items_split: decodeItemsSplit(entry.items_split),
      waiting_on_kind: asWaitingOnKind(entry.waiting_on_kind === undefined || entry.waiting_on_kind === null ? "none" : entry.waiting_on_kind, `initiatives[${idx}].waiting_on_kind`),
      waiting_ask_id: asOptStr(entry.waiting_ask_id, `initiatives[${idx}].waiting_ask_id`),
      priority: asNum(entry.priority, `initiatives[${idx}].priority`),
    };
  });
  const in_flight = asArr(raw.in_flight, "in_flight").map((entry, idx) => {
    if (!isObj(entry)) throw new GatewayError(502, "decode_error", `in_flight[${idx}] invalid`);
    return {
      item_id: asStr(entry.item_id, `in_flight[${idx}].item_id`),
      slug: asStr(entry.slug, `in_flight[${idx}].slug`),
      title: typeof entry.title === "string" ? entry.title : "",
      host: typeof entry.host === "string" ? entry.host : "",
      age_seconds: asNum(entry.age_seconds, `in_flight[${idx}].age_seconds`),
      initiative_slug: asOptStr(entry.initiative_slug, `in_flight[${idx}].initiative_slug`),
    };
  });
  const rawWaiting = asArr(raw.waiting_items, "waiting_items").map((entry, idx) =>
    decodeGoalDetailItem(entry, `waiting_items[${idx}]`),
  );
  const waiting_items = rawWaiting.filter((item) => item.status !== "blocked");
  const blocked_items = Array.isArray(raw.blocked_items)
    ? raw.blocked_items.map((entry, idx) => decodeGoalDetailItem(entry, `blocked_items[${idx}]`))
    : rawWaiting.filter((item) => item.status === "blocked");
  return {
    goal: {
      goal_id: asStr(g.goal_id, "goal.goal_id"),
      project_id: asStr(g.project_id, "goal.project_id"),
      slug: asStr(g.slug, "goal.slug"),
      title: asStr(g.title, "goal.title"),
      metric: typeof g.metric === "string" ? g.metric : "",
      horizon: typeof g.horizon === "string" ? g.horizon : "",
      priority: asNum(g.priority, "goal.priority"),
    },
    scorecard: decodeScorecard(raw.scorecard),
    key_results,
    items_split: decodeItemsSplit(raw.items_split),
    allocation: {
      active_workers: asNum(alloc.active_workers, "allocation.active_workers"),
      queued_items: asNum(alloc.queued_items, "allocation.queued_items"),
      spend_24h_pico: asPico(alloc.spend_24h_pico, "allocation.spend_24h_pico"),
      spend_7d_pico: asPico(alloc.spend_7d_pico, "allocation.spend_7d_pico"),
    },
    initiatives,
    in_flight,
    waiting_items,
    blocked_items,
  };
}

function decodeCausalityNodeRef(raw: unknown, label: string): CausalityNodeRef {
  if (!isObj(raw)) throw new GatewayError(502, "decode_error", `${label} invalid`);
  const kind = raw.kind === "initiative" ? "initiative" : "item";
  return {
    kind,
    id: asStr(raw.id, `${label}.id`),
    slug: asStr(raw.slug, `${label}.slug`),
    title: typeof raw.title === "string" ? raw.title : "",
    status: asStr(raw.status, `${label}.status`),
  };
}


export function resolveCanonicalScopeId(
  scopeId?: string | null,
  projectId?: string | null,
): string | null {
  const s = typeof scopeId === "string" ? scopeId.trim() : "";
  if (s) return s;
  const p = typeof projectId === "string" ? projectId.trim() : "";
  return p || null;
}

function decodeScopeNode(raw: unknown, label: string): ScopeNode {
  if (!isObj(raw)) throw new GatewayError(502, "decode_error", `${label} invalid`);
  const kind = asStr(raw.kind, `${label}.kind`);
  if (kind !== "portfolio" && kind !== "org_unit" && kind !== "project" && kind !== "shared_lib") {
    throw new GatewayError(502, "decode_error", `unknown scope kind: ${kind}`);
  }
  const status = asStr(raw.status, `${label}.status`);
  if (status !== "active" && status !== "paused" && status !== "archived") {
    throw new GatewayError(502, "decode_error", `unknown scope status: ${status}`);
  }
  const rawProjectId = raw.project_id === undefined ? null : asOptStr(raw.project_id, `${label}.project_id`);
  const scope_id =
    raw.scope_id === undefined && kind === "project" && rawProjectId !== null
      ? rawProjectId
      : asStr(raw.scope_id, `${label}.scope_id`);
  const project_id = kind === "project" ? (rawProjectId ?? scope_id) : rawProjectId;
  return {
    scope_id,
    kind,
    slug: asStr(raw.slug, `${label}.slug`),
    title: asStr(raw.title, `${label}.title`),
    project_id,
    budget_pico: asOptPico(raw.budget_pico, `${label}.budget_pico`),
    slot_cap: asOptNum(raw.slot_cap, `${label}.slot_cap`),
    status,
  };
}

export function decodeScopeViewData(raw: unknown): ScopeViewData {
  if (!isObj(raw)) throw new GatewayError(502, "decode_error", "scope.v1 data must be object");
  const nodes = asArr(raw.nodes, "nodes").map((n, idx) => decodeScopeNode(n, `nodes[${idx}]`));
  const edges = asArr(raw.edges, "edges").map((e, idx) => {
    if (!isObj(e)) throw new GatewayError(502, "decode_error", `edges[${idx}] invalid`);
    return {
      parent_scope_id: asStr(e.parent_scope_id, `edges[${idx}].parent_scope_id`),
      child_scope_id: asStr(e.child_scope_id, `edges[${idx}].child_scope_id`),
      edge_kind: typeof e.edge_kind === "string" ? e.edge_kind : "contains",
    };
  });
  const objective_links = asArr(raw.objective_links ?? [], "objective_links").map((l, idx) => {
    if (!isObj(l)) throw new GatewayError(502, "decode_error", `objective_links[${idx}] invalid`);
    return {
      child_goal_id: asStr(l.child_goal_id, `objective_links[${idx}].child_goal_id`),
      parent_goal_id: asStr(l.parent_goal_id, `objective_links[${idx}].parent_goal_id`),
      child_scope_id: asOptStr(l.child_scope_id, `objective_links[${idx}].child_scope_id`),
      parent_scope_id: asOptStr(l.parent_scope_id, `objective_links[${idx}].parent_scope_id`),
      link_kind: typeof l.link_kind === "string" ? l.link_kind : "contributes_to",
      weight: typeof l.weight === "number" ? l.weight : Number(l.weight ?? 1),
    };
  });
  const rollups = asArr(raw.rollups ?? [], "rollups").map((r, idx) => {
    if (!isObj(r)) throw new GatewayError(502, "decode_error", `rollups[${idx}] invalid`);
    return {
      scope_id: asStr(r.scope_id, `rollups[${idx}].scope_id`),
      reachable_count: asNum(r.reachable_count, `rollups[${idx}].reachable_count`),
      queued_items: asNum(r.queued_items, `rollups[${idx}].queued_items`),
      active_slots: asNum(r.active_slots, `rollups[${idx}].active_slots`),
      deliverables_count: asNum(r.deliverables_count, `rollups[${idx}].deliverables_count`),
    };
  });
  const deliverables = asArr(raw.deliverables ?? [], "deliverables").map((d, idx) => {
    if (!isObj(d)) throw new GatewayError(502, "decode_error", `deliverables[${idx}] invalid`);
    const rawScopeId = d.scope_id === undefined ? null : asOptStr(d.scope_id, `deliverables[${idx}].scope_id`);
    const rawProjectId = d.project_id === undefined ? null : asOptStr(d.project_id, `deliverables[${idx}].project_id`);
    return {
      deliverable_id: asStr(d.deliverable_id, `deliverables[${idx}].deliverable_id`),
      item_id: asOptStr(d.item_id, `deliverables[${idx}].item_id`),
      scope_id: rawScopeId ?? rawProjectId,
      project_id: rawProjectId ?? rawScopeId,
      commit_sha: asStr(d.commit_sha, `deliverables[${idx}].commit_sha`),
      commit_summary: asStr(d.commit_summary, `deliverables[${idx}].commit_summary`),
      files_changed: asArr(d.files_changed ?? [], `deliverables[${idx}].files_changed`).map((f, j) => asStr(f, `files_changed[${j}]`)),
      docs_updated: asArr(d.docs_updated ?? [], `deliverables[${idx}].docs_updated`).map((f, j) => asStr(f, `docs_updated[${j}]`)),
      unlocked_items: asArr(d.unlocked_items ?? [], `deliverables[${idx}].unlocked_items`).map((f, j) => asStr(f, `unlocked_items[${j}]`)),
      recorded_at: asStr(d.recorded_at, `deliverables[${idx}].recorded_at`),
    };
  });
  const smells: ScopeSmell[] = asArr(raw.smells ?? [], "smells").map((s, idx) => {
    if (!isObj(s)) throw new GatewayError(502, "decode_error", `smells[${idx}] invalid`);
    const rawKind = asStr(s.kind, `smells[${idx}].kind`);
    if (rawKind !== "unlinked_scope" && rawKind !== "orphan_initiative" && rawKind !== "misaligned_allocation") {
      throw new GatewayError(502, "decode_error", `unknown smell kind: ${rawKind}`);
    }
    const kind: ScopeSmell["kind"] = rawKind;
    return {
      kind,
      scope_id: asStr(s.scope_id, `smells[${idx}].scope_id`),
      initiative_id: s.initiative_id === undefined ? undefined : asStr(s.initiative_id, `smells[${idx}].initiative_id`),
      reason: s.reason === undefined ? undefined : asStr(s.reason, `smells[${idx}].reason`),
    };
  });
  return {
    root_scope_id: asOptStr(raw.root_scope_id, "root_scope_id"),
    selected_scope_id: asOptStr(raw.selected_scope_id, "selected_scope_id"),
    selected_scope: raw.selected_scope == null ? null : decodeScopeNode(raw.selected_scope, "selected_scope"),
    nodes,
    edges,
    objective_links,
    rollups,
    deliverables,
    smells,
    pgmq_attached: Boolean(raw.pgmq_attached),
  };
}

function decodeCausalityData(raw: unknown): CausalityData {
  if (!isObj(raw)) throw new GatewayError(502, "decode_error", "causality.v1 data must be object");
  const goals = asArr(raw.goals, "goals").map((entry, idx) => {
    if (!isObj(entry)) throw new GatewayError(502, "decode_error", `goals[${idx}] invalid`);
    return {
      goal_id: asStr(entry.goal_id, `goals[${idx}].goal_id`),
      slug: asStr(entry.slug, `goals[${idx}].slug`),
      title: asStr(entry.title, `goals[${idx}].title`),
      priority: asNum(entry.priority, `goals[${idx}].priority`),
      project: asOptStr(entry.project, `goals[${idx}].project`),
    };
  });
  const initiatives = asArr(raw.initiatives, "initiatives").map((entry, idx) => {
    if (!isObj(entry)) throw new GatewayError(502, "decode_error", `initiatives[${idx}] invalid`);
    return {
      initiative_id: asStr(entry.initiative_id, `initiatives[${idx}].initiative_id`),
      slug: asStr(entry.slug, `initiatives[${idx}].slug`),
      title: asStr(entry.title, `initiatives[${idx}].title`),
      status: asInitiativeStatus(entry.status, `initiatives[${idx}].status`),
      next_step: asNextStep(entry.next_step === undefined || entry.next_step === null ? "none" : entry.next_step, `initiatives[${idx}].next_step`),
      waiting_on_kind: asWaitingOnKind(entry.waiting_on_kind === undefined || entry.waiting_on_kind === null ? "none" : entry.waiting_on_kind, `initiatives[${idx}].waiting_on_kind`),
      waiting_on_ref: typeof entry.waiting_on_ref === "string" ? entry.waiting_on_ref : "",
      waiting_ask_id: asOptStr(entry.waiting_ask_id, `initiatives[${idx}].waiting_ask_id`),
      priority: asNum(entry.priority, `initiatives[${idx}].priority`),
      goal_slug: typeof entry.goal_slug === "string" ? entry.goal_slug : "",
      goal_title: typeof entry.goal_title === "string" ? entry.goal_title : "",
      project: asOptStr(entry.project, `initiatives[${idx}].project`),
      rests_on: asArr(entry.rests_on ?? [], `initiatives[${idx}].rests_on`).map((r, j) =>
        decodeCausalityNodeRef(r, `initiatives[${idx}].rests_on[${j}]`),
      ),
      unlocks: asArr(entry.unlocks ?? [], `initiatives[${idx}].unlocks`).map((r, j) =>
        decodeCausalityNodeRef(r, `initiatives[${idx}].unlocks[${j}]`),
      ),
    };
  });
  const items = asArr(raw.items, "items").map((entry, idx) => {
    if (!isObj(entry)) throw new GatewayError(502, "decode_error", `items[${idx}] invalid`);
    return {
      item_id: asStr(entry.item_id, `items[${idx}].item_id`),
      slug: asStr(entry.slug, `items[${idx}].slug`),
      title: typeof entry.title === "string" ? entry.title : "",
      status: asItemStatus(entry.status, `items[${idx}].status`),
      priority: asNum(entry.priority, `items[${idx}].priority`),
      initiative_id: entry.initiative_id === undefined ? null : asOptStr(entry.initiative_id, `items[${idx}].initiative_id`),
      initiative_slug: typeof entry.initiative_slug === "string" ? entry.initiative_slug : "", 
      goal_slug: typeof entry.goal_slug === "string" ? entry.goal_slug : "",
      project: asOptStr(entry.project, `items[${idx}].project`),
      holder: asOptStr(entry.holder, `items[${idx}].holder`),
      lease_age_seconds: asOptNum(entry.lease_age_seconds, `items[${idx}].lease_age_seconds`),
      rests_on: asArr(entry.rests_on ?? [], `items[${idx}].rests_on`).map((r, j) =>
        decodeCausalityNodeRef(r, `items[${idx}].rests_on[${j}]`),
      ),
      unlocks: asArr(entry.unlocks ?? [], `items[${idx}].unlocks`).map((r, j) =>
        decodeCausalityNodeRef(r, `items[${idx}].unlocks[${j}]`),
      ),
    };
  });
  const isBlockingStatus = (status: string | null): boolean =>
    status !== null && status !== "landed" && status !== "completed" && status !== "done";
  const itemById = new Map(items.map((it) => [it.item_id, it]));
  const iniById = new Map(initiatives.map((ini) => [ini.initiative_id, ini]));

  const edges: CausalityEdge[] = asArr(raw.edges ?? [], "edges").map((entry, idx) => {
    if (!isObj(entry)) throw new GatewayError(502, "decode_error", `edges[${idx}] invalid`);
    const from_id = asStr(entry.from_id, `edges[${idx}].from_id`);
    const to_id = asStr(entry.to_id, `edges[${idx}].to_id`);
    const fromItem = itemById.get(from_id);
    const toItem = itemById.get(to_id);
    const from_status =
      entry.from_status === undefined
        ? (fromItem?.status ?? null)
        : asOptStr(entry.from_status, `edges[${idx}].from_status`);
    const to_status =
      entry.to_status === undefined
        ? (toItem?.status ?? null)
        : asOptStr(entry.to_status, `edges[${idx}].to_status`);
    const blocking =
      typeof entry.blocking === "boolean"
        ? entry.blocking
        : isBlockingStatus(from_status);
    const standalone =
      typeof entry.standalone === "boolean"
        ? entry.standalone
        : Boolean(
            (fromItem && fromItem.initiative_id === null) ||
            (toItem && toItem.initiative_id === null),
          );
    const cross_initiative =
      typeof entry.cross_initiative === "boolean"
        ? entry.cross_initiative
        : Boolean(
            fromItem?.initiative_id &&
            toItem?.initiative_id &&
            fromItem.initiative_id !== toItem.initiative_id,
          );
    return {
      from_id,
      to_id,
      kind: typeof entry.kind === "string" ? entry.kind : "rests_on",
      blocking,
      from_status,
      to_status,
      cross_initiative,
      standalone,
    };
  });

  const initiative_edges: CausalityInitiativeEdge[] =
    raw.initiative_edges !== undefined
      ? asArr(raw.initiative_edges, "initiative_edges").map((entry, idx) => {
          if (!isObj(entry)) throw new GatewayError(502, "decode_error", `initiative_edges[${idx}] invalid`);
          const from_id = asStr(entry.from_id, `initiative_edges[${idx}].from_id`);
          const to_id = asStr(entry.to_id, `initiative_edges[${idx}].to_id`);
          const from_status =
            entry.from_status === undefined
              ? (iniById.get(from_id)?.status ?? null)
              : asOptStr(entry.from_status, `initiative_edges[${idx}].from_status`);
          const to_status =
            entry.to_status === undefined
              ? (iniById.get(to_id)?.status ?? null)
              : asOptStr(entry.to_status, `initiative_edges[${idx}].to_status`);
          return {
            from_id,
            to_id,
            kind: typeof entry.kind === "string" ? entry.kind : "rests_on",
            blocking: typeof entry.blocking === "boolean" ? entry.blocking : isBlockingStatus(from_status),
            from_status,
            to_status,
            edge_count:
              typeof entry.edge_count === "number" && Number.isFinite(entry.edge_count)
                ? entry.edge_count
                : 1,
          };
        })
      : (() => {
          const derived = new Map<string, CausalityInitiativeEdge>();
          const iniIdSet = new Set(initiatives.map((ini) => ini.initiative_id));
          for (const ini of initiatives) {
            for (const ds of ini.unlocks) {
              if (!iniIdSet.has(ds.id)) continue;
              const key = `${ini.initiative_id}->${ds.id}`;
              if (!derived.has(key)) {
                const toIni = iniById.get(ds.id);
                derived.set(key, {
                  from_id: ini.initiative_id,
                  to_id: ds.id,
                  kind: "rests_on",
                  blocking: isBlockingStatus(ini.status),
                  from_status: ini.status,
                  to_status: toIni?.status ?? ds.status ?? null,
                  edge_count: 1,
                });
              }
            }
          }
          return [...derived.values()];
        })();

  const goal_edges: CausalityGoalEdge[] = asArr(raw.goal_edges ?? [], "goal_edges").map((entry, idx) => {
    if (!isObj(entry)) throw new GatewayError(502, "decode_error", `goal_edges[${idx}] invalid`);
    const kind = typeof entry.kind === "string" ? entry.kind : "contributes_to";
    return {
      from_id: asStr(entry.from_id, `goal_edges[${idx}].from_id`),
      to_id: asStr(entry.to_id, `goal_edges[${idx}].to_id`),
      kind,
      weight:
        typeof entry.weight === "number" && Number.isFinite(entry.weight)
          ? entry.weight
          : Number(entry.weight ?? 1),
      blocking: typeof entry.blocking === "boolean" ? entry.blocking : kind === "blocks",
      child_scope_id: entry.child_scope_id === undefined ? null : asOptStr(entry.child_scope_id, `goal_edges[${idx}].child_scope_id`),
      parent_scope_id: entry.parent_scope_id === undefined ? null : asOptStr(entry.parent_scope_id, `goal_edges[${idx}].parent_scope_id`),
    };
  });

  const rawSupply = raw.edge_supply === undefined || raw.edge_supply === null ? {} : raw.edge_supply;
  if (!isObj(rawSupply)) throw new GatewayError(502, "decode_error", "edge_supply must be object");
  const numOr = (val: unknown, fallback: number): number =>
    typeof val === "number" && Number.isFinite(val) ? val : fallback;
  const edge_supply: CausalityEdgeSupply = {
    item_edges: numOr(rawSupply.item_edges, edges.length),
    initiative_edges: numOr(rawSupply.initiative_edges, initiative_edges.length),
    goal_edges: numOr(rawSupply.goal_edges, goal_edges.length),
    blocking_item_edges: numOr(rawSupply.blocking_item_edges, edges.filter((e) => e.blocking).length),
    blocking_initiative_edges: numOr(
      rawSupply.blocking_initiative_edges,
      initiative_edges.filter((e) => e.blocking).length,
    ),
    blocking_goal_edges: numOr(rawSupply.blocking_goal_edges, goal_edges.filter((e) => e.blocking).length),
    cross_initiative_edges: numOr(
      rawSupply.cross_initiative_edges,
      edges.filter((e) => e.cross_initiative).length,
    ),
    standalone_items: numOr(
      rawSupply.standalone_items,
      items.filter((it) => it.initiative_id === null).length,
    ),
    standalone_edges: numOr(rawSupply.standalone_edges, edges.filter((e) => e.standalone).length),
  };

  return { goals, initiatives, items, edges, initiative_edges, goal_edges, edge_supply };
}

function decodeAskDetailData(raw: unknown): AskDetailData {
  if (!isObj(raw)) throw new GatewayError(502, "decode_error", "ask.v1 data must be object");
  return {
    ask_id: asStr(raw.ask_id, "ask_id"),
    question: asStr(raw.question, "question"),
    reason_code: asStr(raw.reason_code, "reason_code"),
    why_yours: typeof raw.why_yours === "string" ? raw.why_yours : "",
    worst_consequence: isObj(raw.worst_consequence) ? raw.worst_consequence : {},
    options: Array.isArray(raw.options) ? decodeAskOptions(raw.options) : [],
    silence_default: (raw.silence_default === "decline_and_park" ? "decline_and_park" : "wait"),
    evidence_refs: isObj(raw.evidence_refs) ? raw.evidence_refs : {},
    status: asStr(raw.status, "status") as AskRow["status"],
    stage: (typeof raw.stage === "string" ? raw.stage : "proposed") as AskDetailData["stage"],
    floored: Boolean(raw.floored),
    priority_rank: asNum(raw.priority_rank, "priority_rank"),
    version: typeof raw.version === "number" ? raw.version : 1,
    created_at: typeof raw.created_at === "number" ? raw.created_at : 0,
    updated_at: typeof raw.updated_at === "number" ? raw.updated_at : 0,
  };
}

function decodeStewardUpdateReport(r: Record<string, unknown>, label: string): StewardUpdateReport {
  const mentioned_refs: StewardMentionRef[] = asArr(r.mentioned_refs ?? [], `${label}.mentioned_refs`).map((entry, idx) => {
    if (!isObj(entry)) throw new GatewayError(502, "decode_error", `${label}.mentioned_refs[${idx}] invalid`);
    const rawKind = asStr(entry.kind, `${label}.mentioned_refs[${idx}].kind`);
    if (rawKind !== "initiative" && rawKind !== "decision" && rawKind !== "incident" && rawKind !== "item") {
      throw new GatewayError(502, "decode_error", `unknown mentioned_refs kind: ${rawKind}`);
    }
    const kind: StewardMentionKind = rawKind;
    return {
      kind,
      id: asStr(entry.id, `${label}.mentioned_refs[${idx}].id`),
      label: asStr(entry.label, `${label}.mentioned_refs[${idx}].label`),
    };
  });
  return {
    report_id: asStr(r.report_id, `${label}.report_id`),
    project_id: asStr(r.project_id, `${label}.project_id`),
    project: asOptStr(r.project, `${label}.project`),
    steward: asStr(r.steward, `${label}.steward`),
    steward_identity_id: asStr(r.steward_identity_id, `${label}.steward_identity_id`),
    recipient: asStr(r.recipient, `${label}.recipient`),
    summary_text: asStr(r.summary_text, `${label}.summary_text`),
    narrative: asStr(r.narrative, `${label}.narrative`),
    reported_at: asNum(r.reported_at, `${label}.reported_at`),
    mentioned_refs,
  };
}

function decodeStewardUpdateData(raw: unknown): StewardUpdateData {
  if (!isObj(raw)) throw new GatewayError(502, "decode_error", "steward-update.v1 data must be object");
  const reportsRaw = Array.isArray(raw.reports)
    ? raw.reports.map((entry, idx) => {
        if (!isObj(entry)) throw new GatewayError(502, "decode_error", `steward-update.v1 reports[${idx}] invalid`);
        return decodeStewardUpdateReport(entry, `reports[${idx}]`);
      })
    : null;
  if (raw.report == null) {
    return {
      report: reportsRaw && reportsRaw.length > 0 ? reportsRaw[0] : null,
      reports: reportsRaw ?? [],
    };
  }
  if (!isObj(raw.report)) throw new GatewayError(502, "decode_error", "steward-update.v1 report invalid");
  const report = decodeStewardUpdateReport(raw.report, "report");
  return {
    report,
    reports: reportsRaw && reportsRaw.length > 0 ? reportsRaw : [report],
  };
}

function decodeGraveyardData(raw: unknown): GraveyardData {
  if (!isObj(raw)) throw new GatewayError(502, "decode_error", "graveyard.v1 data must be object");
  const entries = asArr(raw.entries, "entries").map((entry, idx) => {
    if (!isObj(entry)) throw new GatewayError(502, "decode_error", `entries[${idx}] invalid`);
    const rawKind = asStr(entry.kind, `entries[${idx}].kind`);
    if (rawKind !== "initiative" && rawKind !== "decision" && rawKind !== "incident") {
      throw new GatewayError(502, "decode_error", `unknown graveyard kind: ${rawKind}`);
    }
    const kind: GraveyardKind = rawKind;
    return {
      kind,
      id: asStr(entry.id, `entries[${idx}].id`),
      ref: asStr(entry.ref, `entries[${idx}].ref`),
      title: asStr(entry.title, `entries[${idx}].title`),
      status: asStr(entry.status, `entries[${idx}].status`),
      why: asStr(entry.why, `entries[${idx}].why`),
      superseded_by: asOptStr(entry.superseded_by, `entries[${idx}].superseded_by`),
      project: asOptStr(entry.project, `entries[${idx}].project`),
      died_at: asNum(entry.died_at, `entries[${idx}].died_at`),
    };
  });
  return {
    entries,
    total: asNum(raw.total, "total"),
    limit: asNum(raw.limit, "limit"),
    offset: asNum(raw.offset, "offset"),
  };
}

function decodeChatViewData(raw: unknown): ChatViewData {
  if (!isObj(raw)) throw new GatewayError(502, "decode_error", "chat.v1 data must be object");
  const status = asStr(raw.status, "status");
  if (status !== "idle" && status !== "in_flight") {
    throw new GatewayError(502, "decode_error", `invalid chat status: ${status}`);
  }
  return {
    session_id: asStr(raw.session_id, "session_id"),
    steward: asOptStr(raw.steward, "steward"),
    project: asOptStr(raw.project, "project"),
    status,
    after_seq: asNum(raw.after_seq, "after_seq"),
    last_seq: asNum(raw.last_seq, "last_seq"),
    events: asArr(raw.events, "events").map(decodeChatEvent),
    usage: decodeChatUsage(raw.usage),
  };
}

function decodePresenceSessionRow(raw: unknown, idx: number): PresenceSessionRow {
  if (!isObj(raw)) throw new GatewayError(502, "decode_error", `sessions[${idx}] invalid`);
  const status = asStr(raw.status, `sessions[${idx}].status`);
  if (status !== "active" && status !== "idle" && status !== "paused" && status !== "ended") {
    throw new GatewayError(502, "decode_error", `invalid presence status: ${status}`);
  }
  const mode = asStr(raw.mode, `sessions[${idx}].mode`);
  if (mode !== "companion" && mode !== "steward" && mode !== "worker" && mode !== "observer") {
    throw new GatewayError(502, "decode_error", `invalid presence mode: ${mode}`);
  }
  return {
    presence_id: asStr(raw.presence_id, `sessions[${idx}].presence_id`),
    session_id: asStr(raw.session_id, `sessions[${idx}].session_id`),
    actor_key: asStr(raw.actor_key, `sessions[${idx}].actor_key`),
    project: raw.project === undefined ? null : asOptStr(raw.project, `sessions[${idx}].project`),
    channel: asStr(raw.channel, `sessions[${idx}].channel`),
    status,
    mode,
    summary: typeof raw.summary === "string" ? raw.summary : "",
    metadata: isObj(raw.metadata) ? raw.metadata : {},
    last_heartbeat_at_ms: asNum(raw.last_heartbeat_at_ms, `sessions[${idx}].last_heartbeat_at_ms`),
    expires_at_ms: raw.expires_at_ms === undefined ? null : asOptNum(raw.expires_at_ms, `sessions[${idx}].expires_at_ms`),
  };
}

function decodeBlackboardEntryRow(raw: unknown, idx: number): BlackboardEntryRow {
  if (!isObj(raw)) throw new GatewayError(502, "decode_error", `blackboard[${idx}] invalid`);
  const kind = asStr(raw.kind, `blackboard[${idx}].kind`);
  if (
    kind !== "note" &&
    kind !== "focus" &&
    kind !== "status" &&
    kind !== "context" &&
    kind !== "handoff" &&
    kind !== "alert" &&
    kind !== "artifact"
  ) {
    throw new GatewayError(502, "decode_error", `invalid blackboard kind: ${kind}`);
  }
  return {
    entry_id: asStr(raw.entry_id, `blackboard[${idx}].entry_id`),
    scope_key: asStr(raw.scope_key, `blackboard[${idx}].scope_key`),
    entry_key: asStr(raw.entry_key, `blackboard[${idx}].entry_key`),
    kind,
    value: isObj(raw.value) ? raw.value : {},
    summary: typeof raw.summary === "string" ? raw.summary : "",
    author: asStr(raw.author, `blackboard[${idx}].author`),
    session_id: raw.session_id === undefined ? null : asOptStr(raw.session_id, `blackboard[${idx}].session_id`),
    project: raw.project === undefined ? null : asOptStr(raw.project, `blackboard[${idx}].project`),
    version: asNum(raw.version, `blackboard[${idx}].version`),
    expires_at_ms: raw.expires_at_ms === undefined ? null : asOptNum(raw.expires_at_ms, `blackboard[${idx}].expires_at_ms`),
    updated_at_ms: asNum(raw.updated_at_ms, `blackboard[${idx}].updated_at_ms`),
  };
}

export function decodePresenceViewData(raw: unknown): PresenceViewData {
  if (!isObj(raw)) throw new GatewayError(502, "decode_error", "presence.v1 data must be object");
  const sessions = asArr(raw.sessions ?? [], "sessions").map((s, i) => decodePresenceSessionRow(s, i));
  const blackboard = asArr(raw.blackboard ?? [], "blackboard").map((b, i) => decodeBlackboardEntryRow(b, i));
  return {
    ok: raw.ok === undefined ? true : Boolean(raw.ok),
    sessions,
    blackboard,
  };
}

/** Exact integer formatting from pico-dollars (1 USD = 10^12 pico-dollars), never via float. */
export function formatPicoUsd(pico: string | null): string {
  if (pico === null) return "—";
  const v = BigInt(pico);
  const whole = v / 1_000_000_000_000n;
  const rem = v % 1_000_000_000_000n;
  const cents = rem / 10_000_000_000n;
  const sub = (rem / 100_000_000n) % 100n;
  if (whole === 0n && cents === 0n && v > 0n) {
    return `$0.00${String(sub).padStart(2, "0")}`;
  }
  return `$${whole}.${String(cents).padStart(2, "0")}`;
}

/** Parse a positive decimal USD string into exact pico-dollars (1 USD = 10^12 pico-dollars), or null if invalid. */
export function parseUsdToPico(raw: string): string | null {
  const s = raw.trim().replace(/^\$/, "");
  if (!/^\d+(?:\.\d{1,12})?$/.test(s)) return null;
  const [whole, frac = ""] = s.split(".");
  const pico = BigInt(whole) * 1_000_000_000_000n + BigInt(frac.padEnd(12, "0"));
  return pico > 0n ? pico.toString() : null;
}

/** Format exact pico-dollars as a plain decimal USD string for form inputs (never via float). */
export function picoToUsdInput(pico: string | null | undefined): string {
  if (!pico || !/^\d+$/.test(pico)) return "";
  const v = BigInt(pico);
  const whole = v / 1_000_000_000_000n;
  const frac = (v % 1_000_000_000_000n).toString().padStart(12, "0").replace(/0+$/, "");
  return frac ? `${whole}.${frac}` : whole.toString();
}

export function sumPico(values: readonly string[]): string {
  let total = 0n;
  for (const s of values) total += BigInt(s);
  return total.toString();
}

export function formatDuration(seconds: number | null): string {
  if (seconds === null) return "—";
  if (seconds < 60) return `${seconds}s`;
  if (seconds < 3600) return `${Math.floor(seconds / 60)}m ${seconds % 60}s`;
  const h = Math.floor(seconds / 3600);
  const m = Math.floor((seconds % 3600) / 60);
  return `${h}h ${m}m`;
}


export type PrincipalKind = "human" | "agent" | "service";
export type PrincipalStatus = "invited" | "active" | "suspended" | "revoked";
export type ScopedRoleName = "viewer" | "operator" | "admin" | "owner";

export interface AuthScopeMembership {
  membership_id: string;
  scope_id: string;
  scope_slug: string;
  scope_title: string;
  role: ScopedRoleName;
}

export interface AuthChannelLink {
  link_id: string;
  channel_kind: ChannelKind;
  external_user_id: string;
  display_handle: string;
  status: string;
}

export interface AuthPrincipalRow {
  principal_id: string;
  tenant_id: string;
  kind: PrincipalKind;
  status: PrincipalStatus;
  display_name: string;
  email: string | null;
  provider: string | null;
  has_voice_pin?: boolean;
  created_at: string;
  updated_at: string;
  memberships: AuthScopeMembership[];
  channel_links?: AuthChannelLink[];
}

export interface AuthAuditRow {
  audit_id: string;
  tenant_id: string;
  actor_id: string | null;
  actor_name: string | null;
  target_id: string | null;
  target_name: string | null;
  scope_id: string | null;
  scope_slug: string | null;
  action_kind: string;
  decision: "allow" | "deny" | "grant" | "revoke";
  reason: string;
  created_at: string;
}

export interface AuthScopeOption {
  scope_id: string;
  slug: string;
  title: string;
  kind: string;
}

export interface UsersViewData {
  principals: AuthPrincipalRow[];
  scopes: AuthScopeOption[];
  audit: AuthAuditRow[];
}

export interface AuthMeResult {
  auth_required: boolean;
  approved: boolean;
  reason?: string;
  supabase_url: string | null;
  supabase_anon_key: string | null;
  principal: AuthPrincipalRow | null;
}

export interface AuthInvitePayload {
  display_name: string;
  email: string;
  kind?: PrincipalKind;
  scope_id?: string;
  role?: ScopedRoleName;
}

export interface AuthSetRolePayload {
  principal_id: string;
  scope_id: string;
  role: ScopedRoleName;
}

export interface AuthSetStatusPayload {
  principal_id: string;
  status: PrincipalStatus;
  reason?: string;
}

function decodeAuthMembership(raw: unknown, idx: number): AuthScopeMembership {
  if (!isObj(raw)) throw new GatewayError(502, "decode_error", `memberships[${idx}] must be object`);
  return {
    membership_id: asStr(raw.membership_id, `memberships[${idx}].membership_id`),
    scope_id: asStr(raw.scope_id ?? raw.project_id, `memberships[${idx}].scope_id`),
    scope_slug: typeof raw.scope_slug === "string" ? raw.scope_slug : "",
    scope_title: typeof raw.scope_title === "string" ? raw.scope_title : "",
    role: asStr(raw.role, `memberships[${idx}].role`) as ScopedRoleName,
  };
}

function decodeAuthPrincipal(raw: unknown, idx: number): AuthPrincipalRow {
  if (!isObj(raw)) throw new GatewayError(502, "decode_error", `principals[${idx}] must be object`);
  return {
    principal_id: asStr(raw.principal_id, `principals[${idx}].principal_id`),
    tenant_id: asStr(raw.tenant_id, `principals[${idx}].tenant_id`),
    kind: asStr(raw.kind, `principals[${idx}].kind`) as PrincipalKind,
    status: asStr(raw.status, `principals[${idx}].status`) as PrincipalStatus,
    display_name: asStr(raw.display_name, `principals[${idx}].display_name`),
    email: typeof raw.email === "string" ? raw.email : null,
    provider: typeof raw.provider === "string" ? raw.provider : null,
    has_voice_pin: typeof raw.has_voice_pin === "boolean" ? raw.has_voice_pin : undefined,
    created_at: typeof raw.created_at === "string" ? raw.created_at : "",
    updated_at: typeof raw.updated_at === "string" ? raw.updated_at : "",
    memberships: Array.isArray(raw.memberships) ? raw.memberships.map((m, j) => decodeAuthMembership(m, j)) : [],
    channel_links: Array.isArray(raw.channel_links)
      ? raw.channel_links.filter(isObj).map((cl, j) => ({
          link_id: typeof cl.link_id === "string" ? cl.link_id : "",
          channel_kind: asChannelKind(cl.channel_kind ?? "telegram", `principals[${idx}].channel_links[${j}].channel_kind`),
          external_user_id: typeof cl.external_user_id === "string" ? cl.external_user_id : "",
          display_handle: typeof cl.display_handle === "string" ? cl.display_handle : "",
          status: typeof cl.status === "string" ? cl.status : "active",
        }))
      : [],
  };
}

export function decodeUsersViewData(raw: unknown): UsersViewData {
  if (!isObj(raw)) throw new GatewayError(502, "decode_error", "users.v1 data must be object");
  const principals = asArr(raw.principals, "principals").map((p, i) => decodeAuthPrincipal(p, i));
  const scopes = asArr(raw.scopes, "scopes").map((s, i) => {
    if (!isObj(s)) throw new GatewayError(502, "decode_error", `scopes[${i}] must be object`);
    return {
      scope_id: asStr(s.scope_id, `scopes[${i}].scope_id`),
      slug: asStr(s.slug, `scopes[${i}].slug`),
      title: typeof s.title === "string" ? s.title : asStr(s.slug, `scopes[${i}].slug`),
      kind: typeof s.kind === "string" ? s.kind : "project",
    };
  });
  const audit = asArr(raw.audit, "audit").map((a, i) => {
    if (!isObj(a)) throw new GatewayError(502, "decode_error", `audit[${i}] must be object`);
    return {
      audit_id: asStr(a.audit_id, `audit[${i}].audit_id`),
      tenant_id: asStr(a.tenant_id, `audit[${i}].tenant_id`),
      actor_id: typeof a.actor_id === "string" ? a.actor_id : null,
      actor_name: typeof a.actor_name === "string" ? a.actor_name : null,
      target_id: typeof a.target_id === "string" ? a.target_id : null,
      target_name: typeof a.target_name === "string" ? a.target_name : null,
      scope_id: typeof a.scope_id === "string" ? a.scope_id : null,
      scope_slug: typeof a.scope_slug === "string" ? a.scope_slug : null,
      action_kind: asStr(a.action_kind, `audit[${i}].action_kind`),
      decision: asStr(a.decision, `audit[${i}].decision`) as AuthAuditRow["decision"],
      reason: typeof a.reason === "string" ? a.reason : "",
      created_at: typeof a.created_at === "string" ? a.created_at : "",
    };
  });
  return { principals, scopes, audit };
}


function decodeOversightRecord(raw: unknown, label: string): OversightRecord {
  if (!isObj(raw)) throw new GatewayError(502, "decode_error", `${label} must be object`);
  const kind = asStr(raw.kind, `${label}.kind`);
  if (kind === "work_unit") {
    const state = asStr(raw.state, `${label}.state`) as OversightWorkUnitState;
    return {
      kind: "work_unit",
      item_id: asStr(raw.item_id, `${label}.item_id`),
      slug: asStr(raw.slug, `${label}.slug`),
      title: asStr(raw.title, `${label}.title`),
      state,
      state_label: asStr(raw.state_label, `${label}.state_label`),
      priority: asNum(raw.priority, `${label}.priority`),
      initiative_slug: typeof raw.initiative_slug === "string" ? raw.initiative_slug : undefined,
      host: typeof raw.host === "string" ? raw.host : undefined,
      landed_sha: typeof raw.landed_sha === "string" ? raw.landed_sha : undefined,
      spent_pico: typeof raw.spent_pico === "number" ? raw.spent_pico : undefined,
    };
  }
  if (kind === "incident_case") {
    const stages = asArr(raw.stages ?? [], `${label}.stages`).map((st, idx) => {
      if (!isObj(st)) throw new GatewayError(502, "decode_error", `${label}.stages[${idx}] invalid`);
      return {
        slot: asStr(st.slot, `${label}.stages[${idx}].slot`) as OversightIncidentSlot,
        slot_label: asStr(st.slot_label, `${label}.stages[${idx}].slot_label`),
        title: asStr(st.title, `${label}.stages[${idx}].title`),
        detail: typeof st.detail === "string" ? st.detail : "",
      };
    });
    return {
      kind: "incident_case",
      incident_id: asStr(raw.incident_id, `${label}.incident_id`),
      pattern_key: asStr(raw.pattern_key, `${label}.pattern_key`),
      title: asStr(raw.title, `${label}.title`),
      status: asStr(raw.status, `${label}.status`) as OversightIncidentCaseStatus,
      occurrence_count: asNum(raw.occurrence_count, `${label}.occurrence_count`),
      symptom: asStr(raw.symptom, `${label}.symptom`),
      root_cause: asStr(raw.root_cause, `${label}.root_cause`),
      action: asStr(raw.action, `${label}.action`),
      prevention: asStr(raw.prevention, `${label}.prevention`),
      stages,
      fix_item_id: typeof raw.fix_item_id === "string" ? raw.fix_item_id : undefined,
      resolved_commit: typeof raw.resolved_commit === "string" ? raw.resolved_commit : undefined,
    };
  }
  throw new GatewayError(502, "decode_error", `unknown oversight record kind: ${kind}`);
}

export function decodeOversightViewData(raw: unknown): OversightViewData {
  if (!isObj(raw)) throw new GatewayError(502, "decode_error", "oversight.v1 data must be object");
  const breadcrumbs = asArr(raw.breadcrumbs, "breadcrumbs").map((c, idx) => {
    if (!isObj(c)) throw new GatewayError(502, "decode_error", `breadcrumbs[${idx}] invalid`);
    return {
      scope_id: asStr(c.scope_id, `breadcrumbs[${idx}].scope_id`),
      slug: asStr(c.slug, `breadcrumbs[${idx}].slug`),
      title: asStr(c.title, `breadcrumbs[${idx}].title`),
      kind: asStr(c.kind, `breadcrumbs[${idx}].kind`) as OversightScopeCrumb["kind"],
      active: Boolean(c.active),
    };
  });
  const scorecards = asArr(raw.scorecards ?? [], "scorecards").map((sc, idx) => {
    if (!isObj(sc)) throw new GatewayError(502, "decode_error", `scorecards[${idx}] invalid`);
    const krs = asArr(sc.krs ?? [], `scorecards[${idx}].krs`).map((k, j) => {
      if (!isObj(k)) throw new GatewayError(502, "decode_error", `scorecards[${idx}].krs[${j}] invalid`);
      const cmp = k.comparator === ">=" || k.comparator === "==" ? k.comparator : "<=";
      return {
        metric_key: asStr(k.metric_key, "metric_key"),
        label: asStr(k.label, "label"),
        comparator: cmp as "<=" | ">=" | "==",
        target: asNum(k.target, "target"),
        current: asNum(k.current, "current"),
        unit: typeof k.unit === "string" ? k.unit : "",
        status: asStr(k.status, "status") as "met" | "on_track" | "at_risk" | "red",
      };
    });
    const kc = isObj(sc.kr_counts) ? sc.kr_counts : {};
    const split = isObj(sc.items_split) ? sc.items_split : {};
    return {
      objective_id: asStr(sc.objective_id, `scorecards[${idx}].objective_id`),
      scope_id: asStr(sc.scope_id, `scorecards[${idx}].scope_id`),
      slug: asStr(sc.slug, `scorecards[${idx}].slug`),
      title: asStr(sc.title, `scorecards[${idx}].title`),
      priority: asNum(sc.priority, `scorecards[${idx}].priority`),
      krs,
      kr_counts: {
        total: typeof kc.total === "number" ? kc.total : krs.length,
        met: typeof kc.met === "number" ? kc.met : 0,
        on_track: typeof kc.on_track === "number" ? kc.on_track : 0,
        at_risk: typeof kc.at_risk === "number" ? kc.at_risk : 0,
        red: typeof kc.red === "number" ? kc.red : 0,
      },
      items_split: {
        landed: typeof split.landed === "number" ? split.landed : 0,
        remaining: typeof split.remaining === "number" ? split.remaining : 0,
        total: typeof split.total === "number" ? split.total : 0,
      },
      total_items: typeof sc.total_items === "number" ? sc.total_items : 0,
    };
  });
  const records = asArr(raw.records ?? [], "records").map((r, idx) => decodeOversightRecord(r, `records[${idx}]`));
  const next_badges = asArr(raw.next_badges ?? [], "next_badges").map((b, idx) => {
    if (!isObj(b)) throw new GatewayError(502, "decode_error", `next_badges[${idx}] invalid`);
    return {
      step: asStr(b.step, `next_badges[${idx}].step`),
      label: asStr(b.label, `next_badges[${idx}].label`),
      tone: asStr(b.tone, `next_badges[${idx}].tone`) as OversightNextStepTone,
    };
  });
  const dObj = isObj(raw.drawer) ? raw.drawer : { drawer: "closed" };
  const drawerKind = typeof dObj.drawer === "string" ? dObj.drawer : "closed";
  let drawer: OversightDrawerModel = { drawer: "closed" };
  if (drawerKind === "work_unit" && isObj(dObj.payload)) {
    drawer = { drawer: "work_unit", payload: decodeOversightRecord({ ...dObj.payload, kind: "work_unit" }, "drawer.payload") as OversightWorkUnit };
  } else if (drawerKind === "incident_case" && isObj(dObj.payload)) {
    drawer = { drawer: "incident_case", payload: decodeOversightRecord({ ...dObj.payload, kind: "incident_case" }, "drawer.payload") as OversightIncidentCase };
  }
  return { breadcrumbs, scorecards, records, next_badges, drawer };
}

export class GatewayClient {
  private readonly baseUrl: string;
  private accessToken: string | null = null;
  constructor(baseUrl = "") {
    this.baseUrl = baseUrl.replace(/\/+$/, "");
  }

  setAccessToken(token: string | null): void {
    this.accessToken = token && token.trim() ? token.trim() : null;
  }

  private authHeaders(extra: Record<string, string> = {}): Record<string, string> {
    if (!this.accessToken) return extra;
    return { ...extra, Authorization: `Bearer ${this.accessToken}` };
  }

  private async fetchView<V extends ViewName, D>(view: V, decodeData: (d: unknown) => D, params?: ListQueryParams): Promise<ViewEnvelope<V, D>> {
    const qs = new URLSearchParams();
    if (params?.tenant) qs.set("tenant", params.tenant);
    if (params?.project) qs.set("project", params.project);
    if (params?.limit !== undefined) qs.set("limit", String(params.limit));
    if (params?.offset !== undefined) qs.set("offset", String(params.offset));
    if (params?.status) qs.set("status", params.status);
    if (params?.q) qs.set("q", params.q);
    const suffix = qs.toString() ? `?${qs.toString()}` : "";
    const res = await fetch(`${this.baseUrl}/v1/views/${view}${suffix}`, { headers: this.authHeaders({ Accept: "application/json" }) });
    const body = await res.json().catch(() => null);
    if (!res.ok) {
      const errObj = isObj(body) ? body : {};
      throw new GatewayError(
        res.status,
        typeof errObj.error === "string" ? errObj.error : `http_${res.status}`,
        typeof errObj.detail === "string" ? errObj.detail : `gateway returned ${res.status}`,
      );
    }
    return decodeEnvelope(body, view, decodeData);
  }

  today(params?: { tenant?: string; project?: string }) {
    return this.fetchView("today.v1", decodeTodayData, params);
  }
  async kpiDetail(kind: KpiDetailKind, params?: { tenant?: string; project?: string }): Promise<ViewEnvelope<"kpi-detail.v1", KpiDetailData>> {
    const qs = new URLSearchParams({ kind });
    if (params?.tenant) qs.set("tenant", params.tenant);
    if (params?.project) qs.set("project", params.project);
    const res = await fetch(`${this.baseUrl}/v1/views/kpi-detail.v1?${qs.toString()}`, { headers: this.authHeaders({ Accept: "application/json" }) });
    const body = await res.json().catch(() => null);
    if (!res.ok) {
      const errObj = isObj(body) ? body : {};
      throw new GatewayError(
        res.status,
        typeof errObj.error === "string" ? errObj.error : `http_${res.status}`,
        typeof errObj.detail === "string" ? errObj.detail : `gateway returned ${res.status}`,
      );
    }
    return decodeEnvelope(body, "kpi-detail.v1", decodeKpiDetailData);
  }
  async costs(params?: CostsQueryParams): Promise<ViewEnvelope<"costs.v1", CostsViewData>> {
    const qs = new URLSearchParams();
    if (params?.tenant) qs.set("tenant", params.tenant);
    if (params?.project) qs.set("project", params.project);
    if (params?.window_start_s !== undefined) qs.set("window_start_s", String(params.window_start_s));
    if (params?.window_len_s !== undefined) qs.set("window_len_s", String(params.window_len_s));
    const suffix = qs.toString() ? `?${qs.toString()}` : "";
    const res = await fetch(`${this.baseUrl}/v1/views/costs.v1${suffix}`, { headers: this.authHeaders({ Accept: "application/json" }) });
    const body = await res.json().catch(() => null);
    if (!res.ok) {
      const errObj = isObj(body) ? body : {};
      throw new GatewayError(
        res.status,
        typeof errObj.error === "string" ? errObj.error : `http_${res.status}`,
        typeof errObj.detail === "string" ? errObj.detail : `gateway returned ${res.status}`,
      );
    }
    return decodeEnvelope(body, "costs.v1", decodeCostsViewData);
  }
  async health(params?: HealthQueryParams): Promise<ViewEnvelope<"health.v1", HealthViewData>> {
    const qs = new URLSearchParams();
    if (params?.tenant) qs.set("tenant", params.tenant);
    if (params?.project) qs.set("project", params.project);
    if (params?.window_start_s !== undefined) qs.set("window_start_s", String(params.window_start_s));
    if (params?.window_len_s !== undefined) qs.set("window_len_s", String(params.window_len_s));
    const suffix = qs.toString() ? `?${qs.toString()}` : "";
    const res = await fetch(`${this.baseUrl}/v1/views/health.v1${suffix}`, { headers: this.authHeaders({ Accept: "application/json" }) });
    const body = await res.json().catch(() => null);
    if (!res.ok) {
      const errObj = isObj(body) ? body : {};
      throw new GatewayError(
        res.status,
        typeof errObj.error === "string" ? errObj.error : `http_${res.status}`,
        typeof errObj.detail === "string" ? errObj.detail : `gateway returned ${res.status}`,
      );
    }
    return decodeEnvelope(body, "health.v1", decodeHealthViewData);
  }
  async reports(params?: ReportsQueryParams): Promise<ViewEnvelope<"reports.v1", ReportsViewData>> {
    const qs = new URLSearchParams();
    if (params?.tenant) qs.set("tenant", params.tenant);
    if (params?.project) qs.set("project", params.project);
    if (params?.steward_id) qs.set("steward_id", params.steward_id);
    if (params?.limit !== undefined) qs.set("limit", String(params.limit));
    if (params?.offset !== undefined) qs.set("offset", String(params.offset));
    if (params?.status) qs.set("status", params.status);
    if (params?.q) qs.set("q", params.q);
    const suffix = qs.toString() ? `?${qs.toString()}` : "";
    const res = await fetch(`${this.baseUrl}/v1/views/reports.v1${suffix}`, { headers: this.authHeaders({ Accept: "application/json" }) });
    const body = await res.json().catch(() => null);
    if (!res.ok) {
      const errObj = isObj(body) ? body : {};
      throw new GatewayError(
        res.status,
        typeof errObj.error === "string" ? errObj.error : `http_${res.status}`,
        typeof errObj.detail === "string" ? errObj.detail : `gateway returned ${res.status}`,
      );
    }
    return decodeEnvelope(body, "reports.v1", decodeReportsViewData);
  }
  async flight(id: string, params?: FlightQueryParams): Promise<ViewEnvelope<"flight.v1", FlightViewData>> {
    const qs = new URLSearchParams({ id, run_id: params?.run_id ?? id });
    if (params?.tenant) qs.set("tenant", params.tenant);
    if (params?.project) qs.set("project", params.project);
    if (params?.include_logs !== undefined) qs.set("include_logs", params.include_logs ? "1" : "0");
    const res = await fetch(`${this.baseUrl}/v1/views/flight.v1?${qs.toString()}`, { headers: this.authHeaders({ Accept: "application/json" }) });
    const body = await res.json().catch(() => null);
    if (!res.ok) {
      const errObj = isObj(body) ? body : {};
      throw new GatewayError(
        res.status,
        typeof errObj.error === "string" ? errObj.error : `http_${res.status}`,
        typeof errObj.detail === "string" ? errObj.detail : `gateway returned ${res.status}`,
      );
    }
    return decodeEnvelope(body, "flight.v1", decodeFlightViewData);
  }
  holds(params?: { tenant?: string; project?: string }): Promise<ViewEnvelope<"holds.v1", HoldsViewData>> {
    return this.fetchView("holds.v1", decodeHoldsViewData, params);
  }
  backlog(params?: { tenant?: string; project?: string }): Promise<ViewEnvelope<"backlog.v1", BacklogViewData>> {
    return this.fetchView("backlog.v1", decodeBacklogViewData, params);
  }
  fleet(params?: ListQueryParams) {
    return this.fetchView("fleet.v1", decodeFleetData, params);
  }
  async queue(params?: QueueQueryParams): Promise<ViewEnvelope<"queue.v1", QueueViewData>> {
    const qs = new URLSearchParams();
    if (params?.tenant) qs.set("tenant", params.tenant);
    if (params?.project) qs.set("project", params.project);
    const state = params?.state ?? params?.status;
    if (state) qs.set("state", state);
    if (params?.block_kind) qs.set("block_kind", params.block_kind);
    if (params?.cursor) qs.set("cursor", params.cursor);
    if (params?.limit !== undefined) qs.set("limit", String(params.limit));
    if (params?.offset !== undefined) qs.set("offset", String(params.offset));
    if (params?.q) qs.set("q", params.q);
    const suffix = qs.toString() ? `?${qs.toString()}` : "";
    const res = await fetch(`${this.baseUrl}/v1/views/queue.v1${suffix}`, { headers: this.authHeaders({ Accept: "application/json" }) });
    const body = await res.json().catch(() => null);
    if (!res.ok) {
      const errObj = isObj(body) ? body : {};
      throw new GatewayError(
        res.status,
        typeof errObj.error === "string" ? errObj.error : `http_${res.status}`,
        typeof errObj.detail === "string" ? errObj.detail : `gateway returned ${res.status}`,
      );
    }
    return decodeEnvelope(body, "queue.v1", decodeQueueViewData);
  }
  async getDomainView<D, V extends DomainViewName = DomainViewName>(
    viewId: V,
    params: DomainViewQueryParams | undefined,
    decodeData: (raw: unknown) => D,
  ): Promise<ViewEnvelope<V, D>> {
    if (!isDomainViewName(viewId)) {
      throw new GatewayError(400, "invalid_domain_view", `invalid domain view id: ${String(viewId)}`);
    }
    if (typeof decodeData !== "function") {
      throw new GatewayError(400, "missing_decoder", `decoder function is required for domain view ${viewId}`);
    }
    const qs = new URLSearchParams();
    if (params) {
      for (const [k, v] of Object.entries(params)) {
        if (v !== undefined && v !== null && v !== "") qs.set(k, String(v));
      }
    }
    const suffix = qs.toString() ? `?${qs.toString()}` : "";
    const res = await fetch(`${this.baseUrl}/v1/views/${viewId}${suffix}`, { headers: this.authHeaders({ Accept: "application/json" }) });
    const body = await res.json().catch(() => null);
    if (!res.ok) {
      const errObj = isObj(body) ? body : {};
      throw new GatewayError(
        res.status,
        typeof errObj.error === "string" ? errObj.error : `http_${res.status}`,
        typeof errObj.detail === "string" ? errObj.detail : `gateway returned ${res.status}`,
      );
    }
    return decodeEnvelope(body, viewId, decodeData);
  }
  register(params?: { tenant?: string; project?: string }) {
    return this.fetchView("register.v1", decodeRegisterData, params);
  }
  decisions(params?: { tenant?: string; project?: string }) {
    return this.fetchView("decisions.v1", decodeDecisionsData, params);
  }
  decisionsLog(params?: ListQueryParams) {
    return this.fetchView("decisions-log.v1", decodeDecisionsLogData, params);
  }
  providers(params?: { tenant?: string; project?: string }) {
    return this.fetchView("providers.v1", decodeProvidersData, params);
  }
  async causality(params?: { tenant?: string; project?: string; goal?: string }): Promise<ViewEnvelope<"causality.v1", CausalityData>> {
    const qs = new URLSearchParams();
    if (params?.tenant) qs.set("tenant", params.tenant);
    if (params?.project) qs.set("project", params.project);
    if (params?.goal) qs.set("goal", params.goal);
    const suffix = qs.toString() ? `?${qs.toString()}` : "";
    const res = await fetch(`${this.baseUrl}/v1/views/causality.v1${suffix}`, { headers: this.authHeaders({ Accept: "application/json" }) });
    const body = await res.json().catch(() => null);
    if (!res.ok) {
      const errObj = isObj(body) ? body : {};
      throw new GatewayError(
        res.status,
        typeof errObj.error === "string" ? errObj.error : `http_${res.status}`,
        typeof errObj.detail === "string" ? errObj.detail : `gateway returned ${res.status}`,
      );
    }
    return decodeEnvelope(body, "causality.v1", decodeCausalityData);
  }
  goals(params?: { tenant?: string; project?: string }) {
    return this.fetchView("goals.v1", decodeGoalsViewData, params);
  }
  stewardUpdate(params?: { tenant?: string; project?: string }) {
    return this.fetchView("steward-update.v1", decodeStewardUpdateData, params);
  }
  async graveyard(params?: ListQueryParams & { kind?: string }): Promise<ViewEnvelope<"graveyard.v1", GraveyardData>> {
    const qs = new URLSearchParams();
    if (params?.tenant) qs.set("tenant", params.tenant);
    if (params?.project) qs.set("project", params.project);
    if (params?.limit !== undefined) qs.set("limit", String(params.limit));
    if (params?.offset !== undefined) qs.set("offset", String(params.offset));
    if (params?.kind) qs.set("kind", params.kind);
    if (params?.q) qs.set("q", params.q);
    const suffix = qs.toString() ? `?${qs.toString()}` : "";
    const res = await fetch(`${this.baseUrl}/v1/views/graveyard.v1${suffix}`, { headers: this.authHeaders({ Accept: "application/json" }) });
    const body = await res.json().catch(() => null);
    if (!res.ok) {
      const errObj = isObj(body) ? body : {};
      throw new GatewayError(
        res.status,
        typeof errObj.error === "string" ? errObj.error : `http_${res.status}`,
        typeof errObj.detail === "string" ? errObj.detail : `gateway returned ${res.status}`,
      );
    }
    return decodeEnvelope(body, "graveyard.v1", decodeGraveyardData);
  }
  async storyEvidence(project: string, goal: string, epic: string, id: string, revision: string, generation: number) {
    const reply = await this.fetchView('story.v1', raw => decodeStory(raw, id), { project, q: id });
    const d = reply.data;
    const latest = d.publications.at(-1);
    if (reply.project !== project || d.goal !== goal || d.epic !== epic || d.revision !== revision ||
        !latest?.story || latest.revision !== revision || latest.generation !== generation) {
      throw new GatewayError(409, 'story_changed', 'Reload the objective to see current evidence');
    }
    return d;
  }
  async goalDetail(id: string): Promise<ViewEnvelope<"goal.v1", GoalDetailData>> {
    const qs = new URLSearchParams({ id });
    const res = await fetch(`${this.baseUrl}/v1/views/goal.v1?${qs.toString()}`, { headers: this.authHeaders({ Accept: "application/json" }) });
    const body = await res.json().catch(() => null);
    if (!res.ok) {
      const errObj = isObj(body) ? body : {};
      throw new GatewayError(
        res.status,
        typeof errObj.error === "string" ? errObj.error : `http_${res.status}`,
        typeof errObj.detail === "string" ? errObj.detail : `gateway returned ${res.status}`,
      );
    }
    return decodeEnvelope(body, "goal.v1", decodeGoalDetailData);
  }
  async itemDetail(id: string): Promise<ViewEnvelope<"item.v1", ItemDetailData>> {
    const qs = new URLSearchParams({ id });
    const res = await fetch(`${this.baseUrl}/v1/views/item.v1?${qs.toString()}`, { headers: this.authHeaders({ Accept: "application/json" }) });
    const body = await res.json().catch(() => null);
    if (!res.ok) {
      const errObj = isObj(body) ? body : {};
      throw new GatewayError(
        res.status,
        typeof errObj.error === "string" ? errObj.error : `http_${res.status}`,
        typeof errObj.detail === "string" ? errObj.detail : `gateway returned ${res.status}`,
      );
    }
    return decodeEnvelope(body, "item.v1", decodeItemDetailData);
  }
  async incidentDetail(id: string): Promise<ViewEnvelope<"incident.v1", IncidentDetailData>> {
    const qs = new URLSearchParams({ id });
    const res = await fetch(`${this.baseUrl}/v1/views/incident.v1?${qs.toString()}`, { headers: this.authHeaders({ Accept: "application/json" }) });
    const body = await res.json().catch(() => null);
    if (!res.ok) {
      const errObj = isObj(body) ? body : {};
      throw new GatewayError(
        res.status,
        typeof errObj.error === "string" ? errObj.error : `http_${res.status}`,
        typeof errObj.detail === "string" ? errObj.detail : `gateway returned ${res.status}`,
      );
    }
    return decodeEnvelope(body, "incident.v1", decodeIncidentDetailData);
  }
  async askDetail(id: string): Promise<ViewEnvelope<"ask.v1", AskDetailData>> {
    const qs = new URLSearchParams({ id });
    const res = await fetch(`${this.baseUrl}/v1/views/ask.v1?${qs.toString()}`, { headers: this.authHeaders({ Accept: "application/json" }) });
    const body = await res.json().catch(() => null);
    if (!res.ok) {
      const errObj = isObj(body) ? body : {};
      throw new GatewayError(
        res.status,
        typeof errObj.error === "string" ? errObj.error : `http_${res.status}`,
        typeof errObj.detail === "string" ? errObj.detail : `gateway returned ${res.status}`,
      );
    }
    return decodeEnvelope(body, "ask.v1", decodeAskDetailData);
  }
  async initiativeDetail(slug: string): Promise<ViewEnvelope<"initiative.v1", InitiativeDetailData>> {
    const qs = new URLSearchParams({ slug });
    const res = await fetch(`${this.baseUrl}/v1/views/initiative.v1?${qs.toString()}`, { headers: this.authHeaders({ Accept: "application/json" }) });
    const body = await res.json().catch(() => null);
    if (!res.ok) {
      const errObj = isObj(body) ? body : {};
      throw new GatewayError(
        res.status,
        typeof errObj.error === "string" ? errObj.error : `http_${res.status}`,
        typeof errObj.detail === "string" ? errObj.detail : `gateway returned ${res.status}`,
      );
    }
    return decodeEnvelope(body, "initiative.v1", decodeInitiativeDetailData);
  }
  chatSessions(params?: { tenant?: string; project?: string }) {
    return this.fetchView("chat-sessions.v1", decodeChatSessionsData, params);
  }
  async chat(sessionId: string, afterSeq = 0): Promise<ViewEnvelope<"chat.v1", ChatViewData>> {
    const qs = new URLSearchParams({ session_id: sessionId, after_seq: String(afterSeq) });
    const res = await fetch(`${this.baseUrl}/v1/views/chat.v1?${qs.toString()}`, { headers: this.authHeaders({ Accept: "application/json" }) });
    const body = await res.json().catch(() => null);
    if (!res.ok) {
      const errObj = isObj(body) ? body : {};
      throw new GatewayError(
        res.status,
        typeof errObj.error === "string" ? errObj.error : `http_${res.status}`,
        typeof errObj.detail === "string" ? errObj.detail : `gateway returned ${res.status}`,
      );
    }
    return decodeEnvelope(body, "chat.v1", decodeChatViewData);
  }
  async scopeView(id?: string): Promise<ViewEnvelope<"scope.v1", ScopeViewData>> {
    const qs = new URLSearchParams();
    if (id) qs.set("id", id);
    const suffix = qs.toString() ? `?${qs.toString()}` : "";
    const res = await fetch(`${this.baseUrl}/v1/views/scope.v1${suffix}`, { headers: this.authHeaders({ Accept: "application/json" }) });
    const body = await res.json().catch(() => null);
    if (!res.ok) {
      const errObj = isObj(body) ? body : {};
      throw new GatewayError(
        res.status,
        typeof errObj.error === "string" ? errObj.error : `http_${res.status}`,
        typeof errObj.detail === "string" ? errObj.detail : `gateway returned ${res.status}`,
      );
    }
    return decodeEnvelope(body, "scope.v1", decodeScopeViewData);
  }
  streamWorkerTailUrl(id: string, afterSeq = 0, host?: string): string {
    const qs = new URLSearchParams({ id, after_seq: String(afterSeq) });
    if (host) qs.set("host", host);
    if (this.accessToken) qs.set("token", this.accessToken);
    return `${this.baseUrl}/v1/views/worker-tail.v1/stream?${qs.toString()}`;
  }
  streamChatUrl(sessionId: string, afterSeq = 0): string {
    const qs = new URLSearchParams({ session_id: sessionId, after_seq: String(afterSeq) });
    if (this.accessToken) qs.set("token", this.accessToken);
    return `${this.baseUrl}/v1/views/chat.v1/stream?${qs.toString()}`;
  }
  async sendChat(payload: {
    session_id: string;
    steward: string;
    project?: string | null;
    text: string;
    idempotency_key?: string;
  }): Promise<SendChatResult> {
    const raw = await this.postCommand("/v1/commands/send_chat", payload);
    if (!isObj(raw)) throw new GatewayError(502, "decode_error", "send_chat response must be object");
    return {
      accepted: Boolean(raw.accepted),
      status: asStr(raw.status, "status"),
      session_id: asStr(raw.session_id, "session_id"),
      steward: asStr(raw.steward, "steward"),
      project: asOptStr(raw.project, "project"),
      mode: asStr(raw.mode, "mode") as "new" | "continue",
    };
  }

  /**
   * Send a chat turn and consume live SSE `chat-event` frames directly when the gateway
   * supports streaming `Accept: text/event-stream` (so fast-model status lines arrive in
   * real time before the turn finishes). Falls back seamlessly to JSON `SendChatResult`.
   */
  async sendChatStream(
    payload: {
      session_id: string;
      steward: string;
      project?: string | null;
      text: string;
      idempotency_key?: string;
    },
    onEvent: (ev: ChatTraceEvent) => void,
  ): Promise<SendChatResult | null> {
    const res = await fetch(`${this.baseUrl}/v1/commands/send_chat`, {
      method: "POST",
      headers: this.authHeaders({
        "Content-Type": "application/json",
        Accept: "text/event-stream, application/json",
      }),
      body: JSON.stringify(payload),
    });
    const ct = res.headers.get("content-type") ?? "";
    if (!res.ok) {
      const errBody = (await res.json().catch(() => null)) as { error?: string; detail?: string } | null;
      throw new GatewayError(
        res.status,
        errBody?.error ?? "http_error",
        errBody?.detail ?? `gateway returned ${res.status}`,
      );
    }
    if (!ct.includes("text/event-stream") || !res.body) {
      const raw = (await res.json().catch(() => null)) as unknown;
      if (!isObj(raw)) throw new GatewayError(502, "decode_error", "send_chat response must be object");
      return {
        accepted: Boolean(raw.accepted),
        status: asStr(raw.status, "status"),
        session_id: asStr(raw.session_id, "session_id"),
        steward: asStr(raw.steward, "steward"),
        project: asOptStr(raw.project, "project"),
        mode: asStr(raw.mode, "mode") as "new" | "continue",
      };
    }

    const reader = res.body.getReader();
    const decoder = new TextDecoder();
    let buf = "";
    while (true) {
      const { value, done } = await reader.read();
      if (done) break;
      buf += decoder.decode(value, { stream: true });
      let idx = buf.indexOf("\n\n");
      while (idx !== -1) {
        const frame = buf.slice(0, idx);
        buf = buf.slice(idx + 2);
        const dataLines = frame
          .split("\n")
          .filter((l) => l.startsWith("data:"))
          .map((l) => l.slice(5).trim());
        if (dataLines.length > 0) {
          try {
            const parsed = JSON.parse(dataLines.join("\n")) as { event?: ChatTraceEvent };
            if (parsed.event && typeof parsed.event.kind === "string") {
              onEvent(parsed.event);
            }
          } catch {
            // ignore malformed frame
          }
        }
        idx = buf.indexOf("\n\n");
      }
    }
    return null;
  }

  async healthz(): Promise<HealthzResult> {
    const res = await fetch(`${this.baseUrl}/healthz`, { headers: this.authHeaders({ Accept: "application/json" }) });
    const body = await res.json().catch(() => null);
    if (!res.ok) {
      const errObj = isObj(body) ? body : {};
      throw new GatewayError(
        res.status,
        typeof errObj.error === "string" ? errObj.error : `http_${res.status}`,
        typeof errObj.detail === "string" ? errObj.detail : `gateway returned ${res.status}`,
      );
    }
    if (!isObj(body)) throw new GatewayError(502, "decode_error", "healthz must be object");
    return {
      ok: Boolean(body.ok),
      status: asStr(body.status, "status"),
      as_of_ms: asOptNum(body.as_of_ms, "as_of_ms"),
    };
  }

  private decodeConfirmationChallenge(raw: Record<string, unknown>): ConfirmationChallenge | null {
    if (raw.status !== "confirmation_required" && raw.refusal !== "confirmationRequired" && raw.error !== "confirmation_required") {
      return null;
    }
    const confirmation_id = typeof raw.confirmation_id === "string" ? raw.confirmation_id : "";
    const nonce = typeof raw.nonce === "string" ? raw.nonce : "";
    if (!confirmation_id || !nonce) return null;
    return {
      status: "confirmation_required",
      confirmation_id,
      nonce,
      summary: typeof raw.summary === "string" ? raw.summary : typeof raw.detail === "string" ? raw.detail : "Confirmation required",
      expires_at_ms: raw.expires_at_ms === undefined ? null : asOptNum(raw.expires_at_ms, "expires_at_ms"),
      confirmation_token: raw.confirmation_token === undefined ? null : asOptStr(raw.confirmation_token, "confirmation_token"),
      command: raw.command === undefined ? null : asOptStr(raw.command, "command"),
    };
  }

  private async postCommand(path: string, payload: unknown): Promise<unknown> {
    const wirePayload =
      isObj(payload) && (typeof payload.idempotency_key !== "string" || !payload.idempotency_key.trim())
        ? { ...payload, idempotency_key: generateIdempotencyKey() }
        : payload;
    const res = await fetch(`${this.baseUrl}${path}`, {
      method: "POST",
      headers: this.authHeaders({ "Content-Type": "application/json", Accept: "application/json" }),
      body: JSON.stringify(wirePayload),
    });
    const body = await res.json().catch(() => null);
    if (!res.ok) {
      const errObj = isObj(body) ? body : {};
      const challenge = this.decodeConfirmationChallenge(errObj);
      if (challenge) {
        throw new GatewayError(res.status, "confirmation_required", challenge.summary, challenge);
      }
      throw new GatewayError(
        res.status,
        typeof errObj.error === "string" ? errObj.error : `http_${res.status}`,
        typeof errObj.detail === "string" ? errObj.detail : `gateway returned ${res.status}`,
      );
    }
    if (isObj(body)) {
      const challenge = this.decodeConfirmationChallenge(body);
      if (challenge) {
        throw new GatewayError(res.status === 200 || res.status === 202 ? 409 : res.status, "confirmation_required", challenge.summary, challenge);
      }
    }
    return body;
  }

  async approveConfirmation(payload: ApproveConfirmationPayload): Promise<ApproveConfirmationResult> {
    const raw = await this.postCommand("/v1/commands/approve_confirmation", payload);
    if (!isObj(raw)) throw new GatewayError(502, "decode_error", "approve_confirmation response must be object");
    return {
      ok: raw.ok === undefined ? Boolean(raw.accepted) : Boolean(raw.ok),
      accepted: raw.accepted === undefined ? Boolean(raw.ok) : Boolean(raw.accepted),
      confirmation_id: asStr(raw.confirmation_id, "confirmation_id"),
      status: asStr(raw.status, "status"),
      confirmation_token: raw.confirmation_token === undefined ? null : asOptStr(raw.confirmation_token, "confirmation_token"),
      command_kind: raw.command_kind === undefined ? null : asOptStr(raw.command_kind, "command_kind"),
      message_id: raw.message_id === undefined ? null : asOptNum(raw.message_id, "message_id"),
      idempotency_key: raw.idempotency_key === undefined ? null : asOptStr(raw.idempotency_key, "idempotency_key"),
      result: raw.result,
    };
  }

  async cancelItem(
    id: string,
    queue = "pool",
    options: { confirmation_token?: string | null; idempotency_key?: string } = {},
  ): Promise<CancelResult> {
    const payload: Record<string, unknown> = { id, queue };
    if (options.confirmation_token !== undefined) payload.confirmation_token = options.confirmation_token;
    if (options.idempotency_key !== undefined) payload.idempotency_key = options.idempotency_key;
    const raw = await this.postCommand("/v1/commands/cancel", payload);
    if (!isObj(raw)) throw new GatewayError(502, "decode_error", "cancel response must be object");
    return {
      ok: Boolean(raw.ok),
      id: asStr(raw.id, "id"),
      queue: asStr(raw.queue, "queue"),
      idempotency_key: raw.idempotency_key === undefined ? null : asOptStr(raw.idempotency_key, "idempotency_key"),
    };
  }

  async retryItem(id: string, queue = "pool", options: { idempotency_key?: string } = {}): Promise<RetryResult> {
    const payload: Record<string, unknown> = { id, queue };
    if (options.idempotency_key !== undefined) payload.idempotency_key = options.idempotency_key;
    const raw = await this.postCommand("/v1/commands/retry", payload);
    if (!isObj(raw)) throw new GatewayError(502, "decode_error", "retry response must be object");
    return {
      ok: Boolean(raw.ok),
      id: asStr(raw.id, "id"),
      retry_id: asStr(raw.retry_id, "retry_id"),
      queue: asStr(raw.queue, "queue"),
      idempotency_key: raw.idempotency_key === undefined ? null : asOptStr(raw.idempotency_key, "idempotency_key"),
    };
  }

  async steerItem(
    id: string,
    text: string,
    queue = "pool",
    options: { idempotency_key?: string } = {},
  ): Promise<SteerResult> {
    const payload: Record<string, unknown> = { id, text, queue };
    if (options.idempotency_key !== undefined) payload.idempotency_key = options.idempotency_key;
    const raw = await this.postCommand("/v1/commands/steer", payload);
    if (!isObj(raw)) throw new GatewayError(502, "decode_error", "steer response must be object");
    return {
      ok: Boolean(raw.ok),
      id: asStr(raw.id, "id"),
      steer_id: asStr(raw.steer_id, "steer_id"),
      queue: asStr(raw.queue, "queue"),
      idempotency_key: raw.idempotency_key === undefined ? null : asOptStr(raw.idempotency_key, "idempotency_key"),
    };
  }

  async resubmitItem(id: string, options: ResubmitPayload = {}): Promise<ResubmitResult> {
    const queue = options.queue ?? "pool";
    const payload: Record<string, unknown> = { id, queue };
    if (options.intent !== undefined) payload.intent = options.intent;
    if (options.done_when !== undefined) payload.done_when = options.done_when;
    if (options.files !== undefined) payload.files = options.files;
    if (options.profile !== undefined) payload.profile = options.profile;
    if (options.confirmation_token !== undefined) payload.confirmation_token = options.confirmation_token;
    if (options.idempotency_key !== undefined) payload.idempotency_key = options.idempotency_key;
    const raw = await this.postCommand("/v1/commands/resubmit", payload);
    if (!isObj(raw)) throw new GatewayError(502, "decode_error", "resubmit response must be object");
    return {
      ok: Boolean(raw.ok),
      id: asStr(raw.id, "id"),
      resubmit_id: asStr(raw.resubmit_id, "resubmit_id"),
      supersedes: raw.supersedes === undefined ? id : asStr(raw.supersedes, "supersedes"),
      queue: raw.queue === undefined ? queue : asStr(raw.queue, "queue"),
      status: raw.status === undefined ? "queued" : asStr(raw.status, "status"),
      message_id: raw.message_id === undefined ? null : asOptNum(raw.message_id, "message_id"),
      idempotency_key: raw.idempotency_key === undefined ? null : asOptStr(raw.idempotency_key, "idempotency_key"),
    };
  }

  async submitItem(payload: SubmitItemPayload): Promise<SubmitItemResult> {
    const queue = payload.queue ?? "pool";
    const body: Record<string, unknown> = {
      project: payload.project,
      intent: payload.intent,
      done_when: payload.done_when,
      queue,
    };
    if (payload.to !== undefined) body.to = payload.to;
    if (payload.profile !== undefined) body.profile = payload.profile;
    if (payload.files !== undefined) body.files = payload.files;
    if (payload.keys !== undefined) body.keys = payload.keys;
    if (payload.depends_on !== undefined) body.depends_on = payload.depends_on;
    if (payload.reply_to !== undefined) body.reply_to = payload.reply_to;
    if (payload.thread !== undefined) body.thread = payload.thread;
    if (payload.priority !== undefined) body.priority = payload.priority;
    if (payload.confirmation_token !== undefined) body.confirmation_token = payload.confirmation_token;
    if (payload.idempotency_key !== undefined) body.idempotency_key = payload.idempotency_key;
    const raw = await this.postCommand("/v1/commands/submit", body);
    if (!isObj(raw)) throw new GatewayError(502, "decode_error", "submit response must be object");
    return {
      ok: raw.ok === undefined ? Boolean(raw.accepted) : Boolean(raw.ok),
      accepted: raw.accepted === undefined ? Boolean(raw.ok) : Boolean(raw.accepted),
      status: raw.status === undefined ? "queued" : asStr(raw.status, "status"),
      id: asStr(raw.id, "id"),
      queue: raw.queue === undefined ? queue : asStr(raw.queue, "queue"),
      project: raw.project === undefined ? null : asOptStr(raw.project, "project"),
      message_id: raw.message_id === undefined ? null : asOptNum(raw.message_id, "message_id"),
      idempotency_key: raw.idempotency_key === undefined ? null : asOptStr(raw.idempotency_key, "idempotency_key"),
    };
  }

  async setHold(payload: SetHoldPayload): Promise<SetHoldResult> {
    const raw = await this.postCommand("/v1/commands/hold", payload);
    if (!isObj(raw)) throw new GatewayError(502, "decode_error", "hold response must be object");
    const scope = asStr(raw.scope, "scope");
    if (scope !== "fleet" && scope !== "project" && scope !== "item" && scope !== "away") {
      throw new GatewayError(502, "decode_error", `unknown hold scope: ${scope}`);
    }
    return {
      ok: Boolean(raw.ok),
      scope,
      target_id: asStr(raw.target_id, "target_id"),
      active: Boolean(raw.active),
      reason: typeof raw.reason === "string" ? raw.reason : payload.reason,
      ttl_seconds: raw.ttl_seconds === undefined ? null : asOptNum(raw.ttl_seconds, "ttl_seconds"),
      idempotency_key: raw.idempotency_key === undefined ? null : asOptStr(raw.idempotency_key, "idempotency_key"),
    };
  }

  async listAttachments(askId?: string): Promise<AttachmentRow[]> {
    const qs = askId ? `?ask_id=${encodeURIComponent(askId)}` : "";
    const res = await fetch(`${this.baseUrl}/v1/attachments${qs}`, {
      headers: this.authHeaders({ Accept: "application/json" }),
    });
    if (!res.ok) return [];
    const body = (await res.json().catch(() => null)) as { data?: { attachments?: unknown[] } } | null;
    const raw = body?.data?.attachments;
    return Array.isArray(raw) ? (raw as AttachmentRow[]) : [];
  }

  async listScopedAttachments(opts?: { askId?: string; scopeId?: string; projectId?: string }): Promise<{
    is_owner: boolean;
    scopes: Array<{ scope_id: string; slug: string; title: string; kind: string }>;
    attachments: AttachmentRow[];
  }> {
    const qs = new URLSearchParams();
    if (opts?.askId) qs.set("ask_id", opts.askId);
    const scopeId = resolveCanonicalScopeId(opts?.scopeId, opts?.projectId);
    if (scopeId) qs.set("scope_id", scopeId);
    const suffix = qs.toString() ? `?${qs.toString()}` : "";
    const res = await fetch(`${this.baseUrl}/v1/attachments${suffix}`, {
      headers: this.authHeaders({ Accept: "application/json" }),
    });
    if (!res.ok) return { is_owner: false, scopes: [], attachments: [] };
    const body = (await res.json().catch(() => null)) as {
      data?: { is_owner?: boolean; scopes?: Array<{ scope_id: string; slug: string; title: string; kind: string }>; attachments?: AttachmentRow[] };
    } | null;
    const attachments = Array.isArray(body?.data?.attachments)
      ? body.data.attachments.map((att) => ({
          ...att,
          scope_id: att.scope_id ?? att.project_id ?? null,
          project_id: att.project_id ?? att.scope_id ?? null,
        }))
      : [];
    return {
      is_owner: Boolean(body?.data?.is_owner),
      scopes: Array.isArray(body?.data?.scopes) ? body.data.scopes : [],
      attachments,
    };
  }

  async depositSecret(payload: { secret_name: string; secret_value: string; ask_id?: string; description?: string }): Promise<{
    ok: boolean;
    secret_ref: string;
    secret_name: string;
  }> {
    const raw = await this.postCommand("/v1/commands/deposit-secret", payload);
    if (!isObj(raw)) throw new GatewayError(502, "decode_error", "deposit-secret response must be object");
    return {
      ok: Boolean(raw.ok),
      secret_ref: asStr(raw.secret_ref, "secret_ref"),
      secret_name: asStr(raw.secret_name, "secret_name"),
    };
  }

  async listSecrets(): Promise<{ vault_available: boolean; secrets: VaultSecretMeta[] }> {
    const res = await fetch(`${this.baseUrl}/v1/secrets`, {
      method: "GET",
      headers: this.authHeaders(),
    });
    const body = (await res.json().catch(() => null)) as {
      data?: { vault_available?: boolean; secrets?: VaultSecretMeta[] };
      error?: string;
      detail?: string;
    } | null;
    if (!res.ok) {
      throw new GatewayError(res.status, body?.error ?? "secrets_list_failed", body?.detail ?? `HTTP ${res.status}`);
    }
    return {
      vault_available: Boolean(body?.data?.vault_available),
      secrets: Array.isArray(body?.data?.secrets) ? body.data.secrets : [],
    };
  }

  async deleteSecret(secretName: string): Promise<void> {
    const res = await fetch(`${this.baseUrl}/v1/secrets/${encodeURIComponent(secretName)}`, {
      method: "DELETE",
      headers: this.authHeaders(),
    });
    const body = (await res.json().catch(() => null)) as { ok?: boolean; error?: string; detail?: string } | null;
    if (!res.ok || body?.ok === false) {
      throw new GatewayError(res.status, body?.error ?? "secret_delete_failed", body?.detail ?? `HTTP ${res.status}`);
    }
  }

  async listAnnotations(
    targetKind: "goal" | "initiative" | "scope" | "item",
    targetId: string,
  ): Promise<AnnotationRow[]> {
    const qs = `?target_kind=${encodeURIComponent(targetKind)}&target_id=${encodeURIComponent(targetId)}`;
    const res = await fetch(`${this.baseUrl}/v1/annotations${qs}`, {
      method: "GET",
      headers: this.authHeaders(),
    });
    const body = (await res.json().catch(() => null)) as {
      data?: { annotations?: AnnotationRow[] };
      error?: string;
      detail?: string;
    } | null;
    if (!res.ok) {
      throw new GatewayError(res.status, body?.error ?? "annotations_list_failed", body?.detail ?? `HTTP ${res.status}`);
    }
    return Array.isArray(body?.data?.annotations) ? body.data.annotations : [];
  }

  async createAnnotation(payload: {
    target_kind: "goal" | "initiative" | "scope" | "item";
    target_id: string;
    body: string;
    kind?: AnnotationKind;
    pinned?: boolean;
  }): Promise<AnnotationRow> {
    const res = await fetch(`${this.baseUrl}/v1/annotations`, {
      method: "POST",
      headers: { "Content-Type": "application/json", ...this.authHeaders() },
      body: JSON.stringify(payload),
    });
    const body = (await res.json().catch(() => null)) as {
      annotation?: AnnotationRow;
      error?: string;
      detail?: string;
    } | null;
    if (!res.ok || !body?.annotation) {
      throw new GatewayError(res.status, body?.error ?? "annotation_create_failed", body?.detail ?? `HTTP ${res.status}`);
    }
    return body.annotation;
  }

  async deleteAnnotation(annotationId: string): Promise<void> {
    const res = await fetch(`${this.baseUrl}/v1/annotations/${encodeURIComponent(annotationId)}`, {
      method: "DELETE",
      headers: this.authHeaders(),
    });
    const body = (await res.json().catch(() => null)) as { ok?: boolean; error?: string; detail?: string } | null;
    if (!res.ok || body?.ok === false) {
      throw new GatewayError(res.status, body?.error ?? "annotation_delete_failed", body?.detail ?? `HTTP ${res.status}`);
    }
  }

  async uploadAttachment(file: File, askId?: string, scopeId?: string): Promise<AttachmentRow> {
    const form = new FormData();
    form.append("file", file);
    if (askId) form.append("ask_id", askId);
    if (scopeId) form.append("scope_id", scopeId);
    const res = await fetch(`${this.baseUrl}/v1/attachments`, {
      method: "POST",
      headers: this.authHeaders(),
      body: form,
    });
    const body = (await res.json().catch(() => null)) as { attachment?: AttachmentRow; error?: string; detail?: string } | null;
    if (!res.ok || !body?.attachment) {
      throw new GatewayError(res.status, body?.error ?? "upload_failed", body?.detail ?? `HTTP ${res.status}`);
    }
    return body.attachment;
  }

  attachmentDownloadUrl(attachmentId: string): string {
    const base = `${this.baseUrl}/v1/attachments/${encodeURIComponent(attachmentId)}/download`;
    // Same-origin requests rely on the HttpOnly session cookie so bearer tokens never leak into URLs/logs.
    if (!this.baseUrl) return base;
    return this.accessToken ? `${base}?token=${encodeURIComponent(this.accessToken)}` : base;
  }

  async deleteAttachment(attachmentId: string): Promise<void> {
    const res = await fetch(`${this.baseUrl}/v1/attachments/${encodeURIComponent(attachmentId)}`, {
      method: "DELETE",
      headers: this.authHeaders(),
    });
    const body = (await res.json().catch(() => null)) as { ok?: boolean; error?: string; detail?: string } | null;
    if (!res.ok || body?.ok === false) {
      throw new GatewayError(res.status, body?.error ?? "delete_failed", body?.detail ?? `HTTP ${res.status}`);
    }
  }

  async answerAsk(payload: {
    ask_id: string;
    choice: string;
    note?: string;
    confirmation_token?: string | null;
    idempotency_key?: string;
  }): Promise<AnswerAskResult> {
    const raw = await this.postCommand("/v1/commands/answer_ask", payload);
    if (!isObj(raw)) throw new GatewayError(502, "decode_error", "answer_ask response must be object");
    return {
      ok: Boolean(raw.ok),
      ask_id: asStr(raw.ask_id, "ask_id"),
      answer_id: asStr(raw.answer_id, "answer_id"),
      status: asStr(raw.status, "status"),
      stage: asStr(raw.stage, "stage"),
      choice: asStr(raw.choice, "choice"),
      note: asStr(raw.note, "note"),
      version: asNum(raw.version, "version"),
      idempotency_key: raw.idempotency_key === undefined ? null : asOptStr(raw.idempotency_key, "idempotency_key"),
    };
  }

  async importProviders(doc: unknown): Promise<ViewEnvelope<"providers.v1", ProvidersData>> {
    const raw = await this.postCommand("/v1/commands/providers-import", doc);
    return decodeEnvelope(raw, "providers.v1", decodeProvidersData);
  }

  async upsertKeyResult(payload: KeyResultUpsertPayload): Promise<{ ok: boolean; kr_id: string }> {
    const raw = await this.postCommand("/v1/commands/kr-upsert", payload);
    if (!isObj(raw)) throw new GatewayError(502, "decode_error", "kr-upsert response must be object");
    return { ok: Boolean(raw.ok), kr_id: asStr(raw.kr_id, "kr_id") };
  }

  async deleteKeyResult(krId: string): Promise<{ ok: boolean; deleted: number }> {
    const raw = await this.postCommand("/v1/commands/kr-delete", { kr_id: krId });
    if (!isObj(raw)) throw new GatewayError(502, "decode_error", "kr-delete response must be object");
    return { ok: Boolean(raw.ok), deleted: asNum(raw.deleted, "deleted") };
  }

  async recordMetric(metricKey: string, value: number, source = "manual"): Promise<{ ok: boolean }> {
    const raw = await this.postCommand("/v1/commands/metric-record", { metric_key: metricKey, value, source });
    if (!isObj(raw)) throw new GatewayError(502, "decode_error", "metric-record response must be object");
    return { ok: Boolean(raw.ok) };
  }

  async upsertInitiative(payload: InitiativeUpsertPayload): Promise<InitiativeMutationResult> {
    const raw = await this.postCommand("/v1/commands/initiative-upsert", payload);
    if (!isObj(raw)) throw new GatewayError(502, "decode_error", "initiative-upsert response must be object");
    return {
      ok: Boolean(raw.ok),
      initiative_id: asStr(raw.initiative_id, "initiative_id"),
      slug: asStr(raw.slug, "slug"),
      status: asStr(raw.status, "status"),
      version: asNum(raw.version, "version"),
    };
  }

  async setInitiativeStatus(slug: string, status: "proposed" | "active" | "paused" | "completed" | "abandoned"): Promise<InitiativeMutationResult> {
    const raw = await this.postCommand("/v1/commands/initiative-set-status", { slug, status });
    if (!isObj(raw)) throw new GatewayError(502, "decode_error", "initiative-set-status response must be object");
    return {
      ok: Boolean(raw.ok),
      initiative_id: asStr(raw.initiative_id, "initiative_id"),
      slug: asStr(raw.slug, "slug"),
      status: asStr(raw.status, "status"),
      version: asNum(raw.version, "version"),
    };
  }

  async upsertGoal(payload: GoalUpsertPayload): Promise<GoalUpsertResult> {
    const raw = await this.postCommand("/v1/commands/goal-upsert", payload);
    if (!isObj(raw)) throw new GatewayError(502, "decode_error", "goal-upsert response must be object");
    return {
      ok: Boolean(raw.ok),
      goal_id: asStr(raw.goal_id, "goal_id"),
      project_id: asStr(raw.project_id, "project_id"),
      slug: asStr(raw.slug, "slug"),
      title: asStr(raw.title, "title"),
      metric: typeof raw.metric === "string" ? raw.metric : "",
      horizon: typeof raw.horizon === "string" ? raw.horizon : "",
      priority: asNum(raw.priority, "priority"),
    };
  }

  async reorderGoal(goal_id: string, priority: number): Promise<GoalReorderResult> {
    const raw = await this.postCommand("/v1/commands/goal-reorder", { goal_id, priority });
    if (!isObj(raw)) throw new GatewayError(502, "decode_error", "goal-reorder response must be object");
    return {
      ok: Boolean(raw.ok),
      goal_id: asStr(raw.goal_id, "goal_id"),
      project_id: asStr(raw.project_id, "project_id"),
      slug: asStr(raw.slug, "slug"),
      title: asStr(raw.title, "title"),
      priority: asNum(raw.priority, "priority"),
    };
  }

  async deleteGoal(goal_id: string): Promise<GoalDeleteResult> {
    const raw = await this.postCommand("/v1/commands/goal-delete", { goal_id });
    if (!isObj(raw)) throw new GatewayError(502, "decode_error", "goal-delete response must be object");
    return {
      ok: Boolean(raw.ok),
      goal_id: asStr(raw.goal_id, "goal_id"),
      slug: asStr(raw.slug, "slug"),
    };
  }

  async initProject(payload: ProjectInitPayload): Promise<ProjectInitResult> {
    const raw = await this.postCommand("/v1/commands/project-init", payload);
    if (!isObj(raw) || !isObj(raw.orientation)) {
      throw new GatewayError(502, "decode_error", "project-init response must be object");
    }
    return {
      ok: Boolean(raw.ok),
      project_id: asStr(raw.project_id, "project_id"),
      slug: asStr(raw.slug, "slug"),
      name: asStr(raw.name, "name"),
      repo_url: typeof raw.repo_url === "string" ? raw.repo_url : "",
      has_provider_profile: Boolean(raw.has_provider_profile),
      orientation: {
        problem_statement: asStr(raw.orientation.problem_statement, "orientation.problem_statement"),
        goal_count: asNum(raw.orientation.goal_count, "orientation.goal_count"),
        initiative_count: asNum(raw.orientation.initiative_count, "orientation.initiative_count"),
        causal_links: asArr(raw.orientation.causal_links, "orientation.causal_links").map((l, idx) => {
          if (!isObj(l)) throw new GatewayError(502, "decode_error", `causal_links[${idx}] invalid`);
          return {
            from_id: asStr(l.from_id, `causal_links[${idx}].from_id`),
            to_id: asStr(l.to_id, `causal_links[${idx}].to_id`),
            kind: asStr(l.kind, `causal_links[${idx}].kind`),
          };
        }),
      },
    };
  }

  async authMe(): Promise<AuthMeResult> {
    const res = await fetch(`${this.baseUrl}/v1/auth/me`, {
      headers: this.authHeaders({ Accept: "application/json" }),
    });
    const body = await res.json().catch(() => null);
    if (!res.ok && res.status !== 401 && res.status !== 403) {
      const errObj = isObj(body) ? body : {};
      throw new GatewayError(
        res.status,
        typeof errObj.error === "string" ? errObj.error : `http_${res.status}`,
        typeof errObj.detail === "string" ? errObj.detail : `gateway returned ${res.status}`,
      );
    }
    if (!isObj(body)) throw new GatewayError(502, "decode_error", "auth/me must be object");
    return {
      auth_required: Boolean(body.auth_required),
      approved: Boolean(body.approved),
      reason: typeof body.reason === "string" ? body.reason : undefined,
      supabase_url: typeof body.supabase_url === "string" ? body.supabase_url : null,
      supabase_anon_key: typeof body.supabase_anon_key === "string" ? body.supabase_anon_key : null,
      principal: isObj(body.principal) ? decodeAuthPrincipal(body.principal, 0) : null,
    };
  }

  users(params?: { tenant?: string; project?: string }) {
    return this.fetchView("users.v1", decodeUsersViewData, params);
  }

  async oversight(scopeId?: string): Promise<ViewEnvelope<"oversight.v1", OversightViewData>> {
    const qs = new URLSearchParams();
    if (scopeId) qs.set("scope_id", scopeId);
    const suffix = qs.toString() ? `?${qs.toString()}` : "";
    const res = await fetch(`${this.baseUrl}/v1/views/oversight.v1${suffix}`, { headers: this.authHeaders({ Accept: "application/json" }) });
    const body = await res.json().catch(() => null);
    if (!res.ok) {
      const errObj = isObj(body) ? body : {};
      throw new GatewayError(
        res.status,
        typeof errObj.error === "string" ? errObj.error : `http_${res.status}`,
        typeof errObj.detail === "string" ? errObj.detail : `gateway returned ${res.status}`,
      );
    }
    return decodeEnvelope(body, "oversight.v1", decodeOversightViewData);
  }

  async inviteUser(payload: AuthInvitePayload): Promise<AuthPrincipalRow> {
    const raw = await this.postCommand("/v1/commands/auth-invite", payload);
    if (!isObj(raw) || !isObj(raw.principal)) {
      throw new GatewayError(502, "decode_error", "auth-invite response must contain principal");
    }
    return decodeAuthPrincipal(raw.principal, 0);
  }

  async setUserRole(payload: AuthSetRolePayload): Promise<AuthScopeMembership> {
    const raw = await this.postCommand("/v1/commands/auth-set-role", payload);
    if (!isObj(raw) || !isObj(raw.membership)) {
      throw new GatewayError(502, "decode_error", "auth-set-role response must contain membership");
    }
    return decodeAuthMembership(raw.membership, 0);
  }

  async voiceToken(payload: {
    profile: "steward" | "product_user";
    project?: string | null;
    session_id?: string | null;
  }): Promise<{
    ok: boolean;
    url: string;
    token: string;
    room_name: string;
    session_id: string;
    call_id: string | null;
    profile_kind: "steward" | "product_user";
  }> {
    const raw = await this.postCommand("/v1/voice/token", payload);
    if (!isObj(raw)) throw new GatewayError(502, "decode_error", "voice token response must be object");
    return {
      ok: Boolean(raw.ok),
      url: asStr(raw.url, "url"),
      token: asStr(raw.token, "token"),
      room_name: asStr(raw.room_name, "room_name"),
      session_id: asStr(raw.session_id, "session_id"),
      call_id: asOptStr(raw.call_id, "call_id"),
      profile_kind: raw.profile_kind === "steward" ? "steward" : "product_user",
    };
  }

  async linkChannel(payload: {
    principal_id: string;
    channel_kind?: ChannelKind;
    external_user_id: string;
    external_chat_id?: string;
    display_handle?: string;
  }): Promise<{ ok: boolean; link_id: string; channel_kind?: string; external_user_id?: string }> {
    const raw = await this.postCommand("/v1/commands/channel-link", {
      channel_kind: payload.channel_kind ?? "telegram",
      ...payload,
    });
    if (!isObj(raw)) throw new GatewayError(502, "decode_error", "channel-link response must be object");
    return {
      ok: Boolean(raw.ok),
      link_id: asStr(raw.link_id, "link_id"),
      channel_kind: typeof raw.channel_kind === "string" ? raw.channel_kind : undefined,
      external_user_id: typeof raw.external_user_id === "string" ? raw.external_user_id : undefined,
    };
  }

  async setVoicePin(payload: {
    principal_id: string;
    pin: string;
    idempotency_key?: string;
  }): Promise<{ ok: boolean; principal_id: string; has_voice_pin: boolean }> {
    const raw = await this.postCommand("/v1/commands/voice-pin", payload);
    if (!isObj(raw)) throw new GatewayError(502, "decode_error", "voice-pin response must be object");
    return {
      ok: Boolean(raw.ok),
      principal_id: asStr(raw.principal_id, "principal_id"),
      has_voice_pin: raw.has_voice_pin === undefined ? true : Boolean(raw.has_voice_pin),
    };
  }

  async setUserStatus(payload: AuthSetStatusPayload): Promise<AuthPrincipalRow> {
    const raw = await this.postCommand("/v1/commands/auth-set-status", payload);
    if (!isObj(raw) || !isObj(raw.principal)) {
      throw new GatewayError(502, "decode_error", "auth-set-status response must contain principal");
    }
    return decodeAuthPrincipal(raw.principal, 0);
  }

  async presence(params?: PresenceQueryParams): Promise<ViewEnvelope<"presence.v1", PresenceViewData>> {
    const qs = new URLSearchParams();
    if (params?.project) qs.set("project", params.project);
    if (params?.scope_key) qs.set("scope_key", params.scope_key);
    if (params?.session_id) qs.set("session_id", params.session_id);
    if (params?.limit !== undefined) qs.set("limit", String(params.limit));
    const suffix = qs.toString() ? `?${qs.toString()}` : "";
    const res = await fetch(`${this.baseUrl}/v1/views/presence.v1${suffix}`, {
      headers: this.authHeaders({ Accept: "application/json" }),
    });
    const body = await res.json().catch(() => null);
    if (!res.ok) {
      const errObj = isObj(body) ? body : {};
      throw new GatewayError(
        res.status,
        typeof errObj.error === "string" ? errObj.error : `http_${res.status}`,
        typeof errObj.detail === "string" ? errObj.detail : `gateway returned ${res.status}`,
      );
    }
    return decodeEnvelope(body, "presence.v1", decodePresenceViewData);
  }

  async updatePresence(payload: PresenceUpdatePayload): Promise<PresenceSessionRow> {
    const raw = await this.postCommand("/v1/commands/presence_update", payload);
    return decodePresenceSessionRow(raw, 0);
  }

  async writeBlackboard(payload: BlackboardWritePayload): Promise<BlackboardEntryRow> {
    const raw = await this.postCommand("/v1/commands/blackboard_write", payload);
    return decodeBlackboardEntryRow(raw, 0);
  }
}

export type ZoomLevel = "portfolio" | "project" | "initiative" | "work-unit";
export type UtilitySection = "none" | "causality" | "queue" | "decisions" | "graveyard" | "providers" | "users" | "under-hood";
