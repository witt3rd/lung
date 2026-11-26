// Typed fail-closed client for the local read-only gateway (fleet.v1, register.v1, decisions.v1, providers.v1).
// Exact pico-dollar integers are decoded as strings/bigint; missing measurements stay null, never 0.

export type ViewName = "today.v1" | "fleet.v1" | "register.v1" | "decisions.v1" | "decisions-log.v1" | "providers.v1" | "chat-sessions.v1" | "chat.v1";

export interface ViewEnvelope<V extends ViewName, D> {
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

export interface TodayInFlightItem {
  host: string;
  item: string;
  age_seconds: number;
}

export interface TodayData {
  kpis: {
    fleet: { active: number; idle_paused: number };
    finished_24h: { landed: number; blocked: number };
    needs_you: number;
    spend_24h_usd: string;
    spend_24h_pico: string;
  };
  needs_attention: TodayAttentionItem[];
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
  status: string;
  next_step: string;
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
  scope_type: string;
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

export interface DecisionsLogData {
  decisions: DecisionRecord[];
  items: DecisionRecord[];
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

export interface CancelResult {
  ok: boolean;
  id: string;
  queue: string;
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

export interface ProjectProviders {
  project: string;
  project_id: string;
  providers: ProviderEntry[];
  models: Record<string, RouteHop[] | string>;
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
  kind: string;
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

export class GatewayError extends Error {
  readonly status: number;
  readonly code: string;
  constructor(status: number, code: string, message: string) {
    super(message);
    this.status = status;
    this.code = code;
  }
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

function decodeEnvelope<V extends ViewName, D>(raw: unknown, view: V, decodeData: (d: unknown) => D): ViewEnvelope<V, D> {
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
  return {
    id: asStr(r.id, "id"),
    project: asStr(r.project, "project"),
    title: asStr(r.title, "title"),
    state: asStr(r.state, "state") as QueueRow["state"],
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
  const in_flight = asArr(raw.in_flight, "in_flight").map((item, i) => {
    if (!isObj(item)) throw new GatewayError(502, "decode_error", `in_flight[${i}] invalid`);
    return {
      host: asStr(item.host, "host"),
      item: asStr(item.item, "item"),
      age_seconds: asNum(item.age_seconds, "age_seconds"),
    };
  });
  return {
    kpis: {
      fleet: { active: asNum(k.fleet.active, "fleet.active"), idle_paused: asNum(k.fleet.idle_paused, "fleet.idle_paused") },
      finished_24h: { landed: asNum(k.finished_24h.landed, "finished_24h.landed"), blocked: asNum(k.finished_24h.blocked, "finished_24h.blocked") },
      needs_you: asNum(k.needs_you, "needs_you"),
      spend_24h_usd: asStr(k.spend_24h_usd, "spend_24h_usd"),
      spend_24h_pico: asPico(k.spend_24h_pico, "spend_24h_pico"),
    },
    needs_attention,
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
    status: asStr(r.status, "status"),
    next_step: asStr(r.next_step, "next_step"),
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
    scope_type: asStr(r.scope_type, "scope_type"),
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

function decodeDecisionsLogData(raw: unknown): DecisionsLogData {
  if (!isObj(raw)) throw new GatewayError(502, "decode_error", "decisions-log.v1 data must be object");
  const decisions = asArr(raw.decisions, "decisions").map(decodeDecisionRecord);
  const items = Array.isArray(raw.items) ? raw.items.map(decodeDecisionRecord) : decisions;
  return {
    decisions,
    items,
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
    return {
      project: asStr(p.project, "project"),
      project_id: asStr(p.project_id, "project_id"),
      providers,
      models: p.models as Record<string, RouteHop[] | string>,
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
    kind: asStr(raw.kind, `events[${idx}].kind`),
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

export class GatewayClient {
  private readonly baseUrl: string;
  constructor(baseUrl = "") {
    this.baseUrl = baseUrl.replace(/\/+$/, "");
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
    const res = await fetch(`${this.baseUrl}/v1/views/${view}${suffix}`, { headers: { Accept: "application/json" } });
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
  fleet(params?: ListQueryParams) {
    return this.fetchView("fleet.v1", decodeFleetData, params);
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
  chatSessions(params?: { tenant?: string; project?: string }) {
    return this.fetchView("chat-sessions.v1", decodeChatSessionsData, params);
  }
  async chat(sessionId: string, afterSeq = 0): Promise<ViewEnvelope<"chat.v1", ChatViewData>> {
    const qs = new URLSearchParams({ session_id: sessionId, after_seq: String(afterSeq) });
    const res = await fetch(`${this.baseUrl}/v1/views/chat.v1?${qs.toString()}`, { headers: { Accept: "application/json" } });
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
  streamChatUrl(sessionId: string, afterSeq = 0): string {
    const qs = new URLSearchParams({ session_id: sessionId, after_seq: String(afterSeq) });
    return `${this.baseUrl}/v1/views/chat.v1/stream?${qs.toString()}`;
  }
  async sendChat(payload: { session_id: string; steward: string; project?: string | null; text: string }): Promise<SendChatResult> {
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

  async healthz(): Promise<HealthzResult> {
    const res = await fetch(`${this.baseUrl}/healthz`, { headers: { Accept: "application/json" } });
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

  private async postCommand(path: string, payload: unknown): Promise<unknown> {
    const res = await fetch(`${this.baseUrl}${path}`, {
      method: "POST",
      headers: { "Content-Type": "application/json", Accept: "application/json" },
      body: JSON.stringify(payload),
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
    return body;
  }

  async cancelItem(id: string, queue = "pool"): Promise<CancelResult> {
    const raw = await this.postCommand("/v1/commands/cancel", { id, queue });
    if (!isObj(raw)) throw new GatewayError(502, "decode_error", "cancel response must be object");
    return {
      ok: Boolean(raw.ok),
      id: asStr(raw.id, "id"),
      queue: asStr(raw.queue, "queue"),
    };
  }

  async importProviders(doc: unknown): Promise<ViewEnvelope<"providers.v1", ProvidersData>> {
    const raw = await this.postCommand("/v1/commands/providers-import", doc);
    return decodeEnvelope(raw, "providers.v1", decodeProvidersData);
  }
}
