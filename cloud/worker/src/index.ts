/**
 * Generic Lung Worker Container entrypoint (Cloud Factory S3).
 *
 * Implements:
 * 1. `LungWorkerContainer` Durable Object / Cloudflare Container class referenced by
 *    `cloud/worker/wrangler.jsonc` (`main = "src/index.ts"`), supporting ephemeral
 *    per-item execution in `LUNG_WORKER_MODE=once` with clean teardown on exit, plus
 *    health, status, wake, and graceful drain routes.
 * 2. Event-driven 1-container-per-item dispatcher (`POST /v1/dispatch` and `scheduled`):
 *    queries Supabase `pgmq.q_pool` for ready items (`vt <= now`, not exhausted).
 *    If empty, 0 containers are started; if N items are ready, dispatches up to
 *    `max_instances` ephemeral DO containers keyed by `msg_id`.
 *
 * Security & config invariants:
 * - Zero project, host, repo, or secret literals.
 * - Fails closed (503) if required boot secrets (`LUNG_POSTGRES_URL` / `DATABASE_URL`,
 *   `LUNG_BROKER_URL`, `LUNG_BROKER_TOKEN`), Supabase config, or `LUNG_WORKER` are absent.
 * - Never echoes secrets in HTTP responses or logs.
 */

export interface TcpPortLike {
  fetch(req: Request): Promise<Response>;
}

export interface ContainerControlLike {
  running?: boolean;
  start?: () => Promise<void> | void;
  signal?: (sig: number) => Promise<void> | void;
  destroy?: () => Promise<void> | void;
  monitor?: () => Promise<void>;
  getTcpPort?: (port: number) => TcpPortLike;
}

export interface DurableObjectIdLike {
  toString(): string;
}

export interface DurableObjectStorageLike {
  get<T = unknown>(key: string): Promise<T | undefined>;
  put<T = unknown>(key: string, value: T): Promise<void>;
  deleteAll?: () => Promise<void>;
  setAlarm?: (scheduledTime: number) => Promise<void>;
  deleteAlarm?: () => Promise<void>;
}

export interface DurableObjectStateLike {
  id: DurableObjectIdLike;
  storage?: DurableObjectStorageLike;
  container?: ContainerControlLike;
  blockConcurrencyWhile?: <T>(fn: () => Promise<T>) => Promise<T>;
  waitUntil?: (promise: Promise<unknown>) => void;
}

export interface FetcherLike {
  fetch(req: Request): Promise<Response>;
}

export interface DurableObjectNamespaceLike {
  idFromName(name: string): DurableObjectIdLike;
  get(id: DurableObjectIdLike): FetcherLike;
}

export interface ScheduledEventLike {
  cron?: string;
  scheduledTime?: number;
}

export interface ExecutionContextLike {
  waitUntil?(promise: Promise<unknown>): void;
}

export interface WorkerEnv {
  LUNG_WORKER?: DurableObjectNamespaceLike;
  LUNG_WORKER_MODE?: string;
  LUNG_QUEUE?: string;
  LUNG_POOL_LEASE?: string;
  LUNG_POOL_BEAT?: string;
  LUNG_POLL_INTERVAL_S?: string;
  LUNG_IMAGE_TAG?: string;
  LUNG_IMAGE_DIGEST?: string;
  LUNG_IMAGE?: string;
  LUNG_COMMIT?: string;
  LUNG_MAX_INSTANCES?: string;
  LUNG_POSTGRES_URL?: string;
  DATABASE_URL?: string;
  LUNG_BROKER_URL?: string;
  LUNG_BROKER_TOKEN?: string;
  LUNG_WORKER_AUTH_TOKEN?: string;
  LUNG_SUPABASE_URL?: string;
  SUPABASE_URL?: string;
  LUNG_SUPABASE_KEY?: string;
  LUNG_SUPABASE_SERVICE_ROLE_KEY?: string;
  SUPABASE_SERVICE_ROLE_KEY?: string;
  SUPABASE_SECRET_KEY?: string;
  LUNG_HOST_ID?: string;
  LUNG_POSTGRES_USER?: string;
  LUNG_POSTGRES_HOST?: string;
  LUNG_POSTGRES_PORT?: string;
  LUNG_POSTGRES_DB?: string;
  BROKER_BEARER_TOKEN?: { get(): Promise<string> } | string;
  SUPABASE_DB_PASSWORD?: { get(): Promise<string> } | string;
  /** GitHub App identity the container's git credential helper (`lung-git-cred`) mints tokens with. */
  GITHUB_APP_ID?: string;
  GITHUB_APP_INSTALLATION_ID?: string;
  GITHUB_APP_REPO?: string;
  GITHUB_REPO?: string;
  [key: string]: unknown;
}

export interface WorkerDeps {
  fetch?: typeof globalThis.fetch;
  now?: () => number;
}

export interface PgmqRow {
  msg_id: number;
  read_ct?: number;
  enqueued_at?: string;
  vt?: string;
  message?: Record<string, unknown> | null;
}

export interface DispatchItemResult {
  msg_id: number;
  container_name: string;
  ok: boolean;
  status: number;
  state?: string;
  error?: string;
}

export interface DispatchResult {
  ok: boolean;
  status: number;
  queue: string;
  ready: number;
  dispatched: number;
  running_containers: number;
  max_instances: number;
  items: DispatchItemResult[];
  error?: string;
  detail?: string;
  missing?: string[];
  upstream_status?: number;
}

const DEFAULT_CONTAINER_PORT = 8080;
const DEFAULT_SLEEP_AFTER = "2h";
const KEEPALIVE_INTERVAL_MS = 4 * 60 * 1000;
const DEFAULT_MAX_INSTANCES = 8;
const SIGTERM = 15;
const SAFE_IDENT_RE = /^[A-Za-z0-9][A-Za-z0-9._:-]{0,127}$/;
const SAFE_QUEUE_RE = /^[A-Za-z0-9_]{1,63}$/;

function jsonResponse(status: number, body: unknown, extraHeaders: Record<string, string> = {}): Response {
  return new Response(JSON.stringify(body), {
    status,
    headers: {
      "content-type": "application/json; charset=utf-8",
      "cache-control": "no-store",
      ...extraHeaders,
    },
  });
}

function isSafeIdent(v: unknown): v is string {
  return typeof v === "string" && SAFE_IDENT_RE.test(v) && !v.includes("..");
}

function isSafeQueueName(v: unknown): v is string {
  return typeof v === "string" && SAFE_QUEUE_RE.test(v);
}

function parseMaxInstances(raw: string | undefined): number {
  if (!raw) return DEFAULT_MAX_INSTANCES;
  const trimmed = raw.trim();
  if (!/^\d+$/.test(trimmed)) return DEFAULT_MAX_INSTANCES;
  const n = Number(trimmed);
  return Number.isSafeInteger(n) && n > 0 ? n : DEFAULT_MAX_INSTANCES;
}

function constantTimeEqual(a: string, b: string): boolean {
  const enc = new TextEncoder();
  const ab = enc.encode(a);
  const bb = enc.encode(b);
  const maxLen = Math.max(ab.length, bb.length);
  let diff = ab.length ^ bb.length;
  for (let i = 0; i < maxLen; i++) {
    const x = i < ab.length ? ab[i] : 0;
    const y = i < bb.length ? bb[i] : 0;
    diff |= x ^ y;
  }
  return diff === 0;
}

export const STRIPPED_CONTAINER_ENV_KEYS = [
  "GITHUB_TOKEN",
  "GH_TOKEN",
  "SSH_AUTH_SOCK",
  "LUNG_ADMIN_TOKEN",
  "LUNG_PUSH_TOKEN",
  "LUNG_WORKER_AUTH_TOKEN",
  "LUNG_SUPABASE_KEY",
  "LUNG_SUPABASE_SERVICE_ROLE_KEY",
  "SUPABASE_SERVICE_ROLE_KEY",
] as const;

export function stripPushAndAdminTokens(envVars: Record<string, string>): Record<string, string> {
  const blocked = new Set<string>(STRIPPED_CONTAINER_ENV_KEYS);
  const cleaned: Record<string, string> = {};
  for (const [key, value] of Object.entries(envVars)) {
    if (!blocked.has(key) && !blocked.has(key.toUpperCase())) {
      cleaned[key] = value;
    }
  }
  return cleaned;
}

function resolveImageDigest(env: WorkerEnv): string {
  return (env.LUNG_IMAGE_DIGEST ?? env.LUNG_IMAGE ?? "").trim();
}

function resolveLungCommit(env: WorkerEnv): string {
  return (env.LUNG_COMMIT ?? "").trim();
}

export function itemContainerName(queue: string, msgId: number): string {
  return `${queue}-msg-${msgId}`;
}

export type ContainerEnvResult =
  | { ok: true; envVars: Record<string, string> }
  | { ok: false; missing: string[] };

export function buildContainerEnv(
  env: WorkerEnv,
  hostId: string,
  overrides: { mode?: string; msgId?: number | string; queue?: string } = {},
): ContainerEnvResult {
  const missing: string[] = [];
  const pgUrl = (env.LUNG_POSTGRES_URL ?? env.DATABASE_URL ?? "").trim();
  const brokerUrl = (env.LUNG_BROKER_URL ?? "").trim();
  const brokerToken = (env.LUNG_BROKER_TOKEN ?? "").trim();

  if (!pgUrl) missing.push("LUNG_POSTGRES_URL");
  if (!brokerUrl) missing.push("LUNG_BROKER_URL");
  if (!brokerToken) missing.push("LUNG_BROKER_TOKEN");

  if (missing.length > 0) {
    return { ok: false, missing };
  }

  const mode = (overrides.mode ?? env.LUNG_WORKER_MODE ?? "serve").trim() || "serve";
  const queue = (overrides.queue ?? env.LUNG_QUEUE ?? "pool").trim() || "pool";
  const envVars: Record<string, string> = {
    LUNG_POSTGRES_URL: pgUrl,
    LUNG_BROKER_URL: brokerUrl,
    LUNG_BROKER_TOKEN: brokerToken,
    LUNG_WORKER_MODE: mode,
    LUNG_QUEUE: queue,
    LUNG_POOL_LEASE: (env.LUNG_POOL_LEASE ?? "120").trim() || "120",
    LUNG_POOL_BEAT: (env.LUNG_POOL_BEAT ?? "30").trim() || "30",
    LUNG_POLL_INTERVAL_S: (env.LUNG_POLL_INTERVAL_S ?? "20").trim() || "20",
    LUNG_IMAGE_TAG: (env.LUNG_IMAGE_TAG ?? "").trim(),
    LUNG_IMAGE_DIGEST: resolveImageDigest(env),
    LUNG_COMMIT: resolveLungCommit(env),
    LUNG_HOST: (env.LUNG_HOST_ID ?? "").trim() || hostId,
  };
  // The container's git credential helper mints a per-run GitHub App token from these; without them
  // `pool/repo-cache` exits 2 and every run fails at the `cache` setup step (`repoUnreadable`).
  const ghAppId = (env.GITHUB_APP_ID ?? "").trim();
  const ghInstall = (env.GITHUB_APP_INSTALLATION_ID ?? "").trim();
  const ghRepo = ((env.GITHUB_APP_REPO ?? env.GITHUB_REPO ?? "") as string).trim();
  if (ghAppId) envVars.LUNG_GITHUB_APP_ID = ghAppId;
  if (ghInstall) envVars.LUNG_GITHUB_INSTALLATION_ID = ghInstall;
  if (ghRepo) envVars.LUNG_GITHUB_REPO = ghRepo;
  if (overrides.msgId !== undefined && overrides.msgId !== null) {
    envVars.LUNG_MSG_ID = String(overrides.msgId);
    envVars.LUNG_TARGET_MSG_ID = String(overrides.msgId);
  }

  return { ok: true, envVars: stripPushAndAdminTokens(envVars) };
}

export class LungWorkerContainer {
  defaultPort = DEFAULT_CONTAINER_PORT;
  sleepAfter = DEFAULT_SLEEP_AFTER;
  enableInternet = true;
  envVars: Record<string, string> = {};

  private readonly ctx: DurableObjectStateLike;
  private readonly env: WorkerEnv;
  private readonly now: () => number;
  private draining = false;
  private drainRequestedAt: string | null = null;
  private lastError: string | null = null;
  private activeMsgId: number | null = null;
  private teardownPromise: Promise<void> | null = null;

  constructor(ctx: DurableObjectStateLike, env: WorkerEnv, deps: WorkerDeps = {}) {
    this.ctx = ctx;
    this.env = env;
    this.now = deps.now ?? Date.now;

    const built = buildContainerEnv(env, ctx.id.toString());
    if (built.ok) {
      this.envVars = built.envVars;
    }
  }

  onStart(): void {
    this.draining = false;
    this.drainRequestedAt = null;
    this.lastError = null;
  }

  onStop(): void {
    this.activeMsgId = null;
  }

  onError(error: unknown): void {
    this.lastError = error instanceof Error ? error.message : String(error);
  }

  async teardown(): Promise<void> {
    if (this.teardownPromise) {
      return this.teardownPromise;
    }
    const runTeardown = async () => {
      try {
        if (this.ctx.container?.running && typeof this.ctx.container?.signal === "function") {
          await this.ctx.container.signal(SIGTERM);
        }
        if (typeof this.ctx.container?.destroy === "function") {
          await this.ctx.container.destroy();
        }
        if (typeof this.ctx.storage?.deleteAlarm === "function") {
          await this.ctx.storage.deleteAlarm();
        }
        if (typeof this.ctx.storage?.deleteAll === "function") {
          await this.ctx.storage.deleteAll();
        }
      } finally {
        this.activeMsgId = null;
        this.draining = false;
        this.drainRequestedAt = null;
        this.teardownPromise = null;
      }
    };
    this.teardownPromise = runTeardown();
    return this.teardownPromise;
  }

  private monitorAndTeardown(): void {
    const monitor = this.ctx.container?.monitor;
    if (typeof monitor !== "function") return;

    const lifecycle = (async () => {
      try {
        await monitor.call(this.ctx.container);
      } catch (err: unknown) {
        this.onError(err);
      } finally {
        await this.teardown();
      }
    })();

    if (typeof this.ctx.waitUntil === "function") {
      this.ctx.waitUntil(lifecycle);
    }
  }

  private metadata(): Record<string, unknown> {
    return {
      image_tag: (this.env.LUNG_IMAGE_TAG ?? "").trim(),
      image_digest: resolveImageDigest(this.env),
      lung_commit: resolveLungCommit(this.env),
      mode: this.envVars.LUNG_WORKER_MODE || (this.env.LUNG_WORKER_MODE ?? "serve").trim() || "serve",
      queue: this.envVars.LUNG_QUEUE || (this.env.LUNG_QUEUE ?? "pool").trim() || "pool",
      msg_id: this.activeMsgId,
    };
  }

  private async handleHealth(): Promise<Response> {
    if (this.draining) {
      return jsonResponse(503, {
        ok: false,
        state: "draining",
        draining: true,
        drain_requested_at: this.drainRequestedAt,
        ...this.metadata(),
      });
    }

    const getTcpPort = this.ctx.container?.getTcpPort;
    if (typeof getTcpPort !== "function") {
      return jsonResponse(503, {
        ok: false,
        state: "unavailable",
        draining: false,
        detail: "container runtime port unavailable",
        ...this.metadata(),
      });
    }

    try {
      const port = getTcpPort.call(this.ctx.container, this.defaultPort);
      const res = await port.fetch(new Request(`http://container:${this.defaultPort}/healthz`));
      let body: unknown = null;
      try {
        body = await res.json();
      } catch {
        body = null;
      }
      if (!res.ok) {
        return jsonResponse(503, {
          ok: false,
          state: "unhealthy",
          draining: false,
          upstream_status: res.status,
          container: body,
          ...this.metadata(),
        });
      }
      return jsonResponse(200, {
        ok: true,
        state: "healthy",
        draining: false,
        container: body,
        ...this.metadata(),
      });
    } catch (err: unknown) {
      const msg = err instanceof Error ? err.message : String(err);
      return jsonResponse(503, {
        ok: false,
        state: "unreachable",
        draining: false,
        detail: msg,
        ...this.metadata(),
      });
    }
  }

  private async handleDrain(): Promise<Response> {
    this.draining = true;
    this.drainRequestedAt = new Date(this.now()).toISOString();

    if (this.ctx.storage) {
      await this.ctx.storage.put("draining", true);
      await this.ctx.storage.put("drain_requested_at", this.drainRequestedAt);
    }

    let signaled = false;
    if (typeof this.ctx.container?.signal === "function") {
      await this.ctx.container.signal(SIGTERM);
      signaled = true;
    }

    return jsonResponse(200, {
      ok: true,
      state: "draining",
      draining: true,
      signaled,
      drain_requested_at: this.drainRequestedAt,
      ...this.metadata(),
    });
  }

  private async handleWake(): Promise<Response> {
    if (this.draining) {
      return jsonResponse(409, {
        error: "container_draining",
        detail: "cannot wake container while draining",
        drain_requested_at: this.drainRequestedAt,
      });
    }

    this.envVars = stripPushAndAdminTokens(this.envVars);
    if (typeof this.ctx.container?.start === "function") {
      await (this.ctx.container as { start(opts?: Record<string, unknown>): Promise<void> }).start({ env: this.envVars, enableInternet: true });
    }
    if (typeof this.ctx.storage?.setAlarm === "function") {
      await this.ctx.storage.setAlarm(Date.now() + KEEPALIVE_INTERVAL_MS);
    }

    return jsonResponse(200, {
      ok: true,
      state: "running",
      draining: false,
      ...this.metadata(),
    });
  }

  private async handleRunOnce(req: Request): Promise<Response> {
    if (this.draining) {
      return jsonResponse(409, {
        error: "container_draining",
        detail: "cannot run item while container is draining",
        drain_requested_at: this.drainRequestedAt,
      });
    }

    let payload: Record<string, unknown> = {};
    try {
      const raw = await req.json();
      if (typeof raw === "object" && raw !== null && !Array.isArray(raw)) {
        payload = raw as Record<string, unknown>;
      }
    } catch {
      return jsonResponse(400, { error: "bad_request", detail: "invalid JSON body" });
    }

    const msgId = payload.msg_id;
    if (typeof msgId !== "number" || !Number.isInteger(msgId) || msgId <= 0) {
      return jsonResponse(400, { error: "bad_request", detail: "msg_id must be a positive integer" });
    }

    const queue = typeof payload.queue === "string" && payload.queue.trim() ? payload.queue.trim() : undefined;
    if (queue !== undefined && !isSafeQueueName(queue)) {
      return jsonResponse(400, { error: "bad_request", detail: "invalid queue name" });
    }

    const built = buildContainerEnv(await resolveSecretsStoreEnv(this.env), this.ctx.id.toString(), {
      mode: "once",
      msgId,
      queue,
    });
    if (!built.ok) {
      return jsonResponse(503, {
        error: "worker_misconfigured",
        missing: built.missing,
      });
    }
    this.envVars = built.envVars;

    if (this.activeMsgId === msgId && this.ctx.container?.running) {
      return jsonResponse(200, {
        ok: true,
        state: "running",
        already_running: true,
        ...this.metadata(),
      });
    }

    this.activeMsgId = msgId;
    if (this.ctx.storage) {
      await this.ctx.storage.put("msg_id", msgId);
      await this.ctx.storage.put("mode", "once");
    }

    this.envVars = stripPushAndAdminTokens(this.envVars);
    if (typeof this.ctx.container?.start === "function") {
      await (this.ctx.container as { start(opts?: Record<string, unknown>): Promise<void> }).start({ env: this.envVars, enableInternet: true });
    }
    if (typeof this.ctx.storage?.setAlarm === "function") {
      await this.ctx.storage.setAlarm(Date.now() + KEEPALIVE_INTERVAL_MS);
    }
    this.monitorAndTeardown();

    return jsonResponse(202, {
      ok: true,
      state: "dispatched",
      ...this.metadata(),
    });
  }

  private handleStatus(): Response {
    return jsonResponse(200, {
      ok: !this.draining,
      state: this.draining ? "draining" : this.activeMsgId !== null ? "running" : "ready",
      draining: this.draining,
      drain_requested_at: this.drainRequestedAt,
      last_error: this.lastError,
      ...this.metadata(),
    });
  }

  async alarm(): Promise<void> {
    if (!this.ctx.container?.running || this.draining) {
      return;
    }
    try {
      const port = this.ctx.container.getTcpPort?.(this.defaultPort);
      if (port) {
        await port.fetch(new Request(`http://container:${this.defaultPort}/healthz`));
      }
    } catch {
      // ignore transient probe errors; monitorAndTeardown owns exit cleanup
    }
    if (this.ctx.container?.running && !this.draining && typeof this.ctx.storage?.setAlarm === "function") {
      await this.ctx.storage.setAlarm(Date.now() + KEEPALIVE_INTERVAL_MS);
    }
  }

  async fetch(req: Request): Promise<Response> {
    const built = buildContainerEnv(await resolveSecretsStoreEnv(this.env), this.ctx.id.toString());
    if (!built.ok) {
      return jsonResponse(503, {
        error: "worker_misconfigured",
        missing: built.missing,
      });
    }
    if (!this.envVars.LUNG_WORKER_MODE) {
      this.envVars = built.envVars;
    }

    const url = new URL(req.url);
    switch (url.pathname) {
      case "/healthz":
      case "/health":
        if (req.method !== "GET") {
          return jsonResponse(405, { error: "method_not_allowed" });
        }
        return this.handleHealth();
      case "/status":
        if (req.method !== "GET") {
          return jsonResponse(405, { error: "method_not_allowed" });
        }
        return this.handleStatus();
      case "/drain":
        if (req.method !== "POST") {
          return jsonResponse(405, { error: "method_not_allowed" });
        }
        return this.handleDrain();
      case "/wake":
        if (req.method !== "POST") {
          return jsonResponse(405, { error: "method_not_allowed" });
        }
        return this.handleWake();
      case "/run":
        if (req.method !== "POST") {
          return jsonResponse(405, { error: "method_not_allowed" });
        }
        return this.handleRunOnce(req);
      case "/teardown":
        if (req.method !== "POST") {
          return jsonResponse(405, { error: "method_not_allowed" });
        }
        await this.teardown();
        return jsonResponse(200, { ok: true, state: "torndown" });
      default:
        return jsonResponse(404, { error: "not_found", path: url.pathname });
    }
  }
}

function isItemReady(row: unknown, nowMs: number): row is PgmqRow {
  if (typeof row !== "object" || row === null || Array.isArray(row)) return false;
  const r = row as Record<string, unknown>;
  if (typeof r.msg_id !== "number" || !Number.isInteger(r.msg_id) || r.msg_id <= 0) {
    return false;
  }
  if (typeof r.vt === "string" && r.vt.trim().length > 0) {
    const vtMs = Date.parse(r.vt);
    if (!Number.isFinite(vtMs) || vtMs > nowMs) {
      return false;
    }
  }
  if (typeof r.read_ct === "number" && typeof r.message === "object" && r.message !== null && !Array.isArray(r.message)) {
    const retries = (r.message as Record<string, unknown>).retries;
    // Allow one reap pass (read_ct == retries + 1) so scale-to-zero containers still boot once to reap exhausted leases and wake steward.
    if (typeof retries === "number" && Number.isInteger(retries) && r.read_ct > retries + 1) {
      return false;
    }
  }
  return true;
}

export async function dispatchReadyItems(env: WorkerEnv, deps: WorkerDeps = {}): Promise<DispatchResult> {
  const queue = (env.LUNG_QUEUE ?? "pool").trim() || "pool";
  const maxInstances = parseMaxInstances(env.LUNG_MAX_INSTANCES);

  if (!isSafeQueueName(queue)) {
    return {
      ok: false,
      status: 400,
      queue,
      ready: 0,
      dispatched: 0,
      running_containers: 0,
      max_instances: maxInstances,
      items: [],
      error: "bad_request",
      detail: "invalid queue name",
    };
  }

  const supabaseUrl = (env.LUNG_SUPABASE_URL ?? env.SUPABASE_URL ?? "").trim().replace(/\/+$/, "");
  const supabaseKey = (
    env.LUNG_SUPABASE_KEY ??
    env.LUNG_SUPABASE_SERVICE_ROLE_KEY ??
    env.SUPABASE_SERVICE_ROLE_KEY ??
    ""
  ).trim();
  const missing: string[] = [];
  if (!supabaseUrl) missing.push("LUNG_SUPABASE_URL");
  if (!supabaseKey) missing.push("LUNG_SUPABASE_KEY");
  if (!env.LUNG_WORKER) missing.push("LUNG_WORKER");

  if (missing.length > 0) {
    return {
      ok: false,
      status: 503,
      queue,
      ready: 0,
      dispatched: 0,
      running_containers: 0,
      max_instances: maxInstances,
      items: [],
      error: "worker_misconfigured",
      missing,
    };
  }

  const nowMs = (deps.now ?? Date.now)();
  const nowIso = new Date(nowMs).toISOString();
  const fetcher = deps.fetch ?? globalThis.fetch;
  const queryUrl =
    `${supabaseUrl}/rest/v1/q_${encodeURIComponent(queue)}` +
    `?select=msg_id,read_ct,enqueued_at,vt,message` +
    `&vt=lte.${encodeURIComponent(nowIso)}` +
    `&order=msg_id.asc&limit=${maxInstances}`;

  let upstream: Response;
  try {
    upstream = await fetcher(queryUrl, {
      method: "GET",
      headers: {
        "accept": "application/json",
        "accept-profile": "pgmq",
        "apikey": supabaseKey,
        "authorization": `Bearer ${supabaseKey}`,
      },
    });
  } catch (err: unknown) {
    const msg = err instanceof Error ? err.message : String(err);
    return {
      ok: false,
      status: 502,
      queue,
      ready: 0,
      dispatched: 0,
      running_containers: 0,
      max_instances: maxInstances,
      items: [],
      error: "upstream_unreachable",
      detail: msg,
    };
  }

  if (upstream.status === 406) {
    try {
      upstream = await fetcher(`${supabaseUrl}/rest/v1/rpc/lung_ready_queue`, {
        method: "POST",
        headers: {
          "accept": "application/json",
          "content-type": "application/json",
          "apikey": supabaseKey,
          "authorization": `Bearer ${supabaseKey}`,
        },
        body: JSON.stringify({ p_queue: queue, p_limit: maxInstances }),
      });
    } catch (err: unknown) {
      const msg = err instanceof Error ? err.message : String(err);
      return {
        ok: false,
        status: 502,
        queue,
        ready: 0,
        dispatched: 0,
        running_containers: 0,
        max_instances: maxInstances,
        items: [],
        error: "upstream_unreachable",
        detail: msg,
      };
    }
  }

  if (!upstream.ok) {
    return {
      ok: false,
      status: 502,
      queue,
      ready: 0,
      dispatched: 0,
      running_containers: 0,
      max_instances: maxInstances,
      items: [],
      error: "upstream_error",
      upstream_status: upstream.status,
    };
  }

  let rows: unknown;
  try {
    const rawBody = (await upstream.json()) as unknown;
    rows = Array.isArray(rawBody)
      ? rawBody
      : (rawBody && typeof rawBody === "object" && Array.isArray((rawBody as { ready?: unknown }).ready)
          ? (rawBody as { ready: unknown[] }).ready
          : rawBody);
  } catch {
    return {
      ok: false,
      status: 502,
      queue,
      ready: 0,
      dispatched: 0,
      running_containers: 0,
      max_instances: maxInstances,
      items: [],
      error: "upstream_invalid_response",
      detail: "pgmq query response is not valid JSON",
    };
  }

  if (!Array.isArray(rows)) {
    return {
      ok: false,
      status: 502,
      queue,
      ready: 0,
      dispatched: 0,
      running_containers: 0,
      max_instances: maxInstances,
      items: [],
      error: "upstream_invalid_response",
      detail: "pgmq query response must be an array",
    };
  }

  const readyItems = rows.filter((row): row is PgmqRow => isItemReady(row, nowMs));
  if (readyItems.length === 0) {
    return {
      ok: true,
      status: 200,
      queue,
      ready: 0,
      dispatched: 0,
      running_containers: 0,
      max_instances: maxInstances,
      items: [],
    };
  }

  const batch = readyItems.slice(0, maxInstances);
  const namespace = env.LUNG_WORKER!;
  const items = await Promise.all(
    batch.map(async (item): Promise<DispatchItemResult> => {
      const containerName = itemContainerName(queue, item.msg_id);
      try {
        const id = namespace.idFromName(containerName);
        const stub = namespace.get(id);
        const res = await stub.fetch(
          new Request("https://worker.internal/run", {
            method: "POST",
            headers: { "content-type": "application/json" },
            body: JSON.stringify({ msg_id: item.msg_id, queue, mode: "once" }),
          }),
        );
        let body: Record<string, unknown> = {};
        try {
          const parsed = await res.json();
          if (typeof parsed === "object" && parsed !== null && !Array.isArray(parsed)) {
            body = parsed as Record<string, unknown>;
          }
        } catch {
          body = {};
        }
        return {
          msg_id: item.msg_id,
          container_name: containerName,
          ok: res.ok,
          status: res.status,
          state: typeof body.state === "string" ? body.state : undefined,
          error: typeof body.error === "string" ? body.error : undefined,
        };
      } catch (err: unknown) {
        return {
          msg_id: item.msg_id,
          container_name: containerName,
          ok: false,
          status: 500,
          error: err instanceof Error ? err.message : String(err),
        };
      }
    }),
  );

  const dispatched = items.filter((it) => it.ok).length;
  return {
    ok: dispatched > 0 || items.length === 0,
    status: 200,
    queue,
    ready: readyItems.length,
    dispatched,
    running_containers: dispatched,
    max_instances: maxInstances,
    items,
  };
}

function authenticateControlRequest(req: Request, env: WorkerEnv): Response | null {
  const expected = (env.LUNG_WORKER_AUTH_TOKEN ?? "").trim();
  if (!expected) return null;

  const authHeader = req.headers.get("authorization") ?? "";
  const match = /^Bearer\s+(.+)$/i.exec(authHeader.trim());
  if (!match || !match[1]) {
    return jsonResponse(
      401,
      { error: "unauthorized", detail: "missing or malformed Bearer token" },
      { "www-authenticate": "Bearer" },
    );
  }
  if (!constantTimeEqual(match[1].trim(), expected)) {
    return jsonResponse(
      401,
      { error: "unauthorized", detail: "invalid Bearer token" },
      { "www-authenticate": "Bearer" },
    );
  }
  return null;
}

export async function handleWorkerRequest(req: Request, env: WorkerEnv, deps: WorkerDeps = {}): Promise<Response> {
  const url = new URL(req.url);

  if (url.pathname === "/healthz" || url.pathname === "/health") {
    if (req.method !== "GET") {
      return jsonResponse(405, { error: "method_not_allowed" });
    }
    return jsonResponse(200, {
      ok: true,
      service: "lung-worker",
      image_tag: (env.LUNG_IMAGE_TAG ?? "").trim(),
      image_digest: resolveImageDigest(env),
      lung_commit: resolveLungCommit(env),
      max_instances: parseMaxInstances(env.LUNG_MAX_INSTANCES),
    });
  }

  if (url.pathname === "/v1/dispatch") {
    if (req.method !== "POST") {
      return jsonResponse(405, { error: "method_not_allowed" });
    }
    const authErr = authenticateControlRequest(req, env);
    if (authErr) return authErr;
    const result = await dispatchReadyItems(env, deps);
    return jsonResponse(result.status, result);
  }

  const segments = url.pathname.split("/").filter((s) => s.length > 0);
  if (segments.length === 4 && segments[0] === "v1" && segments[1] === "workers") {
    const authErr = authenticateControlRequest(req, env);
    if (authErr) return authErr;

    const workerId = segments[2];
    const action = segments[3];
    if (!isSafeIdent(workerId)) {
      return jsonResponse(400, { error: "bad_request", detail: "invalid worker id" });
    }
    if (action !== "healthz" && action !== "status" && action !== "drain" && action !== "wake" && action !== "teardown") {
      return jsonResponse(404, { error: "not_found", path: url.pathname });
    }

    if (!env.LUNG_WORKER) {
      return jsonResponse(503, {
        error: "worker_misconfigured",
        detail: "missing LUNG_WORKER Durable Object binding",
      });
    }

    const id = env.LUNG_WORKER.idFromName(workerId);
    const stub = env.LUNG_WORKER.get(id);
    const targetUrl = new URL(req.url);
    targetUrl.pathname = `/${action}`;
    return stub.fetch(new Request(targetUrl.toString(), { method: req.method, headers: req.headers }));
  }

  return jsonResponse(404, { error: "not_found", path: url.pathname });
}


/**
 * Resolve optional Cloudflare Secrets Store bindings (`.get()`) and split Postgres vars
 * without breaking non-enumerable Cloudflare `env` Proxy getters.
 */
export async function resolveSecretsStoreEnv(raw: WorkerEnv): Promise<WorkerEnv> {
  const overrides: Record<string, unknown> = {};
  if (!raw.LUNG_BROKER_TOKEN && raw.BROKER_BEARER_TOKEN) {
    overrides.LUNG_BROKER_TOKEN = typeof raw.BROKER_BEARER_TOKEN === "string"
      ? raw.BROKER_BEARER_TOKEN
      : await raw.BROKER_BEARER_TOKEN.get();
  }
  if (!raw.LUNG_SUPABASE_KEY && raw.SUPABASE_SECRET_KEY) {
    overrides.LUNG_SUPABASE_KEY = raw.SUPABASE_SECRET_KEY;
  }
  if (!raw.LUNG_POSTGRES_URL && raw.SUPABASE_DB_PASSWORD && raw.LUNG_POSTGRES_HOST) {
    const pw = typeof raw.SUPABASE_DB_PASSWORD === "string"
      ? raw.SUPABASE_DB_PASSWORD
      : await raw.SUPABASE_DB_PASSWORD.get();
    const user = (raw.LUNG_POSTGRES_USER ?? "postgres").trim() || "postgres";
    const port = (raw.LUNG_POSTGRES_PORT ?? "5432").trim() || "5432";
    const db = (raw.LUNG_POSTGRES_DB ?? "postgres").trim() || "postgres";
    overrides.LUNG_POSTGRES_URL = `postgresql://${user}:${encodeURIComponent(pw)}@${raw.LUNG_POSTGRES_HOST.trim()}:${port}/${db}?sslmode=require`;
  }
  if (Object.keys(overrides).length === 0) return raw;
  return new Proxy(raw, {
    get(target, prop, receiver) {
      if (typeof prop === "string" && prop in overrides) return overrides[prop];
      return Reflect.get(target, prop, receiver);
    },
  });
}


/**
 * External 1-minute keepalive for in-flight containers (`vt > now()`).
 * Hits each active Durable Object externally at `/healthz` (which forwards to container:8080/healthz),
 * resetting Cloudflare Containers' 15-minute idle-inactivity timer without ever waking idle containers.
 */
export async function keepaliveInFlightContainers(env: WorkerEnv, deps: WorkerDeps = {}): Promise<number> {
  const queue = (env.LUNG_QUEUE ?? "pool").trim() || "pool";
  if (!isSafeQueueName(queue) || !env.LUNG_WORKER) return 0;
  const supabaseUrl = (env.LUNG_SUPABASE_URL ?? env.SUPABASE_URL ?? "").trim().replace(/\/+$/, "");
  const supabaseKey = (
    env.LUNG_SUPABASE_KEY ??
    env.LUNG_SUPABASE_SERVICE_ROLE_KEY ??
    env.SUPABASE_SERVICE_ROLE_KEY ??
    ""
  ).trim();
  if (!supabaseUrl || !supabaseKey) return 0;
  const maxInstances = parseMaxInstances(env.LUNG_MAX_INSTANCES);
  const nowIso = new Date((deps.now ?? Date.now)()).toISOString();
  const fetcher = deps.fetch ?? globalThis.fetch;
  const url =
    `${supabaseUrl}/rest/v1/q_${encodeURIComponent(queue)}` +
    `?select=msg_id&vt=gt.${encodeURIComponent(nowIso)}&order=msg_id.asc&limit=${maxInstances}`;
  try {
    const res = await fetcher(url, {
      method: "GET",
      headers: {
        apikey: supabaseKey,
        Authorization: `Bearer ${supabaseKey}`,
        "Accept-Profile": "pgmq",
        Accept: "application/json",
      },
    });
    if (!res.ok) return 0;
    const rows = (await res.json()) as Array<{ msg_id?: number }>;
    if (!Array.isArray(rows) || rows.length === 0) return 0;
    let pinged = 0;
    await Promise.all(
      rows.map(async (r) => {
        if (typeof r.msg_id !== "number" || !Number.isInteger(r.msg_id) || r.msg_id <= 0) return;
        const name = itemContainerName(queue, r.msg_id);
        const stub = env.LUNG_WORKER!.get(env.LUNG_WORKER!.idFromName(name));
        await stub.fetch(new Request("https://worker.internal/healthz", { method: "GET" })).catch(() => undefined);
        pinged += 1;
      }),
    );
    return pinged;
  } catch {
    return 0;
  }
}

export default {
  async fetch(req: Request, env: WorkerEnv): Promise<Response> {
    const resolved = await resolveSecretsStoreEnv(env);
    return handleWorkerRequest(req, resolved);
  },
  async scheduled(_event: ScheduledEventLike, env: WorkerEnv, ctx?: ExecutionContextLike): Promise<void> {
    const run = resolveSecretsStoreEnv(env).then(async (resolved) => {
      await Promise.all([dispatchReadyItems(resolved), keepaliveInFlightContainers(resolved)]);
    });
    if (ctx && typeof ctx.waitUntil === "function") {
      ctx.waitUntil(run);
    } else {
      await run;
    }
  },
};
