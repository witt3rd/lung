/**
 * Generic Lung Worker Container entrypoint (Cloud Factory S3).
 *
 * Implements the `LungWorkerContainer` Durable Object / Cloudflare Container class
 * referenced by `cloud/worker/wrangler.jsonc` (`main = "src/index.ts"`), plus the
 * top-level Worker fetch router for health, status, wake, and graceful drain.
 *
 * Security & config invariants:
 * - Zero project, host, repo, or secret literals.
 * - Fails closed (503) if required boot secrets (`LUNG_POSTGRES_URL` / `DATABASE_URL`,
 *   `LUNG_BROKER_URL`, `LUNG_BROKER_TOKEN`) or the `LUNG_WORKER` binding are absent.
 * - Never echoes secrets in HTTP responses or logs.
 */

export interface TcpPortLike {
  fetch(req: Request): Promise<Response>;
}

export interface ContainerControlLike {
  running?: boolean;
  start?: () => Promise<void> | void;
  signal?: (sig: number) => Promise<void> | void;
  getTcpPort?: (port: number) => TcpPortLike;
}

export interface DurableObjectIdLike {
  toString(): string;
}

export interface DurableObjectStorageLike {
  get<T = unknown>(key: string): Promise<T | undefined>;
  put<T = unknown>(key: string, value: T): Promise<void>;
}

export interface DurableObjectStateLike {
  id: DurableObjectIdLike;
  storage?: DurableObjectStorageLike;
  container?: ContainerControlLike;
  blockConcurrencyWhile?: <T>(fn: () => Promise<T>) => Promise<T>;
}

export interface FetcherLike {
  fetch(req: Request): Promise<Response>;
}

export interface DurableObjectNamespaceLike {
  idFromName(name: string): DurableObjectIdLike;
  get(id: DurableObjectIdLike): FetcherLike;
}

export interface WorkerEnv {
  LUNG_WORKER?: DurableObjectNamespaceLike;
  LUNG_WORKER_MODE?: string;
  LUNG_QUEUE?: string;
  LUNG_POOL_LEASE?: string;
  LUNG_POOL_BEAT?: string;
  LUNG_POLL_INTERVAL_S?: string;
  LUNG_IMAGE_TAG?: string;
  LUNG_POSTGRES_URL?: string;
  DATABASE_URL?: string;
  LUNG_BROKER_URL?: string;
  LUNG_BROKER_TOKEN?: string;
  LUNG_WORKER_AUTH_TOKEN?: string;
}

export interface WorkerDeps {
  now?: () => number;
}

const DEFAULT_CONTAINER_PORT = 8080;
const DEFAULT_SLEEP_AFTER = "10m";
const SIGTERM = 15;
const SAFE_IDENT_RE = /^[A-Za-z0-9][A-Za-z0-9._:-]{0,127}$/;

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

export type ContainerEnvResult =
  | { ok: true; envVars: Record<string, string> }
  | { ok: false; missing: string[] };

export function buildContainerEnv(env: WorkerEnv, hostId: string): ContainerEnvResult {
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

  return {
    ok: true,
    envVars: {
      LUNG_POSTGRES_URL: pgUrl,
      LUNG_BROKER_URL: brokerUrl,
      LUNG_BROKER_TOKEN: brokerToken,
      LUNG_WORKER_MODE: (env.LUNG_WORKER_MODE ?? "serve").trim() || "serve",
      LUNG_QUEUE: (env.LUNG_QUEUE ?? "pool").trim() || "pool",
      LUNG_POOL_LEASE: (env.LUNG_POOL_LEASE ?? "120").trim() || "120",
      LUNG_POOL_BEAT: (env.LUNG_POOL_BEAT ?? "30").trim() || "30",
      LUNG_POLL_INTERVAL_S: (env.LUNG_POLL_INTERVAL_S ?? "20").trim() || "20",
      LUNG_IMAGE_TAG: (env.LUNG_IMAGE_TAG ?? "").trim(),
      LUNG_HOST: hostId,
    },
  };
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
    // Lifecycle hook invoked by Cloudflare Containers when the VM stops.
  }

  onError(error: unknown): void {
    this.lastError = error instanceof Error ? error.message : String(error);
  }

  private metadata(): Record<string, unknown> {
    return {
      image_tag: (this.env.LUNG_IMAGE_TAG ?? "").trim(),
      mode: (this.env.LUNG_WORKER_MODE ?? "serve").trim() || "serve",
      queue: (this.env.LUNG_QUEUE ?? "pool").trim() || "pool",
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

    if (typeof this.ctx.container?.start === "function") {
      await this.ctx.container.start();
    }

    return jsonResponse(200, {
      ok: true,
      state: "running",
      draining: false,
      ...this.metadata(),
    });
  }

  private handleStatus(): Response {
    return jsonResponse(200, {
      ok: !this.draining,
      state: this.draining ? "draining" : "ready",
      draining: this.draining,
      drain_requested_at: this.drainRequestedAt,
      last_error: this.lastError,
      ...this.metadata(),
    });
  }

  async fetch(req: Request): Promise<Response> {
    const built = buildContainerEnv(this.env, this.ctx.id.toString());
    if (!built.ok) {
      return jsonResponse(503, {
        error: "worker_misconfigured",
        missing: built.missing,
      });
    }
    this.envVars = built.envVars;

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
      default:
        return jsonResponse(404, { error: "not_found", path: url.pathname });
    }
  }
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

export async function handleWorkerRequest(req: Request, env: WorkerEnv): Promise<Response> {
  const url = new URL(req.url);

  if (url.pathname === "/healthz") {
    if (req.method !== "GET") {
      return jsonResponse(405, { error: "method_not_allowed" });
    }
    return jsonResponse(200, {
      ok: true,
      service: "lung-worker",
      image_tag: (env.LUNG_IMAGE_TAG ?? "").trim(),
    });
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
    if (action !== "healthz" && action !== "status" && action !== "drain" && action !== "wake") {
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

export default {
  async fetch(req: Request, env: WorkerEnv): Promise<Response> {
    return handleWorkerRequest(req, env);
  },
};
