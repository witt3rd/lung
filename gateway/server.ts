import http from "node:http";
import { execFile } from "node:child_process";
import { promisify } from "node:util";

const execFileAsync = promisify(execFile);

export interface GatewayConfig {
  host: string;
  port: number;
  lungQueueBin: string;
  defaultTenant: string;
  allowedOriginPrefix: string;
}

export function configFromEnv(argv: string[] = process.argv.slice(2)): GatewayConfig {
  let port = Number(process.env.LUNG_GATEWAY_PORT ?? "8787");
  for (let i = 0; i < argv.length; i++) {
    if (argv[i] === "--port" && argv[i + 1]) {
      port = Number(argv[i + 1]);
      i++;
    }
  }
  return {
    host: process.env.LUNG_GATEWAY_HOST ?? "127.0.0.1",
    port: Number.isFinite(port) && port >= 0 ? port : 8787,
    lungQueueBin: process.env.LUNG_QUEUE_BIN ?? ".lake/build/bin/lung-queue",
    defaultTenant: process.env.LUNG_GATEWAY_TENANT ?? "default",
    allowedOriginPrefix: process.env.LUNG_GATEWAY_CORS_ORIGIN ?? "http://localhost",
  };
}

interface CmdResult {
  ok: boolean;
  code: number;
  json?: unknown;
  error?: string;
}

async function runLungQueue(bin: string, args: string[], parseJson = true): Promise<CmdResult> {
  try {
    const { stdout } = await execFileAsync(bin, args, { maxBuffer: 16 * 1024 * 1024 });
    return { ok: true, code: 0, json: parseJson ? JSON.parse(stdout) : stdout };
  } catch (err: unknown) {
    const e = err as { code?: number | string; stderr?: string; message?: string };
    const exitCode = typeof e.code === "number" ? e.code : 1;
    const msg = (e.stderr && e.stderr.trim()) || e.message || "lung-queue failed";
    return { ok: false, code: exitCode, error: msg };
  }
}

function corsHeaders(req: http.IncomingMessage, cfg: GatewayConfig): Record<string, string> {
  const origin = req.headers.origin ?? "";
  const isLocalOrigin =
    origin.startsWith("http://localhost:") ||
    origin === "http://localhost" ||
    origin.startsWith("http://127.0.0.1:") ||
    origin === "http://127.0.0.1" ||
    origin.startsWith(cfg.allowedOriginPrefix);
  return {
    "Access-Control-Allow-Origin": isLocalOrigin ? origin : cfg.allowedOriginPrefix,
    "Access-Control-Allow-Methods": "GET, OPTIONS",
    "Access-Control-Allow-Headers": "Content-Type, Authorization",
    "Vary": "Origin",
    "Content-Type": "application/json; charset=utf-8",
  };
}

function sendJson(res: http.ServerResponse, status: number, headers: Record<string, string>, body: unknown): void {
  res.writeHead(status, headers);
  res.end(JSON.stringify(body));
}

function failClosed(res: http.ServerResponse, headers: Record<string, string>, view: string, r: CmdResult): void {
  const status = r.code === 2 ? 400 : 503;
  sendJson(res, status, headers, {
    error: r.code === 2 ? "bad_request" : "store_unreachable",
    view,
    exit_code: r.code,
    detail: r.error ?? "unavailable",
  });
}

export function createGatewayServer(cfg: GatewayConfig): http.Server {
  return http.createServer(async (req, res) => {
    const headers = corsHeaders(req, cfg);
    if (req.method === "OPTIONS") {
      res.writeHead(204, headers);
      res.end();
      return;
    }
    if (req.method !== "GET") {
      sendJson(res, 405, headers, { error: "method_not_allowed" });
      return;
    }

    const url = new URL(req.url ?? "/", `http://${cfg.host}:${cfg.port}`);
    const tenant = url.searchParams.get("tenant") || cfg.defaultTenant;
    const project = url.searchParams.get("project");
    const nowMs = Date.now();

    if (url.pathname === "/healthz") {
      const r = await runLungQueue(cfg.lungQueueBin, ["ping"], false);
      if (!r.ok) {
        sendJson(res, 503, headers, { ok: false, status: "unreachable", exit_code: r.code, detail: r.error });
        return;
      }
      sendJson(res, 200, headers, { ok: true, status: "ok", as_of_ms: nowMs });
      return;
    }

    if (url.pathname === "/v1/views/fleet.v1") {
      const r = await runLungQueue(cfg.lungQueueBin, ["fleet-view", tenant]);
      if (!r.ok) return failClosed(res, headers, "fleet.v1", r);
      const raw = r.json as Record<string, unknown>;
      return sendJson(res, 200, headers, {
        view: "fleet.v1",
        tenant: (raw.tenant as string) ?? tenant,
        project: project ?? null,
        as_of_ms: nowMs,
        freshness: "live",
        data: raw,
      });
    }

    if (url.pathname === "/v1/views/register.v1") {
      const r = await runLungQueue(cfg.lungQueueBin, ["register", "--json"]);
      if (!r.ok) return failClosed(res, headers, "register.v1", r);
      const env = r.json as Record<string, unknown>;
      return sendJson(res, 200, headers, {
        ...env,
        view: "register.v1",
        tenant: env.tenant ?? tenant,
        project: env.project ?? project ?? null,
        as_of_ms: env.as_of_ms ?? nowMs,
        freshness: env.freshness ?? "live",
      });
    }

    if (url.pathname === "/v1/views/decisions.v1") {
      const r = await runLungQueue(cfg.lungQueueBin, ["register", "--json"]);
      if (!r.ok) return failClosed(res, headers, "decisions.v1", r);
      const env = r.json as { data?: { open_asks?: unknown[] }; tenant?: string | null; project?: string | null; as_of_ms?: number | null; freshness?: string };
      return sendJson(res, 200, headers, {
        view: "decisions.v1",
        tenant: env.tenant ?? tenant,
        project: env.project ?? project ?? null,
        as_of_ms: env.as_of_ms ?? nowMs,
        freshness: env.freshness ?? "live",
        data: { open_asks: env.data?.open_asks ?? [] },
      });
    }

    if (url.pathname === "/v1/views/providers.v1") {
      const args = project ? ["providers", project] : ["providers"];
      const r = await runLungQueue(cfg.lungQueueBin, args);
      if (!r.ok) return failClosed(res, headers, "providers.v1", r);
      return sendJson(res, 200, headers, r.json);
    }

    sendJson(res, 404, headers, { error: "not_found", path: url.pathname });
  });
}

if (import.meta.url === `file://${process.argv[1]}`) {
  const cfg = configFromEnv();
  const srv = createGatewayServer(cfg);
  srv.listen(cfg.port, cfg.host, () => {
    const addr = srv.address();
    const boundPort = typeof addr === "object" && addr ? addr.port : cfg.port;
    console.log(`PORT ${boundPort}`);
  });
}
