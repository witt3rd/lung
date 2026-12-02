import assert from "node:assert/strict";
import test from "node:test";
import {
  LungWorkerContainer,
  buildContainerEnv,
  handleWorkerRequest,
  type DurableObjectStateLike,
  type WorkerEnv,
} from "../src/index.ts";

function makeEnv(overrides: Partial<WorkerEnv> = {}): WorkerEnv {
  return {
    LUNG_WORKER_MODE: "serve",
    LUNG_QUEUE: "pool",
    LUNG_POOL_LEASE: "120",
    LUNG_POOL_BEAT: "30",
    LUNG_POLL_INTERVAL_S: "20",
    LUNG_IMAGE_TAG: "v0.1.0",
    LUNG_POSTGRES_URL: "postgres://user:pass@db.example:5432/lung?sslmode=require",
    LUNG_BROKER_URL: "https://broker.example",
    LUNG_BROKER_TOKEN: "broker-token-123",
    ...overrides,
  };
}

function makeDoState(options: {
  id?: string;
  healthStatus?: number;
  healthBody?: unknown;
  healthThrows?: Error;
} = {}) {
  const storageMap = new Map<string, unknown>();
  const signals: number[] = [];
  let starts = 0;

  const state: DurableObjectStateLike = {
    id: { toString: () => options.id ?? "worker-do-1" },
    storage: {
      async get<T = unknown>(key: string) {
        return storageMap.get(key) as T | undefined;
      },
      async put<T = unknown>(key: string, value: T) {
        storageMap.set(key, value);
      },
    },
    container: {
      running: true,
      async start() {
        starts += 1;
      },
      async signal(sig: number) {
        signals.push(sig);
      },
      getTcpPort() {
        return {
          async fetch() {
            if (options.healthThrows) {
              throw options.healthThrows;
            }
            const status = options.healthStatus ?? 200;
            const body = options.healthBody ?? { ok: true, draining: false, image_tag: "v0.1.0" };
            return new Response(JSON.stringify(body), {
              status,
              headers: { "content-type": "application/json" },
            });
          },
        };
      },
    },
  };

  return {
    state,
    storageMap,
    signals,
    getStarts: () => starts,
  };
}

test("buildContainerEnv fails closed when required boot variables are missing and never leaks on success", () => {
  const missingPg = buildContainerEnv(makeEnv({ LUNG_POSTGRES_URL: undefined, DATABASE_URL: undefined }), "h1");
  assert.equal(missingPg.ok, false);
  if (!missingPg.ok) {
    assert.deepEqual(missingPg.missing, ["LUNG_POSTGRES_URL"]);
  }

  const missingAll = buildContainerEnv({}, "h1");
  assert.equal(missingAll.ok, false);
  if (!missingAll.ok) {
    assert.deepEqual(missingAll.missing, ["LUNG_POSTGRES_URL", "LUNG_BROKER_URL", "LUNG_BROKER_TOKEN"]);
  }

  const ok = buildContainerEnv(makeEnv(), "h1");
  assert.equal(ok.ok, true);
  if (ok.ok) {
    assert.equal(ok.envVars.LUNG_HOST, "h1");
    assert.equal(ok.envVars.LUNG_QUEUE, "pool");
    assert.equal(ok.envVars.LUNG_IMAGE_TAG, "v0.1.0");
  }
});

test("LungWorkerContainer fails closed with 503 when boot secrets are missing", async () => {
  const { state } = makeDoState();
  const container = new LungWorkerContainer(state, makeEnv({ LUNG_BROKER_TOKEN: "" }));
  const res = await container.fetch(new Request("https://worker.example/healthz"));
  assert.equal(res.status, 503);
  const json = await res.json();
  assert.equal(json.error, "worker_misconfigured");
  assert.deepEqual(json.missing, ["LUNG_BROKER_TOKEN"]);
});

test("LungWorkerContainer healthz proxies container port 8080 and returns 503 when upstream unhealthy", async () => {
  const { state } = makeDoState({
    healthStatus: 200,
    healthBody: { ok: true, draining: false, image_tag: "v0.1.0" },
  });
  const container = new LungWorkerContainer(state, makeEnv());
  assert.equal(container.defaultPort, 8080);

  const healthyRes = await container.fetch(new Request("https://worker.example/healthz"));
  assert.equal(healthyRes.status, 200);
  const healthyJson = await healthyRes.json();
  assert.equal(healthyJson.ok, true);
  assert.equal(healthyJson.state, "healthy");
  assert.equal(healthyJson.image_tag, "v0.1.0");

  const { state: unhealthyState } = makeDoState({
    healthStatus: 503,
    healthBody: { ok: false, draining: true },
  });
  const unhealthyContainer = new LungWorkerContainer(unhealthyState, makeEnv());
  const unhealthyRes = await unhealthyContainer.fetch(new Request("https://worker.example/healthz"));
  assert.equal(unhealthyRes.status, 503);
  const unhealthyJson = await unhealthyRes.json();
  assert.equal(unhealthyJson.ok, false);
  assert.equal(unhealthyJson.state, "unhealthy");
});

test("LungWorkerContainer POST /drain sends SIGTERM, persists draining state, and blocks wake/healthz", async () => {
  const fixedNow = Date.UTC(2026, 10, 23, 15, 30, 0);
  const { state, storageMap, signals } = makeDoState();
  const container = new LungWorkerContainer(state, makeEnv(), { now: () => fixedNow });

  const drainRes = await container.fetch(new Request("https://worker.example/drain", { method: "POST" }));
  assert.equal(drainRes.status, 200);
  const drainJson = await drainRes.json();
  assert.equal(drainJson.ok, true);
  assert.equal(drainJson.draining, true);
  assert.equal(drainJson.signaled, true);
  assert.equal(drainJson.drain_requested_at, "2026-11-23T15:30:00.000Z");

  assert.deepEqual(signals, [15]);
  assert.equal(storageMap.get("draining"), true);
  assert.equal(storageMap.get("drain_requested_at"), "2026-11-23T15:30:00.000Z");

  const healthAfterDrain = await container.fetch(new Request("https://worker.example/healthz"));
  assert.equal(healthAfterDrain.status, 503);
  const healthJson = await healthAfterDrain.json();
  assert.equal(healthJson.state, "draining");

  const wakeAfterDrain = await container.fetch(new Request("https://worker.example/wake", { method: "POST" }));
  assert.equal(wakeAfterDrain.status, 409);

  container.onStart();
  const statusAfterStart = await container.fetch(new Request("https://worker.example/status"));
  assert.equal(statusAfterStart.status, 200);
  const statusJson = await statusAfterStart.json();
  assert.equal(statusJson.draining, false);
  assert.equal(statusJson.state, "ready");
});

test("handleWorkerRequest routes /healthz, validates worker ids, enforces optional auth, and dispatches to LUNG_WORKER DO", async () => {
  const { state, getStarts } = makeDoState({ id: "pool-0" });
  const env = makeEnv({
    LUNG_WORKER_AUTH_TOKEN: "ctrl-secret",
    LUNG_WORKER: {
      idFromName(name: string) {
        return { toString: () => name };
      },
      get() {
        const container = new LungWorkerContainer(state, makeEnv());
        return {
          fetch: (req: Request) => container.fetch(req),
        };
      },
    },
  });

  const topHealth = await handleWorkerRequest(new Request("https://worker.example/healthz"), env);
  assert.equal(topHealth.status, 200);
  const topJson = await topHealth.json();
  assert.equal(topJson.ok, true);
  assert.equal(topJson.service, "lung-worker");

  const unauth = await handleWorkerRequest(
    new Request("https://worker.example/v1/workers/pool-0/wake", { method: "POST" }),
    env,
  );
  assert.equal(unauth.status, 401);

  const badId = await handleWorkerRequest(
    new Request("https://worker.example/v1/workers/..bad/status", {
      headers: { authorization: "Bearer ctrl-secret" },
    }),
    env,
  );
  assert.equal(badId.status, 400);

  const wake = await handleWorkerRequest(
    new Request("https://worker.example/v1/workers/pool-0/wake", {
      method: "POST",
      headers: { authorization: "Bearer ctrl-secret" },
    }),
    env,
  );
  assert.equal(wake.status, 200);
  const wakeJson = await wake.json();
  assert.equal(wakeJson.state, "running");
  assert.equal(getStarts(), 1);
});
