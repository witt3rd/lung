import assert from "node:assert/strict";
import test from "node:test";
import workerEntry, {
  LungWorkerContainer,
  STRIPPED_CONTAINER_ENV_KEYS,
  buildContainerEnv,
  dispatchReadyItems,
  handleWorkerRequest,
  itemContainerName,
  stripPushAndAdminTokens,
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
    LUNG_IMAGE_DIGEST: "sha256:deadbeef1234",
    LUNG_COMMIT: "abc1234def",
    LUNG_MAX_INSTANCES: "8",
    LUNG_POSTGRES_URL: "postgres://user:pass@db.example:5432/lung?sslmode=require",
    LUNG_BROKER_URL: "https://broker.example",
    LUNG_BROKER_TOKEN: "broker-token-123",
    LUNG_SUPABASE_URL: "https://proj.supabase.co",
    LUNG_SUPABASE_KEY: "sb-secret-key",
    ...overrides,
  };
}

function makeDoState(options: {
  id?: string;
  healthStatus?: number;
  healthBody?: unknown;
  healthThrows?: Error;
  monitorPromise?: Promise<void>;
} = {}) {
  const storageMap = new Map<string, unknown>();
  const signals: number[] = [];
  const waitUntilPromises: Promise<unknown>[] = [];
  let starts = 0;
  let destroys = 0;
  let deleteAlls = 0;
  let running = true;

  const state: DurableObjectStateLike = {
    id: { toString: () => options.id ?? "worker-do-1" },
    storage: {
      async get<T = unknown>(key: string) {
        return storageMap.get(key) as T | undefined;
      },
      async put<T = unknown>(key: string, value: T) {
        storageMap.set(key, value);
      },
      async deleteAll() {
        deleteAlls += 1;
        storageMap.clear();
      },
    },
    waitUntil(p: Promise<unknown>) {
      waitUntilPromises.push(p);
    },
    container: {
      get running() {
        return running;
      },
      async start() {
        running = true;
        starts += 1;
      },
      async signal(sig: number) {
        signals.push(sig);
      },
      async destroy() {
        running = false;
        destroys += 1;
      },
      monitor: options.monitorPromise
        ? async () => {
            await options.monitorPromise;
          }
        : undefined,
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
    waitUntilPromises,
    getStarts: () => starts,
    getDestroys: () => destroys,
    getDeleteAlls: () => deleteAlls,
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

  const ok = buildContainerEnv(
    makeEnv({
      GITHUB_TOKEN: "ghp_secret",
      GH_TOKEN: "gho_secret",
      SSH_AUTH_SOCK: "/tmp/ssh-agent.sock",
      LUNG_ADMIN_TOKEN: "admin-secret",
      LUNG_PUSH_TOKEN: "push-secret",
      LUNG_WORKER_AUTH_TOKEN: "ctrl-secret",
    }),
    "h1",
  );
  assert.equal(ok.ok, true);
  if (ok.ok) {
    assert.equal(ok.envVars.LUNG_HOST, "h1");
    assert.equal(ok.envVars.LUNG_QUEUE, "pool");
    assert.equal(ok.envVars.LUNG_IMAGE_TAG, "v0.1.0");
    assert.equal(ok.envVars.LUNG_IMAGE_DIGEST, "sha256:deadbeef1234");
    assert.equal(ok.envVars.LUNG_COMMIT, "abc1234def");
    for (const key of STRIPPED_CONTAINER_ENV_KEYS) {
      assert.equal(ok.envVars[key], undefined);
    }
  }

  const stripped = stripPushAndAdminTokens({
    LUNG_HOST: "h1",
    GITHUB_TOKEN: "ghp_secret",
    GH_TOKEN: "gho_secret",
    SSH_AUTH_SOCK: "/tmp/agent.sock",
    LUNG_ADMIN_TOKEN: "admin-secret",
    LUNG_PUSH_TOKEN: "push-secret",
    LUNG_WORKER_AUTH_TOKEN: "ctrl-secret",
    LUNG_SUPABASE_KEY: "sb-key",
    LUNG_SUPABASE_SERVICE_ROLE_KEY: "sb-sr-key",
    SUPABASE_SERVICE_ROLE_KEY: "sr-key",
    github_token: "lower-secret",
  });
  assert.deepEqual(stripped, { LUNG_HOST: "h1" });

  const withGh = buildContainerEnv(
    makeEnv({ GITHUB_APP_ID: "5862814", GITHUB_APP_INSTALLATION_ID: "184362711", GITHUB_APP_REPO: "loamis" }),
    "h1",
  );
  assert.equal(withGh.ok, true);
  if (withGh.ok) {
    assert.equal(withGh.envVars.LUNG_GITHUB_APP_ID, "5862814");
    assert.equal(withGh.envVars.LUNG_GITHUB_INSTALLATION_ID, "184362711");
    assert.equal(withGh.envVars.LUNG_GITHUB_REPO, "loamis");
  }

  const noGh = buildContainerEnv(makeEnv(), "h1");
  assert.equal(noGh.ok, true);
  if (noGh.ok) {
    assert.equal(noGh.envVars.LUNG_GITHUB_APP_ID, undefined);
    assert.equal(noGh.envVars.LUNG_GITHUB_REPO, undefined);
  }

  const once = buildContainerEnv(makeEnv(), "pool-msg-42", { mode: "once", msgId: 42 });
  assert.equal(once.ok, true);
  if (once.ok) {
    assert.equal(once.envVars.LUNG_WORKER_MODE, "once");
    assert.equal(once.envVars.LUNG_MSG_ID, "42");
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
  assert.equal(healthyJson.image_digest, "sha256:deadbeef1234");
  assert.equal(healthyJson.lung_commit, "abc1234def");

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
  assert.equal(statusJson.image_digest, "sha256:deadbeef1234");
  assert.equal(statusJson.lung_commit, "abc1234def");
});

test("LungWorkerContainer POST /run starts ephemeral once-mode container and cleanly tears down on exit", async () => {
  let resolveMonitor!: () => void;
  const monitorPromise = new Promise<void>((resolve) => {
    resolveMonitor = resolve;
  });
  const { state, storageMap, signals, waitUntilPromises, getStarts, getDestroys, getDeleteAlls } = makeDoState({
    id: "pool-msg-99",
    monitorPromise,
  });
  const container = new LungWorkerContainer(state, makeEnv());

  const runRes = await container.fetch(
    new Request("https://worker.example/run", {
      method: "POST",
      headers: { "content-type": "application/json" },
      body: JSON.stringify({ msg_id: 99, queue: "pool" }),
    }),
  );
  assert.equal(runRes.status, 202);
  const runJson = await runRes.json();
  assert.equal(runJson.ok, true);
  assert.equal(runJson.state, "dispatched");
  assert.equal(runJson.mode, "once");
  assert.equal(runJson.msg_id, 99);
  assert.equal(container.envVars.LUNG_WORKER_MODE, "once");
  assert.equal(container.envVars.LUNG_MSG_ID, "99");
  assert.equal(storageMap.get("msg_id"), 99);
  assert.equal(getStarts(), 1);
  assert.equal(waitUntilPromises.length, 1);

  resolveMonitor();
  await Promise.all(waitUntilPromises);

  assert.deepEqual(signals, [15]);
  assert.equal(getDestroys(), 1);
  assert.equal(getDeleteAlls(), 1);
  assert.equal(storageMap.size, 0);
});

test("dispatchReadyItems starts 0 containers when pgmq.q_pool is empty", async () => {
  let doGets = 0;
  let queriedUrl = "";
  let queriedProfile = "";
  const env = makeEnv({
    LUNG_WORKER: {
      idFromName(name: string) {
        return { toString: () => name };
      },
      get() {
        doGets += 1;
        throw new Error("should not be called when queue is empty");
      },
    },
  });

  const res = await dispatchReadyItems(env, {
    now: () => Date.UTC(2026, 10, 24, 12, 0, 0),
    fetch: async (input, init) => {
      queriedUrl = String(input);
      queriedProfile = new Headers(init?.headers).get("accept-profile") ?? "";
      return new Response(JSON.stringify([]), { status: 200 });
    },
  });

  assert.equal(res.ok, true);
  assert.equal(res.status, 200);
  assert.equal(res.ready, 0);
  assert.equal(res.dispatched, 0);
  assert.equal(res.running_containers, 0);
  assert.equal(doGets, 0);
  assert.equal(queriedProfile, "pgmq");
  assert.match(queriedUrl, /\/rest\/v1\/q_pool\?/);
});

test("dispatchReadyItems dispatches up to max_instances ephemeral DO containers keyed by msg_id", async () => {
  const dispatchedNames: string[] = [];
  const dispatchedModes: string[] = [];
  const containers = new Map<string, LungWorkerContainer>();
  const baseEnv = makeEnv({ LUNG_MAX_INSTANCES: "2" });

  const env: WorkerEnv = {
    ...baseEnv,
    LUNG_WORKER: {
      idFromName(name: string) {
        return { toString: () => name };
      },
      get(id) {
        const name = id.toString();
        let c = containers.get(name);
        if (!c) {
          const { state } = makeDoState({ id: name });
          c = new LungWorkerContainer(state, baseEnv);
          containers.set(name, c);
        }
        return {
          fetch: async (req: Request) => {
            const clone = req.clone();
            const body = (await clone.json()) as { mode?: string };
            dispatchedNames.push(name);
            dispatchedModes.push(body.mode ?? "");
            return c.fetch(req);
          },
        };
      },
    },
  };

  const nowMs = Date.UTC(2026, 10, 24, 12, 0, 0);
  const rows = [
    { msg_id: 101, read_ct: 0, vt: "2026-11-24T11:59:00.000Z", message: { retries: 2 } },
    // Exhausted item past its reap pass (read_ct > retries + 1) should be skipped
    { msg_id: 102, read_ct: 4, vt: "2026-11-24T11:59:00.000Z", message: { retries: 2 } },
    // Future vt should be skipped
    { msg_id: 103, read_ct: 0, vt: "2026-11-24T12:05:00.000Z", message: { retries: 2 } },
    { msg_id: 104, read_ct: 1, vt: "2026-11-24T11:59:30.000Z", message: { retries: 2 } },
    { msg_id: 105, read_ct: 0, vt: "2026-11-24T11:59:45.000Z", message: { retries: 2 } },
  ];

  const result = await dispatchReadyItems(env, {
    now: () => nowMs,
    fetch: async () => new Response(JSON.stringify(rows), { status: 200 }),
  });

  assert.equal(result.ok, true);
  assert.equal(result.max_instances, 2);
  assert.equal(result.ready, 3);
  assert.equal(result.dispatched, 2);
  assert.equal(result.running_containers, 2);
  assert.deepEqual(dispatchedNames, [itemContainerName("pool", 101), itemContainerName("pool", 104)]);
  assert.deepEqual(dispatchedModes, ["once", "once"]);
  assert.equal(containers.get("pool-msg-101")?.envVars.LUNG_WORKER_MODE, "once");
  assert.equal(containers.get("pool-msg-101")?.envVars.LUNG_MSG_ID, "101");
  assert.equal(containers.get("pool-msg-104")?.envVars.LUNG_MSG_ID, "104");
});

test("handleWorkerRequest routes /healthz, /v1/dispatch, validates worker ids, enforces optional auth, and dispatches to LUNG_WORKER DO", async () => {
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
  assert.equal(topJson.image_digest, "sha256:deadbeef1234");
  assert.equal(topJson.lung_commit, "abc1234def");
  assert.equal(topJson.max_instances, 8);

  const topHealthAlias = await handleWorkerRequest(new Request("https://worker.example/health"), env);
  assert.equal(topHealthAlias.status, 200);
  const topAliasJson = await topHealthAlias.json();
  assert.equal(topAliasJson.image_digest, "sha256:deadbeef1234");
  assert.equal(topAliasJson.lung_commit, "abc1234def");

  const unauthDispatch = await handleWorkerRequest(
    new Request("https://worker.example/v1/dispatch", { method: "POST" }),
    env,
  );
  assert.equal(unauthDispatch.status, 401);

  const dispatchRes = await handleWorkerRequest(
    new Request("https://worker.example/v1/dispatch", {
      method: "POST",
      headers: { authorization: "Bearer ctrl-secret" },
    }),
    env,
    { fetch: async () => new Response(JSON.stringify([]), { status: 200 }) },
  );
  assert.equal(dispatchRes.status, 200);
  const dispatchJson = await dispatchRes.json();
  assert.equal(dispatchJson.dispatched, 0);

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

  // scheduled handler exists for cron-driven dispatch fallback
  assert.equal(typeof workerEntry.scheduled, "function");
});
