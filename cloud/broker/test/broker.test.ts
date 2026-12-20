import assert from "node:assert/strict";
import { generateKeyPairSync, createVerify } from "node:crypto";
import test from "node:test";
import { handleBrokerRequest, type BrokerEnv, type SecretsStoreSecret } from "../src/index.ts";

function makeSecret(value: string): SecretsStoreSecret {
  return {
    async get() {
      return value;
    },
  };
}

function failingSecret(message: string): SecretsStoreSecret {
  return {
    async get() {
      throw new Error(message);
    },
  };
}

const { privateKey: pkcs8PrivateKey, publicKey: rsaPublicKey } = generateKeyPairSync("rsa", {
  modulusLength: 2048,
});
const pkcs8Pem = pkcs8PrivateKey.export({ type: "pkcs8", format: "pem" }).toString();
const pkcs1Pem = pkcs8PrivateKey.export({ type: "pkcs1", format: "pem" }).toString();
const spkiPublicPem = rsaPublicKey.export({ type: "spki", format: "pem" }).toString();

function baseEnv(overrides: Partial<BrokerEnv> = {}): BrokerEnv {
  return {
    BROKER_BEARER_TOKEN: makeSecret("test-bearer-secret"),
    PUBLICATION_BEARER_TOKEN: makeSecret("test-publication-secret"),
    OPENROUTER_MGMT_KEY: makeSecret("or-mgmt-secret"),
    GITHUB_APP_PRIVATE_KEY_PEM: makeSecret(pkcs8Pem),
    R2_API_TOKEN: makeSecret("r2-api-token-secret"),
    R2_PARENT_ACCESS_KEY_ID: makeSecret("r2-parent-key-id"),
    CLICKHOUSE_INSERT_USER: makeSecret("ch_insert_worker"),
    CLICKHOUSE_INSERT_PASSWORD: makeSecret("ch-insert-pass-secret"),
    OPENROUTER_API_BASE: "https://openrouter.example/api/v1",
    GITHUB_API_BASE: "https://github.example",
    CLOUDFLARE_API_BASE: "https://cf.example/client/v4",
    CLOUDFLARE_ACCOUNT_ID: "cf-acct-123",
    R2_BUCKET: "factory-artifacts",
    CLICKHOUSE_ENDPOINT: "https://ch.example:8443",
    CLICKHOUSE_DATABASE: "telemetry",
    CLICKHOUSE_TABLE: "telemetry_events",
    ...overrides,
  };
}

test("GET /healthz returns 200 without auth; POST /healthz returns 405", async () => {
  const res = await handleBrokerRequest(new Request("https://broker.example/healthz"), baseEnv());
  assert.equal(res.status, 200);
  const json = await res.json();
  assert.equal(json.ok, true);
  assert.equal(json.service, "lung-credential-broker");

  const badMethod = await handleBrokerRequest(
    new Request("https://broker.example/healthz", { method: "POST" }),
    baseEnv(),
  );
  assert.equal(badMethod.status, 405);
});

test("bearer auth rejects missing, malformed, or wrong tokens and fails closed on missing store binding", async () => {
  const noHeader = await handleBrokerRequest(
    new Request("https://broker.example/v1/openrouter/mint", {
      method: "POST",
      headers: { "content-type": "application/json" },
      body: JSON.stringify({ run_id: "r1", project: "p1", limit_usd: 1.5 }),
    }),
    baseEnv(),
  );
  assert.equal(noHeader.status, 401);
  assert.equal(noHeader.headers.get("www-authenticate"), "Bearer");

  const wrongToken = await handleBrokerRequest(
    new Request("https://broker.example/v1/openrouter/mint", {
      method: "POST",
      headers: {
        "authorization": "Bearer wrong-secret",
        "content-type": "application/json",
      },
      body: JSON.stringify({ run_id: "r1", project: "p1", limit_usd: 1.5 }),
    }),
    baseEnv(),
  );
  assert.equal(wrongToken.status, 401);

  const missingBinding = await handleBrokerRequest(
    new Request("https://broker.example/v1/openrouter/mint", {
      method: "POST",
      headers: { "authorization": "Bearer test-bearer-secret" },
    }),
    baseEnv({ BROKER_BEARER_TOKEN: undefined }),
  );
  assert.equal(missingBinding.status, 503);

  const failingBinding = await handleBrokerRequest(
    new Request("https://broker.example/v1/openrouter/mint", {
      method: "POST",
      headers: { "authorization": "Bearer test-bearer-secret" },
    }),
    baseEnv({ BROKER_BEARER_TOKEN: failingSecret("store offline") }),
  );
  assert.equal(failingBinding.status, 503);
});

test("POST /v1/openrouter/mint mints ephemeral key with fuse limit and expiry, and /revoke deletes it", async () => {
  const calls: Array<{ url: string; method: string; auth: string | null; body: unknown }> = [];
  const fixedNow = Date.UTC(2026, 10, 23, 12, 0, 0);

  const mockFetch: typeof fetch = async (input, init) => {
    const url = typeof input === "string" ? input : input instanceof URL ? input.toString() : input.url;
    const method = init?.method ?? "GET";
    const headers = new Headers(init?.headers);
    const body = typeof init?.body === "string" ? JSON.parse(init.body) : null;
    calls.push({ url, method, auth: headers.get("authorization"), body });

    if (method === "POST" && url === "https://openrouter.example/api/v1/keys") {
      return new Response(
        JSON.stringify({
          key: "sk-or-v1-ephemeral-123",
          data: { hash: "or-hash-abc", name: body.name, limit: body.limit },
        }),
        { status: 201, headers: { "content-type": "application/json" } },
      );
    }
    if (method === "DELETE" && url === "https://openrouter.example/api/v1/keys/or-hash-abc") {
      return new Response(JSON.stringify({ deleted: true }), {
        status: 200,
        headers: { "content-type": "application/json" },
      });
    }
    return new Response("not found", { status: 404 });
  };

  const mintRes = await handleBrokerRequest(
    new Request("https://broker.example/v1/openrouter/mint", {
      method: "POST",
      headers: {
        "authorization": "Bearer test-bearer-secret",
        "content-type": "application/json",
      },
      body: JSON.stringify({
        run_id: "run-42",
        project: "sample-proj",
        limit_usd: 2.5,
        limit_reset: "daily",
        ttl_seconds: 3600,
      }),
    }),
    baseEnv(),
    { fetch: mockFetch, now: () => fixedNow },
  );

  assert.equal(mintRes.status, 201);
  const mintJson = await mintRes.json();
  assert.equal(mintJson.ok, true);
  assert.equal(mintJson.key, "sk-or-v1-ephemeral-123");
  assert.equal(mintJson.hash, "or-hash-abc");
  assert.equal(mintJson.name, "sample-proj:run-42");
  assert.equal(mintJson.limit_usd, 2.5);
  assert.equal(mintJson.expires_at, "2026-11-23T13:00:00.000Z");

  assert.equal(calls.length, 1);
  assert.equal(calls[0].auth, "Bearer or-mgmt-secret");
  assert.deepEqual(calls[0].body, {
    name: "sample-proj:run-42",
    limit: 2.5,
    limit_reset: "daily",
    expires_at: "2026-11-23T13:00:00.000Z",
  });

  const revokeRes = await handleBrokerRequest(
    new Request("https://broker.example/v1/openrouter/revoke", {
      method: "POST",
      headers: {
        "authorization": "Bearer test-bearer-secret",
        "content-type": "application/json",
      },
      body: JSON.stringify({ key_hash: "or-hash-abc" }),
    }),
    baseEnv(),
    { fetch: mockFetch },
  );
  assert.equal(revokeRes.status, 200);
  const revokeJson = await revokeRes.json();
  assert.equal(revokeJson.ok, true);
  assert.equal(revokeJson.deleted, true);
  assert.equal(calls.length, 2);
  assert.equal(calls[1].method, "DELETE");
  assert.equal(calls[1].auth, "Bearer or-mgmt-secret");

  // Revoke idempotency on 404 from upstream
  const revokeMissing = await handleBrokerRequest(
    new Request("https://broker.example/v1/openrouter/revoke", {
      method: "POST",
      headers: {
        "authorization": "Bearer test-bearer-secret",
        "content-type": "application/json",
      },
      body: JSON.stringify({ key_hash: "or-hash-missing" }),
    }),
    baseEnv(),
    { fetch: mockFetch },
  );
  assert.equal(revokeMissing.status, 200);
  const missingJson = await revokeMissing.json();
  assert.equal(missingJson.already_absent, true);
});

test("finding authorities isolate mint and revoke and require matching provider evidence", async () => {
  const scope = (p: string) => ({project: p, allowance_id: `budget-${p}`, credential_ref: `ref-${p}`});
  const authority = (p: string): BrokerEnv => ({ FINDING_AUTHORITY: scope(p),
    FINDING_BEARER_TOKEN: makeSecret(`supervisor-${p}`), OPENROUTER_MGMT_KEY: makeSecret(`account-${p}`) });
  const calls: string[] = [];
  const invoke = (env: BrokerEnv, caller: string, project: string, change = {}, evidence = {},
      path = "/v1/finding/openrouter/mint") => handleBrokerRequest(new Request(`https://broker.invalid${path}`, {
    method: "POST", headers: {authorization: `Bearer supervisor-${caller}`},
    body: JSON.stringify({...scope(project), run_id: "run", limit: 1.5, limit_usd: 1.5,
      limit_pico: "1500000000000", expires_by: 1800000030, ...change}),
  }), env, { now: () => 1800000000123, fetch: async (_, init) => {
    calls.push(`${init?.method}:${new Headers(init?.headers).get("authorization")}`);
    if (init?.method === "DELETE") return Response.json({deleted: true});
    const sent = JSON.parse(String(init?.body));
    return Response.json({key: "synthetic-only", data: {...sent, limit_reset: null, hash: "fixture", ...evidence}});
  }});
  for (const [p, other] of [["a", "b"], ["b", "a"]]) {
    const env = authority(p);
    const before = calls.length;
    assert.equal((await invoke(env, other, p)).status, 401);
    assert.equal((await invoke(env, p, other)).status, 403);
    assert.equal((await invoke(env, p, p, {allowance_id: `budget-${other}`})).status, 403);
    assert.equal((await invoke(env, p, p, {credential_ref: `ref-${other}`})).status, 403);
    assert.equal((await invoke(env, p, p, {limit_pico: undefined})).status, 400);
    assert.equal((await invoke({...env, ...baseEnv()}, p, p)).status, 503);
    assert.equal((await invoke(env, p, p, {}, {}, "/v1/openrouter/mint")).status, 404);
    const revoke = "/v1/finding/openrouter/revoke";
    assert.equal((await invoke(env, p, other, {key_hash:"fixture"}, {}, revoke)).status, 403);
    assert.equal(calls.length, before);
    const reply = await invoke(env, p, p);
    assert.equal(reply.status, 201);
    assert.deepEqual(await reply.json(), {...scope(p), ok:true, provider:"openrouter", run_id:"run",
      name:`${p}:run`, key:"synthetic-only", hash:"fixture", limit_pico:"1500000000000", expires_ms:1800000030000});
    assert.equal((await invoke(env, p, p, {key_hash:"fixture"}, {}, revoke)).status, 200);
    assert.deepEqual(calls.slice(before), [`POST:Bearer account-${p}`, `DELETE:Bearer account-${p}`]);
  }
  for (const changed of [{name:"b:run"}, {limit:2}, {limit_reset:"daily"}, {expires_at:null},
    {include_byok_in_limit:false}, {expires_at:"2099-01-01T00:00:00Z"}]) {
    const denied = await invoke(authority("a"), "a", "a", {}, changed);
    assert.equal(denied.status, 502);
    assert.deepEqual(await denied.json(), {error:"finding_operation_unconfirmed"});
  }
});

test("native run mint preserves exact exposure and the earlier deadline at the provider", async () => {
  const now = 1800000000123;
  const sent: Array<{ limit: number; expires_at: string }> = [];
  const mint = (changes: Record<string, unknown>) => handleBrokerRequest(
    new Request("https://broker.example/v1/openrouter/mint", {
      method: "POST",
      headers: { authorization: "Bearer test-bearer-secret", "content-type": "application/json" },
      body: JSON.stringify({ project: "sample", run_id: "run", ttl_seconds: 60,
        expires_by: 1800000030, limit_usd: 1.5, limit_pico: "1500000000000", ...changes }),
    }), baseEnv(), { now: () => now, fetch: async (_, init) => {
      sent.push(JSON.parse(String(init?.body)));
      return Response.json({ key: "synthetic", data: { hash: "fixture" } });
    } });
  for (const changes of [
    { expires_by: 1800000000 }, { expires_by: "1800000030" }, { expires_by: null },
    { expires_by: undefined }, { expires_by: 1800000030.5 }, { expires_by: Number.MAX_SAFE_INTEGER },
    { limit_usd: 2 }, { limit_pico: null }, { limit_reset: "daily" },
    { limit_usd: 1000000, limit_pico: "1000000000000000001" },
  ]) assert.equal((await mint(changes)).status, 400);
  assert.equal(sent.length, 0);
  assert.equal((await mint({})).status, 201);
  assert.equal((await mint({ limit_usd: 1e-12, limit_pico: "1", expires_by: 1800000090 })).status, 201);
  assert.deepEqual(sent.map(b => [b.limit, Date.parse(b.expires_at)]), [[1.5, 1800000030000], [1e-12, now + 60000]]);
});

test("POST /v1/openrouter/mint validates inputs and rejects non-positive limits", async () => {
  const badLimit = await handleBrokerRequest(
    new Request("https://broker.example/v1/openrouter/mint", {
      method: "POST",
      headers: {
        "authorization": "Bearer test-bearer-secret",
        "content-type": "application/json",
      },
      body: JSON.stringify({ run_id: "r1", project: "p1", limit_usd: 0 }),
    }),
    baseEnv(),
  );
  assert.equal(badLimit.status, 400);

  const badRunId = await handleBrokerRequest(
    new Request("https://broker.example/v1/openrouter/mint", {
      method: "POST",
      headers: {
        "authorization": "Bearer test-bearer-secret",
        "content-type": "application/json",
      },
      body: JSON.stringify({ run_id: "../escape", project: "p1", limit_usd: 1 }),
    }),
    baseEnv(),
  );
  assert.equal(badRunId.status, 400);
});

test("only a distinct publication principal can request repository writes", async () => {
  for (const [env, status] of [
    [baseEnv(), 401],
    [baseEnv({ PUBLICATION_BEARER_TOKEN: undefined }), 503],
    [baseEnv({ PUBLICATION_BEARER_TOKEN: makeSecret("test-bearer-secret") }), 503],
    [baseEnv({ PUBLICATION_BEARER_TOKEN: failingSecret("private-detail") }), 503],
    [baseEnv({ BROKER_BEARER_TOKEN: undefined }), 503],
  ] as const) {
    let contacted = false;
    const response = await handleBrokerRequest(new Request("https://broker.example/v1/github/mint", {
      method: "POST", headers: { authorization: "Bearer test-bearer-secret" }, body: "{}",
    }), env, { fetch: async () => { contacted = true; throw new Error("unexpected upstream"); } });
    assert.equal(response.status, status);
    assert.equal(contacted, false);
    assert.equal((await response.text()).includes("private-detail"), false);
  }
});

test("POST /v1/github/mint signs RS256 JWT (both PKCS#8 and PKCS#1 PEM) and mints <=10min single-repo token", async () => {
  const fixedNow = Date.UTC(2026, 10, 23, 12, 0, 0);

  for (const [label, pem] of [
    ["pkcs8", pkcs8Pem],
    ["pkcs1", pkcs1Pem],
  ] as const) {
    let capturedJwt = "";
    let capturedBody: Record<string, unknown> | null = null;
    let capturedUrl = "";

    const mockFetch: typeof fetch = async (input, init) => {
      capturedUrl = typeof input === "string" ? input : input instanceof URL ? input.toString() : input.url;
      const headers = new Headers(init?.headers);
      const auth = headers.get("authorization") ?? "";
      capturedJwt = auth.replace(/^Bearer\s+/, "");
      capturedBody = typeof init?.body === "string" ? JSON.parse(init.body) : null;
      return new Response(
        JSON.stringify({
          token: `ghs_${label}_token_xyz`,
          expires_at: "2026-11-23T13:00:00Z",
        }),
        { status: 201, headers: { "content-type": "application/json" } },
      );
    };

    const res = await handleBrokerRequest(
      new Request("https://broker.example/v1/github/mint", {
        method: "POST",
        headers: {
          "authorization": "Bearer test-publication-secret",
          "content-type": "application/json",
        },
        body: JSON.stringify({
          app_id: "123456",
          installation_id: 987654,
          repository: "target-repo",
          ttl_seconds: 600,
        }),
      }),
      baseEnv({ GITHUB_APP_PRIVATE_KEY_PEM: makeSecret(pem) }),
      { fetch: mockFetch, now: () => fixedNow },
    );

    assert.equal(res.status, 201, `failed for ${label}`);
    const json = await res.json();
    assert.equal(json.ok, true);
    assert.equal(json.token, `ghs_${label}_token_xyz`);
    assert.equal(json.repository, "target-repo");
    assert.equal(json.ttl_seconds, 600);
    assert.equal(json.expires_at, "2026-11-23T12:10:00.000Z");
    assert.deepEqual(json.permissions, { contents: "write", metadata: "read" });

    assert.equal(capturedUrl, "https://github.example/app/installations/987654/access_tokens");
    assert.deepEqual(capturedBody, {
      repositories: ["target-repo"],
      permissions: { contents: "write", metadata: "read" },
    });

    // Verify RS256 signature and claims using Node's crypto verifier
    const parts = capturedJwt.split(".");
    assert.equal(parts.length, 3);
    const header = JSON.parse(Buffer.from(parts[0], "base64url").toString("utf8"));
    const payload = JSON.parse(Buffer.from(parts[1], "base64url").toString("utf8"));
    assert.deepEqual(header, { alg: "RS256", typ: "JWT" });
    assert.equal(payload.iss, "123456");
    assert.equal(payload.exp - payload.iat, 660); // 60s skew + 600s ttl
    const verifier = createVerify("RSA-SHA256");
    verifier.update(`${parts[0]}.${parts[1]}`);
    assert.equal(verifier.verify(spkiPublicPem, Buffer.from(parts[2], "base64url")), true);
  }
});

test("POST /v1/github/mint enforces <=600s TTL, single repo name, and narrow permissions", async () => {
  const overTtl = await handleBrokerRequest(
    new Request("https://broker.example/v1/github/mint", {
      method: "POST",
      headers: {
        "authorization": "Bearer test-publication-secret",
        "content-type": "application/json",
      },
      body: JSON.stringify({
        app_id: "123456",
        installation_id: "987654",
        repository: "target-repo",
        ttl_seconds: 601,
      }),
    }),
    baseEnv(),
  );
  assert.equal(overTtl.status, 400);

  const ownerSlashRepo = await handleBrokerRequest(
    new Request("https://broker.example/v1/github/mint", {
      method: "POST",
      headers: {
        "authorization": "Bearer test-publication-secret",
        "content-type": "application/json",
      },
      body: JSON.stringify({
        app_id: "123456",
        installation_id: "987654",
        repository: "org/target-repo",
      }),
    }),
    baseEnv(),
  );
  assert.equal(ownerSlashRepo.status, 400);

  const badPerm = await handleBrokerRequest(
    new Request("https://broker.example/v1/github/mint", {
      method: "POST",
      headers: {
        "authorization": "Bearer test-publication-secret",
        "content-type": "application/json",
      },
      body: JSON.stringify({
        app_id: "123456",
        installation_id: "987654",
        repository: "target-repo",
        permissions: { administration: "write" },
      }),
    }),
    baseEnv(),
  );
  assert.equal(badPerm.status, 400);
});

test("POST /v1/r2/mint mints prefix-scoped R2 temp credentials and fails closed on missing Secrets Store bindings", async () => {
  const fixedNow = Date.UTC(2026, 10, 23, 12, 0, 0);
  let capturedUrl = "";
  let capturedAuth = "";
  let capturedBody: Record<string, unknown> | null = null;

  const mockFetch: typeof fetch = async (input, init) => {
    capturedUrl = typeof input === "string" ? input : input instanceof URL ? input.toString() : input.url;
    const headers = new Headers(init?.headers);
    capturedAuth = headers.get("authorization") ?? "";
    capturedBody = typeof init?.body === "string" ? JSON.parse(init.body) : null;
    return new Response(
      JSON.stringify({
        success: true,
        result: {
          accessKeyId: "temp-r2-ak-1",
          secretAccessKey: "temp-r2-sk-1",
          sessionToken: "temp-r2-st-1",
        },
      }),
      { status: 200, headers: { "content-type": "application/json" } },
    );
  };

  const res = await handleBrokerRequest(
    new Request("https://broker.example/v1/r2/mint", {
      method: "POST",
      headers: {
        "authorization": "Bearer test-bearer-secret",
        "content-type": "application/json",
      },
      body: JSON.stringify({
        run_id: "run-99",
        project: "sample-proj",
        ttl_seconds: 1800,
      }),
    }),
    baseEnv(),
    { fetch: mockFetch, now: () => fixedNow },
  );

  assert.equal(res.status, 201);
  const json = await res.json();
  assert.equal(json.ok, true);
  assert.equal(json.provider, "r2");
  assert.equal(json.bucket, "factory-artifacts");
  assert.equal(json.permission, "object-read-write");
  assert.deepEqual(json.prefixes, ["runs/run-99/", "cache/sample-proj/"]);
  assert.equal(json.access_key_id, "temp-r2-ak-1");
  assert.equal(json.secret_access_key, "temp-r2-sk-1");
  assert.equal(json.session_token, "temp-r2-st-1");
  assert.equal(json.ttl_seconds, 1800);
  assert.equal(json.expires_at, "2026-11-23T12:30:00.000Z");

  assert.equal(capturedUrl, "https://cf.example/client/v4/accounts/cf-acct-123/r2/temp-access-credentials");
  assert.equal(capturedAuth, "Bearer r2-api-token-secret");
  assert.deepEqual(capturedBody, {
    bucket: "factory-artifacts",
    parentAccessKeyId: "r2-parent-key-id",
    permission: "object-read-write",
    ttlSeconds: 1800,
    prefixes: ["runs/run-99/", "cache/sample-proj/"],
  });

  // Fails closed when Secrets Store bindings are absent
  const missingToken = await handleBrokerRequest(
    new Request("https://broker.example/v1/r2/mint", {
      method: "POST",
      headers: {
        "authorization": "Bearer test-bearer-secret",
        "content-type": "application/json",
      },
      body: JSON.stringify({ run_id: "run-99", project: "sample-proj" }),
    }),
    baseEnv({ R2_API_TOKEN: undefined }),
  );
  assert.equal(missingToken.status, 503);

  const missingParent = await handleBrokerRequest(
    new Request("https://broker.example/v1/r2/mint", {
      method: "POST",
      headers: {
        "authorization": "Bearer test-bearer-secret",
        "content-type": "application/json",
      },
      body: JSON.stringify({ run_id: "run-99", project: "sample-proj" }),
    }),
    baseEnv({ R2_PARENT_ACCESS_KEY_ID: undefined }),
  );
  assert.equal(missingParent.status, 503);

  // Rejects path traversal and invalid permission
  const badRun = await handleBrokerRequest(
    new Request("https://broker.example/v1/r2/mint", {
      method: "POST",
      headers: {
        "authorization": "Bearer test-bearer-secret",
        "content-type": "application/json",
      },
      body: JSON.stringify({ run_id: "../escape", project: "sample-proj" }),
    }),
    baseEnv(),
  );
  assert.equal(badRun.status, 400);

  const badPerm = await handleBrokerRequest(
    new Request("https://broker.example/v1/r2/mint", {
      method: "POST",
      headers: {
        "authorization": "Bearer test-bearer-secret",
        "content-type": "application/json",
      },
      body: JSON.stringify({ run_id: "run-99", project: "sample-proj", permission: "admin" }),
    }),
    baseEnv(),
  );
  assert.equal(badPerm.status, 400);

  // GET /v1/r2/mint returns 405
  const wrongMethod = await handleBrokerRequest(
    new Request("https://broker.example/v1/r2/mint", { method: "GET" }),
    baseEnv(),
  );
  assert.equal(wrongMethod.status, 405);
});

test("POST /v1/clickhouse/mint returns INSERT-only telemetry credentials and fails closed on missing secrets or non-INSERT privileges", async () => {
  const fixedNow = Date.UTC(2026, 10, 23, 12, 0, 0);

  const res = await handleBrokerRequest(
    new Request("https://broker.example/v1/clickhouse/mint", {
      method: "POST",
      headers: {
        "authorization": "Bearer test-bearer-secret",
        "content-type": "application/json",
      },
      body: JSON.stringify({
        run_id: "run-99",
        project: "sample-proj",
        ttl_seconds: 3600,
      }),
    }),
    baseEnv(),
    { now: () => fixedNow },
  );

  assert.equal(res.status, 201);
  const json = await res.json();
  assert.equal(json.ok, true);
  assert.equal(json.provider, "clickhouse");
  assert.equal(json.run_id, "run-99");
  assert.equal(json.project, "sample-proj");
  assert.equal(json.endpoint, "https://ch.example:8443");
  assert.equal(json.database, "telemetry");
  assert.equal(json.table, "telemetry_events");
  assert.deepEqual(json.privileges, ["INSERT"]);
  assert.equal(json.username, "ch_insert_worker");
  assert.equal(json.password, "ch-insert-pass-secret");
  assert.equal(json.ttl_seconds, 3600);
  assert.equal(json.expires_at, "2026-11-23T13:00:00.000Z");

  // Rejects SELECT or broader privileges
  const badPriv = await handleBrokerRequest(
    new Request("https://broker.example/v1/clickhouse/mint", {
      method: "POST",
      headers: {
        "authorization": "Bearer test-bearer-secret",
        "content-type": "application/json",
      },
      body: JSON.stringify({
        run_id: "run-99",
        project: "sample-proj",
        privileges: ["INSERT", "SELECT"],
      }),
    }),
    baseEnv(),
  );
  assert.equal(badPriv.status, 400);

  // Rejects non-HTTPS endpoint
  const insecureEndpoint = await handleBrokerRequest(
    new Request("https://broker.example/v1/clickhouse/mint", {
      method: "POST",
      headers: {
        "authorization": "Bearer test-bearer-secret",
        "content-type": "application/json",
      },
      body: JSON.stringify({
        run_id: "run-99",
        project: "sample-proj",
        endpoint: "http://ch.example:8123",
      }),
    }),
    baseEnv(),
  );
  assert.equal(insecureEndpoint.status, 400);

  // Fails closed when Secrets Store bindings are absent
  const missingUser = await handleBrokerRequest(
    new Request("https://broker.example/v1/clickhouse/mint", {
      method: "POST",
      headers: {
        "authorization": "Bearer test-bearer-secret",
        "content-type": "application/json",
      },
      body: JSON.stringify({ run_id: "run-99", project: "sample-proj" }),
    }),
    baseEnv({ CLICKHOUSE_INSERT_USER: undefined }),
  );
  assert.equal(missingUser.status, 503);

  const missingPass = await handleBrokerRequest(
    new Request("https://broker.example/v1/clickhouse/mint", {
      method: "POST",
      headers: {
        "authorization": "Bearer test-bearer-secret",
        "content-type": "application/json",
      },
      body: JSON.stringify({ run_id: "run-99", project: "sample-proj" }),
    }),
    baseEnv({ CLICKHOUSE_INSERT_PASSWORD: undefined }),
  );
  assert.equal(missingPass.status, 503);

  // GET /v1/clickhouse/mint returns 405
  const wrongMethod = await handleBrokerRequest(
    new Request("https://broker.example/v1/clickhouse/mint", { method: "GET" }),
    baseEnv(),
  );
  assert.equal(wrongMethod.status, 405);
});
