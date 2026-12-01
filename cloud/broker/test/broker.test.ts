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
    OPENROUTER_MGMT_KEY: makeSecret("or-mgmt-secret"),
    GITHUB_APP_PRIVATE_KEY_PEM: makeSecret(pkcs8Pem),
    OPENROUTER_API_BASE: "https://openrouter.example/api/v1",
    GITHUB_API_BASE: "https://github.example",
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
          "authorization": "Bearer test-bearer-secret",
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
        "authorization": "Bearer test-bearer-secret",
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
        "authorization": "Bearer test-bearer-secret",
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
        "authorization": "Bearer test-bearer-secret",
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
