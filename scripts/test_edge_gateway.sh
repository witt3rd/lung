#!/usr/bin/env bash
# Offline contract tests for `ui/src/lib/server/edge-gateway.ts` (`@lung/ui/server`).
# Exercises auth, views, domain views, SSE worker-tail streaming, attachments,
# forwarded commands, direct RPC commands, and fail-closed error paths using
# mocked fetch/rpc/authenticate/bucket ports (zero network calls).
export LC_ALL=C
set -euo pipefail
cd "$(dirname "$0")/.."
. .land/tool/lib/ran.sh

T=$(mktemp -d "${TMPDIR:-/tmp}/lung-edge-gateway.XXXXXX")
cleanup() {
  trap - EXIT INT TERM HUP
  rm -rf -- "$T"
}
trap cleanup EXIT
trap 'exit 143' INT TERM HUP

NODE_BIN=$(command -v /usr/bin/node || command -v node)

cat > "$T/run-tests.mjs" <<'EOF'
import assert from 'node:assert/strict';
import path from 'node:path';
import { pathToFileURL } from 'node:url';

const modUrl = pathToFileURL(path.resolve('ui/src/lib/server/edge-gateway.ts')).href;
const { handleLungGateway, resolveAuthMe, verifySupabaseBearer } = await import(modUrl);
const clientModUrl = pathToFileURL(path.resolve('ui/src/lib/gateway.ts')).href;
const {
  GatewayClient,
  GatewayError,
  asInitiativeStatus,
  asNextStep,
  asWaitingOnKind,
  asItemStatus,
  asBacklogItemState,
  asChannelKind,
  asScopeAssignmentType,
  asChatEventKind,
  decodePresenceViewData,
  decodeScopeViewData,
  decodeUsersViewData,
  resolveCanonicalScopeId
} = await import(clientModUrl);

let ran = 0;
async function test(name, fn) {
  await fn();
  ran++;
}

function baseCfg(overrides = {}) {
  return {
    tenant: 'acme',
    supabaseUrl: 'https://proj.supabase.co',
    supabaseAnonKey: 'anon-key',
    supabaseSecretKey: 'secret-key',
    fetch: async () => {
      throw new Error('unexpected network fetch');
    },
    ...overrides
  };
}

function approvedAuth(overrides = {}) {
  return async () => ({
    auth_required: true,
    approved: true,
    supabase_url: 'https://proj.supabase.co',
    supabase_anon_key: 'anon-key',
    principal: {
      id: 'p-1',
      email: 'alice@example.com',
      memberships: [{ scope_slug: 'proj-a', scope_id: 's-1', role: 'operator' }],
      ...overrides
    }
  });
}

function req(urlPath, init = {}) {
  return new Request(`https://edge.test${urlPath}`, init);
}

// 1. Unconfigured Supabase + no rpc port -> 503
await test('unconfigured_503', async () => {
  const res = await handleLungGateway(
    req('/v1/auth/me'),
    baseCfg({ supabaseUrl: '', supabaseSecretKey: '' })
  );
  assert.equal(res.status, 503);
  assert.deepEqual(await res.json(), { error: 'supabase_unconfigured' });
});

// 2. verifySupabaseBearer fails closed on missing/invalid headers & normalizes email
await test('verify_supabase_bearer', async () => {
  const cfg = baseCfg({
    fetch: async (url, init) => {
      assert.equal(url, 'https://proj.supabase.co/auth/v1/user');
      assert.equal(init.headers.apikey, 'anon-key');
      assert.equal(init.headers.authorization, 'Bearer tok-123');
      return new Response(JSON.stringify({ id: 'u-1', email: '  Alice@Example.COM ' }), { status: 200 });
    }
  });
  assert.equal(await verifySupabaseBearer(cfg, null), null);
  assert.equal(await verifySupabaseBearer(cfg, 'Basic abc'), null);
  assert.equal(await verifySupabaseBearer(cfg, 'Bearer   '), null);
  assert.deepEqual(await verifySupabaseBearer(cfg, 'Bearer tok-123'), {
    sub: 'u-1',
    email: 'alice@example.com'
  });

  const badCfg = baseCfg({
    fetch: async () => new Response('unauthorized', { status: 401 })
  });
  assert.equal(await verifySupabaseBearer(badCfg, 'Bearer bad'), null);
});

// 3. resolveAuthMe via Supabase PostgREST RPC & injected authenticate port
await test('resolve_auth_me', async () => {
  const calls = [];
  const cfg = baseCfg({
    fetch: async (url, init) => {
      calls.push({ url, init });
      if (url.endsWith('/auth/v1/user')) {
        return new Response(JSON.stringify({ id: 'u-2', email: 'bob@example.com' }), { status: 200 });
      }
      if (url.endsWith('/rest/v1/rpc/lung_gateway_auth_me')) {
        assert.equal(init.method, 'POST');
        assert.deepEqual(JSON.parse(init.body), { p_sub: 'u-2', p_email: 'bob@example.com' });
        return new Response(JSON.stringify({ approved: true, principal: { email: 'bob@example.com' } }), { status: 200 });
      }
      throw new Error(`unexpected url: ${url}`);
    }
  });
  const unauth = await resolveAuthMe(cfg, null);
  assert.equal(unauth.approved, false);
  assert.equal(unauth.principal, null);

  const auth = await resolveAuthMe(cfg, 'Bearer jwt-2');
  assert.equal(auth.approved, true);
  assert.deepEqual(auth.principal, { email: 'bob@example.com' });
  assert.equal(calls.length, 2);

  // Injected authenticate port overrides Supabase
  const injected = await resolveAuthMe(
    baseCfg({ authenticate: approvedAuth() }),
    null
  );
  assert.equal(injected.approved, true);
  assert.equal(injected.principal.email, 'alice@example.com');
});

// 4. GET /v1/auth/me & auth gating (401, 403, 405, ?token= fallback)
await test('auth_me_and_gating', async () => {
  const m405 = await handleLungGateway(req('/v1/auth/me', { method: 'POST' }), baseCfg());
  assert.equal(m405.status, 405);

  const meRes = await handleLungGateway(
    req('/v1/auth/me'),
    baseCfg({
      authenticate: async () => ({
        auth_required: true,
        approved: false,
        supabase_url: null,
        supabase_anon_key: null,
        principal: null
      })
    })
  );
  assert.equal(meRes.status, 200);
  assert.equal((await meRes.json()).approved, false);

  const r401 = await handleLungGateway(
    req('/v1/views/today.v1'),
    baseCfg({
      authenticate: async () => ({
        auth_required: true,
        approved: false,
        supabase_url: null,
        supabase_anon_key: null,
        principal: null
      })
    })
  );
  assert.equal(r401.status, 401);
  assert.deepEqual(await r401.json(), { error: 'unauthorized' });

  const r403 = await handleLungGateway(
    req('/v1/views/today.v1'),
    baseCfg({
      authenticate: async () => ({
        auth_required: true,
        approved: false,
        supabase_url: null,
        supabase_anon_key: null,
        principal: { email: 'pending@example.com' }
      })
    })
  );
  assert.equal(r403.status, 403);
  assert.deepEqual(await r403.json(), { error: 'not_approved' });

  // ?token= query param forwarded as Bearer
  let seenHeader = null;
  const rTok = await handleLungGateway(
    req('/v1/views/today.v1?token=qs-tok'),
    baseCfg({
      authenticate: async (h) => {
        seenHeader = h;
        return {
          auth_required: true,
          approved: true,
          supabase_url: null,
          supabase_anon_key: null,
          principal: { email: 'alice@example.com' }
        };
      },
      rpc: async () => ({ ok: true, data: { items: [] } })
    })
  );
  assert.equal(seenHeader, 'Bearer qs-tok');
  assert.equal(rTok.status, 200);
});

// 5. GET /v1/views/<view>
await test('views_standard', async () => {
  const m405 = await handleLungGateway(
    req('/v1/views/today.v1', { method: 'POST' }),
    baseCfg({ authenticate: approvedAuth() })
  );
  assert.equal(m405.status, 405);

  let captured = null;
  const res = await handleLungGateway(
    req('/v1/views/today.v1?project=proj-a&limit=10'),
    baseCfg({
      authenticate: approvedAuth(),
      rpc: async (name, payload) => {
        captured = { name, payload };
        return { ok: true, data: { count: 3 } };
      }
    })
  );
  assert.equal(res.status, 200);
  assert.deepEqual(captured, {
    name: 'lung_gateway_view',
    payload: { p_view: 'today.v1', p_params: { project: 'proj-a', limit: '10' } }
  });
  const body = await res.json();
  assert.equal(body.view, 'today.v1');
  assert.equal(body.tenant, 'acme');
  assert.equal(body.project, null);
  assert.equal(body.freshness, 'live');
  assert.equal(typeof body.as_of_ms, 'number');
  assert.deepEqual(body.data, { count: 3 });

  const errRes = await handleLungGateway(
    req('/v1/views/bad.v1'),
    baseCfg({
      authenticate: approvedAuth(),
      rpc: async () => ({ ok: false, status: 400, detail: 'unknown view' })
    })
  );
  assert.equal(errRes.status, 400);
  assert.deepEqual(await errRes.json(), { error: 'gateway_view_error', detail: 'unknown view' });
});

// 3.2.2: scope, not highest role, determines which domain provider gets a read.
await test('domain_project_authority', async () => {
  const view = 'domain.ops.health.v1';
  const seen = [];
  const request = (query, auth) => handleLungGateway(
    req(`/v1/views/${view}?${query}`, { headers: { authorization: 'Bearer fixture' } }),
    baseCfg({
      domainViewProviders: { [view]: 'https://provider.test/read' },
      fetch: async (url) => {
        const project = new URL(url).searchParams.get('project');
        seen.push(project);
        return Response.json({ view, tenant: 'acme', project, freshness: 'live', data: {} });
      }, ...auth
    }));
  for (const role of ['owner', 'admin', 'viewer']) {
    const auth = { authenticate: approvedAuth({ memberships: [{ role, scope_slug: 'proj-a' }] }) };
    assert.equal((await request('project=proj-a', auth)).status, 200);
    for (const query of ['project=proj-b', '', 'project=proj-a&project=proj-b', 'project=proj-a&tenant=other']) {
      assert.equal((await request(query, auth)).status, 403);
    }
  }
  assert.deepEqual(seen, ['proj-a', 'proj-a', 'proj-a']);
  for (const memberships of [[], [null], [{ role: 'owner', scope_slug: 'fleet' }]]) {
    assert.equal((await request('project=proj-b', { authenticate: approvedAuth({ memberships }) })).status, 403);
  }
  assert.equal(seen.length, 3);

  // DB-backed principals need the service's typed read grant, not a role fallback.
  for (const grant of [false, null, 'true', true]) {
    const cfg = {
      fetch: async (url) => {
        if (url.endsWith('/auth/v1/user')) return Response.json({ id: 'u', email: 'u@example.com' });
        if (url.endsWith('/rpc/lung_gateway_auth_me')) return Response.json({ approved: true,
          principal: { principal_id: 'actor', memberships: [{ role: 'owner', scope_slug: 'parent' }] } });
        seen.push(new URL(url).searchParams.get('project'));
        return Response.json({ view, tenant: 'acme', project: 'child', freshness: 'live', data: {} });
      },
      rpc: async (name, payload) => {
        assert.equal(name, 'lung_gateway_project_read');
        assert.deepEqual(payload, { p_principal_id: 'actor', p_project: 'child' });
        return { ok: true, data: grant };
      }
    };
    assert.equal((await request('project=child', cfg)).status, grant === true ? 200 : 403);
  }
  assert.deepEqual(seen.slice(3), ['child']);
});

// 6. GET /v1/views/domain.<ns>.<name>.v<N>
await test('domain_views', async () => {
  const badName = await handleLungGateway(
    req('/v1/views/domain.INVALID'),
    baseCfg({ authenticate: approvedAuth() })
  );
  assert.equal(badName.status, 400);
  assert.equal((await badName.json()).refusal, 'wrongType');

  const badProj = await handleLungGateway(
    req('/v1/views/domain.ops.health.v1?project=a..b'),
    baseCfg({ authenticate: approvedAuth() })
  );
  assert.equal(badProj.status, 400);
  assert.equal((await badProj.json()).refusal, 'wrongType');

  const forbidden = await handleLungGateway(
    req('/v1/views/domain.ops.health.v1?project=other-proj'),
    baseCfg({
      authenticate: approvedAuth(),
      domainViewProviders: { 'domain.ops.health.v1': 'https://provider.test/health' }
    })
  );
  assert.equal(forbidden.status, 403);
  assert.equal((await forbidden.json()).refusal, 'unauthorized');

  const unreg = await handleLungGateway(
    req('/v1/views/domain.ops.health.v1?project=proj-a'),
    baseCfg({ authenticate: approvedAuth() })
  );
  assert.equal(unreg.status, 400);
  assert.equal((await unreg.json()).refusal, 'unknownViewVersion');

  // Invalid scheme -> 503
  const badScheme = await handleLungGateway(
    req('/v1/views/domain.ops.health.v1?project=proj-a'),
    baseCfg({
      authenticate: approvedAuth(),
      domainViewProviders: { 'domain.ops.health.v1': 'ftp://provider.test/health' }
    })
  );
  assert.equal(badScheme.status, 503);
  assert.equal((await badScheme.json()).error, 'store_unreachable');

  // Envelope mismatch -> 503
  const mismatch = await handleLungGateway(
    req('/v1/views/domain.ops.health.v1?project=proj-a'),
    baseCfg({
      authenticate: approvedAuth(),
      domainViewProviders: { 'domain.ops.health.v1': 'https://provider.test/health' },
      fetch: async () =>
        new Response(
          JSON.stringify({ view: 'wrong.v1', tenant: 'acme', freshness: 'live', data: {} }),
          { status: 200 }
        )
    })
  );
  assert.equal(mismatch.status, 503);

  // Valid domain view strips refresh & token, forwards tenant & project
  let fetchedUrl = null;
  const okRes = await handleLungGateway(
    req('/v1/views/domain.ops.health.v1?project=proj-a&refresh=1&token=secret&window=24h'),
    baseCfg({
      authenticate: approvedAuth(),
      domainViewProviders: { 'domain.ops.health.v1': 'https://provider.test/health/' },
      fetch: async (u) => {
        fetchedUrl = new URL(u);
        return new Response(
          JSON.stringify({
            view: 'domain.ops.health.v1',
            tenant: 'acme',
            project: 'proj-a',
            as_of_ms: 1700000000000,
            freshness: 'snapshot',
            data: { status: 'green' }
          }),
          { status: 200 }
        );
      }
    })
  );
  assert.equal(okRes.status, 200);
  assert.equal(fetchedUrl.searchParams.get('refresh'), null);
  assert.equal(fetchedUrl.searchParams.get('token'), null);
  assert.equal(fetchedUrl.searchParams.get('tenant'), 'acme');
  assert.equal(fetchedUrl.searchParams.get('project'), 'proj-a');
  assert.equal(fetchedUrl.searchParams.get('window'), '24h');
  assert.deepEqual(await okRes.json(), {
    view: 'domain.ops.health.v1',
    tenant: 'acme',
    project: 'proj-a',
    as_of_ms: 1700000000000,
    freshness: 'snapshot',
    data: { status: 'green' }
  });
});

// 7. Worker-tail SSE streaming
await test('worker_tail_sse', async () => {
  const badId = await handleLungGateway(
    req('/v1/views/worker-tail.v1/stream?id=bad%20id!'),
    baseCfg({ authenticate: approvedAuth() })
  );
  assert.equal(badId.status, 400);

  const unconf = await handleLungGateway(
    req('/v1/views/worker-tail.v1/stream?id=item-1'),
    baseCfg({ authenticate: approvedAuth() })
  );
  assert.equal(unconf.status, 503);
  assert.deepEqual(await unconf.json(), { error: 'clickhouse_unconfigured' });

  const rows = [
    JSON.stringify({
      seq: 1,
      kind: 'telemetry',
      summary: 'chat-event',
      text: JSON.stringify({ kind: 'usage', promptTokens: 10, cachedTokens: 2, outputTokens: 5, spentPico: '1234' })
    }),
    JSON.stringify({
      seq: 2,
      kind: 'finished',
      outcome: 'done',
      sha: 'deadbeef'
    })
  ].join('\n');

  const sseRes = await handleLungGateway(
    req('/v1/views/worker-tail.v1/stream?id=item-1'),
    baseCfg({
      authenticate: approvedAuth(),
      clickhouseUrl: 'https://ch.test',
      clickhouseReadUser: 'reader',
      clickhouseReadPassword: 'pw',
      defaultWorkerHost: 'worker-01',
      fetch: async (u, init) => {
        assert.ok(u.startsWith('https://ch.test/?query='));
        assert.ok(init.headers.authorization.startsWith('Basic '));
        return new Response(rows, { status: 200 });
      }
    })
  );
  assert.equal(sseRes.status, 200);
  assert.match(sseRes.headers.get('content-type'), /text\/event-stream/);
  const text = await sseRes.text();
  assert.match(text, /event: waiting/);
  assert.match(text, /event: live/);
  assert.match(text, /event: spend/);
  assert.match(text, /"spent_pico":"1234"/);
  assert.match(text, /event: event/);
  assert.match(text, /event: finished/);
  assert.match(text, /"sha":"deadbeef"/);
});

// 8. Attachments list, upload, download
await test('attachments_crud', async () => {
  const bucketStore = new Map();
  const bucket = {
    async put(key, value, opts) {
      bucketStore.set(key, { value, opts });
    },
    async get(key) {
      const entry = bucketStore.get(key);
      if (!entry) return null;
      return {
        body: new ReadableStream({
          start(c) {
            c.enqueue(new Uint8Array(entry.value));
            c.close();
          }
        }),
        size: entry.value.byteLength,
        httpMetadata: entry.opts?.httpMetadata
      };
    }
  };

  // List
  const listRes = await handleLungGateway(
    req('/v1/attachments?ask_id=ask-1'),
    baseCfg({
      authenticate: approvedAuth(),
      rpc: async (name, p) => {
        assert.equal(name, 'lung_gateway_attachments_for_actor');
        assert.equal(p.p_ask_id, 'ask-1');
        return { ok: true, data: [{ id: 'att-1' }] };
      }
    })
  );
  assert.equal(listRes.status, 200);
  assert.deepEqual((await listRes.json()).data, [{ id: 'att-1' }]);

  // Upload unconfigured -> 503
  const noBucket = await handleLungGateway(
    req('/v1/attachments', { method: 'POST' }),
    baseCfg({ authenticate: approvedAuth() })
  );
  assert.equal(noBucket.status, 503);

  // Upload success -> 201
  const form = new FormData();
  form.append('file', new File(['hello world'], 'report (1).txt', { type: 'text/plain' }));
  form.append('ask_id', 'ask-1');
  let savedKey = null;
  const upRes = await handleLungGateway(
    req('/v1/attachments', { method: 'POST', body: form }),
    baseCfg({
      authenticate: approvedAuth(),
      attachmentsBucket: bucket,
      rpc: async (name, p) => {
        assert.equal(name, 'lung_gateway_attachment_create');
        assert.equal(p.p_filename, 'report__1_.txt');
        assert.equal(p.p_byte_size, 11);
        assert.equal(p.p_sha256.length, 64);
        savedKey = p.p_storage_key;
        return { ok: true, data: { id: 'att-2', storage_key: savedKey } };
      }
    })
  );
  assert.equal(upRes.status, 201);
  assert.ok(bucketStore.has(savedKey));

  // Download -> 200
  const dlRes = await handleLungGateway(
    req('/v1/attachments/att-2/download'),
    baseCfg({
      authenticate: approvedAuth(),
      attachmentsBucket: bucket,
      rpc: async (name, p) => {
        assert.equal(name, 'lung_gateway_attachment_get');
        assert.equal(p.p_attachment_id, 'att-2');
        return { ok: true, data: { storage_key: savedKey, filename: 'report.txt', content_type: 'text/plain' } };
      }
    })
  );
  assert.equal(dlRes.status, 200);
  assert.equal(dlRes.headers.get('content-disposition'), 'attachment; filename="report.txt"');
  assert.equal(await dlRes.text(), 'hello world');
});

// 9. Forwarded commands: validation, gatewayUrl forwarding, rpc fallback, supabase confirmation_required
await test('forwarded_commands', async () => {
  // Invalid JSON body -> 400
  const badJson = await handleLungGateway(
    req('/v1/commands/cancel', { method: 'POST', body: 'not-json' }),
    baseCfg({ authenticate: approvedAuth() })
  );
  assert.equal(badJson.status, 400);

  // Invalid idempotency_key -> 400
  const badIk = await handleLungGateway(
    req('/v1/commands/cancel', { method: 'POST', body: JSON.stringify({ id: 'i-1', idempotency_key: '   ' }) }),
    baseCfg({ authenticate: approvedAuth() })
  );
  assert.equal(badIk.status, 400);

  // submit validation: profile & to mutually exclusive
  const bothToProfile = await handleLungGateway(
    req('/v1/commands/submit', {
      method: 'POST',
      body: JSON.stringify({ project: 'lung', intent: 'do', done_when: 'ok', to: 'a', profile: 'b' })
    }),
    baseCfg({ authenticate: approvedAuth() })
  );
  assert.equal(bothToProfile.status, 400);
  assert.match((await bothToProfile.json()).detail, /cannot both be set/);

  // hold validation: invalid scope
  const badHold = await handleLungGateway(
    req('/v1/commands/hold', {
      method: 'POST',
      body: JSON.stringify({ scope: 'bogus', target_id: 'x', active: true, reason: 'why' })
    }),
    baseCfg({ authenticate: approvedAuth() })
  );
  assert.equal(badHold.status, 400);

  // Forwarding to gatewayUrl with actor header, bearer token, and idempotency_key echo
  let gwReq = null;
  const fwdRes = await handleLungGateway(
    req('/v1/commands/steer', {
      method: 'POST',
      body: JSON.stringify({ id: 'item-9', text: 'focus', idempotency_key: 'ik-9' })
    }),
    baseCfg({
      authenticate: approvedAuth(),
      gatewayUrl: 'https://gw.test/',
      gatewayToken: 'gw-tok',
      fetch: async (u, init) => {
        gwReq = { u, init };
        return new Response(JSON.stringify({ ok: true }), { status: 200 });
      }
    })
  );
  assert.equal(fwdRes.status, 200);
  assert.equal(gwReq.u, 'https://gw.test/v1/commands/steer');
  assert.equal(gwReq.init.headers['x-lung-actor-email'], 'alice@example.com');
  assert.equal(gwReq.init.headers.authorization, 'Bearer gw-tok');
  assert.deepEqual(await fwdRes.json(), { ok: true, idempotency_key: 'ik-9' });

  // Upstream non-JSON -> 502
  const badGw = await handleLungGateway(
    req('/v1/commands/cancel', { method: 'POST', body: JSON.stringify({ id: 'i-1' }) }),
    baseCfg({
      authenticate: approvedAuth(),
      gatewayUrl: 'https://gw.test',
      fetch: async () => new Response('<html>oops</html>', { status: 200 })
    })
  );
  assert.equal(badGw.status, 502);

  // Supabase PostgREST confirmation_required -> 409
  const confRes = await handleLungGateway(
    req('/v1/commands/cancel', { method: 'POST', body: JSON.stringify({ id: 'i-1' }) }),
    baseCfg({
      authenticate: approvedAuth(),
      fetch: async () =>
        new Response(JSON.stringify({ status: 'confirmation_required', confirmation_id: 'c-1' }), { status: 200 })
    })
  );
  assert.equal(confRes.status, 409);
  assert.equal((await confRes.json()).confirmation_id, 'c-1');
});

// 10. Direct RPC commands & unknown command/route -> 404
await test('direct_rpc_commands_and_404', async () => {
  const rpcCalls = [];
  const cfg = baseCfg({
    authenticate: approvedAuth(),
    rpc: async (name, payload) => {
      rpcCalls.push({ name, payload });
      return { ok: true, data: { applied: true } };
    }
  });

  // answer_ask
  const askRes = await handleLungGateway(
    req('/v1/commands/answer_ask', {
      method: 'POST',
      body: JSON.stringify({ ask_id: 'a-1', choice: 'yes', idempotency_key: 'ik-ask' })
    }),
    cfg
  );
  assert.equal(askRes.status, 200);
  assert.deepEqual(await askRes.json(), { applied: true, idempotency_key: 'ik-ask' });

  // deposit-secret validation
  const badSec = await handleLungGateway(
    req('/v1/commands/deposit-secret', { method: 'POST', body: JSON.stringify({ secret_name: 'K' }) }),
    cfg
  );
  assert.equal(badSec.status, 400);

  // channel-link
  const linkRes = await handleLungGateway(
    req('/v1/commands/channel-link', {
      method: 'POST',
      body: JSON.stringify({ principal_id: 'p-1', external_user_id: 'tg-42' })
    }),
    cfg
  );
  assert.equal(linkRes.status, 200);
  assert.equal(rpcCalls.at(-1).name, 'lung_channel_link_principal');
  assert.equal(rpcCalls.at(-1).payload.p_external_chat_id, 'tg-42');

  // unknown command -> 404
  const unkCmd = await handleLungGateway(
    req('/v1/commands/no-such-cmd', { method: 'POST', body: JSON.stringify({}) }),
    cfg
  );
  assert.equal(unkCmd.status, 404);
  assert.deepEqual(await unkCmd.json(), { error: 'unknown_command', command: 'no-such-cmd' });

  // unknown route -> 404
  const unkRoute = await handleLungGateway(req('/v1/other'), cfg);
  assert.equal(unkRoute.status, 404);
  assert.deepEqual(await unkRoute.json(), { error: 'not_found', path: '/v1/other' });
});

// 11. Steward Chat views (chat.v1 includes after_seq) & streaming send_chat via broker /v1/openrouter/mint
await test('steward_chat_views_and_streaming_send_chat', async () => {
  const { turns, scope, imagesFor } = await import(pathToFileURL(path.resolve('cloud/channels/telegram/src/turn.ts')).href);
  const msg = (message_id, fields) => ({chat:{id:42},from:{id:7},message_id,...fields});
  const forwarded = {forward_origin:{type:'user'},media_group_id:'a'};
  const parts = [msg(1,{text:'compare'}),msg(2,{...forwarded,caption:'first',photo:[{file_id:'tiny',width:1,height:1},{file_id:'big',width:2,height:2}]}),msg(3,{...forwarded,document:{file_id:'doc',mime_type:'image/png'}}),msg(4,{...forwarded,text:'/new'}),msg(5,{text:'which?'})];
  const textOf = m=>m.text ?? m.caption ?? '';
  const batch = turns([...parts].reverse(),textOf);
  assert.equal(batch.length,1);
  assert.deepEqual(batch[0].files,['big','doc']);
  assert.match(batch[0].text,/compare.*first.*image 2.*\/new.*which\?/s);
  assert.notEqual(scope(parts[0]),scope(msg(1,{message_thread_id:1})));
  assert.notEqual(scope(parts[0]),scope(msg(1,{from:{id:8}})));
  assert.equal(turns([parts[1],msg(6,{text:'/new'})],textOf).length,2);
  assert.equal(turns([parts[0],parts[4]],textOf).length,2);
  const media = {big:[255,216,255,1],doc:[137,80,78,71,13,10,26,10,1]};
  const originalFetch = globalThis.fetch;
  let images;
  try {
    globalThis.fetch = async (url,opts) => opts?.body ? Response.json({result:{file_path:'photos/'+JSON.parse(opts.body).file_id}}) : new Response(new Uint8Array(media[url.split('/').at(-1)]));
    images = await imagesFor(batch[0].files,'https://telegram.invalid','fixture');
  } finally { globalThis.fetch=originalFetch; }
  const fetchUrls = [], vision = [];
  const cfg = baseCfg({
    authenticate: async () => ({
      auth_required: true,
      approved: true,
      supabase_url: 'https://supa.example',
      supabase_anon_key: 'anon',
      principal: {
        principal_id: 'p-op',
        email: 'op@example.com',
        display_name: 'Operator',
        memberships: [{ role: 'owner', scope_slug: 'fleet' }]
      }
    }),
    brokerUrl: 'https://broker.example',
    brokerBearerToken: 'broker-tok',
    rpc: async (name) => {
      if (name === 'lung_chat_events_list') {
        return {
          ok: true,
          data: {
            steward: 'steward:fleet',
            project: 'demo',
            title: 'Fleet check',
            status: 'idle',
            last_seq: 2,
            events: [
              { seq: 1, turn: 1, kind: 'user', text: 'status?' },
              { seq: 2, turn: 1, kind: 'assistant', text: 'All green.' }
            ]
          }
        };
      }
      if (name === 'lung_resolve_model_route') {
        return { ok: true, data: { found: true, model_id: 'fast-model' } };
      }
      return { ok: true, data: {} };
    },
    fetch: async (url, init) => {
      fetchUrls.push(String(url));
      if (String(url).endsWith('/v1/openrouter/mint')) {
        return new Response(JSON.stringify({ key: 'or-ephemeral', hash: 'h-1' }), { status: 200 });
      }
      if (String(url).endsWith('/v1/openrouter/revoke')) {
        return new Response(JSON.stringify({ ok: true }), { status: 200 });
      }
      if (String(url).endsWith('/chat/completions')) {
        const content=JSON.parse(init.body).messages.at(-1).content;
        if (Array.isArray(content)) vision.push(content);
        return new Response(
          JSON.stringify({
            choices: [{ message: { content: 'Checking fleet status…' } }],
            usage: { prompt_tokens: 10, completion_tokens: 5 }
          }),
          { status: 200 }
        );
      }
      throw new Error(`unexpected fetch url: ${url}`);
    }
  });

  // GET /v1/views/chat.v1 must include numeric after_seq for gateway.ts decodeChatViewData
  const chatRes = await handleLungGateway(req('/v1/views/chat.v1?session_id=chat-1&after_seq=0'), cfg);
  assert.equal(chatRes.status, 200);
  const chatJson = await chatRes.json();
  assert.equal(chatJson.data.after_seq, 0);
  assert.equal(chatJson.data.last_seq, 2);
  assert.equal(chatJson.data.events.length, 2);

  // POST /v1/commands/send_chat with Accept: text/event-stream must stream SSE and hit /v1/openrouter/mint & /revoke
  const sendRes = await handleLungGateway(
    req('/v1/commands/send_chat', {
      method: 'POST',
      headers: { accept: 'text/event-stream', 'content-type': 'application/json' },
      body: JSON.stringify({ session_id: 'chat-1', steward: 'steward:fleet', project: 'demo', text: batch[0].text, images })
    }),
    cfg
  );
  assert.equal(sendRes.status, 200);
  assert.ok((sendRes.headers.get('content-type') || '').includes('text/event-stream'));
  const sseText = await sendRes.text();
  assert.deepEqual(vision.map(parts=>parts.slice(1).map(x=>x.image_url.url)),[['data:image/jpeg;base64,/9j/AQ==','data:image/png;base64,iVBORw0KGgoB']]);
  assert.ok(vision[0][0].text.includes(batch[0].text));
  assert.ok(!sseText.includes('base64,'));
  assert.ok(sseText.includes('"kind":"status"'), 'expected status event in SSE');
  assert.ok(sseText.includes('"kind":"assistant"'), 'expected assistant event in SSE');
  assert.ok(sseText.includes('"kind":"turnEnd"'), 'expected turnEnd event in SSE');
  assert.ok(fetchUrls.some((u) => u.endsWith('/v1/openrouter/mint')), 'expected /v1/openrouter/mint');
  assert.ok(fetchUrls.some((u) => u.endsWith('/v1/openrouter/revoke')), 'expected /v1/openrouter/revoke');
});

// 12. Continuous Presence (I-21 D4): presence.v1 view, presence_update, blackboard_write + gateway.ts decodePresenceViewData
await test('presence_v1_and_blackboard_commands', async () => {
  const rpcCalls = [];
  const sampleSession = {
    presence_id: 'pres-1',
    session_id: 'chat-pres-1',
    actor_key: 'companion',
    project: 'proj-a',
    channel: 'web',
    status: 'active',
    mode: 'companion',
    summary: 'Reviewing backlog',
    metadata: { source: 'ui' },
    last_heartbeat_at_ms: 1700000001000,
    expires_at_ms: 1700000301000
  };
  const sampleEntry = {
    entry_id: 'bb-1',
    scope_key: 'session:chat-pres-1',
    entry_key: 'focus',
    kind: 'focus',
    value: { topic: 'D4 presence' },
    summary: 'Focusing on D4 presence UI',
    author: 'companion',
    session_id: 'chat-pres-1',
    project: 'proj-a',
    version: 2,
    expires_at_ms: null,
    updated_at_ms: 1700000002000
  };

  const cfg = baseCfg({
    authenticate: approvedAuth(),
    rpc: async (name, payload) => {
      rpcCalls.push({ name, payload });
      if (name === 'lung_presence_v1') {
        return {
          ok: true,
          data: { ok: true, sessions: [sampleSession], blackboard: [sampleEntry] }
        };
      }
      if (name === 'lung_presence_heartbeat') {
        return { ok: true, data: sampleSession };
      }
      if (name === 'lung_blackboard_write') {
        if (payload.p_expected_version === 99) {
          return { ok: false, status: 409, detail: 'conflict: blackboard version mismatch (expected 99, actual 2)' };
        }
        return { ok: true, data: sampleEntry };
      }
      throw new Error(`unexpected rpc: ${name}`);
    }
  });

  // GET /v1/views/presence.v1 -> envelope + GatewayClient decodePresenceViewData
  const presRes = await handleLungGateway(
    req('/v1/views/presence.v1?project=proj-a&scope_key=session:chat-pres-1&session_id=chat-pres-1&limit=25'),
    cfg
  );
  assert.equal(presRes.status, 200);
  const presEnv = await presRes.json();
  assert.equal(presEnv.view, 'presence.v1');
  assert.equal(rpcCalls[0].name, 'lung_presence_v1');
  assert.deepEqual(rpcCalls[0].payload, {
    p_project: 'proj-a',
    p_scope_key: 'session:chat-pres-1',
    p_session_id: 'chat-pres-1',
    p_limit: 25
  });
  const decoded = decodePresenceViewData(presEnv.data);
  assert.equal(decoded.ok, true);
  assert.equal(decoded.sessions.length, 1);
  assert.equal(decoded.sessions[0].actor_key, 'companion');
  assert.equal(decoded.sessions[0].status, 'active');
  assert.equal(decoded.blackboard.length, 1);
  assert.equal(decoded.blackboard[0].kind, 'focus');
  assert.equal(decoded.blackboard[0].version, 2);

  // Fail closed on invalid status/kind in decodePresenceViewData
  assert.throws(
    () => decodePresenceViewData({ sessions: [{ ...sampleSession, status: 'bogus' }], blackboard: [] }),
    /invalid presence status/
  );
  assert.throws(
    () => decodePresenceViewData({ sessions: [], blackboard: [{ ...sampleEntry, kind: 'bogus' }] }),
    /invalid blackboard kind/
  );

  // GatewayClient.presence() end-to-end against handleLungGateway
  const origFetch = globalThis.fetch;
  globalThis.fetch = async (input, init) => {
    const u = typeof input === 'string' ? input : input.url;
    const pathAndQs = u.startsWith('https://edge.test') ? u.slice('https://edge.test'.length) : u;
    return handleLungGateway(req(pathAndQs, init), cfg);
  };
  try {
    const client = new GatewayClient('https://edge.test');
    const clientRes = await client.presence({ project: 'proj-a', session_id: 'chat-pres-1' });
    assert.equal(clientRes.view, 'presence.v1');
    assert.equal(clientRes.data.sessions[0].presence_id, 'pres-1');
    assert.equal(clientRes.data.blackboard[0].entry_id, 'bb-1');

    const updated = await client.updatePresence({
      session_id: 'chat-pres-1',
      status: 'active',
      mode: 'companion',
      project: 'proj-a',
      summary: 'Reviewing backlog'
    });
    assert.equal(updated.session_id, 'chat-pres-1');

    const written = await client.writeBlackboard({
      scope_key: 'session:chat-pres-1',
      entry_key: 'focus',
      kind: 'focus',
      summary: 'Focusing on D4 presence UI',
      expected_version: 1
    });
    assert.equal(written.version, 2);
  } finally {
    globalThis.fetch = origFetch;
  }

  // POST /v1/commands/presence_update validation -> 400 on invalid status
  const badStatus = await handleLungGateway(
    req('/v1/commands/presence_update', {
      method: 'POST',
      body: JSON.stringify({ session_id: 'chat-pres-1', status: 'flying' })
    }),
    cfg
  );
  assert.equal(badStatus.status, 400);

  // POST /v1/commands/blackboard_write CAS conflict -> 409
  const conflictRes = await handleLungGateway(
    req('/v1/commands/blackboard_write', {
      method: 'POST',
      body: JSON.stringify({
        scope_key: 'session:chat-pres-1',
        entry_key: 'focus',
        kind: 'focus',
        expected_version: 99
      })
    }),
    cfg
  );
  assert.equal(conflictRes.status, 409);
});

// 13. Voice Slice 4 (I-22): E.164 phone channel linking & voice-pin command
await test('phone_channel_linking_and_voice_pin', async () => {
  const rpcCalls = [];
  const cfg = baseCfg({
    authenticate: approvedAuth(),
    rpc: async (name, payload) => {
      rpcCalls.push({ name, payload });
      if (name === 'lung_channel_link_principal') {
        return {
          ok: true,
          data: {
            ok: true,
            link_id: 'link-phone-1',
            channel_kind: payload.p_channel_kind,
            external_user_id: payload.p_external_user_id
          }
        };
      }
      if (name === 'lung_voice_set_pin') {
        if (payload.p_principal_id === 'p-missing') {
          return { ok: false, status: 404, detail: 'not_found: principal not found' };
        }
        if (payload.p_principal_id === 'p-forbidden') {
          return { ok: false, status: 403, detail: 'forbidden: owner required' };
        }
        return {
          ok: true,
          data: {
            ok: true,
            principal_id: payload.p_principal_id,
            has_voice_pin: true
          }
        };
      }
      throw new Error(`unexpected rpc: ${name}`);
    }
  });

  // Invalid channel_kind -> 400
  const badKind = await handleLungGateway(
    req('/v1/commands/channel-link', {
      method: 'POST',
      body: JSON.stringify({ principal_id: 'p-1', channel_kind: 'fax', external_user_id: '+14155550100' })
    }),
    cfg
  );
  assert.equal(badKind.status, 400);
  assert.match((await badKind.json()).detail, /invalid channel_kind/);

  // Invalid phone E.164 -> 400 (no leading +, too short, letters)
  for (const badNum of ['4155550100', '+123', '+04155550100', '+1415abc0100']) {
    const res = await handleLungGateway(
      req('/v1/commands/channel-link', {
        method: 'POST',
        body: JSON.stringify({ principal_id: 'p-1', channel_kind: 'phone', external_user_id: badNum })
      }),
      cfg
    );
    assert.equal(res.status, 400, `expected 400 for ${badNum}`);
    assert.match((await res.json()).detail, /valid E\.164/);
  }

  // Invalid phone external_chat_id -> 400
  const badChat = await handleLungGateway(
    req('/v1/commands/channel-link', {
      method: 'POST',
      body: JSON.stringify({
        principal_id: 'p-1',
        channel_kind: 'phone',
        external_user_id: '+14155550100',
        external_chat_id: 'not-e164'
      })
    }),
    cfg
  );
  assert.equal(badChat.status, 400);
  assert.match((await badChat.json()).detail, /external_chat_id must be valid E\.164/);

  // Valid phone link normalizes whitespace/dashes/parens & defaults external_chat_id to normalized number
  const okPhone = await handleLungGateway(
    req('/v1/commands/channel-link', {
      method: 'POST',
      body: JSON.stringify({
        principal_id: 'p-1',
        channel_kind: ' PHONE ',
        external_user_id: '+1 (415) 555-0100',
        display_handle: 'Alice Cell'
      })
    }),
    cfg
  );
  assert.equal(okPhone.status, 200);
  const okPhoneJson = await okPhone.json();
  assert.equal(okPhoneJson.link_id, 'link-phone-1');
  assert.equal(okPhoneJson.channel_kind, 'phone');
  assert.equal(okPhoneJson.external_user_id, '+14155550100');
  assert.deepEqual(rpcCalls.at(-1), {
    name: 'lung_channel_link_principal',
    payload: {
      p_actor_email: 'alice@example.com',
      p_principal_id: 'p-1',
      p_channel_kind: 'phone',
      p_external_user_id: '+14155550100',
      p_external_chat_id: '+14155550100',
      p_display_handle: 'Alice Cell'
    }
  });

  // voice-pin: missing principal_id or pin -> 400
  const missingPin = await handleLungGateway(
    req('/v1/commands/voice-pin', {
      method: 'POST',
      body: JSON.stringify({ principal_id: 'p-1', pin: '   ' })
    }),
    cfg
  );
  assert.equal(missingPin.status, 400);

  // voice-pin: invalid PIN format (too short, too long, non-digits) -> 400
  for (const badPin of ['123', '1234567890123', '12ab']) {
    const res = await handleLungGateway(
      req('/v1/commands/voice-pin', {
        method: 'POST',
        body: JSON.stringify({ principal_id: 'p-1', pin: badPin })
      }),
      cfg
    );
    assert.equal(res.status, 400, `expected 400 for pin ${badPin}`);
    assert.match((await res.json()).detail, /4 to 12 digits/);
  }

  // voice-pin: RPC error status mapping (403 forbidden, 404 not_found)
  const pin403 = await handleLungGateway(
    req('/v1/commands/voice-pin', {
      method: 'POST',
      body: JSON.stringify({ principal_id: 'p-forbidden', pin: '1234' })
    }),
    cfg
  );
  assert.equal(pin403.status, 403);
  assert.equal((await pin403.json()).error, 'voice_pin_failed');

  const pin404 = await handleLungGateway(
    req('/v1/commands/voice-pin', {
      method: 'POST',
      body: JSON.stringify({ principal_id: 'p-missing', pin: '123456' })
    }),
    cfg
  );
  assert.equal(pin404.status, 404);

  // voice-pin: valid 4-12 digit PIN -> 200 & GatewayClient linkChannel/setVoicePin round-trip
  const origFetch = globalThis.fetch;
  globalThis.fetch = async (input, init) => {
    const u = typeof input === 'string' ? input : input.url;
    const pathAndQs = u.startsWith('https://edge.test') ? u.slice('https://edge.test'.length) : u;
    return handleLungGateway(req(pathAndQs, init), cfg);
  };
  try {
    const client = new GatewayClient('https://edge.test');
    const linked = await client.linkChannel({
      principal_id: 'p-1',
      channel_kind: 'phone',
      external_user_id: '+1 415-555-0199'
    });
    assert.equal(linked.ok, true);
    assert.equal(linked.channel_kind, 'phone');
    assert.equal(linked.external_user_id, '+14155550199');

    const pinRes = await client.setVoicePin({
      principal_id: 'p-1',
      pin: '482910'
    });
    assert.deepEqual(pinRes, { ok: true, principal_id: 'p-1', has_voice_pin: true });
    assert.deepEqual(rpcCalls.at(-1), {
      name: 'lung_voice_set_pin',
      payload: {
        p_actor_email: 'alice@example.com',
        p_principal_id: 'p-1',
        p_pin: '482910'
      }
    });
  } finally {
    globalThis.fetch = origFetch;
  }
});

// 14. Platform Coherency (I-22): unified scope_id === project_id routing across edge-gateway & gateway.ts
await test('unified_scope_id_project_id_routing', async () => {
  const rpcCalls = [];
  const bucketStore = new Map();
  const bucket = {
    async put(key, value, opts) {
      bucketStore.set(key, { value, opts });
    },
    async get() {
      return null;
    }
  };

  // Membership carries project_id === scope_id without scope_slug matching
  const projectUuid = '11111111-1111-4111-8111-111111111111';
  const cfg = baseCfg({
    authenticate: async () => ({
      auth_required: true,
      approved: true,
      supabase_url: 'https://proj.supabase.co',
      supabase_anon_key: 'anon-key',
      principal: {
        id: 'p-1',
        email: 'alice@example.com',
        memberships: [{ scope_slug: 'proj-a', scope_id: projectUuid, project_id: projectUuid, role: 'operator' }]
      }
    }),
    attachmentsBucket: bucket,
    domainViewProviders: { 'domain.ops.health.v1': 'https://provider.test/health' },
    fetch: async (u) => {
      const parsed = new URL(u);
      return new Response(
        JSON.stringify({
          view: 'domain.ops.health.v1',
          tenant: 'acme',
          project: parsed.searchParams.get('project'),
          as_of_ms: 1700000000000,
          freshness: 'live',
          data: { ok: true }
        }),
        { status: 200 }
      );
    },
    rpc: async (name, payload) => {
      rpcCalls.push({ name, payload });
      if (name === 'lung_gateway_attachments_for_actor') {
        return {
          ok: true,
          data: {
            is_owner: false,
            scopes: [{ scope_id: projectUuid, slug: 'proj-a', title: 'Project A', kind: 'project' }],
            attachments: [
              {
                attachment_id: 'att-scope',
                ask_id: null,
                scope_id: projectUuid,
                filename: 'notes.txt',
                content_type: 'text/plain',
                byte_size: 5,
                created_at_ms: 1700000000000
              }
            ]
          }
        };
      }
      if (name === 'lung_gateway_attachment_create') {
        return { ok: true, data: { id: 'att-up', scope_id: payload.p_scope_id } };
      }
      return { ok: true, data: { ok: true } };
    }
  });

  // 1) Domain view access authorized by project_id === scope_id
  const domByUuid = await handleLungGateway(
    req(`/v1/views/domain.ops.health.v1?project=${projectUuid}`),
    cfg
  );
  assert.equal(domByUuid.status, 200);
  assert.equal((await domByUuid.json()).project, projectUuid);

  // Also authorized when membership only provides project_id (legacy shape)
  const domLegacyMem = await handleLungGateway(
    req(`/v1/views/domain.ops.health.v1?project=${projectUuid}`),
    baseCfg({
      ...cfg,
      authenticate: async () => ({
        auth_required: true,
        approved: true,
        supabase_url: null,
        supabase_anon_key: null,
        principal: {
          id: 'p-1',
          email: 'alice@example.com',
          memberships: [{ scope_slug: 'other', project_id: projectUuid, role: 'viewer' }]
        }
      })
    })
  );
  assert.equal(domLegacyMem.status, 200);

  // 2) GET /v1/attachments?project_id=... resolves p_scope_id; scope_id takes precedence when both provided
  const attByProj = await handleLungGateway(req(`/v1/attachments?project_id=${projectUuid}`), cfg);
  assert.equal(attByProj.status, 200);
  assert.equal(rpcCalls.at(-1).name, 'lung_gateway_attachments_for_actor');
  assert.equal(rpcCalls.at(-1).payload.p_scope_id, projectUuid);

  const attBoth = await handleLungGateway(
    req(`/v1/attachments?scope_id=${projectUuid}&project_id=22222222-2222-4222-8222-222222222222`),
    cfg
  );
  assert.equal(attBoth.status, 200);
  assert.equal(rpcCalls.at(-1).payload.p_scope_id, projectUuid);

  // 3) POST /v1/attachments accepts project_id fallback and maps to p_scope_id
  const form = new FormData();
  form.append('file', new File(['hello'], 'scope.txt', { type: 'text/plain' }));
  form.append('project_id', projectUuid);
  const upRes = await handleLungGateway(req('/v1/attachments', { method: 'POST', body: form }), cfg);
  assert.equal(upRes.status, 201);
  assert.equal(rpcCalls.at(-1).name, 'lung_gateway_attachment_create');
  assert.equal(rpcCalls.at(-1).payload.p_scope_id, projectUuid);

  // 4) Commands accept either scope_id or project_id and normalize to the expected RPC param
  const cmdCases = [
    {
      cmd: 'auth-invite',
      body: { email: 'new@example.com', display_name: 'New', project_id: projectUuid, role: 'operator' },
      rpcName: 'lung_gateway_auth_invite',
      field: 'p_scope_id',
      expected: projectUuid
    },
    {
      cmd: 'auth-set-role',
      body: { principal_id: 'p-2', project_id: projectUuid, role: 'operator' },
      rpcName: 'lung_gateway_auth_set_role',
      field: 'p_scope_id',
      expected: projectUuid
    },
    {
      cmd: 'goal-upsert',
      body: { slug: 'g-1', title: 'Goal 1', scope_id: projectUuid },
      rpcName: 'lung_gateway_goal_upsert',
      field: 'p_project_id',
      expected: projectUuid
    },
    {
      cmd: 'initiative-upsert',
      body: { slug: 'i-1', title: 'Init 1', goal_id: 'g-1', scope_id: projectUuid },
      rpcName: 'lung_gateway_initiative_upsert',
      field: 'p_project_id',
      expected: projectUuid
    },
    {
      cmd: 'metric-record',
      body: { metric_key: 'k-1', value: 42, scope_id: projectUuid },
      rpcName: 'lung_gateway_record_metric',
      field: 'p_project_id',
      expected: projectUuid
    }
  ];

  for (const c of cmdCases) {
    const res = await handleLungGateway(
      req(`/v1/commands/${c.cmd}`, { method: 'POST', body: JSON.stringify(c.body) }),
      cfg
    );
    assert.equal(res.status, 200, `${c.cmd} expected 200`);
    const last = rpcCalls.at(-1);
    assert.equal(last.name, c.rpcName);
    assert.equal(last.payload[c.field], c.expected, `${c.cmd} ${c.field}`);
  }

  // 5) gateway.ts helpers: resolveCanonicalScopeId, decodeScopeViewData, listScopedAttachments
  assert.equal(resolveCanonicalScopeId('  ', projectUuid), projectUuid);
  assert.equal(resolveCanonicalScopeId(projectUuid, 'other'), projectUuid);
  assert.equal(resolveCanonicalScopeId(null, undefined), null);

  const scopeView = decodeScopeViewData({
    root_scope_id: 'root-1',
    selected_scope_id: projectUuid,
    nodes: [
      {
        kind: 'project',
        slug: 'proj-a',
        title: 'Project A',
        project_id: projectUuid,
        budget_pico: null,
        slot_cap: 4,
        status: 'paused'
      }
    ],
    edges: [],
    objective_links: [],
    rollups: [],
    deliverables: [
      {
        deliverable_id: 'del-1',
        item_id: 'item-1',
        project_id: projectUuid,
        commit_sha: 'abc123',
        commit_summary: 'ship',
        files_changed: [],
        recorded_at: '2026-12-08T00:00:00Z'
      }
    ],
    smells: []
  });
  assert.equal(scopeView.nodes[0].scope_id, projectUuid);
  assert.equal(scopeView.nodes[0].project_id, projectUuid);
  assert.equal(scopeView.deliverables[0].scope_id, projectUuid);
  assert.equal(scopeView.deliverables[0].project_id, projectUuid);

  const origFetch = globalThis.fetch;
  globalThis.fetch = async (input, init) => {
    const u = typeof input === 'string' ? input : input.url;
    const pathAndQs = u.startsWith('https://edge.test') ? u.slice('https://edge.test'.length) : u;
    return handleLungGateway(req(pathAndQs, init), cfg);
  };
  try {
    const client = new GatewayClient('https://edge.test');
    const listed = await client.listScopedAttachments({ projectId: projectUuid });
    assert.equal(listed.attachments.length, 1);
    assert.equal(listed.attachments[0].scope_id, projectUuid);
    assert.equal(listed.attachments[0].project_id, projectUuid);
    assert.equal(rpcCalls.at(-1).name, 'lung_gateway_attachments_for_actor');
    assert.equal(rpcCalls.at(-1).payload.p_scope_id, projectUuid);
  } finally {
    globalThis.fetch = origFetch;
  }
});


// 15. Platform Coherency (I-22): PlanningOntology closed-enum validation in edge-gateway & gateway.ts decoders
await test('planning_ontology_closed_enums', async () => {
  const rpcCalls = [];
  let rejectRpc = false;
  const cfg = baseCfg({
    authenticate: approvedAuth(),
    rpc: async (name, payload) => {
      if (rejectRpc) {
        throw new Error(`RPC ${name} must not be called on invalid enum`);
      }
      rpcCalls.push({ name, payload });
      if (name === 'lung_gateway_auth_invite' || name === 'lung_gateway_auth_set_status') {
        return { ok: true, data: { principals: [], scopes: [], audit: [] } };
      }
      if (name === 'lung_gateway_auth_set_role') {
        return { ok: true, data: { principals: [], scopes: [], audit: [] } };
      }
      if (name === 'lung_channel_link_principal') {
        return {
          ok: true,
          data: {
            ok: true,
            link_id: 'link-1',
            channel_kind: payload.p_channel_kind,
            external_user_id: payload.p_external_user_id
          }
        };
      }
      return { ok: true, data: { ok: true } };
    }
  });

  // A. edge-gateway.ts command handlers fail closed (400) before calling RPC
  rejectRpc = true;
  const badCommands = [
    {
      cmd: 'auth-invite',
      body: { email: 'a@example.com', kind: 'robot', role: 'viewer' },
      match: /invalid principal kind/
    },
    {
      cmd: 'auth-invite',
      body: { email: 'a@example.com', kind: 'human', role: 'superuser' },
      match: /invalid role/
    },
    {
      cmd: 'auth-set-role',
      body: { principal_id: 'p-1', scope_id: 's-1', role: 'root' },
      match: /invalid role/
    },
    {
      cmd: 'auth-set-status',
      body: { principal_id: 'p-1', status: 'deleted' },
      match: /invalid principal status/
    },
    {
      cmd: 'initiative-upsert',
      body: { slug: 'i-1', title: 'Init', goal_id: '' },
      match: /slug, title, and goal_id are required/
    },
    {
      cmd: 'initiative-upsert',
      body: { slug: 'i-1', title: 'Init', goal_id: 'g-1', status: 'waiting_decision' },
      match: /invalid initiative status/
    },
    {
      cmd: 'initiative-set-status',
      body: { slug: 'i-1', status: '' },
      match: /slug and status are required/
    },
    {
      cmd: 'initiative-set-status',
      body: { slug: 'i-1', status: 'unknown_state' },
      match: /invalid initiative status/
    },
    {
      cmd: 'kr-upsert',
      body: { goal_id: 'g-1', metric_key: 'k', label: 'L', comparator: '!=' },
      match: /invalid comparator/
    },
    {
      cmd: 'channel-link',
      body: { principal_id: 'p-1', channel_kind: 'irc', external_user_id: 'alice' },
      match: /invalid channel_kind/
    }
  ];

  for (const tc of badCommands) {
    const res = await handleLungGateway(
      req(`/v1/commands/${tc.cmd}`, { method: 'POST', body: JSON.stringify(tc.body) }),
      cfg
    );
    assert.equal(res.status, 400, `${tc.cmd} expected 400 for ${JSON.stringify(tc.body)}`);
    const json = await res.json();
    assert.equal(json.error, 'bad_request');
    assert.match(json.detail, tc.match);
  }

  // B. Valid closed enums normalize and reach RPC
  rejectRpc = false;
  const okCommands = [
    {
      cmd: 'auth-invite',
      body: { email: 'bot@example.com', kind: 'AGENT', role: 'OPERATOR' },
      rpcName: 'lung_gateway_auth_invite',
      check: (p) => {
        assert.equal(p.p_kind, 'agent');
        assert.equal(p.p_role, 'operator');
      }
    },
    {
      cmd: 'auth-set-role',
      body: { principal_id: 'p-1', scope_id: 's-1', role: 'ADMIN' },
      rpcName: 'lung_gateway_auth_set_role',
      check: (p) => assert.equal(p.p_role, 'admin')
    },
    {
      cmd: 'auth-set-status',
      body: { principal_id: 'p-1', status: 'SUSPENDED' },
      rpcName: 'lung_gateway_auth_set_status',
      check: (p) => assert.equal(p.p_status, 'suspended')
    },
    {
      cmd: 'initiative-upsert',
      body: { slug: 'i-1', title: 'Init', goal_id: 'g-1', status: 'proposed' },
      rpcName: 'lung_gateway_initiative_upsert',
      check: (p) => assert.equal(p.p_status, 'proposed')
    },
    {
      cmd: 'initiative-set-status',
      body: { slug: 'i-1', status: 'waiting_decision' },
      rpcName: 'lung_gateway_initiative_set_status',
      check: (p) => assert.equal(p.p_status, 'waiting_decision')
    },
    {
      cmd: 'initiative-set-status',
      body: { slug: 'i-1', status: 'blocked' },
      rpcName: 'lung_gateway_initiative_set_status',
      check: (p) => assert.equal(p.p_status, 'blocked')
    },
    {
      cmd: 'kr-upsert',
      body: { goal_id: 'g-1', metric_key: 'k', label: 'L', comparator: '>=' },
      rpcName: 'lung_gateway_kr_upsert',
      check: (p) => assert.equal(p.p_comparator, '>=')
    },
    {
      cmd: 'channel-link',
      body: { principal_id: 'p-1', channel_kind: 'WEBRTC', external_user_id: 'rtc-1' },
      rpcName: 'lung_channel_link_principal',
      check: (p) => assert.equal(p.p_channel_kind, 'webrtc')
    }
  ];

  for (const tc of okCommands) {
    const res = await handleLungGateway(
      req(`/v1/commands/${tc.cmd}`, { method: 'POST', body: JSON.stringify(tc.body) }),
      cfg
    );
    assert.equal(res.status, 200, `${tc.cmd} expected 200 for ${JSON.stringify(tc.body)}`);
    const last = rpcCalls.at(-1);
    assert.equal(last.name, tc.rpcName);
    tc.check(last.payload);
  }

  // C. gateway.ts closed-enum decoders: accept canonical values, fail closed with GatewayError(502, 'decode_error')
  const decoderCases = [
    { fn: asInitiativeStatus, valid: ['proposed', 'active', 'waiting_decision', 'blocked', 'paused', 'completed', 'abandoned'], bad: 'stale' },
    { fn: asNextStep, valid: ['plan_items', 'dispatch_ready', 'wait_for_ask', 'wait_for_upstream', 'verify_outcome', 'close', 'none'], bad: 'skip' },
    { fn: asWaitingOnKind, valid: ['none', 'ask', 'upstream_project', 'item_block', 'capacity', 'hold'], bad: 'human' },
    { fn: asItemStatus, valid: ['draft', 'ready', 'queued', 'claimed', 'landed', 'blocked', 'cancelled'], bad: 'held' },
    { fn: asBacklogItemState, valid: ['draft', 'ready', 'queued', 'claimed', 'landed', 'blocked', 'cancelled', 'held'], bad: 'archived' },
    { fn: asChannelKind, valid: ['telegram', 'slack', 'sms', 'email', 'phone', 'webrtc'], bad: 'fax' },
    { fn: asScopeAssignmentType, valid: ['tenant', 'organisation', 'portfolio', 'project'], bad: 'workspace' },
    { fn: asChatEventKind, valid: ['user', 'status', 'thinking', 'toolCall', 'toolResult', 'assistant', 'usage', 'turnEnd', 'refusal'], bad: 'system' }
  ];

  for (const dc of decoderCases) {
    for (const v of dc.valid) {
      assert.equal(dc.fn(v), v);
    }
    assert.throws(
      () => dc.fn(dc.bad),
      (err) => err instanceof GatewayError && err.status === 502 && err.code === 'decode_error'
    );
    assert.throws(
      () => dc.fn(123),
      (err) => err instanceof GatewayError && err.status === 502 && err.code === 'decode_error'
    );
  }

  // D. End-to-end GatewayClient view decoding fails closed on invalid PlanningOntology enums
  assert.throws(
    () =>
      decodeUsersViewData({
        principals: [
          {
            principal_id: 'p-1',
            kind: 'human',
            display_name: 'Alice',
            email: 'alice@example.com',
            status: 'active',
            created_at_ms: 1,
            memberships: [],
            channel_links: [{ channel_kind: 'fax', display_handle: 'x' }]
          }
        ],
        scopes: [],
        audit: []
      }),
    (err) => err instanceof GatewayError && err.code === 'decode_error'
  );

  let viewPayload = null;
  const viewCfg = baseCfg({
    authenticate: approvedAuth(),
    rpc: async (name) => {
      if (name === 'lung_chat_events_list') return { ok: true, data: viewPayload };
      return { ok: true, data: viewPayload };
    }
  });
  const origFetch = globalThis.fetch;
  globalThis.fetch = async (input, init) => {
    const u = typeof input === 'string' ? input : input.url;
    const pathAndQs = u.startsWith('https://edge.test') ? u.slice('https://edge.test'.length) : u;
    return handleLungGateway(req(pathAndQs, init), viewCfg);
  };
  try {
    const client = new GatewayClient('https://edge.test');

    viewPayload = {
      goals: [],
      initiatives: [
        { initiative_id: 'i-1', slug: 'I-1', goal_slug: null, title: 'T', status: 'bogus', next_step: 'none', waits_on: '', priority: 0 }
      ],
      open_asks: []
    };
    await assert.rejects(() => client.register(), (e) => e instanceof GatewayError && e.code === 'decode_error');

    viewPayload = {
      initiative: {
        initiative_id: 'i-1',
        slug: 'I-1',
        goal_slug: null,
        title: 'T',
        summary: '',
        status: 'active',
        next_step: 'plan_items',
        next_step_note: '',
        waiting_on_kind: 'bogus_wait',
        waiting_on_ref: '',
        waiting_ask_id: null,
        priority: 0
      },
      items: [],
      open_asks: []
    };
    await assert.rejects(() => client.initiativeDetail('I-1'), (e) => e instanceof GatewayError && e.code === 'decode_error');

    viewPayload = {
      decisions: [
        {
          decision_id: 'd-1',
          decision_number: 1,
          scope_type: 'bogus_scope',
          scope_id: 's-1',
          areas: [],
          title: 'D1',
          status: 'accepted',
          decided_at: null,
          superseded_by: null,
          sections: {}
        }
      ],
      answered_asks: []
    };
    await assert.rejects(() => client.decisionsLog(), (e) => e instanceof GatewayError && e.code === 'decode_error');

    viewPayload = {
      steward: 'steward:fleet',
      project: 'demo',
      title: 'Chat',
      status: 'idle',
      last_seq: 1,
      events: [{ seq: 1, turn: 1, kind: 'bogus_event', text: 'hi' }]
    };
    await assert.rejects(() => client.chat('chat-1'), (e) => e instanceof GatewayError && e.code === 'decode_error');
  } finally {
    globalThis.fetch = origFetch;
  }
});

console.log(JSON.stringify({ ok: true, cases: ran }));
EOF

out=$("$NODE_BIN" "$T/run-tests.mjs")
echo "$out" | grep -q '"ok":true' || { echo "test_edge_gateway: unexpected output: $out" >&2; exit 1; }
cases=$(echo "$out" | "$NODE_BIN" -e 'const d = JSON.parse(require("fs").readFileSync(0, "utf8")); console.log(d.cases);')
for _ in $(seq 1 "$cases"); do
  ran_case
done

ran_done test_edge_gateway
