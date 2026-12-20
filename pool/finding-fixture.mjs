// L36 only. Real broker handler over verified loopback TLS. The provider
// management plane is in memory; inference goes only to scripts/mock-serve.
import { createServer as tls } from 'node:https';
import { createServer as http, request } from 'node:http';
import { randomUUID } from 'node:crypto';
import { readFileSync, appendFileSync, writeFileSync } from 'node:fs';
import { handleBrokerRequest } from '../cloud/broker/src/index.ts';

const [dir, project, item, port, scenario] = process.argv.slice(2);
const record = event => appendFileSync(`${dir}/events`, `${event}\n`);
const listen = server => new Promise(resolve => server.listen(0, '127.0.0.1', () => resolve(server.address().port)));
const secret = value => ({get: async () => value});
const env = {
  FINDING_AUTHORITY: {project, allowance_id:'budget-right', credential_ref:'fixture-right'},
  FINDING_BEARER_TOKEN: secret('synthetic-supervisor'), OPENROUTER_MGMT_KEY: secret('synthetic-management'),
  OPENROUTER_API_BASE: 'https://provider.invalid',
};
let key;
const hash = randomUUID();
async function manage(url, init) {
  if (init.headers.authorization !== 'Bearer synthetic-management') return new Response(null, {status:403});
  if (url === 'https://provider.invalid/keys' && init.method === 'POST' && !key) {
    const sent = JSON.parse(init.body);
    if (sent.name !== `${project}:${item}` || sent.limit !== 0.125) return new Response(null, {status:400});
    key = randomUUID();
    record('mint');
    return Response.json({key, data:{...sent, hash, limit_reset:null}});
  }
  if (key && init.method === 'DELETE' && url === `https://provider.invalid/keys/${hash}`) {
    key = undefined;
    record('revoked');
    return Response.json({deleted:true});
  }
  return new Response(null, {status:400});
}
const broker = tls({cert:readFileSync(`${dir}/cert`), key:readFileSync(`${dir}/tls-key`)}, async (req,res) => {
  const chunks = [];
  for await (const chunk of req) chunks.push(chunk);
  const result = await handleBrokerRequest(new Request(`https://localhost${req.url}`, {
    method:req.method, headers:req.headers, body:Buffer.concat(chunks),
  }), env, {fetch:manage});
  if (!result.ok) record(`broker_${result.status}`);
  if (scenario === 'lost' && req.url.endsWith('/revoke') && result.ok) {
    record('ack_lost');
    res.destroy();
    return;
  }
  res.writeHead(result.status, {'content-type':'application/json'});
  res.end(await result.text());
});
const model = http(async (req,res) => {
  if (!key || req.headers.authorization !== `Bearer ${key}` || req.method !== 'POST' || req.url !== '/v1/chat/completions') {
    record(!key || req.headers.authorization !== `Bearer ${key}` ? 'wrong_key' : 'wrong_route');
    res.writeHead(403).end(); return;
  }
  const chunks = [];
  for await (const chunk of req) chunks.push(chunk);
  const body = Buffer.concat(chunks);
  if (body.includes(key) || body.includes('synthetic-supervisor') || body.includes('synthetic-management')) {
    record('credential_in_body'); res.writeHead(400).end(); return;
  }
  const observed = new Promise(resolve => process.once('SIGUSR2', resolve));
  record('authorized');
  if (scenario === 'cancel') return; // Hold until the supervisor stops the reviewer.
  await observed; // Only answer once the Captain has observed the live lease.
  const upstream = request({hostname:'127.0.0.1', port:Number(port), path:req.url, method:'POST',
    headers:{'content-type':'application/json','content-length':body.length}}, reply => {
    res.writeHead(reply.statusCode, reply.headers); reply.pipe(res);
  });
  upstream.end(body);
});
const ports = [await listen(broker), await listen(model)];
writeFileSync(`${dir}/ports`, ports.join(' ') + '\n');
