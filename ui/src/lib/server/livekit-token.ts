/**
 * Zero-dependency Web Crypto HS256 LiveKit AccessToken JWT minter (Decision 0087).
 * Works identically in Cloudflare Workers, Node 26, and Deno without `jsonwebtoken` or `livekit-server-sdk`.
 */

function b64url(input: Uint8Array | string): string {
	const bytes = typeof input === 'string' ? new TextEncoder().encode(input) : input;
	let bin = '';
	for (let i = 0; i < bytes.length; i++) bin += String.fromCharCode(bytes[i]);
	return btoa(bin).replace(/\+/g, '-').replace(/\//g, '_').replace(/=+$/g, '');
}

export interface LiveKitTokenGrant {
	apiKey: string;
	apiSecret: string;
	identity: string;
	name?: string;
	roomName: string;
	metadata?: string;
	ttlSeconds?: number;
}

export async function mintLiveKitToken(grant: LiveKitTokenGrant): Promise<string> {
	const now = Math.floor(Date.now() / 1000);
	const ttl = Math.max(60, Math.min(grant.ttlSeconds ?? 3600, 14400));
	const header = { alg: 'HS256', typ: 'JWT' };
	const payload: Record<string, unknown> = {
		iss: grant.apiKey,
		sub: grant.identity,
		nbf: now - 5,
		exp: now + ttl,
		name: grant.name ?? grant.identity,
		video: {
			roomJoin: true,
			room: grant.roomName,
			canPublish: true,
			canSubscribe: true,
			canPublishData: true
		}
	};
	if (grant.metadata) payload.metadata = grant.metadata;

	const signingInput = `${b64url(JSON.stringify(header))}.${b64url(JSON.stringify(payload))}`;
	const key = await crypto.subtle.importKey(
		'raw',
		new TextEncoder().encode(grant.apiSecret),
		{ name: 'HMAC', hash: 'SHA-256' },
		false,
		['sign']
	);
	const sig = new Uint8Array(await crypto.subtle.sign('HMAC', key, new TextEncoder().encode(signingInput)));
	return `${signingInput}.${b64url(sig)}`;
}
