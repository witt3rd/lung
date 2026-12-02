// Browser-side Supabase Auth OAuth (Google & GitHub) PKCE + session storage helpers.
// Zero external dependencies; uses standard Web Crypto and fetch APIs.

export type OAuthProvider = "google" | "github";

export interface StoredAuthSession {
  access_token: string;
  refresh_token: string | null;
  expires_at: number | null;
}

const SESSION_STORAGE_KEY = "lung_auth_session_v1";
const PKCE_VERIFIER_KEY = "lung_pkce_verifier_v1";

function toBase64Url(bytes: Uint8Array): string {
  let bin = "";
  for (let i = 0; i < bytes.length; i++) {
    bin += String.fromCharCode(bytes[i]);
  }
  return btoa(bin).replace(/\+/g, "-").replace(/\//g, "_").replace(/=+$/, "");
}

export function generateCodeVerifier(): string {
  const bytes = new Uint8Array(32);
  crypto.getRandomValues(bytes);
  return toBase64Url(bytes);
}

export async function computeCodeChallenge(verifier: string): Promise<string> {
  const data = new TextEncoder().encode(verifier);
  const digest = await crypto.subtle.digest("SHA-256", data);
  return toBase64Url(new Uint8Array(digest));
}

export function loadStoredSession(): StoredAuthSession | null {
  try {
    const raw = localStorage.getItem(SESSION_STORAGE_KEY);
    if (!raw) return null;
    const parsed = JSON.parse(raw) as Partial<StoredAuthSession>;
    if (typeof parsed.access_token !== "string" || !parsed.access_token) return null;
    return {
      access_token: parsed.access_token,
      refresh_token: typeof parsed.refresh_token === "string" ? parsed.refresh_token : null,
      expires_at: typeof parsed.expires_at === "number" ? parsed.expires_at : null,
    };
  } catch {
    return null;
  }
}

export function saveStoredSession(session: StoredAuthSession): void {
  try {
    localStorage.setItem(SESSION_STORAGE_KEY, JSON.stringify(session));
  } catch {
    // ignore storage quota errors
  }
}

export function clearStoredSession(): void {
  try {
    localStorage.removeItem(SESSION_STORAGE_KEY);
    sessionStorage.removeItem(PKCE_VERIFIER_KEY);
  } catch {
    // ignore
  }
}

export async function startOAuthLogin(
  supabaseUrl: string,
  provider: OAuthProvider,
  redirectTo: string,
): Promise<void> {
  const cleanUrl = supabaseUrl.replace(/\/+$/, "");
  const verifier = generateCodeVerifier();
  const challenge = await computeCodeChallenge(verifier);
  try {
    sessionStorage.setItem(PKCE_VERIFIER_KEY, verifier);
  } catch {
    // ignore
  }
  const qs = new URLSearchParams({
    provider,
    redirect_to: redirectTo,
    code_challenge: challenge,
    code_challenge_method: "s256",
  });
  window.location.assign(`${cleanUrl}/auth/v1/authorize?${qs.toString()}`);
}

export async function exchangePkceCode(
  supabaseUrl: string,
  anonKey: string,
  authCode: string,
): Promise<StoredAuthSession> {
  const cleanUrl = supabaseUrl.replace(/\/+$/, "");
  let verifier = "";
  try {
    verifier = sessionStorage.getItem(PKCE_VERIFIER_KEY) ?? "";
    sessionStorage.removeItem(PKCE_VERIFIER_KEY);
  } catch {
    verifier = "";
  }
  if (!verifier) {
    throw new Error("Missing PKCE verifier for OAuth callback.");
  }
  const res = await fetch(`${cleanUrl}/auth/v1/token?grant_type=pkce`, {
    method: "POST",
    headers: {
      "Content-Type": "application/json",
      apikey: anonKey,
    },
    body: JSON.stringify({ auth_code: authCode, code_verifier: verifier }),
  });
  const body = (await res.json().catch(() => null)) as Record<string, unknown> | null;
  if (!res.ok || !body || typeof body.access_token !== "string") {
    const msg =
      (body && typeof body.error_description === "string" && body.error_description) ||
      (body && typeof body.msg === "string" && body.msg) ||
      `OAuth token exchange failed (${res.status})`;
    throw new Error(msg);
  }
  const expiresIn = typeof body.expires_in === "number" ? body.expires_in : null;
  const session: StoredAuthSession = {
    access_token: body.access_token,
    refresh_token: typeof body.refresh_token === "string" ? body.refresh_token : null,
    expires_at: expiresIn !== null ? Math.floor(Date.now() / 1000) + expiresIn : null,
  };
  saveStoredSession(session);
  return session;
}

export function parseImplicitHash(hash: string): StoredAuthSession | null {
  const raw = hash.startsWith("#") ? hash.slice(1) : hash;
  if (!raw) return null;
  const params = new URLSearchParams(raw);
  const accessToken = params.get("access_token");
  if (!accessToken) return null;
  const refreshToken = params.get("refresh_token");
  const expiresInRaw = params.get("expires_in");
  const expiresIn = expiresInRaw && /^\d+$/.test(expiresInRaw) ? Number(expiresInRaw) : null;
  const session: StoredAuthSession = {
    access_token: accessToken,
    refresh_token: refreshToken || null,
    expires_at: expiresIn !== null ? Math.floor(Date.now() / 1000) + expiresIn : null,
  };
  saveStoredSession(session);
  return session;
}

export async function refreshAuthSession(
  supabaseUrl: string,
  anonKey: string,
  refreshToken: string,
): Promise<StoredAuthSession | null> {
  const cleanUrl = supabaseUrl.replace(/\/+$/, "");
  const res = await fetch(`${cleanUrl}/auth/v1/token?grant_type=refresh_token`, {
    method: "POST",
    headers: {
      "Content-Type": "application/json",
      apikey: anonKey,
    },
    body: JSON.stringify({ refresh_token: refreshToken }),
  });
  if (!res.ok) return null;
  const body = (await res.json().catch(() => null)) as Record<string, unknown> | null;
  if (!body || typeof body.access_token !== "string") return null;
  const expiresIn = typeof body.expires_in === "number" ? body.expires_in : null;
  const session: StoredAuthSession = {
    access_token: body.access_token,
    refresh_token: typeof body.refresh_token === "string" ? body.refresh_token : refreshToken,
    expires_at: expiresIn !== null ? Math.floor(Date.now() / 1000) + expiresIn : null,
  };
  saveStoredSession(session);
  return session;
}

export async function logoutSupabase(
  supabaseUrl: string,
  anonKey: string,
  accessToken: string | null,
): Promise<void> {
  clearStoredSession();
  if (!supabaseUrl || !accessToken) return;
  const cleanUrl = supabaseUrl.replace(/\/+$/, "");
  await fetch(`${cleanUrl}/auth/v1/logout`, {
    method: "POST",
    headers: {
      apikey: anonKey,
      Authorization: `Bearer ${accessToken}`,
    },
  }).catch(() => undefined);
}
