"""
Self-hosted Lung Voice Channel Worker (Decision 0087 / LungSpec.VoiceChannel).

Runs a LiveKit Agents cascade over OpenRouter:
  WebRTC / SIP audio -> Silero VAD (barge-in) -> OpenRouter STT -> OpenRouter LLM (+ profile-gated tools) -> sentence-streamed OpenRouter TTS.

Zero hardcoded projects, hosts, or accounts:
- Reads session profile (`steward` vs `product_user`), `project`, `session_id`, and `call_id` from
  LiveKit participant/room metadata (minted fail-closed by `@lung/ui/server` `POST /v1/voice/token`
  or SIP ingress lookup via `public.lung_channel_resolve_principal('phone', e164)`).
- Persists every spoken turn (`user`, `assistant`, `turnEnd`) into `lung.chat_events` (`0027`)
  and closes `lung.voice_calls` (`0028`) on disconnect so calls appear in Web UI & Telegram history.
- Enforces `LungSpec.VoiceChannel` invariants:
  * `product_user` NEVER receives steward/DB/fleet tools.
  * Mutating steward tools (`submit_work`, `set_initiative_status`) require explicit `spoken_confirmed=True`.
"""
from __future__ import annotations

import json
import logging
import os
import time
from typing import Any

import httpx
from livekit.agents import Agent, AgentSession, AutoSubscribe, JobContext, WorkerOptions, cli, function_tool
from livekit.plugins import openai, silero

logger = logging.getLogger("lung.voice")


class LungStorePort:
    """Calls `public.lung_*` RPCs either via Supabase PostgREST or direct Postgres (`LUNG_DATABASE_URL`)."""

    def __init__(self) -> None:
        self.supa_url = os.environ.get("LUNG_SUPABASE_URL", "").strip().rstrip("/")
        self.supa_key = os.environ.get("LUNG_SUPABASE_SECRET_KEY", "").strip()
        self.db_url = os.environ.get("LUNG_DATABASE_URL", "").strip()
        self.gw_url = os.environ.get("LUNG_GATEWAY_URL", "").strip().rstrip("/")
        self.gw_token = os.environ.get("LUNG_GATEWAY_TOKEN", "").strip()

    async def rpc(self, fn: str, payload: dict[str, Any]) -> dict[str, Any] | None:
        if self.supa_url and self.supa_key:
            async with httpx.AsyncClient(timeout=10.0) as client:
                r = await client.post(
                    f"{self.supa_url}/rest/v1/rpc/{fn}",
                    headers={
                        "apikey": self.supa_key,
                        "authorization": f"Bearer {self.supa_key}",
                        "content-type": "application/json",
                    },
                    json=payload,
                )
                if r.is_success:
                    return r.json()
                logger.warning("RPC %s failed: HTTP %s %s", fn, r.status_code, r.text[:200])
                return None
        if self.db_url:
            import psycopg

            args_sql = ", ".join(f"{k} => %({k})s" for k in payload.keys())
            sql = f"select public.{fn}({args_sql})"
            params = {k: (json.dumps(v) if isinstance(v, (dict, list)) else v) for k, v in payload.items()}
            with psycopg.connect(self.db_url, autocommit=True) as conn:
                row = conn.execute(sql, params).fetchone()
                return row[0] if row else None
        return None

    async def append_chat_event(self, session_id: str, seq: int, turn: int, kind: str, payload: dict[str, Any]) -> None:
        await self.rpc(
            "lung_chat_event_append",
            {
                "p_session_id": session_id,
                "p_seq": seq,
                "p_turn": turn,
                "p_kind": kind,
                "p_payload": payload,
            },
        )

    async def end_call(self, call_id: str | None, duration_s: int) -> None:
        if not call_id:
            return
        await self.rpc(
            "lung_voice_call_end",
            {
                "p_call_id": call_id,
                "p_status": "completed",
                "p_duration_seconds": duration_s,
            },
        )


def _steward_instructions(project: str | None) -> str:
    scope = f"project '{project}'" if project else "the full portfolio"
    return (
        f"You are the voice steward for {scope}. Keep spoken answers crisp, natural, and concise "
        "(1 to 3 short sentences unless asked for detail — remember this is a live voice call). "
        "Before calling any mutating tool (submit_work or set_initiative_status), state the exact action "
        "and ask the caller for explicit spoken confirmation, and only pass spoken_confirmed=true after they say yes."
    )


def _product_instructions() -> str:
    return (
        "You are a calm, plain-spoken voice analysis assistant. Keep replies natural and concise for a live phone/voice call. "
        "Provide grounded analysis — never personalized financial or trading advice, and never mention internal engineering jargon or SQL."
    )


class ProductVoiceAgent(Agent):
    """End-user voice agent: zero DB/repo/fleet tools (`LungSpec.VoiceChannel.product_user_never_gets_steward_tools`)."""

    def __init__(self) -> None:
        super().__init__(instructions=_product_instructions())


class StewardVoiceAgent(Agent):
    """Operator/owner voice agent with read-only live fleet inspection and confirmation-gated action tools."""

    def __init__(self, store: LungStorePort, project: str | None) -> None:
        super().__init__(instructions=_steward_instructions(project))
        self._store = store
        self._project = project

    @function_tool
    async def fleet_status(self) -> str:
        """Fetch live fleet KPIs, active workers, and open asks."""
        data = await self._store.rpc("lung_gateway_view", {"p_view": "today.v1", "p_params": {}})
        return json.dumps(data or {"error": "unavailable"})[:3000]

    @function_tool
    async def submit_work(
        self,
        project: str,
        task_kind: str,
        slug: str,
        title: str,
        intent: str,
        files: list[str],
        spoken_confirmed: bool = False,
    ) -> str:
        """Queue a concrete work item (requires explicit spoken confirmation and concrete file paths)."""
        if not spoken_confirmed:
            return "Refused: mutating voice tool requires explicit spoken confirmation first. Ask the caller to confirm."
        clean_files = [f.strip() for f in files if f.strip() and f.strip().lower() != "discover"]
        if not clean_files:
            return "Refused: concrete file paths are required (never 'discover'). Use task_kind='research' under docs/studies/ first."
        if not self._store.gw_url:
            return "Error: LUNG_GATEWAY_URL is not configured on this voice worker."
        headers = {"content-type": "application/json"}
        if self._store.gw_token:
            headers["authorization"] = f"Bearer {self._store.gw_token}"
        async with httpx.AsyncClient(timeout=15.0) as client:
            r = await client.post(
                f"{self._store.gw_url}/v1/commands/submit",
                headers=headers,
                json={
                    "project": project,
                    "task_kind": "research" if task_kind == "research" else "impl",
                    "id": slug,
                    "title": title,
                    "intent": intent,
                    "files": clean_files,
                },
            )
            return f"HTTP {r.status_code}: {r.text[:400]}"


async def entrypoint(ctx: JobContext) -> None:
    await ctx.connect(auto_subscribe=AutoSubscribe.AUDIO_ONLY)
    participant = await ctx.wait_for_participant()
    store = LungStorePort()

    meta: dict[str, Any] = {}
    if participant.metadata:
        try:
            meta = json.loads(participant.metadata)
        except json.JSONDecodeError:
            meta = {}

    profile = meta.get("profile", "product_user")
    project = meta.get("project")
    session_id = meta.get("session_id") or f"voice-{ctx.room.name}"
    call_id = meta.get("call_id")

    # SIP fail-closed check: resolve caller E.164 via lung_channel_resolve_principal('phone', e164)
    if participant.identity.startswith("sip_") or participant.attributes.get("sip.phoneNumber"):
        e164 = participant.attributes.get("sip.phoneNumber", "")
        resolved = await store.rpc(
            "lung_channel_resolve_principal",
            {"p_channel_kind": "phone", "p_external_user_id": e164},
        )
        if not resolved or not resolved.get("linked"):
            logger.info("Refusing unlinked SIP caller %s", e164)
            await ctx.room.disconnect()
            return
        profile = "product_user"  # SIP steward requires explicit DTMF PIN step-up (Slice 4)

    api_key = os.environ.get("OPENROUTER_API_KEY", "").strip()
    base_url = os.environ.get("OPENROUTER_BASE_URL", "https://openrouter.ai/api/v1").strip()
    llm_model = os.environ.get("LUNG_VOICE_LLM_MODEL", "deepseek/deepseek-v4.1-flash-1017").strip()
    stt_model = os.environ.get("LUNG_VOICE_STT_MODEL", "openai/whisper-large-v3").strip()
    tts_model = os.environ.get("LUNG_VOICE_TTS_MODEL", "elevenlabs/eleven_flash_v2_5").strip()
    tts_voice = os.environ.get("LUNG_VOICE_TTS_VOICE", "alloy").strip()

    agent = StewardVoiceAgent(store, project) if profile == "steward" else ProductVoiceAgent()
    session = AgentSession(
        vad=silero.VAD.load(),
        stt=openai.STT(model=stt_model, api_key=api_key, base_url=base_url),
        llm=openai.LLM(model=llm_model, api_key=api_key, base_url=base_url),
        tts=openai.TTS(model=tts_model, voice=tts_voice, api_key=api_key, base_url=base_url),
        allow_interruptions=True,
    )

    started_at = time.monotonic()
    seq = 0
    turn = 1

    @session.on("user_input_transcribed")
    def _on_user(ev: Any) -> None:
        nonlocal seq
        txt = getattr(ev, "transcript", "") or ""
        if getattr(ev, "is_final", True) and txt.strip():
            seq += 1
            ctx.proc.loop.create_task(store.append_chat_event(session_id, seq, turn, "user", {"text": txt.strip()}))

    @session.on("conversation_item_added")
    def _on_assistant(ev: Any) -> None:
        nonlocal seq, turn
        item = getattr(ev, "item", None)
        if getattr(item, "role", None) == "assistant":
            txt = getattr(item, "text_content", "") or ""
            if txt.strip():
                seq += 1
                ctx.proc.loop.create_task(store.append_chat_event(session_id, seq, turn, "assistant", {"text": txt.strip()}))
                turn += 1

    await session.start(agent=agent, room=ctx.room)
    try:
        await session.generate_reply(instructions="Greet the caller warmly in one short sentence and ask how you can help.")
        await ctx.wait_for_disconnect()
    finally:
        await store.end_call(call_id, max(0, int(time.monotonic() - started_at)))


if __name__ == "__main__":
    cli.run_app(WorkerOptions(entrypoint_fnc=entrypoint))
