"""
Self-hosted Lung Voice Channel Adapter (Decision 0087 / LungSpec.VoiceChannel).

Pure audio transport + VAD/barge-in + STT/TTS adapter — ZERO duplicate agent logic, ZERO duplicate
prompts, ZERO duplicate tool definitions, and ZERO direct LLM calls.

Every spoken turn routes through our ONE shared Lung gateway (the exact same backend as Web & Telegram):
  - `steward` profile      -> POST /v1/commands/send_chat + SSE /v1/views/chat.v1/stream
  - `product_user` profile -> POST /api/ask/sessions/<session_id>/messages (SSE)

Because our Lung gateway owns the agent loop, tools, guardrails, spend accounting, auto-titling,
and Postgres `0027` chat persistence, a caller can talk over WebRTC or SIP phone and immediately
see or continue the exact same conversation in the Web UI or Telegram.
"""
from __future__ import annotations

import asyncio
import json
import logging
import os
import time
import uuid
from typing import Any

import httpx
from livekit.agents import Agent, AgentSession, AutoSubscribe, JobContext, WorkerOptions, cli, llm
from livekit.plugins import openai, silero
from livekit.plugins.openai import tts as openai_tts

logger = logging.getLogger("lung.voice")


class LungGatewayStream(llm.LLMStream):
    """Streams assistant text deltas from our shared Lung gateway SSE into LiveKit's sentence-buffered TTS."""

    def __init__(
        self,
        parent: "LungGatewayLLM",
        *,
        chat_ctx: llm.ChatContext,
        tools: list[Any],
        conn_options: Any,
    ) -> None:
        super().__init__(parent, chat_ctx=chat_ctx, tools=tools, conn_options=conn_options)
        self._parent = parent

    def _latest_user_text(self) -> str:
        items = getattr(self._chat_ctx, "items", None) or getattr(self._chat_ctx, "messages", [])
        for item in reversed(items):
            if getattr(item, "role", None) == "user":
                txt = getattr(item, "text_content", None)
                if callable(txt):
                    txt = txt()
                if isinstance(txt, str) and txt.strip():
                    return txt.strip()
                content = getattr(item, "content", None)
                if isinstance(content, str) and content.strip():
                    return content.strip()
                if isinstance(content, list):
                    joined = " ".join(str(p) for p in content if isinstance(p, str)).strip()
                    if joined:
                        return joined
        return ""

    async def _run(self) -> None:
        user_text = self._latest_user_text()
        if not user_text:
            return
        req_id = f"lung-{uuid.uuid4().hex[:12]}"
        headers: dict[str, str] = {"content-type": "application/json"}
        if self._parent.gateway_token:
            headers["authorization"] = f"Bearer {self._parent.gateway_token}"
        if self._parent.actor_email:
            headers["x-lung-voice-email"] = self._parent.actor_email

        async with httpx.AsyncClient(timeout=None) as client:
            if self._parent.profile == "steward":
                # 1. Start/continue turn on the shared Lung gateway using direct SSE streaming
                #    so assistant text arrives as soon as the turn completes (no second roundtrip).
                stream_headers = {**headers, "accept": "text/event-stream"}
                async with client.stream(
                    "POST",
                    f"{self._parent.gateway_url}/v1/commands/send_chat",
                    headers=stream_headers,
                    json={
                        "session_id": self._parent.session_id,
                        "steward": self._parent.steward,
                        "project": self._parent.project,
                        "text": user_text,
                    },
                ) as sse:
                    if not sse.is_success:
                        self._emit_text(req_id, f"Sorry, I could not reach the steward gateway (HTTP {sse.status_code}).")
                        return
                    async for line in sse.aiter_lines():
                        if not line.startswith("data:"):
                            continue
                        try:
                            payload = json.loads(line[5:].strip())
                        except json.JSONDecodeError:
                            continue
                        ev = payload.get("event") if isinstance(payload, dict) and "event" in payload else payload
                        if not isinstance(ev, dict):
                            continue
                        seq = ev.get("seq")
                        if isinstance(seq, int) and seq > self._parent.last_seq:
                            self._parent.last_seq = seq
                        kind = ev.get("kind")
                        if kind == "assistant" and isinstance(ev.get("text"), str) and ev["text"].strip():
                            self._emit_text(req_id, ev["text"].strip())
                        elif kind == "refusal" and isinstance(ev.get("reason"), str):
                            self._emit_text(req_id, f"Request refused: {ev['reason']}")
                            return
                        elif kind == "turnEnd":
                            if ev.get("outcome") == "failed" and isinstance(ev.get("reason"), str):
                                self._emit_text(req_id, f"Sorry, I hit an error: {ev['reason']}")
                            return
            else:
                # Product user (e.g. Ask Loamis): exact same SSE endpoint used by Web & Telegram
                # Note: sanitize underscores -> hyphens so session_id satisfies strict [a-zA-Z0-9-]+ validators.
                safe_sid = self._parent.session_id.replace("_", "-")
                ask_url = f"{self._parent.app_url}/api/ask/sessions/{safe_sid}/messages"
                async with client.stream("POST", ask_url, headers=headers, json={"text": user_text}) as sse:
                    if not sse.is_success:
                        self._emit_text(req_id, f"Sorry, I could not reach the assistant (HTTP {sse.status_code}).")
                        return
                    emitted = False
                    async for line in sse.aiter_lines():
                        if not line.startswith("data:"):
                            continue
                        try:
                            ev = json.loads(line[5:].strip())
                        except json.JSONDecodeError:
                            continue
                        if not isinstance(ev, dict):
                            continue
                        kind = ev.get("kind")
                        if kind == "assistant" and isinstance(ev.get("text"), str) and ev["text"].strip():
                            emitted = True
                            self._emit_text(req_id, ev["text"].strip())
                        elif kind == "turnEnd":
                            if ev.get("outcome") == "failed" and isinstance(ev.get("reason"), str):
                                emitted = True
                                self._emit_text(req_id, f"Sorry, I hit an error: {ev['reason']}")
                            return
                    if not emitted:
                        logger.warning("voice ask SSE returned 0 assistant chunks for url=%s", ask_url)

    def _emit_text(self, req_id: str, text: str) -> None:
        self._event_ch.send_nowait(
            llm.ChatChunk(
                id=req_id,
                delta=llm.ChoiceDelta(role="assistant", content=text),
            )
        )


class LungGatewayLLM(llm.LLM):
    """Thin LiveKit LLM plugin delegating 100% of reasoning, tools, and persistence to our shared Lung gateway."""

    def __init__(
        self,
        *,
        profile: str,
        session_id: str,
        steward: str,
        project: str | None,
        gateway_url: str,
        app_url: str,
        gateway_token: str,
        actor_email: str = "",
    ) -> None:
        super().__init__()
        self.profile = profile
        self.session_id = session_id
        self.steward = steward
        self.project = project
        self.gateway_url = gateway_url.rstrip("/")
        self.app_url = app_url.rstrip("/")
        self.gateway_token = gateway_token
        self.actor_email = actor_email
        self.last_seq = 0

    def chat(
        self,
        *,
        chat_ctx: llm.ChatContext,
        tools: list[Any] | None = None,
        conn_options: Any = None,
        **kwargs: Any,
    ) -> LungGatewayStream:
        return LungGatewayStream(self, chat_ctx=chat_ctx, tools=tools or [], conn_options=conn_options)


async def _call_rpc(fn: str, payload: dict[str, Any]) -> dict[str, Any] | None:
    supa_url = os.environ.get("LUNG_SUPABASE_URL", "").strip().rstrip("/")
    supa_key = os.environ.get("LUNG_SUPABASE_SECRET_KEY", "").strip()
    db_url = os.environ.get("LUNG_DATABASE_URL", "").strip()
    if supa_url and supa_key:
        async with httpx.AsyncClient(timeout=10.0) as client:
            r = await client.post(
                f"{supa_url}/rest/v1/rpc/{fn}",
                headers={"apikey": supa_key, "authorization": f"Bearer {supa_key}", "content-type": "application/json"},
                json=payload,
            )
            return r.json() if r.is_success else None
    if db_url:
        import psycopg

        args_sql = ", ".join(f"{k} => %({k})s" for k in payload.keys())
        params = {k: (json.dumps(v) if isinstance(v, (dict, list)) else v) for k, v in payload.items()}
        with psycopg.connect(db_url, autocommit=True) as conn:
            row = conn.execute(f"select public.{fn}({args_sql})", params).fetchone()
            return row[0] if row else None
    return None


async def entrypoint(ctx: JobContext) -> None:
    await ctx.connect(auto_subscribe=AutoSubscribe.AUDIO_ONLY)
    participant = await ctx.wait_for_participant()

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
    actor_email = str(meta.get("email") or "").strip().lower()
    steward = f"steward:{project}" if project else "steward:fleet"

    is_sip = bool(participant.identity.startswith("sip_") or participant.attributes.get("sip.phoneNumber"))
    sip_e164 = ""
    sip_principal_id = ""
    sip_can_steward = False
    if is_sip:
        # SIP fail-closed caller check via lung_channel_resolve_principal('phone', e164)
        sip_e164 = str(participant.attributes.get("sip.phoneNumber") or "").strip()
        resolved = await _call_rpc(
            "lung_channel_resolve_principal",
            {"p_channel_kind": "phone", "p_external_user_id": sip_e164},
        )
        if not resolved or not resolved.get("linked"):
            logger.info("Refusing unlinked SIP caller %s", sip_e164)
            await ctx.room.disconnect()
            return
        actor_email = str(resolved.get("email") or actor_email).strip().lower()
        sip_principal_id = str(resolved.get("principal_id") or "").strip()
        roles = resolved.get("roles") if isinstance(resolved.get("roles"), list) else []
        sip_can_steward = any(
            isinstance(r, dict) and r.get("role") in ("owner", "admin", "operator")
            for r in roles
        )
        if not project:
            env_proj = os.environ.get("LUNG_VOICE_STEWARD_PROJECT", "").strip()
            if env_proj:
                project = env_proj
                steward = f"steward:{project}"
        # Fail closed: SIP callers ALWAYS start as product_user until DTMF PIN verifies via lung_voice_verify_sip_pin.
        profile = "product_user" 

    api_key = os.environ.get("OPENROUTER_API_KEY", "").strip()
    base_url = os.environ.get("OPENROUTER_BASE_URL", "https://openrouter.ai/api/v1").strip()
    # Resolve STT & TTS from Postgres project_model_routes (falling back to app-wide `_default` via 0030)
    stt_route = await _call_rpc("lung_resolve_model_route", {"p_project": project or "_default", "p_model_class": "stt"}) or {}
    tts_route = await _call_rpc("lung_resolve_model_route", {"p_project": project or "_default", "p_model_class": "tts"}) or {}
    stt_model = (stt_route.get("model_id") if stt_route.get("found") else None) or os.environ.get("LUNG_VOICE_STT_MODEL", "x-ai/grok-stt-2.0").strip()
    tts_model = (tts_route.get("model_id") if tts_route.get("found") else None) or os.environ.get("LUNG_VOICE_TTS_MODEL", "qwen/qwen3-tts-1.7b").strip()
    tts_params = tts_route.get("params") if isinstance(tts_route.get("params"), dict) else {}
    tts_voice = str(tts_params.get("voice") or os.environ.get("LUNG_VOICE_TTS_VOICE", "default")).strip()
    gateway_url = os.environ.get("LUNG_GATEWAY_URL", "http://127.0.0.1:8787").strip()
    app_url = os.environ.get("LUNG_APP_URL", gateway_url).strip()
    gateway_token = (
        os.environ.get("LUNG_GATEWAY_TOKEN", "").strip()
        or os.environ.get("LIVEKIT_API_SECRET", "").strip()
    )

    lung_llm = LungGatewayLLM(
        profile=profile,
        session_id=session_id,
        steward=steward,
        project=project,
        gateway_url=gateway_url,
        app_url=app_url,
        gateway_token=gateway_token,
        actor_email=actor_email,
    )

    # OpenRouter TTS models stream raw audio (not OpenAI's proprietary stream_format="sse").
    # Register the resolved TTS model in livekit-plugins-openai's AUDIO_STREAM_MODELS set so
    # it sends stream_format="audio" instead of "sse" (which OpenRouter rejects with HTTP 404).
    if hasattr(openai_tts, "AUDIO_STREAM_MODELS") and isinstance(openai_tts.AUDIO_STREAM_MODELS, set):
        openai_tts.AUDIO_STREAM_MODELS.add(tts_model)

    session = AgentSession(
        vad=silero.VAD.load(),
        stt=openai.STT(model=stt_model, api_key=api_key, base_url=base_url),
        llm=lung_llm,
        tts=openai.TTS(model=tts_model, voice=tts_voice, api_key=api_key, base_url=base_url),
    )

    started_at = time.monotonic()
    disconnected = asyncio.Event()

    def _on_disconnect(*_args: Any) -> None:
        disconnected.set()

    ctx.room.on("disconnected", _on_disconnect)
    session.on("close", _on_disconnect)
    session.on(
        "user_input_transcribed",
        lambda ev: logger.info(
            "voice STT transcribed room=%s final=%s text=%r",
            ctx.room.name,
            getattr(ev, "is_final", None),
            getattr(ev, "transcript", ""),
        ),
    )

    logger.info(
        "voice session starting room=%s profile=%s session_id=%s stt=%s tts=%s(%s)",
        ctx.room.name,
        profile,
        session_id,
        stt_model,
        tts_model,
        tts_voice,
    )
    # SIP DTMF PIN step-up (Decision 0087 Slice 4 / LungSpec.VoiceChannel.sip_steward_without_pin_refused):
    # Buffer sip_dtmf_received digits; '#' submits, '*' clears; never log plaintext PIN digits.
    if is_sip and sip_can_steward and sip_principal_id:
        dtmf_buf: list[str] = []
        dtmf_lock = asyncio.Lock()

        async def _verify_sip_pin(pin_value: str) -> None:
            res = await _call_rpc(
                "lung_voice_verify_sip_pin",
                {
                    "p_principal_id": sip_principal_id,
                    "p_pin": pin_value,
                    "p_caller_e164": sip_e164 or None,
                    "p_project": project,
                },
            )
            if isinstance(res, dict) and res.get("verified") is True and res.get("profile") == "steward":
                lung_llm.profile = "steward"
                logger.info("SIP steward step-up verified room=%s principal=%s", ctx.room.name, sip_principal_id)
                await session.say("Steward mode unlocked. Go ahead.", allow_interruptions=True, add_to_chat_ctx=False)
                return
            reason = res.get("reason") if isinstance(res, dict) else "verify_failed"
            logger.info("SIP steward step-up refused room=%s principal=%s reason=%s", ctx.room.name, sip_principal_id, reason)
            if reason == "pin_locked":
                await session.say("Too many incorrect PIN attempts. PIN is locked.", allow_interruptions=True, add_to_chat_ctx=False)
            elif reason == "pin_not_set":
                await session.say("No voice PIN is configured for this account.", allow_interruptions=True, add_to_chat_ctx=False)
            else:
                await session.say("Invalid PIN. Press your PIN followed by pound to unlock steward mode.", allow_interruptions=True, add_to_chat_ctx=False)

        async def _handle_dtmf(ev: Any) -> None:
            if lung_llm.profile == "steward":
                return
            if hasattr(ev, "participant") and getattr(ev, "participant", None) is not None:
                p_ident = getattr(ev.participant, "identity", None)
                if p_ident and p_ident != participant.identity:
                    return
            digit = str(getattr(ev, "digit", "") or "").strip()
            if not digit:
                code = getattr(ev, "code", None)
                if isinstance(code, int):
                    digit = {10: "*", 11: "#"}.get(code, str(code) if 0 <= code <= 9 else "")
            if not digit:
                return
            pin_to_verify: str | None = None
            async with dtmf_lock:
                if digit == "*":
                    dtmf_buf.clear()
                    return
                if digit == "#":
                    if dtmf_buf:
                        pin_to_verify = "".join(dtmf_buf)
                        dtmf_buf.clear()
                elif digit.isdigit() and len(dtmf_buf) < 12:
                    dtmf_buf.append(digit)
            if pin_to_verify is not None:
                await _verify_sip_pin(pin_to_verify)

        def _on_sip_dtmf(ev: Any) -> None:
            asyncio.create_task(_handle_dtmf(ev))

        ctx.room.on("sip_dtmf_received", _on_sip_dtmf)

    await session.start(agent=Agent(instructions=""), room=ctx.room)
    try:
        if is_sip and sip_can_steward and sip_principal_id:
            greeting = "Loamis connected. Enter your steward PIN followed by pound to unlock steward mode, or speak normally."
        elif lung_llm.profile == "steward":
            greeting = "Steward connected. Go ahead."
        else:
            greeting = "Loamis connected. How can I help?"
        await session.say(greeting, allow_interruptions=True, add_to_chat_ctx=False)
    except Exception:
        logger.exception("voice greeting failed room=%s", ctx.room.name)
    try:
        await disconnected.wait()
    finally:
        if call_id:
            await _call_rpc(
                "lung_voice_call_end",
                {
                    "p_call_id": call_id,
                    "p_status": "completed",
                    "p_duration_seconds": max(0, int(time.monotonic() - started_at)),
                },
            )


if __name__ == "__main__":
    cli.run_app(WorkerOptions(entrypoint_fnc=entrypoint))
