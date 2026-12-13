"""Pluggable external TTS clause streamer with generation-counter barge-in cancellation.

Mirrors `LungSpec.PresenceChannel` (`startSpeaking`, `onBargeIn`, `shouldDeliverChunk`).
Zero product- or persona-specific strings.
"""

from __future__ import annotations

import asyncio
import json
import re
import urllib.request
from dataclasses import dataclass
from typing import Awaitable, Callable, List, Optional

_CLAUSE_SPLIT_RE = re.compile(r"(?<=[.!?;:\n])\s+")
_MARKDOWN_STRIP_RE = re.compile(r"[`*_~#>\[\]]+")


def sanitize_for_tts(text: str) -> str:
    """Strip markdown punctuation and collapse whitespace for clean TTS synthesis."""
    cleaned = _MARKDOWN_STRIP_RE.sub(" ", text)
    return " ".join(cleaned.split()).strip()


def split_clauses(text: str) -> List[str]:
    """Deterministically segment text into speakable clauses."""
    clean = sanitize_for_tts(text)
    if not clean:
        return []
    return [c.strip() for c in _CLAUSE_SPLIT_RE.split(clean) if c.strip()]


@dataclass
class PresenceState:
    generation: int = 0
    speaking: bool = False
    echo_gate_open: bool = True

    def start_speaking(self) -> int:
        self.generation += 1
        self.speaking = True
        self.echo_gate_open = False
        return self.generation

    def finish_speaking(self) -> None:
        self.speaking = False
        self.echo_gate_open = True

    def on_barge_in(self) -> int:
        self.generation += 1
        self.speaking = False
        self.echo_gate_open = True
        return self.generation

    def should_deliver_chunk(self, chunk_gen: int) -> bool:
        return self.speaking and chunk_gen == self.generation

    def should_accept_mic_audio(self, barge_in_detected: bool) -> bool:
        if self.speaking and not self.echo_gate_open:
            return barge_in_detected
        return True


class TtsClauseStreamer:
    """Streams clauses to a configurable HTTP `POST /synthesize` endpoint (24 kHz mono PCM16)."""

    def __init__(
        self,
        tts_url: str,
        state: PresenceState,
        play_pcm24k: Callable[[bytes], Awaitable[None]],
        voice: str = "default",
        synth_fn: Optional[Callable[[str, str], bytes]] = None,
    ) -> None:
        self.tts_url = tts_url.rstrip("/")
        self.state = state
        self.play_pcm24k = play_pcm24k
        self.voice = voice
        self._synth_fn = synth_fn or self._http_synthesize

    def _http_synthesize(self, clause: str, voice: str) -> bytes:
        req = urllib.request.Request(
            f"{self.tts_url}/synthesize",
            data=json.dumps({"text": clause, "voice": voice, "sample_rate": 24000, "format": "pcm16"}).encode(),
            headers={"Content-Type": "application/json"},
            method="POST",
        )
        with urllib.request.urlopen(req, timeout=15) as resp:
            return resp.read()

    async def speak_text(self, text: str) -> int:
        """Synthesize and play clauses; returns number of chunks delivered before completion or barge-in."""
        clauses = split_clauses(text)
        if not clauses:
            return 0
        gen = self.state.start_speaking()
        delivered = 0
        try:
            for clause in clauses:
                if not self.state.should_deliver_chunk(gen):
                    break
                pcm = await asyncio.to_thread(self._synth_fn, clause, self.voice)
                if not self.state.should_deliver_chunk(gen):
                    break
                await self.play_pcm24k(pcm)
                delivered += 1
        finally:
            if self.state.generation == gen:
                self.state.finish_speaking()
        return delivered
