#!/usr/bin/env python3
"""lung python guest: stock CPython, one JSON line in, one JSON line out.

Adapted from rung's guest (same protocol). The namespace persists across strikes and across guest death
(pickle in LUNG_PY_STORE). Added: a small helper library -- read, write, edit, grep, find, ls, sh -- whose
outputs are *capped* so one strike cannot flood the model's context, with the full text spilled to a file
the agent can page through. The guest runs jailed (bubblewrap): the host is mostly invisible, the workspace is
the only writable tree, there is no network, and a strike has a wall-clock timeout enforced by the host.
"""

from __future__ import annotations

import ast
import fnmatch
import io
import json
import os
import pickle
import re
import subprocess
import sys
import threading
import time
import traceback
from contextlib import redirect_stderr, redirect_stdout
from pathlib import Path
from typing import Any

_store = os.environ.get("LUNG_PY_STORE") or ""
STORE = Path(_store).expanduser() if _store else None
NAMESPACE_PATH = STORE / "namespace.pkl" if STORE else None

def _read_excerpt_bytes() -> int | None:
    raw = os.environ.get("LUNG_EXCERPT_BYTES", "").strip()
    if not raw:
        return None
    try:
        n = int(raw)
        return n if n > 0 else None
    except ValueError:
        return None


EXCERPT_BYTES: int | None = _read_excerpt_bytes()
_spill_n = 0
_told: set[str] = set()   # unpicklable names already reported (say it once, not every strike)
_lock = threading.Lock()  # par() runs helpers in threads: the spill counter and the once-only AGENTS.md notice are the only shared state

PAR_ALLOWED = ("read", "read_many", "rg", "grep", "find", "ls", "sh")


def _spill(text: str) -> str:
    """Write the full text where the agent can page it; return the path."""
    global _spill_n
    base = (STORE / "spill") if STORE else Path("/tmp")
    base.mkdir(parents=True, exist_ok=True)
    with _lock:
        _spill_n += 1
        n = _spill_n
    p = base / f"out-{os.getpid()}-{n}.txt"
    p.write_text(text)
    return str(p)


def _tail(text: str, what: str = "output") -> str:
    """Keep the *end* (errors and results are last) within LUNG_EXCERPT_BYTES; spill the full text."""
    if EXCERPT_BYTES is None:
        return text
    b = text.encode("utf-8", "replace")
    if len(b) <= EXCERPT_BYTES:
        return text
    s = b[-EXCERPT_BYTES:].decode("utf-8", "replace")
    lines = text.count("\n") + 1
    path = _spill(text)
    return f"[{what} truncated: showing the last part of {lines} lines; full text: {path} (read it with read(path, offset=..))]\n{s}"


def _head(text: str, what: str = "output") -> str:
    """Keep the *start* within LUNG_EXCERPT_BYTES; spill the full text."""
    if EXCERPT_BYTES is None:
        return text
    b = text.encode("utf-8", "replace")
    if len(b) <= EXCERPT_BYTES:
        return text
    s = b[:EXCERPT_BYTES].decode("utf-8", "replace")
    lines = text.count("\n") + 1
    return f"[{what} truncated: showing the first part of {lines} lines; full text: {_spill(text)} (read it with read(path, offset=..))]\n{s}"


# ---- nested AGENTS.md: instructions that apply below the workspace -----------------------------------------------------
# The AGENTS.md files on the path *down to* the workspace are in the system text. One *below* it applies only to its subtree, so
# the first time the agent touches a path under it, the helper prepends it to the result (and never again).
_SEEN = {p for p in os.environ.get("LUNG_AGENTS_SEEN", "").split(":") if p}
_BASE = os.getcwd()


def _nested(path: str) -> str:
    with _lock:
        note, paths = _nested_locked(path)
        _SEEN.update(paths)
        return note


def _nested_locked(path: str) -> tuple[str, list[str]]:
    """Prepare the whole notice before consuming any of it. Caller holds _lock."""
    try:
        p = Path(path).expanduser()
        p = p if p.is_absolute() else Path(_BASE) / p
        d = p if p.is_dir() else p.parent
        rel = Path(os.path.normpath(d)).relative_to(_BASE)
    except (ValueError, OSError):
        return "", []
    notes, paths, cur = [], [], Path(_BASE)
    for part in rel.parts:
        cur = cur / part
        f = cur / "AGENTS.md"
        if str(f) not in _SEEN and f.is_file():
            notes.append(f"[AGENTS.md for {cur} applies to this path:\n{f.read_text()}]")
            paths.append(str(f))
    return ("\n".join(notes) + "\n" if notes else ""), paths


# ---- helper library (names injected into the namespace; not persisted) --------------------------------------

def _lines(path: str, offset: int = 1, limit: int | None = None) -> str:
    """The numbered lines of one file, from `offset` (1-based) to its end, or for `limit` lines: the body of `read` and of one
    `read_many` item. Nothing is cut but by the caller's own `limit`: no page cap, no byte cap, no continuation note."""
    p = Path(path).expanduser()
    if p.is_dir():
        return f"{path} is a directory; use ls({path!r})"
    data = p.read_bytes()
    if b"\0" in data[:8192]:
        return f"{path} looks binary ({len(data)} bytes)"
    lines = data.decode("utf-8", "replace").split("\n")
    if lines and lines[-1] == "":
        lines.pop()
    total = len(lines)
    start = max(1, int(offset))
    if start > max(total, 1):
        return f"[offset {start} is past the end: {total} lines]"
    stop = total if limit is None else min(total, start - 1 + max(0, int(limit)))
    return "\n".join(f"{i + 1:>6}\t{lines[i]}" for i in range(start - 1, stop))


_MAX_IMAGE_BYTES = 20 * 1024 * 1024


def _detect_image_mime(data: bytes) -> tuple[str, str] | None:
    if len(data) >= 3 and data[:3] == b"\xff\xd8\xff":
        return ("image/jpeg", "jpg")
    if len(data) >= 8 and data[:8] == b"\x89PNG\r\n\x1a\n":
        return ("image/png", "png")
    if len(data) >= 4 and data[:4] == b"GIF8":
        return ("image/gif", "gif")
    if len(data) >= 12 and data[:4] == b"RIFF" and data[8:12] == b"WEBP":
        return ("image/webp", "webp")
    return None


def read_image(path: str, detail: str = "auto") -> str:
    """Read a JPEG, PNG, WebP, or GIF image (<= 20 MiB), store it out-of-line in the session media
    sidecar directory ($LUNG_MEDIA_DIR or <LUNG_JOURNAL>.media), and return a typed image marker so
    the harness attaches it as an OpenAI-compatible image_url content part on the next model turn."""
    import hashlib
    p = Path(path).expanduser()
    if p.is_dir():
        return f"read_image error: {path} is a directory"
    if not p.exists():
        return f"read_image error: {path} does not exist"
    data = p.read_bytes()
    if len(data) == 0:
        return f"read_image error: {path} is empty (0 bytes)"
    if len(data) > _MAX_IMAGE_BYTES:
        return f"read_image error: {path} exceeds {_MAX_IMAGE_BYTES} byte limit ({len(data)} bytes)"
    detected = _detect_image_mime(data)
    if detected is None:
        return f"read_image error: {path} is not a supported image (expected JPEG, PNG, WebP, or GIF)"
    mime, ext = detected
    digest = hashlib.sha256(data).hexdigest()
    media_dir = os.environ.get("LUNG_MEDIA_DIR", "").strip()
    if not media_dir:
        media_dir = ".lung-media"
    mdir = Path(media_dir)
    mdir.mkdir(parents=True, exist_ok=True)
    out_file = mdir / f"{digest}.{ext}"
    if not out_file.exists():
        out_file.write_bytes(data)
    det = (detail or "auto").strip() or "auto"
    return f"[image: {p.name} ({mime}, sha256:{digest}, detail:{det})]"


def read(path: str, offset: int = 1, limit: int | None = None) -> str:
    """Read a text file WHOLE, as numbered lines from `offset` (1-based). There is no page limit: a long file comes back in full,
    and the harness admits the result like any other (a long one is kept out of line as a pointer), so the reader never cuts it.
    `offset` and an explicit `limit` are there for a caller that asks for a range."""
    body = _lines(path, offset, limit)
    return _nested(path) + body


def recall(handle: int, offset: int = 1, limit: int | None = None) -> str:
    """Read back a text that was moved out of the context (a handle named in an elision note): WHOLE, numbered lines like read()."""
    if STORE is None:
        return "[recall: there is no store in this guest]"
    p = STORE / "handles" / str(int(handle))
    if not p.is_file():
        return f"[recall: no stored text under handle {int(handle)}]"
    return read(str(p), offset, limit)


def _read_item(item: Any) -> str:
    """One `read_many` item: a path (the whole file) or a (path, start, end) range of 1-based lines, both ends included. Anything
    else is an error line for THAT item. The only parsing is of the path and the line numbers the caller states."""
    if not isinstance(item, (tuple, list)):
        return read(os.fspath(item))
    if len(item) not in (2, 3):
        return f"[read_many: {item!r} is not (path, start, end)]"
    path, start = item[0], item[1]
    end = item[2] if len(item) == 3 else None
    if not isinstance(path, (str, os.PathLike)):
        return f"[read_many: {item!r} has no path]"
    if not isinstance(start, int) or isinstance(start, bool) or (end is not None and (not isinstance(end, int) or isinstance(end, bool))):
        return f"[read_many: {os.fspath(path)}: {start!r}..{end!r} is not a line range]"
    if end is None:
        return read(os.fspath(path), start)
    if end < start:
        return f"[read_many: {os.fspath(path)}: the range {start}..{end} ends before it starts]"
    return read(os.fspath(path), start, end - start + 1)


def _item_head(item: Any) -> str:
    """The line that introduces one `read_many` item's text: its path (and, for a range, the lines asked for)."""
    if isinstance(item, (str, os.PathLike)):
        return f"== {os.fspath(item)}"
    if isinstance(item, (tuple, list)) and len(item) in (2, 3) and isinstance(item[0], (str, os.PathLike)):
        end = "" if len(item) == 2 else f"..{item[2]}"
        return f"== {os.fspath(item[0])} lines {item[1]}{end}"
    return f"== {item!r}"


def read_many(items: Any) -> str:
    """Read MANY files in ONE call: `items` is a list whose elements are a path (the whole file) or a (path, start, end) range of
    1-based lines (both ends included). Returns ONE text: every file in the order given, each introduced by its path, with the
    same numbered lines `read` returns. A path that cannot be read is one error line for THAT item and the rest still return.
    No limit on the number of files or on their size (the harness admits the result like any other)."""
    try:
        given = list(items)
    except TypeError:
        return f"[read_many: {items!r} is not a list of paths or (path, start, end) ranges]"
    out = []
    for item in given:
        try:
            body = _read_item(item)
        except (OSError, ValueError) as exc:
            body = f"[read_many: cannot read it: {type(exc).__name__}: {exc}]"
        out.append(_item_head(item) + "\n" + body)
    return "\n\n".join(out) if out else "[read_many: no items]"


def write(path: str, content: str) -> str:
    """Create or overwrite a file (parent directories are created)."""
    note = _nested(path)
    p = Path(path).expanduser()
    p.parent.mkdir(parents=True, exist_ok=True)
    p.write_text(content)
    return note + f"wrote {len(content.encode('utf-8'))} bytes to {path}"


def edit(path: str, old: str, new: str, replace_all: bool = False) -> str:
    """Exact text replacement. `old` must occur exactly once (else it is an error, with the count), unless
    replace_all. Returns a short diff of what changed."""
    p = Path(path).expanduser()
    text = p.read_text()
    if old == "":
        raise ValueError("edit: `old` is empty")
    n = text.count(old)
    if n == 0:
        raise ValueError(f"edit: `old` not found in {path} (match it exactly, including whitespace)")
    if n > 1 and not replace_all:
        raise ValueError(f"edit: `old` occurs {n} times in {path}; add context to make it unique, or pass replace_all=True")
    out = text.replace(old, new) if replace_all else text.replace(old, new, 1)
    import difflib
    d = "\n".join(difflib.unified_diff(text.split("\n"), out.split("\n"), f"a/{path}", f"b/{path}", lineterm="", n=2))
    diff = _head(d, "diff")  # spilling also uses _lock
    with _lock:
        # The target may itself be AGENTS.md. Show the rules in force before the edit.
        note, paths = _nested_locked(path)
        p.write_text(out)
        _SEEN.update(paths)
    return note + diff


def rg(pattern: str, path: str = ".", glob: str | None = None, ignore_case: bool = False,
       literal: bool = False, context: int = 0) -> str:
    """Search with ripgrep. Exit 1 is a clean miss; other errors must reach the caller."""
    args = ["rg", "-n", "--no-heading", "--color", "never"]
    if ignore_case:
        args.append("-i")
    if literal:
        args.append("-F")
    if context:
        args += ["-C", str(context)]
    if glob:
        args += ["-g", glob]
    args += ["--", pattern, path]
    r = subprocess.run(args, capture_output=True, text=True, timeout=60)
    if r.returncode not in (0, 1):
        raise RuntimeError(f"rg exited {r.returncode}: {_tail(r.stderr, 'rg diagnostic')}")
    return _head(r.stdout, "matches") or "(no matches)"


def grep(pattern: str, path: str = ".", glob: str | None = None, ignore_case: bool = False,
         literal: bool = False, context: int = 0) -> str:
    """Compatibility for older callers and installations without ripgrep."""
    try:
        return rg(pattern, path, glob, ignore_case, literal, context)
    except FileNotFoundError:
        rx = re.compile(re.escape(pattern) if literal else pattern, re.I if ignore_case else 0)
        rows = []
        for root, _, files in os.walk(path):
            if "/.git" in root or "/.lake" in root:
                continue
            for f in files:
                if glob and not fnmatch.fnmatch(f, glob):
                    continue
                fp = os.path.join(root, f)
                try:
                    for i, line in enumerate(open(fp, errors="replace"), 1):
                        if rx.search(line):
                            rows.append(f"{fp}:{i}:{line.rstrip()}")
                except OSError:
                    pass
        out = "\n".join(rows)
    return _head(out, "matches") or "(no matches)"


def find(glob: str, path: str = ".") -> str:
    """List files matching a glob (e.g. '**/*.lean'), relative to `path`, sorted."""
    base = Path(path).expanduser()
    hits = sorted(str(p.relative_to(base)) for p in base.glob(glob)
                  if p.is_file() and ".git/" not in str(p) and ".lake/" not in str(p))
    return _head("\n".join(hits), "files") if hits else "(no files)"


def ls(path: str = ".") -> str:
    """List a directory (`/` marks directories)."""
    note = _nested(path)
    p = Path(path).expanduser()
    names = sorted((e.name + ("/" if e.is_dir() else "")) for e in p.iterdir())
    return note + (_head("\n".join(names), "entries") if names else "(empty)")


def _clamp_cmd_timeout(cmd_timeout: float | int | None, remaining_round_budget: float | int | None) -> float | int | None:
    """Clamp `cmd_timeout` to at most `remaining_round_budget` (mirrors `LungSpec.RunLimits.clampCmdTimeoutOpt`)."""
    if remaining_round_budget is None:
        return cmd_timeout
    budget = max(0, remaining_round_budget)
    if cmd_timeout is None:
        return budget
    return min(max(0, cmd_timeout), budget)


def _active_round_budget() -> float | None:
    """Remaining round budget from `LUNG_ROUND_BUDGET_S` when set, else None."""
    raw = os.environ.get("LUNG_ROUND_BUDGET_S", "").strip()
    if not raw:
        return None
    try:
        return max(0.0, float(raw))
    except ValueError:
        return None


def sh(cmd: str, timeout: float | int | None = None, cwd: str | None = None,
       remaining_round_budget: float | int | None = None) -> str:
    """Run a shell command (bash -c). Returns the exit status and the *tail* of the combined output
    (the full output is spilled to a file when long). A command over `timeout` seconds, when one is given,
    is killed, and `timeout` is hard-clamped to at most `remaining_round_budget` (and any active round budget).
    A killed command still reports what it had written, stdout then stderr, before the kill marker."""
    budget = _clamp_cmd_timeout(remaining_round_budget, _active_round_budget())
    effective_timeout = _clamp_cmd_timeout(timeout, budget)
    try:
        r = subprocess.run(["bash", "-c", cmd], capture_output=True, text=True, timeout=effective_timeout, cwd=cwd)
        out = (r.stdout or "") + (r.stderr or "")
        code = r.returncode
    except subprocess.TimeoutExpired as e:
        # TimeoutExpired can carry bytes even with text=True. Decode each stream separately.
        raw = "".join(part.decode("utf-8", "replace") if isinstance(part, (bytes, bytearray)) else (part or "")
                      for part in (e.stdout, e.stderr))
        return _tail(raw, "output") + f"\n[killed: still running after {effective_timeout}s]"
    body = _tail(out.rstrip("\n"), "output")
    return f"[exit {code}]\n{body}" if code != 0 else (body if body else "[exit 0]")


class ParResults(list):
    """The records of one par(): a list of {"ok", "out", "error"}, one per call, in call order. As the last expression it shows as readable text."""

    def text(self) -> str:
        return "\n".join(r["head"] + ("\n" + r["out"] if r["ok"] else f" -> {r['error']}") for r in self)


def _par_call(call: Any) -> str:
    """Run one par item: (name, *args) with an optional trailing dict of keyword arguments, or a bare string (a shell command)."""
    if isinstance(call, str):
        call = ("sh", call)
    if not isinstance(call, (tuple, list)) or not call or not isinstance(call[0], str):
        raise ValueError("a par item is (name, *args[, {kwargs}]) or a shell command string")
    name, args = call[0], list(call[1:])
    kw = dict(args.pop()) if args and isinstance(args[-1], dict) else {}
    if name not in PAR_ALLOWED:
        raise ValueError(f"par runs only {', '.join(PAR_ALLOWED)}, not {name!r}: a write could conflict with a sibling call")
    if name == "sh":
        cmd = kw.get("cmd", args[0] if args else None)
        return sh(
            cmd,
            timeout=kw.get("timeout", args[1] if len(args) > 1 else None),
            cwd=kw.get("cwd", args[2] if len(args) > 2 else None),
            remaining_round_budget=kw.get("remaining_round_budget", args[3] if len(args) > 3 else None),
        )
    return HELPERS[name](*args, **kw)


def par(calls: Any) -> ParResults:
    """Run independent read-only calls CONCURRENTLY and return all results together, in call order, each with its own record.
    par([("read", "a.py"), ("rg", "foo", "src", {"glob": "*.py"}), "git status"]). Only read, read_many, rg, grep, find, ls and sh (a bare string is
    sh) are allowed: they must not depend on each other nor write to the same files. An item that fails (or is not allowed) is one error
    record and hides nothing else. Every item runs; each result is bounded the way the helper bounds its own output."""
    items = list(calls)
    slots: list[Any] = [None] * len(items)

    def work(i: int) -> None:
        try:
            slots[i] = (True, _par_call(items[i]))
        except Exception as exc:  # noqa: BLE001 -- one item's failure is its own record
            slots[i] = (False, f"{type(exc).__name__}: {exc}")

    threads = [threading.Thread(target=work, args=(i,), daemon=True) for i in range(len(items))]
    for t in threads:
        t.start()
    for t in threads:
        t.join()
    res = ParResults()
    for i, call in enumerate(items):
        head = f"[{i}] {call if isinstance(call, str) else (', '.join(map(repr, call)) if isinstance(call, (tuple, list)) else repr(call))}"[:120]
        got = slots[i]
        text = str(got[1])
        res.append({"head": head, "ok": got[0], "out": text if got[0] else "", "error": None if got[0] else text})
    return res


HELPERS = {"read": read, "read_image": read_image, "read_many": read_many, "recall": recall, "write": write, "edit": edit, "rg": rg, "grep": grep, "find": find, "ls": ls, "sh": sh, "par": par}

NS: dict[str, Any] = {"__name__": "__guest__"}


def _install() -> None:
    NS.update(HELPERS)


def _load() -> None:
    """Restore the namespace saved by the last strike (or exit). Format 2 (below) holds one pickle per value, so one value that no longer loads is dropped alone;
    the older format (one pickle of the whole dict) is still read."""
    if NAMESPACE_PATH is None or not NAMESPACE_PATH.is_file():
        return
    try:
        with NAMESPACE_PATH.open("rb") as fh:
            loaded = pickle.load(fh)
        if isinstance(loaded, dict):
            if loaded.get("__v__") == 2:
                mods = loaded.get("modules", {})
                vals = {}
                for key, blob in loaded.get("values", {}).items():
                    try:
                        vals[key] = pickle.loads(blob)
                        _SNAP[key] = (None, blob)
                    except Exception as exc:  # noqa: BLE001
                        sys.stderr.write(f"guest: dropped {key!r} from the saved namespace: {exc}\n")
                for key, first in loaded.get("alias", {}).items():      # two names that held one object still hold one object
                    if first in vals:
                        vals[key] = vals[first]
            else:
                mods = loaded.pop("__modules__", {})
                vals = loaded
            NS.clear()
            NS.update(vals)
            NS.setdefault("__name__", "__guest__")
            import importlib
            for alias, name in mods.items():      # modules are re-imported, not pickled
                try:
                    NS[alias] = importlib.import_module(name)
                except Exception:  # noqa: BLE001
                    pass
    except Exception as exc:  # noqa: BLE001 -- the guest must start even if the pickle is junk
        sys.stderr.write(f"guest: failed to load namespace: {exc}\n")


# ---- saving the namespace ----------------------------------------------------------------------------------------
# Format 2 of namespace.pkl: {"__v__": 2, "values": {name: pickle bytes}, "alias": {name: the name that holds the same object}, "modules": {alias: module name}}. Each value is pickled ONCE per save (the old code pickled
# every value twice and the whole dict again); an immutable value that is the same object as at the last save is not pickled again; the file is not rewritten when no
# value's bytes changed. And a strike that cannot have changed the namespace does not save at all (`_may_change`): saving was ~27 ms per call at 8 MB of namespace.
_SNAP: dict[str, tuple[Any, bytes]] = {}   # name -> (the object when immutable, else None; its pickle at the last save)
_SAVED: dict[str, Any] | None = None       # the payload last written (None: nothing written by this guest yet)
_IMMUTABLE = (str, bytes, int, float, complex, bool, type(None))
# Names that reach the namespace without naming a variable in it.
_DYNAMIC = {"globals", "locals", "vars", "eval", "exec", "compile", "setattr", "delattr", "__import__", "breakpoint"}
_BINDERS = (ast.Import, ast.ImportFrom, ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef, ast.Global, ast.Nonlocal, ast.Delete, ast.Match, ast.ExceptHandler)


def _may_change(code: str) -> bool:
    """False only when the strike CANNOT change what a save would write: its code binds, imports, deletes or defines nothing, uses no dynamic-namespace builtin, and
    names no variable of the namespace (a value changes in place only through a name that holds it, or an alias, which is such a name). The helpers and builtins are not
    variables. Anything unparsable or unclear is True (save)."""
    try:
        for node in ast.walk(ast.parse(code, filename="<strike>", mode="exec")):
            if isinstance(node, _BINDERS):
                return True
            if isinstance(node, ast.Name) and (not isinstance(node.ctx, ast.Load) or node.id in _DYNAMIC or (node.id in NS and node.id not in HELPERS)):
                return True
        return False
    except Exception:  # noqa: BLE001
        return True


def _persist() -> list[str]:
    """Save the namespace now (atomic: temp file, rename). Returns the names that cannot be saved."""
    global _SAVED
    if NAMESPACE_PATH is None:
        return []
    import types
    dropped: list[str] = []
    values: dict[str, bytes] = {}
    alias: dict[str, str] = {}
    held: dict[int, str] = {}
    mods: dict[str, str] = {}
    snap: dict[str, tuple[Any, bytes]] = {}
    for key, value in NS.items():
        if key in HELPERS or key.startswith("__"):
            continue
        if isinstance(value, types.ModuleType):
            mods[key] = value.__name__
            continue
        if not isinstance(value, _IMMUTABLE):
            if id(value) in held:
                alias[key] = held[id(value)]
                continue
            held[id(value)] = key
        old = _SNAP.get(key)
        if isinstance(value, _IMMUTABLE) and old is not None and old[0] is value:
            blob = old[1]                                   # the same immutable object as at the last save
        else:
            try:
                blob = pickle.dumps(value, protocol=pickle.HIGHEST_PROTOCOL)
            except Exception:
                dropped.append(key)
                continue
        values[key] = blob
        snap[key] = (value if isinstance(value, _IMMUTABLE) else None, blob)
    _SNAP.clear()
    _SNAP.update(snap)
    payload = {"__v__": 2, "values": values, "alias": alias, "modules": mods}
    if payload != _SAVED:
        NAMESPACE_PATH.parent.mkdir(parents=True, exist_ok=True)
        tmp = NAMESPACE_PATH.with_suffix(".pkl.tmp")
        with tmp.open("wb") as fh:
            pickle.dump(payload, fh, protocol=pickle.HIGHEST_PROTOCOL)
        tmp.replace(NAMESPACE_PATH)
        _SAVED = payload
    return dropped


def _jsonable(value: Any) -> Any:
    if value is None:
        return None
    if isinstance(value, ParResults):
        return value.text()
    try:
        json.dumps(value)
        return value
    except TypeError:
        return {"repr": repr(value), "type": type(value).__qualname__}


def _split_last_expr(code: str) -> tuple[str | None, ast.expr | None]:
    tree = ast.parse(code, filename="<strike>", mode="exec")
    if not tree.body:
        return code, None
    last = tree.body[-1]
    if not isinstance(last, ast.Expr):
        return code, None
    prelude = ast.Module(body=tree.body[:-1], type_ignores=[])
    prelude_src = ast.unparse(prelude) if prelude.body else None
    return prelude_src, last.value


def _strike(code: str) -> dict[str, Any]:
    stdout, stderr = io.StringIO(), io.StringIO()
    value: Any = None
    dirty = _may_change(code)          # read before the strike runs: a strike that cannot change the namespace is not saved
    try:
        prelude, expr = _split_last_expr(code)
        with redirect_stdout(stdout), redirect_stderr(stderr):
            if prelude:
                exec(compile(prelude, "<strike>", "exec"), NS, NS)
            if expr is not None:
                value = eval(compile(ast.Expression(expr), "<strike>", "eval"), NS, NS)
        dropped = _persist() if dirty else []
        fresh = [d for d in dropped if d not in _told]
        if fresh:
            _told.update(fresh)
            stderr.write("guest: these names cannot be saved between sessions (they live only while this guest runs): " + ", ".join(fresh) + "\n")
        return {"ok": True, "value": _jsonable(value) if expr is not None else None,
                "stdout": stdout.getvalue(), "stderr": stderr.getvalue(), "error": None}
    except SyntaxError:
        return {"ok": False, "value": None, "stdout": stdout.getvalue(), "stderr": stderr.getvalue(),
                "error": traceback.format_exc(limit=3)}
    except BaseException:  # noqa: BLE001 -- includes SystemExit from model code
        try:
            if dirty:
                _persist()
        except Exception:  # noqa: BLE001
            pass
        return {"ok": False, "value": None, "stdout": stdout.getvalue(), "stderr": stderr.getvalue(),
                "error": traceback.format_exc(limit=8)}


def _save_on_exit() -> None:
    """The last save: a strike judged unable to change the namespace is not saved, so whatever it changed behind the guest's back (a thread it started) is saved here."""
    try:
        _persist()
    except Exception as exc:  # noqa: BLE001
        sys.stderr.write(f"guest: could not save the namespace at exit: {exc}\n")


def _handle(msg: dict[str, Any]) -> dict[str, Any]:
    mid = msg.get("id", "")
    op = msg.get("op", "")
    base = {"id": mid, "ok": True, "value": None, "stdout": "", "stderr": "", "error": None}
    if op == "ping":
        return {**base, "value": "pong"}
    if op == "shutdown":
        _save_on_exit()
        return base
    if op == "reset":
        global _SAVED
        _SNAP.clear()
        _SAVED = None
        NS.clear()
        NS["__name__"] = "__guest__"
        _install()
        if NAMESPACE_PATH is not None and NAMESPACE_PATH.exists():
            NAMESPACE_PATH.unlink()
        return base
    if op == "strike":
        result = _strike(str(msg.get("code", "")))
        result["id"] = mid
        return result
    return {**base, "ok": False, "error": f"unknown op: {op!r}"}


def _self_test() -> int:
    global STORE, NAMESPACE_PATH, _SAVED, EXCERPT_BYTES
    import tempfile
    with tempfile.TemporaryDirectory() as tmp:
        STORE = Path(tmp)
        NAMESPACE_PATH = STORE / "namespace.pkl"
        _install()
        r = _strike("x = 1\nx + 1")
        assert r["ok"] and r["value"] == 2, r
        NS.clear(); NS["__name__"] = "__guest__"; _load(); _install()
        assert _strike("x")["value"] == 1
        r = _strike("print('hi')")
        assert r["ok"] and r["stdout"] == "hi\n", r
        assert not _strike("1/0")["ok"]
        f = Path(tmp) / "a.txt"
        assert _strike(f"write({str(f)!r}, 'one\\ntwo\\nthree\\n')")["ok"]
        r = _strike(f"edit({str(f)!r}, 'two', '2')")
        assert r["ok"], r
        assert "2" in _strike(f"read({str(f)!r})")["value"]
        assert not _strike(f"edit({str(f)!r}, 'zzz', 'y')")["ok"]
        assert "exit 3" in _strike("sh('exit 3')")["value"]
        # cmd_timeout <= remaining_round_budget clamp (mirrors LungSpec.RunLimits.clampCmdTimeoutOpt)
        assert _clamp_cmd_timeout(120, 30) == 30
        assert _clamp_cmd_timeout(10, 30) == 10
        assert _clamp_cmd_timeout(None, 30) == 30
        assert _clamp_cmd_timeout(10, 0) == 0
        assert _clamp_cmd_timeout(120, None) == 120
        assert _clamp_cmd_timeout(None, None) is None
        clamped = _strike("sh('sleep 5', timeout=10, remaining_round_budget=0.2)")["value"]
        assert "killed: still running after 0.2s" in clamped, clamped
        clamped_none = _strike("sh('sleep 5', remaining_round_budget=0.2)")["value"]
        assert "killed: still running after 0.2s" in clamped_none, clamped_none
        clamped_zero = _strike("sh('sleep 1', timeout=10, remaining_round_budget=0)")["value"]
        assert "killed: still running after 0s" in clamped_zero, clamped_zero
        os.environ["LUNG_ROUND_BUDGET_S"] = "0.2"
        try:
            clamped_env = _strike("sh('sleep 5', timeout=10)")["value"]
            assert "killed: still running after 0.2s" in clamped_env, clamped_env
        finally:
            os.environ.pop("LUNG_ROUND_BUDGET_S", None)
        EXCERPT_BYTES = 65536
        not_big = _strike("sh('seq 1 5000')")["value"]
        assert "truncated" not in not_big and "5000" in not_big, not_big[:200]
        EXCERPT_BYTES = 4096
        big = _strike("sh('seq 1 5000')")["value"]
        assert "truncated" in big and "5000" in big, big[:200]
        # nested AGENTS.md: announced once, on first touch below the workspace
        global _BASE, _SEEN
        _BASE = tmp; _SEEN = set()
        (Path(tmp) / "sub").mkdir(); (Path(tmp) / "sub" / "AGENTS.md").write_text("SUBRULE")
        (Path(tmp) / "sub" / "f.txt").write_text("x\n")
        first = _strike(f"read({str(Path(tmp) / 'sub' / 'f.txt')!r})")["value"]
        again = _strike(f"read({str(Path(tmp) / 'sub' / 'f.txt')!r})")["value"]
        assert "SUBRULE" in first and "SUBRULE" not in again, (first, again)
        # par: results in call order, one record each, a failing item hides nothing, writes are refused, concurrent, bounded
        g = str(f)
        r = _strike(f"par([('read', {g!r}), ('read', '/nonexistent/x'), 'echo hi', ('write', {g!r}, 'z'), ('nope',), 7])")
        assert r["ok"] and isinstance(r["value"], str), r
        rs = par([("read", g), ("read", "/nonexistent/x"), "echo hi", ("write", g, "z"), ("nope",), 7])
        assert [x["ok"] for x in rs] == [True, False, True, False, False, False], rs
        assert "2" in rs[0]["out"] and "FileNotFoundError" in rs[1]["error"] and rs[2]["out"] == "hi", rs
        assert "write" in rs[3]["error"] and f.read_text().startswith("one"), rs[3]
        t0 = time.monotonic()
        rs = par([("sh", "sleep 1.%d; echo %d" % (9 - i, i)) for i in range(10)])   # more than eight run, the first finishes last, all at once
        assert time.monotonic() - t0 < 3.5, "par is not concurrent"
        assert [x["out"] for x in rs] == [str(i) for i in range(10)] and all(x["ok"] for x in rs), rs
        # nothing is cut but by the one bound every helper has: a long result is shown in part with a pointer to the file that holds the rest
        rs = par([("sh", "head -c 400000 /dev/zero | tr '\\0' y")] * 2)
        assert all("full text:" in x["out"] for x in rs), [len(x["out"]) for x in rs]
        # read: the WHOLE file, whatever its length (no page limit, no continuation note); and many files in one call
        long = Path(tmp) / "long.txt"
        long.write_text("".join(f"L{n}\n" for n in range(1, 2501)))
        whole = _strike(f"read({str(long)!r})")["value"]
        assert whole.count("\n") == 2499 and "  2500\tL2500" in whole and "  1\tL1" in whole and "continue with" not in whole, whole[-200:]
        assert _strike(f"read({str(long)!r}, 2500)")["value"].strip().endswith("2500\tL2500")
        picks = _strike(f"read({str(long)!r}, 3, 2)")["value"].split("\n")
        assert len(picks) == 2 and picks[0].endswith("\tL3") and picks[1].endswith("\tL4"), picks
        a, b = Path(tmp) / "a.txt", Path(tmp) / "b.txt"
        a.write_text("alpha\nsecond\nthird\n"); b.write_text("beta\n")
        many = _strike(f"read_many([{str(a)!r}, {str(b)!r}])")["value"]
        assert many.index("alpha") < many.index("  2\tsecond") < many.index("beta") and str(a) in many.split("beta")[0] and str(b) in many.split("alpha")[1], many
        assert many.count("==") == 2, many
        mixed = _strike(f"read_many([{str(a)!r}, '/nonexistent/nope.txt', ({str(b)!r}, 1, 1)])")["value"]
        assert "alpha" in mixed and "cannot read it" in mixed and "FileNotFoundError" in mixed and "beta" in mixed, mixed
        assert mixed.index("alpha") < mixed.index("cannot read it") < mixed.index("beta"), mixed
        rng = _strike(f"read_many([({str(a)!r}, 2, 3)])")["value"]
        assert "second" in rng and "third" in rng and "alpha" not in rng, rng
        assert _strike("read_many([])")["value"] == "[read_many: no items]"
        assert "is not a list" in _strike("read_many(7)")["value"]
        rs = par([("read_many", [str(a), str(b)]), ("read", str(long))])
        assert rs[0]["ok"] and rs[1]["ok"] and "alpha" in rs[0]["out"] and "  2500\tL2500" in rs[1]["out"], [x["ok"] for x in rs]
        # recall: a stored text read back by its handle (the host mirrors the texts into STORE/handles)
        (Path(tmp) / "handles").mkdir(exist_ok=True); (Path(tmp) / "handles" / "7").write_text("alpha\nbeta\n")
        _old_store = STORE; STORE = Path(tmp)
        got = recall(7); miss = recall(8)
        STORE = _old_store
        assert "alpha" in got and "beta" in got and "no stored text" in miss, (got, miss)
        # saving: what survives a restart, and what a strike that cannot change the namespace costs
        def restart() -> None:
            global _SAVED
            NS.clear(); NS["__name__"] = "__guest__"; _SNAP.clear(); _SAVED = None; _load(); _install()
        pkl = Path(tmp) / "namespace.pkl"
        assert _strike("l = [1]\nn = 5\nimport math")["ok"] and _strike("l.append(2)")["ok"]   # an in-place change through a name is saved
        restart()
        assert _strike("(l, n, math.floor(2.5))")["value"] == ([1, 2], 5, 2), "the namespace did not survive a restart"
        _strike("l.append(3)")
        before = pkl.stat().st_mtime_ns
        assert _strike("print(1 + 1)")["stdout"] == "2\n" and _strike("len(read('/etc/hostname'))")["ok"] and pkl.stat().st_mtime_ns == before, "a strike that cannot change it saved"
        mtime = pkl.stat().st_mtime_ns
        _strike("n")                                                      # names a variable: saved, but no value changed: the file is not rewritten
        assert pkl.stat().st_mtime_ns == mtime, "an unchanged namespace was rewritten"
        for code, want in [("print(1+1)", False), ("sh('ls')", False), ("par(['echo a'])", False), ("len(l)", True), ("y = 1", True), ("import os", True), ("globals()", True),
                           ("for i in range(2): pass", True), ("def f(): pass", True), ("del n", True), ("setattr(math, 'q', 1)", True), ("1 +", True)]:
            assert _may_change(code) == want, (code, want)
        r = _strike("import threading\nlock = threading.Lock()\nok = 1")
        assert "lock" in r["stderr"] and r["ok"], r                       # a value that cannot be pickled is dropped and said once, the rest is saved
        restart()
        assert "lock" not in NS and NS["ok"] == 1 and NS["l"] == [1, 2, 3]
        NS["late"] = [9]                                                  # changed behind a strike's back (a thread): saved at exit
        _save_on_exit(); restart()
        assert NS["late"] == [9]
        with pkl.open("wb") as fh:                                        # the old format (one pickle of the dict) and one value that no longer loads
            pickle.dump({"q": 7, "__modules__": {}}, fh)
        restart(); assert NS["q"] == 7
        with pkl.open("wb") as fh:
            pickle.dump({"__v__": 2, "values": {"a": pickle.dumps(1), "b": b"junk"}, "modules": {}}, fh)
        restart(); assert NS["a"] == 1 and "b" not in NS
        _strike("p = []\nq = p")                                         # one object under two names stays one object after a restart
        restart(); _strike("q.append(1)"); assert NS["p"] is NS["q"] and NS["p"] == [1]
    # a child that reads stdin gets end-of-file, never the protocol (the guest as the host runs it: a real process with a protocol pipe)
    import subprocess as _sp
    p = _sp.Popen([sys.executable, str(Path(__file__).resolve())], stdin=_sp.PIPE, stdout=_sp.PIPE, text=True)
    p.stdin.write(json.dumps({"id": "1", "op": "strike", "code": "import subprocess\nprint(subprocess.run(['cat'], capture_output=True, text=True, timeout=20).stdout == '')"}) + "\n"); p.stdin.flush()
    got = json.loads(p.stdout.readline())
    p.stdin.write(json.dumps({"id": "2", "op": "shutdown"}) + "\n"); p.stdin.flush(); p.wait(timeout=20)
    assert got.get("ok") and "True" in (got.get("stdout") or "") + str(got.get("value")), got
    print("guest self-test ok")
    return 0


def main() -> int:
    if "--self-test" in sys.argv:
        return _self_test()
    if STORE:
        STORE.mkdir(parents=True, exist_ok=True)
    _load()
    _install()
    sys.stdout.reconfigure(line_buffering=True)
    # The host's protocol is read from a copy of fd 0, and fd 0 itself becomes /dev/null: a child process (`rg` with no path, `cat`, a prompt)
    # inherits it and reads end-of-file at once. Before, it read the protocol pipe: the call hung until the strike timeout, and the child could swallow the host's next message.
    proto = os.fdopen(os.dup(0), "r", encoding="utf-8")
    os.dup2(os.open(os.devnull, os.O_RDONLY), 0)
    sys.stdin = open(os.devnull)
    for raw in proto:
        line = raw.strip()
        if not line:
            continue
        try:
            msg = json.loads(line)
        except json.JSONDecodeError as exc:
            sys.stdout.write(json.dumps({"id": "", "ok": False, "value": None, "stdout": "", "stderr": "",
                                         "error": f"bad json: {exc}"}) + "\n")
            continue
        sys.stdout.write(json.dumps(_handle(msg)) + "\n")
        if msg.get("op") == "shutdown":
            return 0
    _save_on_exit()                       # stdin closed (the host went away)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
