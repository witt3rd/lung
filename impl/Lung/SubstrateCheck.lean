import Lung.Durable
import Lung.Http
/-! The durable file operations the harness uses (`Lung.appendDurable`, `Lung.truncateDurable`, `Lung.sha256Hex`) against the contract of the library's shim table
(`vbm-journal`'s `native/vbm_journal.c`, trust ledger T33; the library tests its shims against their models, this checks that lung's use of them keeps what lung relies on): the
bytes are written verbatim, an error is reported and never acknowledged, a truncate does not create. Also verifies `Lung.HttpProgress` live counters (`bytesReceived`, `connected`,
`status`, `lastEventMs`) over `substrate/http.c`. Test code: lives in `lung-check`, not in the agent. -/
namespace Lung.SubstrateCheck

def failsWith (what : String) (r : IO Unit) : IO Bool := do
  match ← r.toBaseIO with
  | .error e => pure ((toString e).startsWith what)
  | .ok _ => pure false

private def pollUntil (pred : Lung.HttpProgress.Snapshot → Bool) (p : Lung.HttpProgress)
    (iters : Nat := 200) : IO Lung.HttpProgress.Snapshot := do
  for _ in List.range iters do
    let s ← p.read
    if pred s then return s
    IO.sleep 10
  p.read

private def pyServerScript : String :=
  "import socket, sys\n" ++
  "s = socket.socket()\n" ++
  "s.bind(('127.0.0.1', 0))\n" ++
  "s.listen(2)\n" ++
  "print(s.getsockname()[1], flush=True)\n" ++
  "c, _ = s.accept()\n" ++
  "buf = b''\n" ++
  "while b'\\r\\n\\r\\n' not in buf or not buf.endswith(b'{}'):\n" ++
  "  d = c.recv(4096)\n" ++
  "  if not d: break\n" ++
  "  buf += d\n" ++
  "print('accepted', flush=True)\n" ++
  "for line in sys.stdin:\n" ++
  "  cmd = line.strip()\n" ++
  "  if cmd == 'headers':\n" ++
  "    c.sendall(b'HTTP/1.1 200 OK\\r\\nContent-Type: text/event-stream\\r\\n\\r\\n')\n" ++
  "    print('sent_headers', flush=True)\n" ++
  "  elif cmd == 'keepalive':\n" ++
  "    c.sendall(b': keepalive\\n\\n')\n" ++
  "    print('sent_keepalive', flush=True)\n" ++
  "  elif cmd == 'data':\n" ++
  "    c.sendall(b'data: ok\\n\\n')\n" ++
  "    c.close()\n" ++
  "    print('sent_data', flush=True)\n" ++
  "    break\n" ++
  "s.close()\n"

def selfTest : IO UInt32 := do
  -- Exercise the actual native SIMD dispatch, unavailable to the elaborator.
  let observe := LungSpec.HttpProgress.observe
  if (observe {} ": data: ping\r\n\r\n".toUTF8).2 then return 1
  let (partialEvent, early) := observe {} "da".toUTF8
  let (dispatched, completed) := observe partialEvent "ta: hi\r\r".toUTF8
  if early || !completed || (observe dispatched ": ping\n\n".toUTF8).2 then return 1
  let good ← IO.mkRef true
  let check (what : String) (c : Bool) : IO Unit := do
    unless c do IO.eprintln s!"[substrate contract] FAILED: {what}"; good.set false
  IO.FS.withTempDir fun dir => do
    let p := (dir / "j.journal").toString
    let l2 := "b\x00\u00e9{\"k\":1}"
    Lung.appendDurable p "a\n".toUTF8
    Lung.appendDurable p (l2 ++ "\n").toUTF8
    let bytes ← IO.FS.readBinFile p
    check "an acknowledged append is exactly the line, appended, bytes verbatim (NUL, UTF-8)" (bytes == "a\n".toUTF8 ++ (l2 ++ "\n").toUTF8)
    check "an append to a missing directory is an error" (← failsWith "journal open" (Lung.appendDurable (dir / "no" / "j").toString "x\n".toUTF8))
    check "a full disk (/dev/full) is an error, not an acknowledgement" (← failsWith "journal" (Lung.appendDurable "/dev/full" "x\n".toUTF8))
    Lung.truncateDurable p 2
    check "truncate cuts to the length asked and nothing else" ((← IO.FS.readBinFile p) == "a\n".toUTF8)
    check "truncate of a missing file is an error (it does not create)" (← failsWith "journal open" (Lung.truncateDurable (dir / "absent").toString 0))
    check "truncate did not create the missing file" (!(← (dir / "absent").pathExists))
    -- the check can fail: an append that succeeds is not read as an error, and a real error with the wrong text is not accepted
    check "failsWith rejects a success" (!(← failsWith "journal" (Lung.appendDurable p "c\n".toUTF8)))
    check "failsWith rejects the wrong error" (!(← failsWith "journal open" (Lung.appendDurable "/dev/full" "x\n".toUTF8)))
    check "sha256 known answer" (Lung.sha256Hex "abc" == "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad")
    check "httpPost refuses timeoutMs = 0" (← failsWith "lung:http400:-1:timeout_ms must be positive" (do let _ ← Lung.httpPost "http://127.0.0.1:1" "" "{}" 0; pure ()))
    check "httpRequest refuses timeoutMs = 0" (← failsWith "lung:http400:-1:timeout_ms must be positive" (do let _ ← Lung.httpRequest "GET" "http://127.0.0.1:1" "" "" "application/json" "" 0; pure ()))

    -- Live HttpProgress probe checks
    let prog ← Lung.HttpProgress.new
    let s0 ← prog.read
    check "HttpProgress initial state is zero/disconnected/none"
      (s0 == { bytesReceived := 0, connected := false, status := none, lastEventMs := none })
    check "httpPostWatched refuses timeoutMs = 0"
      (← failsWith "lung:http400:-1:timeout_ms must be positive"
        (do let _ ← Lung.httpPostWatched "http://127.0.0.1:1" "" "{}" prog 0; pure ()))
    let s0' ← prog.read
    check "HttpProgress after refused timeoutMs = 0 stays disconnected/none"
      (s0' == { bytesReceived := 0, connected := false, status := none, lastEventMs := none })

    let child ← IO.Process.spawn {
      cmd := "python3"
      args := #["-c", pyServerScript]
      stdin := .piped
      stdout := .piped
    }
    try
      let portStr := (← child.stdout.getLine).trimAscii.toString
      let url := s!"http://127.0.0.1:{portStr}/v1/chat/completions"
      let cancel ← Lung.Cancel.new
      try
        let task ← IO.asTask (prio := .dedicated)
          (Lung.httpPostWatched url "" "{}" prog 10000 cancel)
        let _ ← child.stdout.getLine -- "accepted" 
        let sConn ← pollUntil (fun s => s.connected) prog
        check "HttpProgress reports connected = true before response bytes arrive"
          (sConn.connected && sConn.bytesReceived == 0 && sConn.status.isNone && sConn.lastEventMs.isNone)

        child.stdin.putStr "headers\n"
        child.stdin.flush
        let _ ← child.stdout.getLine -- "sent_headers"
        let sHdr ← pollUntil (fun s => s.status.isSome) prog
        check "HttpProgress reports live status = some 200, bytes > 0, and lastEventMs"
          (sHdr.connected && sHdr.status == some 200 && sHdr.bytesReceived > 0 && sHdr.lastEventMs.isSome)

        child.stdin.putStr "keepalive\n"
        child.stdin.flush
        let _ ← child.stdout.getLine -- "sent_keepalive"
        let sKeep ← pollUntil (fun s => s.bytesReceived > sHdr.bytesReceived) prog
        check "HttpProgress SSE comment keepalive increases bytesReceived without advancing lastEventMs"
          (sKeep.connected && sKeep.status == some 200 && sKeep.bytesReceived > sHdr.bytesReceived && sKeep.lastEventMs == sHdr.lastEventMs)

        child.stdin.putStr "data\n"
        child.stdin.flush
        let _ ← child.stdout.getLine -- "sent_data"
        let res ← IO.wait task
        let bodyOk := match res with
          | .ok body => body == ": keepalive\n\ndata: ok\n\n"
          | .error _ => false
        check "httpPostWatched returns full SSE body" bodyOk
        let sDone ← prog.read
        let evOk := match sHdr.lastEventMs, sDone.lastEventMs with
          | some t1, some t2 => t2 >= t1
          | _, _ => false
        check "HttpProgress after completion is disconnected with final bytes, status, and lastEventMs"
          (!sDone.connected && sDone.status == some 200 && sDone.bytesReceived > sKeep.bytesReceived && evOk)
      finally
        Lung.Cancel.close cancel
    finally
      child.kill
      let _ ← child.wait
  if ← good.get then IO.println "substrate contract: lung's durable append/truncate and its digest keep their contract over the library's shims (verbatim bytes, errors reported, no create on truncate): ok"; return 0
  else return 1

end Lung.SubstrateCheck
