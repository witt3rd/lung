/-! Trusted substrate binding: one blocking HTTPS POST (docs/trust-boundary.md).

First cut shells out to the system `curl` (the toolchain's bundled glibc cannot link system
libcurl). The URL, headers and credential go to curl on stdin as a config, never on argv.
UNVERIFIED: part of the trust boundary. A static-TLS C23 substrate replaces this later. -/
namespace Lung

private def q (s : String) : String :=
  "\"" ++ (s.replace "\\" "\\\\" |>.replace "\"" "\\\"" |>.replace "\n" "\\n") ++ "\""

/-- POST `body` (JSON) to `url`. `bearer` empty = no Authorization header. Errors on transport
failure or non-2xx status. -/
def httpPost (url bearer body : String) : IO String := do
  let cfg := s!"url = {q url}\nheader = \"Content-Type: application/json\"\n" ++
    (if bearer.isEmpty then "" else s!"header = {q ("Authorization: Bearer " ++ bearer)}\n") ++
    s!"data-binary = {q body}\nfail\nsilent\nshow-error\nmax-time = 120\n"
  let child ← IO.Process.spawn
    { cmd := "curl", args := #["-K", "-"], stdin := .piped, stdout := .piped, stderr := .piped }
  let (stdin, child) ← child.takeStdin
  stdin.putStr cfg
  stdin.flush
  let out ← IO.asTask child.stdout.readToEnd
  let err ← child.stderr.readToEnd
  let code ← child.wait
  let body ← IO.ofExcept out.get
  if code != 0 then throw (IO.userError s!"curl exit {code}: {err.trimAscii}")
  return body

end Lung
