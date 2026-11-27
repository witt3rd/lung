import LeanJson.Compat
import LungSpec.JsonBridge
import Lung.WorkMain
/-! # The route at launch against the real reader (mesh wiring step 2, flag `identities`)

`Lung.WorkMain.launchRoute` reads the host profile's switch, the mesh file and the item, and answers `LungSpec.LaunchRoute.decideWith`; this suite runs it over real files in a scratch directory and compares the verdict (and the
members the agent's launch gains) with what the study says: flag off or an item with no address is today's launch, byte for byte (no member), whatever the mesh file holds (even one that is missing or not JSON); a `to` the registry holds launches the registry's
profile attached as that identity; an unknown `to` is refused naming it, and so is a registry that does not decode; a registry's profile wins over an item's own `profile` (the item carrying both is refused as `profileWithTo`). The suite shows it can fail: a route
that ignores `to`, and one that lets the item's `profile` override an identity's, are each caught. The end-to-end half (the real `lung-work` binary, the launch environment, the unstarted claim) is `scripts/test_work.sh`.
Test code: not part of what `lung-agent` executes. -/
namespace Lung.IdentityCheck
open LeanJson.Compat LungSpec

def mesh : String := (JsonBridge.ofLean Identity.okJson).compress

/-- A corpus: (name, flag, mesh file text (none: no file), item, wanted verdict). -/
def corpus : List (String × Bool × Option String × Json × LaunchRoute.Verdict) :=
  let plain := Json.mkObj [("intent", "x"), ("project", "lung")]
  [("flag off, today's item", false, some mesh, plain, .today),
   ("flag off, an item with a to is today's launch", false, some mesh, Json.mkObj [("to", "forge")], .today),
   ("flag off, a mesh that is not JSON", false, some "not json", Json.mkObj [("to", "forge")], .today),
   ("flag on, today's item, no mesh file", true, none, plain, .today),
   ("flag on, today's item, a mesh that is not JSON", true, some "not json", plain, .today),
   ("flag on, a to the registry holds", true, some mesh, Json.mkObj [("to", "forge"), ("intent", "x")], .launch ⟨"coder", some "forge"⟩),
   ("flag on, the other identity", true, some mesh, Json.mkObj [("to", "augur")], .launch ⟨"being", some "augur"⟩),
   ("flag on, a to the registry lacks", true, some mesh, Json.mkObj [("to", "ghost")], .refused (.address (.unknownIdentity "ghost"))),
   ("flag on, a to and no mesh file: the empty registry, so unknown", true, none, Json.mkObj [("to", "forge")], .refused (.address (.unknownIdentity "forge"))),
   ("flag on, a to and a registry that is null", true, some "{\"identities\": null}", Json.mkObj [("to", "forge")], .refused (.registry (.wrongType "identities"))),
   ("flag on, a to and a registry with a duplicate", true, some (JsonBridge.ofLean Identity.dupJson).compress, Json.mkObj [("to", "a")], .refused (.registry (.duplicate "a"))),
   ("flag on, a profile alone", true, some mesh, Json.mkObj [("profile", "judge")], .launch ⟨"judge", none⟩),
   ("flag on, a profile with a to", true, some mesh, Json.mkObj [("to", "forge"), ("profile", "judge")], .refused (.address .profileWithTo)),
   ("flag on, a to that is a number", true, some mesh, Json.mkObj [("to", (7 : Nat))], .refused (.address (.wrongType "to")))]

/-- Mutant: a route that ignores `to` (it treats every item as a nameless worker). -/
def ignoresTo : LaunchRoute.Router := fun lk d a => Addressing.route lk d { a with to := none }

/-- Mutant: a decoder that does not refuse a `profile` beside a `to` (it reads the address without the `profile` member, then puts the item's `profile` back). -/
def laxDecode : LaunchRoute.Decoder := fun j =>
  match Addressing.decode (match JsonBridge.toLean j with | Lean.Json.obj m => Lean.Json.obj (m.erase "profile") | o => o) with
  | .ok a => .ok { a with profile := ((j.getObjVal? "profile").toOption.bind (·.getStr?.toOption)) }
  | .error r => .error r

/-- Mutant: a route that lets the item's own `profile` override an identity's (reachable only with the lax decoder: the real one refuses the pair). -/
def itemProfileWins : LaunchRoute.Router := fun lk d a =>
  match Addressing.route lk d a, a.profile with
  | .ok t, some p => .ok { t with profile := p }
  | r, _ => r

/-- Run the corpus through `launchRoute` with a router: the disagreements. -/
def failures (dec : LaunchRoute.Decoder) (rt : LaunchRoute.Router) : IO (List String) := do
  let dir := s!"{(← IO.getEnv "TMPDIR").getD "/tmp"}/identity-check-{← IO.monoNanosNow}"
  IO.FS.createDirAll dir
  let badR ← IO.mkRef ([] : List String)
  try
    for (name, on, text, item, want) in corpus do
      let path := s!"{dir}/mesh.json"
      match text with
      | some t => IO.FS.writeFile path t
      | none => do (try IO.FS.removeFile path catch _ => pure ())
      let prof := if on then Json.mkObj [("identities", 1)] else Json.mkObj []
      let got ← WorkMain.launchRoute prof item path dec rt
      if got != want then badR.modify (· ++ [s!"{name}: {repr got}, wanted {repr want}"])
      if want == .today && !(LaunchRoute.members got).isEmpty then badR.modify (· ++ [s!"{name}: today's launch gained members"])
  finally IO.FS.removeDirAll dir
  badR.get

def selfTest : IO UInt32 := do
  let mut bad := 0
  let realDec : LaunchRoute.Decoder := fun j => Addressing.decode (JsonBridge.toLean j)
  for l in (← failures realDec Addressing.route) do IO.eprintln s!"[identity] {l}"; bad := bad + 1
  if (← failures realDec ignoresTo).isEmpty then IO.eprintln "[identity] a route that ignores `to` passes (the suite cannot fail)"; bad := bad + 1
  if (← failures laxDecode itemProfileWins).isEmpty then IO.eprintln "[identity] a route that lets the item's profile override an identity's passes (the suite cannot fail)"; bad := bad + 1
  pure (if bad == 0 then 0 else 1)

end Lung.IdentityCheck
