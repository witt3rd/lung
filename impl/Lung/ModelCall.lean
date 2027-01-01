import LungSpec.ModelCallPlan
import LungSpec.Media
import Lung.Env
import Lung.Instances
/-! # The model-call handler (decision 0007): one call, answered by events

Thin I/O port binding over `LungSpec.ModelCallPlan`: `ioStoreCalls` and `ioCallModelWithStats`
hold all orchestration, `IO` hook assembly, request-body encoding, error classification, context
rendering, and limits/environment wiring; this file binds `Env` (`Lung.Instances.offActive`,
`Lung.Llm.checkedReply`, `Lung.Reasoning.record`, `note`, `put`, `statsAdapter`), `LUNG_MODALITIES`,
and out-of-line `<journal>.media/` image sidecar loading for `LungSpec.Media.expandLatestTurn`. -/
open LungSpec LungSpec.System LungSpec.ModelCallPlan

namespace Lung.Interp

/-- `StatsAdapter` for `Lung.Interp.Stats`, delegating `StatsSnap` projection and intake,
post-call, and reply updates to `LungSpec.ModelCallPlan.StatsAdapter`. -/
def statsAdapter : StatsAdapter Stats where
  prevCtx := Stats.prevCtx
  prevEpoch := Stats.prevEpoch
  breaks := Stats.breaks
  lastEnd := Stats.lastEnd
  gateMs := Stats.gateMs
  tools := Stats.tools
  drift := Stats.drift
  calls := Stats.calls
  prompt := Stats.prompt
  cached := Stats.cached
  setIntake := fun x prevCtx prevEpoch breaks => { x with prevCtx, prevEpoch, breaks }
  setPostCall := fun x lastEnd tools gateMs => { x with lastEnd, tools, gateMs }
  applyReply := fun x lastUsage lastReported drift calls prompt cached =>
    { x with lastUsage, lastReported, drift, calls, prompt, cached }

/-- The machine's calls for the calls the provider made, delegating to
`LungSpec.ModelCallPlan.ioStoreCalls`. -/
abbrev storeCalls :
    (String → IO Payload) → Array Lung.Ports.ToolPort → Nat → Array Lung.Native.Call → IO (List ToolCall) :=
  ioStoreCalls

/-- Resolve the out-of-line media sidecar directory (`LUNG_MEDIA_DIR` or `<journal>.media`). -/
private def mediaDirOf (_e : Env) : IO (Option String) := do
  match ← IO.getEnv "LUNG_MEDIA_DIR" with
  | some d => if !d.isEmpty then return some d
  | none => pure ()
  match ← IO.getEnv "LUNG_JOURNAL" with
  | some j => if !j.isEmpty then return some (j ++ ".media")
  | none => pure ()
  return some "lung.journal.media"

/-- Pre-load base64 payloads for any `ImageRef` markers referenced in the current context blocks
    from `<mediaDir>/<sha256>.<ext>` (or `<sha256>.<ext>.b64`). Text-only turns do zero disk I/O. -/
private def loadMediaResolver (e : Env) (req : LlmReq) : IO (LungSpec.Media.ImageRef → Option String) := do
  let some dir ← mediaDirOf e | return (fun _ => none)
  let st ← e.store.get
  let rendered := (LungSpec.Stored.render (fun h => st[h]!) req.context).toArray
  let mut refs : List LungSpec.Media.ImageRef := []
  for msg in rendered do
    match msg with
    | .text "user" t => refs := refs ++ LungSpec.Media.extractImageRefs t
    | .tool _ t => refs := refs ++ LungSpec.Media.extractImageRefs t
    | _ => pure ()
  if refs.isEmpty then
    return (fun _ => none)
  let mut table : List (String × String) := []
  for r in refs do
    let key := LungSpec.Media.sidecarFileName r
    if table.any (fun kv => kv.1 == key) then continue
    let candidates : List String := [dir, ".lung-media", "lung.journal.media"]
    let mut b64? : Option String := none
    for d in candidates do
      if b64?.isSome then break
      let rawPath := System.FilePath.mk s!"{d}/{key}"
      let b64Path := System.FilePath.mk s!"{d}/{key}.b64"
      b64? ← try
        if ← b64Path.pathExists then
          pure (some ((← IO.FS.readFile b64Path).trimAscii.toString))
        else if ← rawPath.pathExists then
          let bs ← IO.FS.readBinFile rawPath
          pure (some (LungSpec.Media.encodeBase64 bs))
        else
          pure none
      catch _ => pure none
    if let some b64 := b64? then
      table := (key, b64) :: table
  return fun r => (table.find? (fun kv => kv.1 == LungSpec.Media.sidecarFileName r)).map Prod.snd

/-- One model call, delegating orchestration and hook/limits wiring to
`LungSpec.ModelCallPlan.ioCallModelWithStats`. -/
def callModel (e : Env) (req : LlmReq) : IO (List SEvent) := do
  let modalities := WireRequest.parseModalities (← IO.getEnv "LUNG_MODALITIES")
  let resolveMedia ← loadMediaResolver e req
  ioCallModelWithStats
    statsAdapter
    e.stats
    Lung.Instances.offActive
    (Lung.Llm.checkedReply e.authorizeSend e.interruptHttp)
    (note e)
    (put e)
    Lung.Reasoning.record
    e.store
    e.calls
    e.tools
    e.toolDecls
    e.model
    e.base
    e.key
    e.cp
    e.sysText
    e.lim
    e.outcomes
    e.reasoning
    e.journal
    req
    modalities
    resolveMedia

end Lung.Interp
