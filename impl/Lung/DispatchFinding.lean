import Lung.PoolQueue
import Lung.Jnl
import LungSpec.FindingBroker
import Lung.ScopePreflight

namespace Lung.DispatchFinding
open LungSpec.DispatchFinding LungSpec.DispatchRunWorld

private def launch (db : PoolQueue.Conn) (item runner : String) (t : Ticket) : IO Bool :=
  IO.FS.withTempDir fun dir => do
    let status ← IO.mkRef (none : Option UInt32)
    let finished ← IO.mkRef false
    let journal := (dir / "review.j").toString
    IO.FS.writeFile (dir / "request") (prompt t)
    let progress := fun (body : Option String) => do
      let reply ← PoolQueue.run db (progressSql body)
        [("item",item),("msg",toString t.msg),("gen",toString t.gen)]
      pure (reply.bind fun s => (LungSpec.QueueCli.readBool s).mapError LungSpec.QueueCli.Err.refused)
    let hooks := { ioDispatchHooks with
      tryWait := fun child => do
        let result ← child.tryWait
        status.set result
        return result
      readFile := fun _ => do
        let key := do pure (← IO.FS.readFile (dir / "journal.key")).trimAscii.toString
        let (entries,sig) ← LungSpec.JournalOpen.ioInspect Lung.Sign.keyFor key VbmJournal.Shims.real journal
        pure ((report t (← status.get) entries sig).getD "") }
    let renew := do
      try pure (confirmed (← progress none)) catch _ => pure false
    let cfg := mkDispatchCfg (ε := PoolQueue.Err) (fun _ _ _ _ => do return .ok (← renew))
      (fun _ _ _ body => progress (some body))
      "pool" t.msg t.gen t.lease t.beat t.poll t.grace (some t.deadline)
      (command runner dir.toString t) dir.toString #[] (dir / "pid").toString journal
      (pure ()) finishBody (fun _ => pure ()) (fun event => do
        if let .finished := event then finished.set true)
    unless ← renew do return false
    let send := fun url header body => do
      try
        return some (← ScopePreflight.httpTransport "POST" url header "application/json" body 15000)
      catch _ => return none
    LungSpec.FindingBroker.deliver item t (fun k => do IO.getEnv k) ioNowMs send fun secret => do
      try
        if let some key := secret then
          ScopePreflight.writeKeyFile (credentialPath dir.toString) key
          unless ← renew do return false
        let _ ← superviseWithHooksM hooks (fun msg => throw (IO.userError msg)) cfg
        finished.get
      catch _ => return false

def main (args : List String) : IO UInt32 := do
  let .ok db ← PoolQueue.connFromEnvOnly | return 2
  let take := fun item => do
    pure ((← PoolQueue.run db takeSql [("item",item)]).mapError (fun _ => "unconfirmed"))
  run args (← IO.getEnv "LUNG_FINDING_RUNNER") take ioNowMs (launch db)

end Lung.DispatchFinding
