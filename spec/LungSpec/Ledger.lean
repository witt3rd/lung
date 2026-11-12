import Lean
import LungSpec
import LandLedger
/-! # The obligation ledger (decision 0007, section 7)

Every claim the system makes, keyed by the rung-fleet prop it discharges (`docs/rung-fleet-props.md`) or by the system
theorem clause (`system.*`). A claim is `proved` only by naming theorems (double-backtick names are checked at
elaboration, so a renamed or deleted theorem breaks this file), `partial` when theorems cover only a part (the note says
which part is open), `open` when nothing is proved, or `limit` when no machine decides it (the note says who carries it).
`land-lean ledger` renders `docs/proof-ledger.md` from this list and ratchets it: proved may only rise, open may
only fall. A report may not call anything verified that is not `proved`. -/
open Lean LungSpec LungSpec.System LungSpec.Steward
open LungSpec.Chief (take_needs_complete_ask close_needs_landed hold_key_fresh restart_guard)
open LungSpec.RoleGuard (admit_iff_depth_rule spawn_keeps_admission no_fourth_level)
open LungSpec.Policy (allow_bounded cost_cached_mono excerpt_fits admit_window_free ctxLimitOf_window_free windowChoice_env modelChoice_role_wins modelChoice_fleet_over_house sameModel_refl mask_clean)

open Land.Ledger

def rawLedger : List Obligation := [
  -- 1 what the fleet is
  O "fleet-is-a-product-crate" (.limit "design convention; checked by review"),
  O "native-members-only" (.limit "design convention: no foreign-harness code path exists"),
  O "fleet-reuses-the-host-unchanged" (.partly [``hostStep_consistent] "the fleet's state lives in the host's journal machinery (queue journal) and its steers and reports go through the inbox; the host itself is one core (profiles), not a second program"),
  O "no-consumer-in-the-repository" (.limit "checked by grep in Tier 1 (to be added)"),
  O "the-chiefs-instructions-are-consumer-text" (.limit "profile text is data outside spec"),
  O "no-credential-in-a-committed-file" (.partly [] "redaction is a heuristic (Redact); the env-name rule is a convention"),
  -- 2 roles
  O "three-roles" (.proved [``commissioned_by, ``depth_three, ``admit_iff_depth_rule, ``spawn_keeps_admission, ``no_fourth_level]),
  O "chief-is-a-host-per-session" (.open_ "Host layer (0007 addendum A.1)"),
  O "steward-is-a-host-per-project" (.open_ "Host layer (0007 addendum A.1)"),
  O "crew-is-an-agent-in-isolation" (.open_ "isolation is a runTools/commission handler obligation"),
  O "reporting-line-is-a-tree" (.proved [``depth_three, ``admit_iff_depth_rule, ``no_fourth_level, ``commissioned_by, ``crew_chief_refused, ``crew_cross_branch_refused, ``spawn_depth_bounded, ``LungSpec.Steward.verb_cap]),
  O "one-interface-to-the-principal" (.partly [``crew_chief_refused] "the principal's channel and owner-role admission are not modelled"),
  O "chiefs-do-not-share-context" (.open_ "per-core journal isolation as a world property"),
  O "a-member-is-named-by-its-role" (.limit "naming convention in the instance index (data)"),
  -- 3 delegation lifecycle
  O "delegation-is-a-ladder" (.proved [``step_allowed, ``held_has_exit, ``stalled_has_exit, ``hold_then_resolve, ``stall_then_recover]),
  O "a-skipped-transition-does-not-compile" (.partly [``step_allowed] "the property is proved (a skipped transition is not a transition); the compile-time form, an indexed family that makes it unwritable, is not built"),
  O "held-and-stalled-are-recoverable" (.proved [``held_has_exit, ``stalled_has_exit, ``hold_then_resolve, ``stall_then_recover]),
  O "a-brief-is-a-typed-contract" (.proved [``assign_needs_complete_brief, ``delegate_needs_complete_brief]),
  O "a-stalled-crew-is-escalated-not-looped" (.partly [``restart_bounded, ``guarded_no_run] "stall bound as a clock event; escalate-after-second-obstacle"),
  O "completion-is-judged-apart-from-its-author" (.proved [``done_needs_disjoint_validator, ``author_cannot_complete, ``coder_cannot_complete, ``validator_not_author, ``memberDone_done]),
  O "unlanded-work-is-never-retired" (.proved [``retire_needs_proof, ``retire_only_from_finished, ``memberDone_retired, ``close_needs_landed]),
  -- 4 delivery
  O "the-durable-record-is-the-delivery" (.proved [``hostStep_ack, ``hostStep_record_first, ``receipt_names_the_line, ``deliver_append_only, ``intake_idempotent]),
  O "an-unconsumed-receipt-does-not-compile" (.partly [``consume_once, ``consume_needs_issue] "consumption by state is proved; the compile-fail form is not"),
  O "duplicate-delivery-is-idempotent" (.proved [``deliver_idempotent, ``deliver_many]),
  O "a-kill-loses-no-completion" (.partly [``settle_clears, ``settle_notifies, ``recover_idempotent, ``recover_eq, ``settle_quiet] "an acknowledged event survives and nothing in flight is left waiting or re-run (proved over the Core); delivery of a commission's completion between hosts is not yet in the model"),
  O "crew-record-kinds-are-fleet-owned" (.partly [``entry_unknown_kind_refused, ``sevent_unknown_kind_refused] "an unknown record kind is refused, never guessed (fail closed); no schema version or migration of older records yet (expand and contract)"),
  -- 5 verbs and attachment
  O "fleet-verbs" (.open_ "verbs are tools in the registry (0007 step 2)"),
  O "a-steer-is-an-inbox-item" (.proved [``pending_kept, ``steer_buffers, ``followup_buffers, ``intake_complete, ``intake_idempotent, ``hostStep_fresh_first]),
  O "cli-grammar-round-trips" (.proved [``LungSpec.Cli.parse_render, ``LungSpec.Cli.usage_exit]),
  O "grant-never-mints-an-unparsed-act" (.proved [``LungSpec.Cli.parse_grant_sound, ``LungSpec.Cli.grant_acts_privileged, ``LungSpec.Cli.actOfName_ne_ordinary]),
  O "system.steer-exactly-once" (.proved [``intake_idempotent, ``intake_fresh, ``intake_nodup, ``intake_complete, ``intake_sublist]),
  O "read-and-list-never-write" (.proved [``LungSpec.Steward.verb_list_pure, ``LungSpec.Steward.verb_read_pure, ``LungSpec.Chief.verb_list_pure, ``LungSpec.Chief.verb_read_pure]),
  O "a-read-only-role-watches-the-fleet" (.partly [``Steward.verb_list_pure] "`lung-agent ls` (instances and their state from the OS lock) and `watch` (a journal read without the writer's lock) never write; a handler with a recorded suite and a test, not a theorem; no event stream or read-only role profile yet"),
  O "stop-records-why" (.partly [``stop_item_is_cancel, ``Provenance.owner_stop_is_cancel, ``Provenance.stop_needs_owner, ``Provenance.filed_owner_stop_is_cancel, ``Instances.stopVerdict_send_iff, ``hostStep_record_first, ``agent_cancel_starts_nothing] "a stop request is an inbox item the machine takes as a cancel, journaled with the item's id, its reason stored beside it; stop is refused for an instance that is not running (proved: it reaches a listed, running instance's inbox only); the stop authority (who may stop whom) is not yet checked"),
  O "an-observer-cannot-prompt" (.proved [``agent_observer_cannot_prompt]),
  O "remote-uses-the-same-verbs" (.limit "placement is not a guarantee (addendum A.9)"),
  -- 6 authority and policy
  O "authority-is-explicit-and-typed" (.proved [``only_principal_mints, ``no_token_only_ordinary]),
  O "irreversible-action-needs-authority" (.proved [``permittedB_iff, ``token_does_not_widen, ``only_principal_mints, ``land_needs_authority]),
  O "a-member-cannot-widen-its-own-policy" (.partly [``attenuated_le_parent, ``attenuated_le_child, ``validator_attenuated] "commission_is_a_kid is proved for the agent core; the profile table is not written"),
  O "a-model-downgrade-needs-authority" (.open_ "model policy as spec (addendum A.5)"),
  -- 7 the work queue
  O "the-queue-is-the-hosts-own" (.partly [``one_writer, ``recover_eq] "the queue is the records of the member's own queue journal (chained, signed, one live writer, kept across runs) and its state is their fold (the last record for an id wins); the fold is by construction, not proved"),
  O "a-queue-has-one-writer" (.partly [``one_writer, ``acquire_held, ``release_only_holder] "the contract as a model; the file backend enforces it with an exclusive flock and the journal suite checks a second writer is refused (and rejects an unfenced backend); other members reach the queue only through the inbox (intake)"),
  O "an-external-reference-is-not-state" (.open_ "ledger reference as data on an item"),
  O "a-decision-is-a-held-item" (.proved [``hold_then_resolve, ``wrong_key_keeps_hold, ``hold_key_fresh]),
  -- 8 supervision
  O "recovery-from-the-record" (.partly [``replay_good, ``settle_good, ``recover_idempotent, ``recover_eq] "obligations, holds and the away state are not in the journal model"),
  O "supervision-reconciles-from-disk" (.partly [] "a fresh steward or chief reads its queue journal and is told which tasks or asks were left in flight by a process that has stopped (tested for both the steward and the chief); it does not yet reconcile against the instance index"),
  O "an-obligation-closes-by-a-record" (.partly [``LungSpec.Chief.verb_keeps_held, ``LungSpec.Chief.memberDone_keeps_hold, ``hold_then_resolve, ``wrong_key_keeps_hold] "proved for the chief's keyed holds (the obligation that matters most): no verb and no member result releases one; only `resolve`, the principal's durable answer, does; a promised reply and a queued item are not yet obligations in the state"),
  O "away-state-is-a-record-fact" (.partly [``away_surfaces_only_urgent, ``urgent_always_surfaced, ``away_silences_progress, ``awayOf_last, ``awayOf_same] "the state is the last `away` record of the chief's queue journal (set from the principal's channel, `lung-agent away on|off`; it survives a restart) and the chief's ledger notes are filtered by it; the chief's own final report and holds are not yet typed as notices"),
  O "escalation-goes-up-one-level" (.proved [``turnStep_sends, ``sends_only_to_parent_or_sender, ``crew_chief_refused, ``crew_cross_branch_refused]),
  O "principal-facing-text-states-outcomes" (.limit "no machine decides; carried by the profile's text"),
  -- 9 models and spend
  O "models-are-resolved-in-one-place" (.partly [``modelChoice_role_wins, ``modelChoice_fleet_over_house, ``windowChoice_env] "the precedence and the drift comparison are spec (Policy.lean); the downgrade rule (6.3) and drift as a hard failure are not built"),
  O "a-call-is-checked-against-its-configuration" (.partly [``sameModel_refl] "the comparison is spec; drift is reported, not yet a hard failure (addendum A.5)"),
  O "a-spend-cap-stops-and-says-why" (.proved [``agent_left_within_cap, ``turn_left_within_cap, ``turnCore_calls_need_budget, ``proceed_exhausted]),
  -- 10 placement
  O "placement-is-local-first" (.limit "placement is not a guarantee"),
  -- the system theorem (0007 section 3)
  O "system.invariant-holds" (.proved [``agent_inv_reach, ``turn_inv_reach, ``turn_nonvacuous]),
  O "system.effects-permitted" (.proved [``turnStep_effOk, ``turnCore_effects_permitted, ``journaled_turn_effects_permitted]),
  O "system.tool-turn-pairs-results-in-order" (.partly [``orderedResults_length, ``refused_all_complete, ``toolDone_once, ``injectAll_pending, ``turnStep_inv, ``LungSpec.Stored.render_paired, ``LungSpec.Stored.envelope_roundtrip, ``LungSpec.Reply.replyCalls_nodup, ``LungSpec.Reply.unfit_call_refused] "what the model is shown pairs every call with exactly one answer (the provider's JSON around it is a boundary); the handler's promise (one answer per call, within the admission cap) is a HandlerSpec obligation; effect typing (irreversible once) is not in the turn yet"),
  O "system.no-call-runs-unless-permitted" (.proved [``refusal_none, ``turnStep_effOk]),
  O "system.replay-reproduces-state" (.proved [``recover_eq, ``journaled_replay, ``head_pins_state, ``replay_good, ``replay_append, ``settle_quiet, ``sevent_roundtrip, ``entry_roundtrip, ``rebuild_of_write, ``rebuild_of_written_json]),
  O "system.journal-before-effect" (.partly [``journaled_persists_first, ``journaled_inv_reach, ``hostStep_record_first, ``hostStep_ack, ``hostStep_one_record, ``hostStep_fresh_first] "proved on the action list the host loop produces; the interpreter's one remaining promise is to perform the list in order (tested by the crash-after-persist cases)"),
  O "system.host-loop-consistent" (.proved [``hostStep_consistent, ``hostStep_queue]),
  O "system.policies-are-the-spec" (.proved [``allow_bounded, ``cost_cached_mono, ``excerpt_fits, ``mask_clean, ``admit_window_free, ``ctxLimitOf_window_free]),
  O "system.instance-index-never-overwrites" (.proved [``Instances.instance_roundtrip, ``Instances.pickId_safe, ``Instances.pickId_first, ``Instances.pickId_same]),
  O "system.instructions-outermost-first-closest-wins" (.proved [``Instructions.pathChain_chained, ``Instructions.pathChain_last, ``Instructions.parseFrontmatter_ne_empty, ``Instructions.addSkill_closest_wins, ``Instructions.stack_nodup, ``Instructions.withExtras_nodup, ``Instructions.vet_safe, ``Instructions.vet_partition, ``Instructions.stack_vet_safe]),
  O "system.jail-argv-is-the-spec" (.proved [``LungSpec.Jail.network_unshared_unless_granted, ``LungSpec.Jail.network_granted_iff, ``LungSpec.Jail.host_readonly_first, ``LungSpec.Jail.home_hidden, ``LungSpec.Jail.protect_after_workdir, ``LungSpec.Jail.git_protected_after_workdir, ``LungSpec.Jail.workdir_mode, ``LungSpec.Jail.environment_cleared_first, ``LungSpec.Jail.home_env_is_tmp, ``LungSpec.Jail.render_inj, ``LungSpec.Jail.invocation_command_last, ``LungSpec.Jail.skill_target_inside, ``LungSpec.Jail.unsafe_name_refused]),
  O "system.chief-verbs-are-the-spec" (.proved [``LungSpec.Chief.verb_cap, ``take_needs_complete_ask, ``close_needs_landed, ``hold_key_fresh, ``restart_guard, ``LungSpec.Chief.validator_not_steward, ``LungSpec.Chief.memberDone_done]),
  O "system.steward-verbs-are-the-spec" (.proved [``verb_cap, ``verb_never_done, ``delegate_needs_complete_brief, ``land_needs_authority, ``memberDone_done, ``memberDone_retired, ``validator_not_author]),
  O "system.delegation-refuses-the-infeasible" (.proved [``LungSpec.Feasibility.check_admit_sound, ``LungSpec.Feasibility.check_readOnly_admits, ``LungSpec.Feasibility.check_discover_admits, ``LungSpec.Feasibility.check_mixed_admits, ``LungSpec.Feasibility.check_refuses_all_blocked, ``LungSpec.Feasibility.check_refuses_red, ``LungSpec.Feasibility.writeBlock_readOnly, ``LungSpec.Feasibility.task91_shapes, ``LungSpec.Steward.delegate_infeasible_starts_nothing, ``LungSpec.Steward.delegate_assigned_feasible, ``LungSpec.Steward.delegate_scripts_refused, ``LungSpec.Steward.plan_infeasible_plans_nothing, ``LungSpec.Steward.assigned_call_feasible, ``LungSpec.Outcome.writeStopOutcome_some, ``LungSpec.Outcome.recoverEnded_mentions]),
  O "system.run-ends-in-one-typed-outcome" (.proved [``LungSpec.Outcome.Tag.mem_all, ``LungSpec.Outcome.Kind.mem_all, ``LungSpec.Outcome.Kind.ofName_name, ``LungSpec.Outcome.decodeRaw_tag, ``LungSpec.Outcome.decodeRaw_kind, ``LungSpec.Outcome.parse_ok, ``LungSpec.Outcome.parse_byModel, ``LungSpec.Outcome.decode_ok, ``LungSpec.Outcome.decode_toJson, ``LungSpec.Outcome.finalize_once, ``LungSpec.Outcome.ofReport_ok, ``LungSpec.Outcome.ofReport_finish, ``LungSpec.Outcome.ofReport_final, ``LungSpec.Outcome.ofReport_budget, ``LungSpec.Outcome.ofReport_nofinish, ``LungSpec.Outcome.render_bracketed, ``LungSpec.Outcome.render_mentions_blocked, ``LungSpec.Outcome.unknownRefs_nil_iff, ``LungSpec.Outcome.finishRun_ok_iff, ``LungSpec.Outcome.mem_modelKinds, ``LungSpec.Outcome.enabled_iff, ``LungSpec.Outcome.writeStopOutcome_some, ``LungSpec.Outcome.recoverEnded_mentions, ``LungSpec.System.final_reply_runs_tools, ``LungSpec.System.settleEnd_done, ``LungSpec.System.endsRun_failed_finish, ``LungSpec.System.terminal_step_outcome, ``LungSpec.Reply.final_keeps_tools, ``LungSpec.Reply.admitCallsK_final, ``LungSpec.ModelPlan.closingK_final]),
  O "system.edit-notice-is-ephemeral-and-bounded" (.proved [``LungSpec.EditSteer.edit_none_when_edited, ``LungSpec.EditSteer.edit_none_without_total, ``LungSpec.EditSteer.edit_fires_once, ``LungSpec.EditSteer.edit_text, ``LungSpec.EditSteer.reached_zero, ``LungSpec.EditSteer.requestMsgs_tail_only]),
  O "system.refusal-wording-is-the-spec" (.proved [``LungSpec.Refusal.chief_wording_bracketed, ``LungSpec.Refusal.chief_wording_generic, ``LungSpec.Refusal.chief_facts_nonempty, ``LungSpec.Refusal.chief_mentions, ``LungSpec.Refusal.fleet_wording_bracketed, ``LungSpec.Refusal.fleet_wording_generic, ``LungSpec.Refusal.fleet_facts_nonempty, ``LungSpec.Refusal.fleet_mentions]),
  O "system.finish-gate-asks-before-finishing" (.proved [``gate_holds_finish, ``gate_pass_is_ungated]),
  O "system.finish-gate-refusal-feeds-back-and-counts" (.proved [``gate_refusal_buffers, ``gate_refusal_counts]),
  O "system.finish-gate-bounded" (.proved [``turn_rounds_reach, ``gate_stops]),
  O "system.finish-check-is-the-spec" (.proved [``LungSpec.FinishCheck.run_none_iff, ``LungSpec.FinishCheck.run_some, ``LungSpec.FinishCheck.run_pass, ``LungSpec.FinishCheck.run_default, ``LungSpec.FinishCheck.runM_id, ``LungSpec.FinishCheck.mem_plan, ``LungSpec.FinishCheck.silent_success_passes, ``LungSpec.FinishCheck.not_run_refuses, ``LungSpec.FinishCheck.feedback_bracketed, ``LungSpec.FinishCheck.pattern_feedback_names, ``LungSpec.FinishCheck.verify_feedback_names, ``LungSpec.FinishCheck.shown_verify, ``LungSpec.FinishCheck.shown_other]),
  O "system.call-breaker-is-the-spec" (.proved [``LungSpec.Breaker.permit_bounded, ``LungSpec.Breaker.permit_ok_iff, ``LungSpec.Breaker.permit_zero_cap, ``LungSpec.Breaker.permit_writes, ``LungSpec.Breaker.reach_bounded, ``LungSpec.Breaker.refusal_names, ``LungSpec.Breaker.capOf_default, ``LungSpec.Breaker.parseLines_append, ``LungSpec.Breaker.parseLines_junk]),
  O "system.off-switch-is-read-at-every-boundary" (.proved [``LungSpec.Off.callGate_iff, ``LungSpec.Off.callGate_failed, ``LungSpec.Off.off_ends_agent, ``LungSpec.Off.off_ends_agentH, ``LungSpec.Off.off_ends_turn, ``LungSpec.Off.off_no_call, ``LungSpec.Off.supervise_off_escalates, ``LungSpec.Off.spawnAllowed_off, ``LungSpec.Off.spawnAllowed_on, ``LungSpec.Off.fleetGate_off, ``LungSpec.Off.fleetGate_on, ``LungSpec.Off.fleetGate_no_start, ``LungSpec.Off.chiefGate_off, ``LungSpec.Off.chiefGate_on, ``LungSpec.Off.mem_stopTargets_iff, ``LungSpec.Off.stopTargets_retired, ``LungSpec.Off.stopTargets_reachable]),
  O "system.finish-gate-recovery" (.proved [``settleGate_cancelled, ``settle_quiet]),
  O "system.recovery-settles-in-flight-over-the-core" (.proved [``settle_quiet, ``settle_cancelled, ``settleFold_held, ``settleFold_idle]),
  O "system.journal-backend-is-any-compliant-port" (.proved [``recover_eq, ``head_pins_state, ``read_logAll]),
  O "system.memory-and-allocation-bounded" (.open_ "allocation ratchet only (a ratchet, not a proof)"),
  O "system.every-commission-ends" (.proved [``commission_ends, ``answer_exists, ``mu_decreases, ``stepH_reply_progress, ``stepH_failed_progress]),
  O "system.tool-calls-paired-and-irreversible-once" (.partly [``dispatchAll_paired, ``settleTools_paired, ``irreversible_once, ``turn_settled, ``orderedResults_length] "irreversible-once is proved for the tool log (Tools) but not yet wired into the turn"),
  O "system.no-forbidden-channel" (.partly [``turnStep_sends, ``crew_cross_branch_refused, ``inject_sound] "the machine addresses only its commissioner or the sender it refused (proved over the closed alphabets); delivery between hosts is the commission and inbox handlers' (a world-level statement is open)"),
  O "system.budget-never-exceeded" (.proved [``agent_left_within_cap, ``turn_left_within_cap, ``turnCore_calls_need_budget])
]

/-- What the ledger adds to a claim the theorems do not say by themselves (the generated ledger prints it beside the claim). -/
def caveats : List (String × String) := [
  ("a-spend-cap-stops-and-says-why", "bounds ISSUED CALLS (cap = budget + 1), not real spend: `Agent.spent` is the amount REMAINING (renaming it to `left` is a spec change, the owner's call), an in-flight call's cost saturates, and the call breaker (calls per hour) is the second guard"),
  ("an-observer-cannot-prompt", "proved of the machine, not live: the driver stamps every inbox item owner, sender 1 (Interp.lean:62), so the observer branch is never taken until intake stamps channels"),
  ("a-steer-is-an-inbox-item", "the steer from the parent is live; the follow-up rule (a non-parent sender) is proved of the machine, not live: every inbox sender is 1 until intake stamps senders"),
  ("escalation-goes-up-one-level", "the peer and observer rules are proved of the machine, not live: every inbox item is stamped owner, sender 1 until intake stamps channels")]

def ledger : List Obligation := rawLedger.map fun o => match caveats.lookup o.slug with | some c => o.withCaveat c | none => o
