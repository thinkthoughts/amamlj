# RLT-TOT-001C developer report

Registration `1126c7e417d7c4181d04a5b06705ba1ea252f001` (with Amendment 001). Baseline
`2d28909edf084eb7c4c33e2a32d91598b0b365e1`, AMAMLJ v0.4. **Status: developer candidate; formal acceptance pending independent
review and replay.** Developed by Claude (Anthropic) from Dan Hawkley's registration.

The results are statements about the abstract model in `lean/`. Whether Totem's software, or the full specification, matches the
model is a separate question that this work leaves open.

## 1. Obligations

Source sections are in the pinned `spec/index.html`. All theorems are in `lean/AgentAuth/Theorems.lean`, namespace `AgentAuth`.
Each holds for both readings of who issues a grant (question Q1).

| ID | Declarations | Sections | Controls |
|---|---|---|---|
| F01 | `F01_active_needs_both_owners`, `F01_missing_consent_refused`, `F01_inactive_refused` | 5.5 | N01, P01 |
| F02 | `F02_model_event_keeps_authority`, `F02_model_trace_keeps_authority`, `F02_model_trace_keeps_eligibility`, `F02_model_only_narrows` | 1.2, 6.6 | N02 |
| F03 | `F03_owner_event_keeps_other_side`, `F03_bad_owner_event_ignored`, `F03_side_changes_only_by_its_owner`, `F03_grant_comes_from_governing_owner` | 1.2, 5, 5.5 | N03, P02 |
| F04 | `F04_authorized_is_bound`, `F04_wrong_{issuer,subject,actor,audience,target,scope,resource}` | 5.1, 5.3, 6.2 | N04, P01 |
| F05 | `F05_{no_grant,revoked,expired,not_yet_valid,bad_grant_signature,bad_request_signature,bad_child_signature,store_unavailable}`, with `F06_failed_preflight_blocks` for "regardless of model allowance" | 1.2, 5.7, 6.2 | N05 |
| F06 | `F06_failed_preflight_blocks`, `F06_decision_at_least_as_strict`, `F06_rule_block_final`, `F06_rule_quarantine_holds`, `F06_authorized_is_eligible` | 6.2, 6.6 | N06 |
| F07 | `F07_trust_is_advisory`, `F07_age_never_matters` | 4.5, 4.9, 5.2 | N07 |
| F08 | `F08_suspended_refused`, `F08_suspended_actor_refused`, `F08_restricted_needs_confirmation`, `F08_watch_equals_good` | 4.5, 5.2, 6.2 | N08, P03 |
| F09 | `F09_r4_needs_step_up`, `F09_step_up_comes_from_governing_owner` | 5.1, 5.4 | N09, P03 |
| F10 | `F10_admission_attenuates`, `F10_children_were_admitted`, `F10_dispatch_within_direct_grant`, `F10_strictest_approval_applies` | 5.6 | N10, P04 |
| F11 | `F11_revoked_ancestor_blocks`, `F11_revocation_is_lasting` | 5.6, 5.7 | N11 |
| F12 | `F12_acceptance`, `F12_missing_party_refused` | 3, 4.1 | N12, P04 |
| F13 | `F13_accepted_but_wrong`, `F13_no_implication` | 4.1 | N13 |

Supporting results: `eligible_iff`, `attenuates_iff`, `needsConfirmation_iff` and `authorized_iff` tie each executable decision to a
written proposition. `closed_is_final`, `logged_allow_is_justified` and `end_to_end` cover whole traces.

## 2. Acceptance gates

| Gate | Developer | Independent | Evidence |
|---|---|---|---|
| A01 source provenance | PASS | BLOCKED | `results/source_pins.json`: commit, blob and SHA-256 of all 18 upstream files, unchanged |
| A02 model and design | PASS | BLOCKED | `lean/AgentAuth/Model.lean`, `Spec.lean`; sections 1, 3 and 4 here |
| A03 kernel-checked proofs | PASS | BLOCKED | `results/declarations.jsonl`: no written declaration uses any axiom |
| A04 controls | PASS | BLOCKED | `results/controls.jsonl`; also checked by the kernel in `ControlsCheck.lean` |
| A05 mutation sensitivity | PASS | BLOCKED | `results/mutations.json`: 58 of 58 source defects change a named control's outcome |
| A06 fresh build | PASS | BLOCKED | `evidence/`: clean clone, network disabled during the build |
| A07 independent review and replay | BLOCKED | BLOCKED | [ACCEPTANCE.md](ACCEPTANCE.md) |
| A08 README and questions | PASS | BLOCKED | [lean/README.md](lean/README.md), [UPSTREAM-PR.md](UPSTREAM-PR.md) |

**Axioms.** All written declarations are axiom-free: no `propext`, `Quot.sound` or `Classical.choice`, and no `sorry`, `admit`,
`native_decide` or custom axiom. Lean itself generates 33 `injEq` lemmas that use `propext`; none of the written declarations
depends on them. The control checks use `decide +kernel`, which is evaluated by the kernel.

**Controls.** 213 cases and 111 contrasts, run for both readings. A *case* compares the model with a stated outcome. A *contrast*
shows an input where the model and a named weakened variant disagree. Compiled code and the kernel agree on all of them. The
N-to-F mapping comes from the registration; the table above was written after the first control runs.

**Mutations.** Two categories, kept separate. *Behavior:* each of 58 one-place edits to `Model.lean` changes the outcome of the
controls named for it. *Proofs:* each edit also makes at least one proof fail to compile. The second is reported for
information and is no evidence of a semantic difference by itself.

## 3. Assumptions and unbounded types

- **Trusted inputs:** `Facts` (time, signature results, store and limit status, unspent budgets, standing, scores), `Rules`
  (rule and fail-mode verdicts), the `authentic` flag on events, the scope-to-risk registry, and each receipt signature's `valid` flag.
- **Unbounded:** identifiers, times, amounts, depths and scores are `Nat`. Chains, traces, permission lists and signature lists
  are finite lists of any length. Classes such as risk, standing and verdict are finite enumerations.
- **Hypotheses in theorems:** `F07_trust_is_advisory` needs the governing owner's opt-in rule to be off, and
  `optIn_matters` shows the hypothesis is necessary. `F08_watch_equals_good` assumes every agent is `good` or `watch`.
- **Distinctness:** no theorem assumes the two owners differ. If one owner held both sides, F01 would still say that both sides
  were approved, by the same owner.

## 4. Model choices for the reviewer to confirm

1. The issuing side is a parameter (Q1). The governing owner is the one who issues, confirms and revokes.
2. Delegation needs the governing owner's confirmation, because the specification classes `delegate.further` as R4.
3. Standing is checked for every agent in a chain, so a suspended or restricted intermediate also counts.
4. Full access counts only for directly issued grants; a delegated R3 action under it asks the owner.
5. An expired parent can still admit a child. Dispatch checks every ancestor's window, so such a child is unusable.
6. Model advice is the latest one received, whichever action it was about. It can only narrow.
7. A connection has states `pending`, `active` and `closed`. Pausing and resuming are outside the model.

## 5. Findings

- **R01. The grant issuer is ambiguous, and it matters.** §5 describes an owner authorizing their own agent, and §5.2 an
  owner granting to a peer. The overview page has sentences of both kinds. If the acting agent's owner is the issuer, a restricted
  agent's own owner can release its R3/R4 pause. `readings_differ` checks this in the kernel for both. This is a question about
  the published text, with no claim about Totem's implementation.
- **R02. R0 under store failure is stated two ways** (§5.7 and §6.8), as the registration noted. The model takes the stricter one.
- **R03. A gap in the developer's own controls was found and fixed.** Mutation testing first distinguished 57 of 58
  defects. No control isolated the parent link of a delegated grant. A child that outlives a replaced grant now does.
- **R04. Receipt acceptance is silent on correctness by design.** F13 holds for every digest function, collision-free ones included.
  It describes what a two-party signature means and reports no fault.
- **R05. Contribution licensing is open.** The upstream repository has no licence file.

## 6. Limits

One developer wrote the model, the theorems, the controls and the mutations, so agreement among them is weaker than independent
review. The 58 defects are a chosen sample. Trust also rests on Lean 4.21.0's kernel and compiler; no second proof checker was run.
