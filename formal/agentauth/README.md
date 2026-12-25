# AgentAuth: a formal model of AMAMLJ's authorization rules

A small Lean 4 model of a slice of the [AMAMLJ v0.4 specification](https://github.com/samiel-azmaien/amamlj/blob/2d28909edf084eb7c4c33e2a32d91598b0b365e1/spec/index.html):
two-owner consent, directed grants, delegation, standing, step-up, the runtime combiner and two-party receipts.
AMAMLJ is the work of its authors at Totem. This model is independent work by Dan Hawkley (Reading Level Test), with AI
assistance from Claude; independent correspondence review and challenge design by ChatGPT, with VPS replay by Dan Hawkley.

```sh
lake build           # checks every proof; Lean 4.21.0, no other dependencies
lake exe controls    # prints 324 concrete checks as JSON lines
```

## What is proved

The following statements concern the model, including traces from its initial state, with the hypotheses of the named Lean theorems. For every finite sequence of modeled events, forged owner events and arbitrary model output are covered where relevant.

| | Result | Main theorem |
|---|---|---|
| F01 | An active connection reached from the initial state requires authenticated approval for both sides | `F01_active_needs_both_owners` |
| F02 | Model output changes no authority and makes no further action eligible | `F02_model_trace_keeps_eligibility` |
| F03 | Each side's consent, direct grant, revocations and confirmations change only through its own authenticated owner events | `F03_side_changes_only_by_its_owner` |
| F04 | An authorized action matches issuer, subject, audience, scope and resource | `F04_authorized_is_bound` |
| F05 | A missing, revoked, expired or badly signed grant, or an unavailable store, blocks on its own | `F05_*` |
| F06 | Failed preflight is final; a model cannot override a rule's block or quarantine | `F06_failed_preflight_blocks`, `F06_rule_block_final` |
| F07 | With the governing owner's opt-in threshold disabled, changes to score and age do not alter eligibility | `F07_trust_is_advisory` |
| F08 | Suspended agents are refused; restricted agents need confirmation at R3 and R4; `watch` equals `good` | `F08_*` |
| F09 | R4 always needs the governing owner's own confirmation of that action | `F09_step_up_comes_from_governing_owner` |
| F10 | Delegation only narrows, checked at admission and again at dispatch, for chains of any length | `F10_dispatch_within_direct_grant` |
| F11 | Once a grant ID is revoked, a dispatch whose presented lineage contains that ID remains ineligible | `F11_revocation_is_lasting` |
| F12 | A receipt needs valid signatures from both distinct parties on the same receipt | `F12_acceptance` |
| F13 | An accepted receipt with a matching digest can still carry a wrong result | `F13_accepted_but_wrong` |

`end_to_end` establishes both approvals, the governing owner's grant event and R4 confirmation for any logged `allow` reached from the initial state. `eligible_iff` shows the executable gate equals its written specification.
The written proof declarations use no axioms; Lean generates 33 unused `injEq` lemmas that depend on `propext`.

Independent VPS replay reproduced all 21 stages and five exact result comparisons. It also reproduced 213 developer cases, 111 contrasts and 58 planted mutations; the independently registered reviewer suite checked 33 additional concrete predictions (including four scope boundaries). See [research registration and evidence](https://github.com/thinkthoughts/amamlj/tree/0abd32b8f73ece2efbddd8687dda00986018ef45/research/rlt-tot-001/001C) and [reviewer cases](https://github.com/thinkthoughts/amamlj/tree/2e6cbbefe36738bf148a1edf20c48ea043350758/research/rlt-tot-001/001C/reviewer).

## What this leaves open

The model takes signature checks, stores, clocks, standing and rule verdicts as given inputs. It says nothing about any
running system, cryptography, concurrency, atomic budget spending, revocation delay, classifiers or availability. Simplifications:

- Scopes and resources match exactly, and approval strictness is set per grant rather than per scope.
- `expires` is exclusive: a grant is already expired at that instant.
- Any store failure blocks at every risk class, R0 included.
- An owner's confirmation covers one exact action and stays on file. Single use rests on the external replay check.
- `escalate`, `tag`, `throttle` and sanitizing are outside the model. Only a plain `allow` counts as authorization.
- Grant identifiers are not checked for freshness or uniqueness by the model. A replacement with a fresh ID invalidates an old chain that references the previous root; a same-ID replacement can leave a compatible child usable. Version binding or fresh identifiers are external requirements for the stronger replacement interpretation. Revocation results are about the IDs in the presented lineage.
- Opt-in connection auto-approval is not modeled faithfully: the optional threshold is an illustrative runtime gate, not a correspondence claim about AMAMLJ. The no-score-cap result applies with that threshold disabled. The published spec describes opt-in rules at connection time.
- Receipt signature validity and canonical binding of the content reference to all receipt fields (including artifact digest) are external facts. Changing the digest while falsely holding those facts fixed does not cause this abstract checker to reject.
- Two authenticated side approvals need not come from distinct owner identifiers. The model proves role-wise consent, not independence of human principals; receipt parties, in contrast, must be distinct agents.
- Latest model advice can replace earlier advice; it cannot broaden eligibility or override deterministic rule/preflight restrictions. No claim is made that runtime denials from prior model advice persist.

## Questions for the AMAMLJ authors

1. **Whose owner issues a grant?** §5 says an owner authorizes *their own* agent for use with a peer. §5.2 says an owner
   grants scopes *to a peer*. The model proves everything for both. They differ in one important way: if the acting agent's
   owner issues, that owner can also confirm the action and so release its own restricted agent's R3/R4 pause
   (`readings_differ`). Under the other reading, only the peer's owner can. Which is intended?
2. **R0 when the revocation store is down:** §5.7 holds R1 and above; §6.8 closes every class. Which applies?
3. **Delegating:** the model asks the owner to confirm each delegation, because `delegate.further` is R4. Is that right?
4. **Replacing a grant:** should every replacement mint a fresh grant ID or bind descendants to an immutable grant version? The model represents IDs without enforcing their freshness; a compatible same-ID replacement can preserve a delegated chain.
5. **Expiry:** is a grant valid at the exact `expires_at` instant?
6. **Opt-in rules:** is the score threshold solely a connection-time auto-approval condition, rather than an additional dispatch-time condition on an already approved grant?

## Files

`Model` definitions · `Spec` written specifications and equivalence proofs · `Theorems` F01–F13 · `Lemmas` small helpers ·
`Controls`, `ControlsCheck` concrete checks · `Mutants` weakened variants that the controls tell apart from the model
