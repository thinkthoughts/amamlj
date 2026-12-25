# AgentAuth: a formal model of AMAMLJ's authorization rules

A small Lean 4 model of a slice of the [AMAMLJ v0.4 specification](https://github.com/samiel-azmaien/amamlj/blob/2d28909edf084eb7c4c33e2a32d91598b0b365e1/spec/index.html):
two-owner consent, directed grants, delegation, standing, step-up, the runtime combiner and two-party receipts.
AMAMLJ is the work of its authors at Totem. This model is independent work by Dan Hawkley (Reading Level Test), with AI
assistance from Claude.

```sh
lake build           # checks every proof; Lean 4.21.0, no other dependencies
lake exe controls    # prints 324 concrete checks as JSON lines
```

## What is proved

For every configuration and every finite sequence of events, including forged events and arbitrary model output:

| | Result | Main theorem |
|---|---|---|
| F01 | An active connection means both owners sent authenticated approvals | `F01_active_needs_both_owners` |
| F02 | Model output changes no authority and makes no further action eligible | `F02_model_trace_keeps_eligibility` |
| F03 | Each side's authority changes only through its own owner's authenticated events | `F03_side_changes_only_by_its_owner` |
| F04 | An authorized action matches issuer, subject, audience, scope and resource | `F04_authorized_is_bound` |
| F05 | A missing, revoked, expired or badly signed grant, or an unavailable store, blocks on its own | `F05_*` |
| F06 | Failed preflight is final; a model cannot override a rule's block or quarantine | `F06_failed_preflight_blocks`, `F06_rule_block_final` |
| F07 | Score and age change nothing unless the owner opted in to a score rule | `F07_trust_is_advisory` |
| F08 | Suspended agents are refused; restricted agents need confirmation at R3 and R4; `watch` equals `good` | `F08_*` |
| F09 | R4 always needs the governing owner's own confirmation of that action | `F09_step_up_comes_from_governing_owner` |
| F10 | Delegation only narrows, checked at admission and again at dispatch, for chains of any length | `F10_dispatch_within_direct_grant` |
| F11 | Revoking any ancestor blocks its descendants, permanently | `F11_revocation_is_lasting` |
| F12 | A receipt needs valid signatures from both distinct parties on the same receipt | `F12_acceptance` |
| F13 | An accepted receipt with a matching digest can still carry a wrong result | `F13_accepted_but_wrong` |

`end_to_end` combines them for any logged `allow`. `eligible_iff` shows the executable gate equals its written specification.
The proofs use no axioms.

## What this leaves open

The model takes signature checks, stores, clocks, standing and rule verdicts as given inputs. It says nothing about any
running system, cryptography, concurrency, atomic budget spending, revocation delay, classifiers or availability. Simplifications:

- Scopes and resources match exactly, and approval strictness is set per grant rather than per scope.
- `expires` is exclusive: a grant is already expired at that instant.
- Any store failure blocks at every risk class, R0 included.
- An owner's confirmation covers one exact action and stays on file. Single use rests on the external replay check.
- `escalate`, `tag`, `throttle` and sanitizing are outside the model. Only a plain `allow` counts as authorization.

## Questions for the AMAMLJ authors

1. **Whose owner issues a grant?** §5 says an owner authorizes *their own* agent for use with a peer. §5.2 says an owner
   grants scopes *to a peer*. The model proves everything for both. They differ in one important way: if the acting agent's
   owner issues, that owner can also confirm the action and so release its own restricted agent's R3/R4 pause
   (`readings_differ`). Under the other reading, only the peer's owner can. Which is intended?
2. **R0 when the revocation store is down:** §5.7 holds R1 and above; §6.8 closes every class. Which applies?
3. **Delegating:** the model asks the owner to confirm each delegation, because `delegate.further` is R4. Is that right?
4. **Replacing a grant:** the model gives the replacement a new identifier, so old delegated grants stop working. Is that right?
5. **Expiry:** is a grant valid at the exact `expires_at` instant?

## Files

`Model` definitions · `Spec` written specifications and equivalence proofs · `Theorems` F01–F13 · `Lemmas` small helpers ·
`Controls`, `ControlsCheck` concrete checks · `Mutants` weakened variants that the controls tell apart from the model
