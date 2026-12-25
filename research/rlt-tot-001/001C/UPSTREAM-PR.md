# Prepared upstream contribution

**Status: hold.** Open only after (1) independent acceptance of the RLT-TOT-001C candidate and (2) the maintainers agree on
licensing, since the repository has no licence file. A short issue asking about both is a sensible first step.

- Into: `samiel-azmaien/amamlj`, `main` (prepared against `2d28909`; recheck for newer commits)
- Patch: [`upstream/formal-agentauth.patch`](upstream/formal-agentauth.patch) adds `formal/agentauth/` and changes no existing file.
  Apply with `git apply`. The site is served from the repository root, so the new folder would be publicly reachable there.

## Title

Add a formal model of the authorization rules (Lean 4)

## Description

This adds `formal/agentauth/`, a small Lean 4 model of the v0.4 authorization rules with machine-checked proofs. It covers consent
from both owners, directed grants, delegation, standing, R4 step-up, the runtime combiner and two-party receipts.

The proofs support the main promises of the specification, within the model: only authenticated owner events create authority,
model output can only narrow, delegation only attenuates, revoking an ancestor blocks its descendants, and score or age matters only
under an owner's opt-in rule. They cover any finite sequence of events and use no axioms. `lake build` checks everything in
seconds with Lean 4.21.0 and no other dependencies.

It is a model of the published text. Signatures, stores and clocks are inputs, and it makes no claim about Totem's implementation.

**Your input would help most on one question.** §5 reads as though an owner authorizes their own agent, and §5.2 as though an
owner grants to the peer. Under the first reading, a restricted agent's own owner could release its R3/R4 pause. Which do you intend?
Four smaller questions are in the README.

Independent work by Dan Hawkley (Reading Level Test), developed with AI assistance (Claude). Licence: whatever permissive terms you prefer.
