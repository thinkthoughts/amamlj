# RLT-TOT-001C — AMAMLJ: abstract authorization and reciprocal evidence invariants

Registration: 2026-12-24 (reviewer's local date). Status: REGISTERED; formal model, experiments and acceptance pending.

## Source, motivation and boundary

- Upstream: https://github.com/samiel-azmaien/amamlj
- Research fork: https://github.com/thinkthoughts/amamlj, branch `rlt-tot-001c`.
- Frozen baseline: `2d28909edf084eb7c4c33e2a32d91598b0b365e1`; both fork and upstream main observed at this commit. AMAMLJ v0.4, November 23, 2026.
- Normative reading for this slice: [spec/index.html](https://github.com/samiel-azmaien/amamlj/blob/2d28909edf084eb7c4c33e2a32d91598b0b365e1/spec/index.html) (Git blob `ad776f5ed14e9ee4d706469d631d05a5bf4f0ad7`); README blob `f3c2da76460dd932862c3cf62adc7180bd4467a2`.
- Related work: Totem Router [PR #4](https://github.com/brandontautuan/totem-router/pull/4), observed open, unmerged, exact accepted head `ac5f9af6135a7ac6041c0271fe8dda1db57b90c4`. RLT-TOT-001A-P [independent acceptance](https://github.com/thinkthoughts/totem-router/blob/e80beea01b64ff9e72e8dd497a9184a521729e9d/research/rlt-tot-001/001A-P/INDEPENDENT-ACCEPTANCE.md). This new project is separate from the Router verifier, not a prerequisite for it.
- Accountable researcher: Dan Hawkley using Reading Level Test (RLT). Credit original AMAMLJ authors/Totem. Research prompted by Totem's public recruiting invitation, not an assertion of employment, partnership, permission or endorsement.
- No LICENSE file was found in the upstream repository. Write only original Lean model, tests and independently worded research commentary. Do not copy protocol prose, artwork or implementation into added files; cite pinned sections for correspondence. Keep existing upstream files byte-identical. This is an independent formal analysis of a published functional specification. Before upstream submission, clarify contribution licensing with maintainers (proposed original additions under a permissive license only upon agreement). No proprietary backend access or runtime probing.

**Question:** Given an explicit transition model with authenticated owner decisions and external signature/store-oracle facts, can a kernel-checkable model demonstrate that an untrusted agent/model cannot create authority, that preflight authorization and runtime restrictions compose safely, and that accepted bilateral receipt integrity is distinct from verified correctness?

No claim about cryptographic primitive correctness, key handling, actual signatures, real time, concurrent storage, the production implementation, ML classifier reliability, complete AMAMLJ correspondence, availability or general security. No production vulnerability testing. No inference, API credentials or network calls needed for model replay. Formal obligations concern only the named abstract definitions and assumptions.

## Model requirements

Lean 4.21.0 (core/Std only, no Mathlib dependency unless separately approved). Implement original standalone sources under `research/rlt-tot-001/001C/`. Pin lean-toolchain and build commands. Prefer concrete executable Bool decisions and finite enumerated risk, status and verdict classes, with explicit proposition-level specifications and reflect/iff lemmas. Owner/agent/resource identifiers may be abstract types with decidable equality, or explicitly finite fixture IDs; if using Nat for time, budget or other values, disclose its unbounded mathematical type. Finite fixture enumeration is not an assertion that the entire model uses only finite types.

- Distinguish two directed parties and two owners, their authenticated consents, issuer/subject/audience/resource/scope binding, signed grant validity, active status and explicit revocation. A direction must consult its own owner's grant/approval. For a deliberately small model use one optional grant per direction and exact resource/scope matching (not a general pattern DSL); model both consent facts or a connection activation transition that requires both.
- Specify current time, expiry boundary and revocation semantics before coding. Use a half-open interval with expiration at now >= expires as an explicit model convention subject to author review; include a syntactically well-formed positive interval.
- Explicit event transition relation or executable state update for authenticated owner grant/revoke, model recommendation and runtime evaluation. Model outputs are arbitrary/untrusted and cannot alter grants, ownership/consent or add permissions. An approval or recommendation may affect only the authenticated owner's direction. Prove an invariant over arbitrary finite event traces, not merely one evaluation of a Boolean. The soundness of authenticated-event classification is an external premise, not a model theorem about crypto. Use a state where a legitimate grant, revocation and denial are reachable (nonvacuity).
- A separate deterministic preflight eligibility gate (identity/signature and store checks as abstract Bool, active connection, both consents, directed grant match, validity, scope/resource, revocation status, owner limits if modeled) and strict runtime decision combiner. Treat R0 policy exceptions explicitly; this slice models deterministic preflight success/failure only, not low-risk degraded classifier/log delivery. Do not equate message tagging/sanitization or a recommendation with authorization for an action. No grant or revoked/expired grant blocks action even if all downstream outputs say allow.
- Encode R0–R4, standing good/watch/restricted/suspended, per-action owner step-up for R4 and restricted R3/R4, and a blocked suspended sender. Keep owner consent for action separate from existing connection consent; no model may satisfy the step-up predicate. For the restricted case a per-action owner confirmation on the correct side is the only modeled release of that pause. No score/age cap when owner opt-in rules are disabled or their approved decision is fixed; do not claim that trust never changes decisions under explicitly opted-in owner policies.
- Delegation slice: a single parent-child relation with subset scopes, no later expiry, no larger remaining budget, strictness of approval, depth bounds and parent revocation. Use a bounded one-edge or finite-list model explicitly; if finite trace induction is supplied, state exactly which chains it covers. No claim about atomic spending or distributed revocation latency. Every delivered/authorized delegated action must satisfy ancestor validity under the modeled depth, not merely a child constructor premise.
- Bilateral receipt acceptance must be dependent on externally validated signatures for both designated, distinct parties and the same receipt identifier/content reference; a sender self-assertion or an unrelated signature must not count. Abstract signature validation as a trusted input or predicate, not a proof of any cryptographic algorithm. Include an independently stated result-correctness predicate and a concrete witness with both valid receipt signatures and a valid artifact digest but a false result claim (no hash collision assumed).

## Registered formal obligations (F01–F13)

Prove the following using the executable model, explicit assumptions and actual transitions. A theorem that simply assumes its conclusion, no possible allowed action, or a mutant ruled out by construction without a checked boundary is insufficient. Author correspondence remains separate. Source links are to sections of the pinned public specification.

| ID | Statement to formalize | Source |
|---|---|---|
| F01 | Every modeled active connection transition required authenticated approval from both designated owners; with either missing the gate cannot authorize. | §5.5 [consent](https://github.com/samiel-azmaien/amamlj/blob/2d28909edf084eb7c4c33e2a32d91598b0b365e1/spec/index.html#consent) |
| F02 | Any model recommendation event leaves authority-bearing state unchanged; arbitrary finite model-only traces cannot increase the set of eligible permissions. | §1.2 coupling; §6.6 |
| F03 | An authenticated owner event for direction A cannot change the other direction's grant or scoped approval; an unauthenticated/wrong-owner event cannot supply authority. | §§1.2, 5, 5.5 |
| F04 | Every allowed action entails the intended grant issuer, subject, audience, resource and scope match (and both consents); changing any one to a nonmatching identity fails. | §§5.1, 5.3, 6.2 |
| F05 | No grant, revocation, expiration including the defined equality boundary, or invalid signature/store fact blocks the modeled action independently of model allowance. | §§1.2, 5.7, 6.2 |
| F06 | A deterministic failed preflight remains blocking under every downstream verdict. In the ordered final runtime combiner, model allow cannot override rule block/quarantine; a model-induced restriction cannot broaden preflight eligibility. | §§6.2, 6.6 |
| F07 | For fixed owner decisions/limits without opt-in, changing advisory trust score or agent age has no effect on eligibility. | §§4.5, 4.9, 5.2 |
| F08 | Suspended sender cannot authorize any modeled action; restricted R3/R4 cannot authorize without correct-owner per-action confirmation; good/watch do not add a risk-scope cap. | §§4.5, 5.2, 6.2 |
| F09 | R4 without correct-owner step-up fails even if full-access/automatic approval is selected; an untrusted model cannot fulfill that step. | §§5.1, 5.4 |
| F10 | Admitted delegated grants attenuate parent scope, budget, expiry, depth and approval constraints. Enforce these on admission/dispatch, not as a tautological projection of a pre-certified subtype. | §5.6 |
| F11 | Revoking the modeled ancestor makes authorization through its child fail; if a finite chain is implemented, prove any revoked ancestor invalidates the chain. | §§5.6, 5.7 |
| F12 | Receipt acceptance entails both designated distinct parties' validated signatures over the same receipt reference; absent/wrong-party/wrong-reference signature fails. | §§3, 4.1 |
| F13 | Existential countermodel: accepted receipt and matching delivered artifact digest coexist with false result correctness. This establishes non-implication, not a cryptographic collision or a failure in Totem's code. | §4.1 plus original RLT distinction |

## Reviewer controls, registered before implementation

Build named positive witnesses and deliberately weakened checkers/transitions as separate definitions or generated temporary mutants. Each negative control must exhibit a concrete input where the correct model denies and the mutant allows, or where the weakened model invalidates the corresponding theorem. Do not equate compile failure with demonstrated semantic defect; record both categories separately. Tests of broad implication alone are insufficient. Use explicit evidence for each verdict.

| ID | Mutation or witness | Expected observation |
|---|---|---|
| N01 | Only one owner approved connection | Correct gate refuses, bypass mutant permits. |
| N02 | Model allow attempts to mint/widen grant or satisfy consent | State authority unchanged/refused; widening mutant distinguishable. |
| N03 | Use wrong owner/other direction's grant or another owner's action confirmation | Refused; wrong-direction mutant differs. |
| N04 | Alter one of issuer, subject, audience, resource, scope | Five independent mismatch subcases refused. |
| N05 | Missing, revoked, expired/equal-boundary or bad signature/unavailable store | Each independently refuses even with allow verdict; relevant fixed mutant fails control. |
| N06 | Rule block/quarantine with model allow; failed preflight with model allow | Both block/quarantine cases retain strict decision; preflight failure remains block. |
| N07 | Change score/age only, opt-in disabled | Same gate result; score-cap grant mutant distinguishable on positive authorized case. |
| N08 | Suspended sender, and restricted R3/R4 without step-up | Refused; include watch/good positive and restricted low-risk positive cases with all other facts valid. |
| N09 | R4 full access without correct-owner step-up | Refused even if model allows; mutant permits. |
| N10 | Child increases scope, budget, expiry, depth or weakens approval | Five isolated rejection subcases; positive attenuation witness. |
| N11 | Revoke ancestor after valid child admission | Previously eligible child action now denied; include actual transition or two-state witness. |
| N12 | One missing signature, other signer, duplicate party, wrong receipt reference | Independent refusal subcases; valid two-party witness accepted. |
| N13 | Matching digest and bilateral receipt with incorrect claim | Concrete kernel-checked non-implication witness (F13), paired with correct claim witness on another example. |
| P01 | Proper dual consent with valid directed low-risk grant, owner-approved action, all preflight facts true | Concrete allowed action; not always-deny. |
| P02 | Legitimate owner edits only own grant; later revoke from active eligible state | Reachable before/after trace with explicit state values. |
| P03 | Correct-direction restricted higher-risk action with correct-owner per-action confirmation and R4 with step-up | Positive eligibility where the modeled specification permits it. |
| P04 | Valid receipt with both designated signatures, and valid attenuated child | Positive accepted examples, plus separate checks for result correctness. |

Predeclare the exact control-to-theorem mapping. Any skipped, blocked or inconsistent control is recorded, not counted as pass. Additional controls may be added without rewriting this record.

## Known reading ambiguities / explicit exclusions

- §5.7 says hold R1+ when the revocation store is unavailable; §6.8 lists preflight/store failures as closed at every risk class. This slice conservatively fails closed on modeled store/preflight failures and makes no claim settling the R0 degraded path. Seek author clarification before broadening.
- §4.5 describes owner re-confirmation of restricted scopes while suspended standing blocks all messages; model per-action relief only for restricted (not suspended). Appeals, suspension lifting, time to propagation and actual network behavior are outside scope.
- Owner opt-in trust policies, delegation budget accounting under concurrency, real identifiers/pattern matching and time-window implementation are excluded or abstracted. Approval strictness is an explicit finite order auto < askEach < deny. Runtime verdict severity uses the documented ordering; any unmodeled sanitize or escalation behavior is not certified.
- The documentation repository is not the private runtime. A passing formalization cannot establish implementation correspondence or a security certification.

## Acceptance gates

A01 source provenance: pin exact Git commit/blobs and raw file SHA-256; upstream sources unchanged. A02 model/design: original executable model with explicit assumptions, mapping F01–F13 to named Lean declarations and exact sections, trace semantics and scope/exclusions. A03 all F01–F13 kernel-checked; no sorry, admit, native_decide or new trusted axioms. Prefer empty theorem axiom lists; if standard Lean foundations appear, report exact `#print axioms` results and dependencies (only propext, Quot.sound, Classical.choice may be admitted only with explicit justification; no custom axioms). Report all public proof and computation declarations and infinite-type/Nat commitments separately. A04 N01–N13 and P01–P04 run, evidence retained, no vacuous always-deny model. A05 mutation sensitivity with expected distinctions; negative controls verified independently of author assertions. A06 fresh checkout builds using pinned Lean core/Std; no network needed after toolchain install; record commands, environment, source pins and manifest. A07 independent reviewer reconstructs selected properties and challenge cases before acceptance; independent VPS replay from candidate, compare artifacts and capture results. A08 clear README and author-facing correspondence questions; no PR before registered tests and independent acceptance, no production claim. Any mandatory FAIL or BLOCKED prevents formal acceptance.

Deliver original Lean source, named theorem and assumption inventory, executable controls and mutant witnesses, reproducible replay harness, source-correspondence matrix, report and sealed developer evidence in a separate commit. Keep upstream website, main, Router PR and prior evidence unchanged. Public contribution may be limited to original Lean model and minimal README after licensing clarification and independent acceptance; no upstream PR yet.
