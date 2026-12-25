# RLT-TOT-001C — independent acceptance and upstream disposition

Decision: **ACCEPTED for the registered abstract authorization model, with the correspondence limits in this review.** Not a certification of the AMAMLJ implementation, its cryptography, or full specification. Upstream submission remains on hold for contribution licensing. No new proof or model code was substituted.

## Pins and evidence

- Registration + amendment: 1126c7e417d7c4181d04a5b06705ba1ea252f001.
- Candidate: 91ae88a1d46b95c9b2440999a026f840d0c3e879.
- Developer seal: 0abd32b8f73ece2efbddd8687dda00986018ef45; archive SHA-256 c8bd3d4c1d2a8b739f0a132f0f464bab3e73795ddd57db321951f45b31473cfb.
- Independent replay: Dan Hawkley's VPS, Lean 4.21.0 commit 6741444a63ee. User-transmitted console records the verified developer archive and manifest, all 21 stages PASS, five exact committed artifact comparisons PASS, networkDisabled=true, exit 0. Independent archive SHA-256 4f272aa65bf47e1544a987dd13fe4ae9c45fa85d60cfd6cd6dd4c82c41996a18; path /home/dan/rlt-tot-001c-vps.rXJPmg/independent/RLT-TOT-001C-independent-evidence.tar.gz.
- Reviewer preregistration d64453be0a5dba043972ef23c65bb514cacbd96a; reviewer implementation 2e6cbbefe36738bf148a1edf20c48ea043350758. ChatGPT prepared challenges without reading developer Controls.lean/Mutants.lean; Dan Hawkley ran them against the built candidate.
- User-transmitted reviewer console records all 33 actual Bool outputs matching fixed expected values, the kernel assertion accepted, four manifest entries OK, exit 0. Evidence path /home/dan/rlt-tot-001c-vps.rXJPmg/reviewer.33li8u. The raw VPS archive/files were not uploaded to or directly rehashed by this reviewer; the record relies on the independently executed VPS console supplied by Dan. Developer archive verification and independent archive verification were reported by that console.

## Registered gates

| Gate | Decision | Basis |
|---|---|---|
| A01 | PASS | Source pins, registration ancestry, upstream and registration unchanged; 18 baseline files as replayed. |
| A02 | PASS for bounded model | Reviewed model and F01–F13 statements against pinned sections, with restrictions below. Not full protocol correspondence. |
| A03 | PASS | Lean build and audit replayed; 341 written declarations reported axiom-free; 33 auto-generated unused injEq lemmas use propext. |
| A04 | PASS | 213 cases and 111 contrasts reproduce; build includes kernel control checks. |
| A05 | PASS | 58 planted source mutations reproduced; semantic controls and proof failures recorded separately; one earlier control gap fixed before freeze. |
| A06 | PASS | VPS fresh clone, exact Lean version, isolated network, committed artifact comparison. |
| A07 | PASS | Separate reviewer cases registered and all 33 matched; user-run VPS logs and reported manifests as above. This is AI-assisted independent review of a different developer's work, not two independent proof kernels. |
| A08 | PASS with this independent documentation addendum | Original README's broad phrasing requires the limits below. Corrected upstream README in exact port commit 7ee62117a03be539e54c29d191ef9438007fc0fb. |

## Statement correspondence and disposition

F01/F03: role-wise approvals and owner isolation from initial state or stated event hypotheses; no assumption of distinct humans. F02: model advice does not change authority or eligibility and cannot authorize beyond preflight or rule ceilings. It may replace an earlier restrictive advice, reopening already eligible actions. F04/F05: exact resource/scope and grant binding, validity, signatures, store and revocation for presented chain; external facts trusted. F06: strict deterministic combiner, plain allow only. F07: score/age invariance with opt-in disabled, not opted-in auto-approval semantics. F08/F09: standing and exact action confirmation by the governing owner, under both possible issuer readings. F10/F11: attenuation of each modeled link and presented lineage; revocation persists for identifiers and does not prove version/fresh ID semantics. F12/F13: signatures over the same referenced content, distinct designated agent IDs, and receipt/digest agreement cannot imply truth of task result; full canonical reference binding is external.

All reviewer predictions matched: C01–C04 for both issuer readings (22 checks); C05–C09 (11 checks). Four boundary categories require explicit caveats rather than being presented as security guarantees:

- C06: compatible same-ID root replacement preserves an old chain (true). A new root ID refuses the tested old chain (C05). The README's original sentence implying replacement gets a fresh ID was stronger than executable semantics. External freshness/immutable version binding must be made explicit. This does not invalidate F11 for a revoked ID in the presented lineage.
- C07: an opted-in minimum score of 100 refuses a good, explicitly approved action at 99 and allows it at 100. The spec's §§4.5, 5.2, 5.4 opt-in examples describe connection auto-approval, not a new dispatch-time cap. The optional threshold is an illustrative non-corresponding feature; the accepted F07 slice has it disabled.
- C08: a receipt and two signatures for a common symbolic content reference are accepted; modified content reference refused. Altering artifactDigest alone with content reference and valid flags unchanged is accepted. External signature validation must bind the full canonical contents. No collision, signature forgery or implementation exploit is demonstrated.
- C09: a shared owner ID can authenticate two side approvals; one approval remains insufficient. Distinct real owners are not established by role-wise consent.

## Review of report section 4 choices

1. Issuer direction: accept parameterization of both readings, author intent unresolved. 2. Delegation requiring owner confirmation: accept conservative abstraction, author intent unresolved. 3. Standing of all lineage agents: accept stronger conservative model, not verbatim protocol claim. 4. Direct-only full access: accept stated simplification, no blanket equivalence to every approval mode. 5. Admission of expired parent: accept distinction of admission and dispatch, not a certification of eager admission rules. 6. Latest advice: accept only eligibility-relative safety; not monotonic over past advice. 7. pending/active/closed: accept restricted lifecycle, pause/resume excluded. Conservative R0 store failure and half-open expiry convention remain explicit. No additional author-specific assumption is silently accepted as production behavior.

## Port and licensing

The independent reviewer prepared the PR branch rlt-tot-001c-pr at 7ee62117a03be539e54c29d191ef9438007fc0fb, directly on observed unchanged upstream main 2d28909edf084eb7c4c33e2a32d91598b0b365e1. GitHub compare confirms one commit, only 14 additions under formal/agentauth/, no existing file changed. Each of the 13 non-README Git blob IDs exactly matches the independently replayed patch; README alone is revised to incorporate this review and credit AI assistance. Exact final port branch has not been rebuilt on VPS yet; prior replay built the exact computational files. No upstream PR opened. The upstream repository had no explicit license file at review; registration requires maintainer agreement on contribution licensing before submission. Ask maintainer, do not assert an existing license or agreement. No claim of endorsement or employment.
