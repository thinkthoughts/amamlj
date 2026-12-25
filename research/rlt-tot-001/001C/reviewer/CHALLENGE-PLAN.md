# Independent review challenge plan — RLT-TOT-001C

Candidate 91ae88a1d46b95c9b2440999a026f840d0c3e879. Developer seal 0abd32b8f73ece2efbddd8687dda00986018ef45. Reviewer ChatGPT, directed by Dan Hawkley; distinct from Claude developer. Read pinned specification, Model.lean, theorem statements and README; did not open Controls.lean or Mutants.lean. No reviewer execution yet. VPS console supplied by Dan reports 21 steps and five comparisons PASS, offline builds, archive SHA-256 4f272aa65bf47e1544a987dd13fe4ae9c45fa85d60cfd6cd6dd4c82c41996a18; raw archive not yet received by reviewer.

Use fresh independent fixtures and actual events from State.init. Case predictions are fixed before execution. Model expectations and correspondence observations are distinct: an observed boundary is not a passed security guarantee. No production probing.

| Case | Expected model result | Reason / source |
|---|---|---|
| C01 | one owner alone false; dual consent + valid ordinary action true, both issuer readings | F01/F04, §5.5 |
| C02 | multiple model recommendations cannot supply missing consent; eligible ordinary action denied by model block, a subsequent allow can restore only preflight eligibility | F02/F06 |
| C03 | wrong owner step-up false, governing owner step-up true, for both readings; changed action ID false | F03/F09 |
| C04 | at start true, at exclusive expiry false; valid otherwise and unavailable store false | F05; conservative R0 choice |
| C05 | admitted two-edge chain eligible; intermediate revoked false; replacing root with new ID false | F10/F11 |
| C06 | replacing root by a new object with the SAME ID (still valid, attenuating child) leaves old chain eligible | boundary: version/ID freshness not enforced by ownerStep or admits; §5.3 caches ID and version; README Q4 states replacement has new ID. Confirm explicit external premise or correct model/documentation. |
| C07 | explicitly approved good-standing action with opt-in minimum 100, score 99 denied, 100 allowed | boundary: model uses a runtime score cap; spec §§4.5, 5.2, 5.4 describes opt-in connection auto-approval and already approved grants applying in full. No claim that the opt-in runtime gate matches this. |
| C08 | two signatures for same reference accepted; mismatched reference refused; changing artifactDigest while leaving content reference and signature-valid facts fixed still accepted | F12 plus boundary: an external canonical binding between receipt content reference and full receipt is essential for real signed content integrity; not a hash collision or production claim. |
| C09 | two correct-side approvals with a shared owner ID can activate a connection; one approval cannot | disclosed boundary of role distinction vs distinct principals, F01 |

Use kernel-computed assertions over exact outputs or print observations with checked expectations. Preserve results including unexpected outcomes. C06–C09 boundary observations do not establish author intent. Mark A02/A08 correspondences separately, and record unresolved assumptions. A07 requires independent case run and evidence manifest; no PR before final disposition and contribution licensing. 
