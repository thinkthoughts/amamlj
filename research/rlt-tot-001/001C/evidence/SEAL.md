# RLT-TOT-001C developer evidence seal

| Item | Value |
|---|---|
| Candidate commit | `91ae88a1d46b95c9b2440999a026f840d0c3e879` |
| Registration commit | `1126c7e417d7c4181d04a5b06705ba1ea252f001` |
| Baseline commit | `2d28909edf084eb7c4c33e2a32d91598b0b365e1` |
| `spec/index.html` SHA-256 | `1601b43b6bbe718908c3b2a547f26a7d6f6c27919813c0b017b649ec49794e28` |
| Evidence archive SHA-256 | `c8bd3d4c1d2a8b739f0a132f0f464bab3e73795ddd57db321951f45b31473cfb` |
| Lean | 4.21.0, commit `6741444a63ee`; Linux release archive SHA-256 `455c6df09d5bd54d2a51b137939c47e2dda816d512ac789c4b3642c9bf98bde8` as downloaded |
| Replay | Fresh clone from GitHub, Python 3.10, network disabled during builds, developer role, 2026-12-24: PASS |
| Formal acceptance | Pending independent review and replay |

```sh
cd research/rlt-tot-001/001C/evidence
sha256sum -c RLT-TOT-001C-developer-evidence.tar.gz.sha256
D=$(mktemp -d) && tar -xzf RLT-TOT-001C-developer-evidence.tar.gz -C "$D"
cd "$D/evidence" && sha256sum -c MANIFEST.sha256
```

Timestamps make each archive hash unique, so compare the results inside between machines. These hashes detect later changes;
they carry no proof of who ran the replay.
