# RLT-TOT-001C independent acceptance (VPS)

Run on a second machine as an ordinary user. Needs git, Python 3.10+ and Lean 4.21.0. Allow about 1.5 GB if the toolchain is new,
plus 150 MB for the replay. The mutation step takes 5 to 15 minutes on two cores.

## 1. Toolchain (skip if `lean +leanprover/lean4:v4.21.0 --version` already works)

```sh
curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -o elan-init.sh   # read it before running
sh elan-init.sh -y --default-toolchain leanprover/lean4:v4.21.0
. ~/.elan/env
```

## 2. Replay

The candidate commit is in `evidence/SEAL.md`, one commit later on `rlt-tot-001c`. Confirm it with the developer separately.

```sh
export ELAN_TOOLCHAIN=leanprover/lean4:v4.21.0
CANDIDATE=<40-character candidate commit>
SRC=https://github.com/thinkthoughts/amamlj
mkdir -p ~/rlt-tot-001c && cd ~/rlt-tot-001c
git clone --quiet "$SRC" review
git -C review checkout --quiet --detach "$CANDIDATE"
python3 -I review/research/rlt-tot-001/001C/replay.py --source "$SRC" --commit "$CANDIDATE" --out "$PWD/independent" --role independent
echo "exit $?"
```

Exit 0 means every step passed and the results equal the committed ones. `replay.json` records whether the build ran with the
network disabled (`networkDisabled`); some systems forbid that to ordinary users, and the build then runs normally.
Keep a failed run's folder, and use a new `--out` for any further attempt.

## 3. Reconstruct and challenge

1. Read `lean/AgentAuth/Model.lean` against the pinned specification before reading the theorems. Do the definitions say what
   sections 4.5, 5 and 6.2 say?
2. Read each theorem *statement* in `Theorems.lean`. Does it express its registered obligation, with acceptable hypotheses?
3. Write your own cases, with outcomes fixed beforehand, without opening `Controls.lean`. Save as `Challenge.lean` in the
   replay's `independent/checkout/research/rlt-tot-001/001C/lean/` and run `lake env lean Challenge.lean`:

```lean
import AgentAuth.Theorems
open AgentAuth
-- #eval eligible cfg authority facts action      -- a concrete case
-- example : <a property you expect> := ...       -- a property of your own
-- #print axioms F10_dispatch_within_direct_grant
```

## 4. Decide

Record PASS, FAIL or BLOCKED for A01–A08 with your archive's SHA-256, and approve or dispute each model choice in `REPORT.md`
section 4. Any mandatory FAIL or BLOCKED prevents acceptance. Record the decision in a new commit, leaving the candidate and the
developer evidence unchanged. The upstream PR stays closed until then.
