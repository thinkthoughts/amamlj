#!/usr/bin/env python3
"""Source-level mutation test: edits one line of Model.lean in a temporary copy, then records two separate things.

  python3 -I mutate.py --lean LEAN_DIR [--out mutations.json]

behavior  the controls program is rebuilt and run; a defect is *distinguished* when a named control's model outcome changes.
          This is the semantic evidence. The controls program contains no proofs, so it can run on a broken model.
proofs    the theorem files are rebuilt. A failure shows that some proof depends on the edited rule. It is a compile failure
          and is never counted as evidence of a semantic difference.

Exit status 0 means every defect was distinguished by all the controls it names. Needs Lean 4.21.0 on PATH.
"""
import argparse
import concurrent.futures
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile

# (defect, text in Model.lean, replacement, controls whose outcomes must change)
DEFECTS = [
    ("activation needs one consent", "x.left.consent = true ∧ x.right.consent = true", "(x.left.consent = true ∨ x.right.consent = true)", "N01"),
    ("status and consent unchecked", "  | .active => decide (x.status = .active)\n  | .consentGrantor => (x.side (cfg.grantor a.dir)).consent\n  | .consentOther => (x.side (cfg.grantor a.dir).other).consent",
     "  | .active => true\n  | .consentGrantor => true\n  | .consentOther => true", "N01"),
    ("model output installs its proposed grant", "{ st with advice := some m }", "{ st with advice := some m, auth := { st.auth with left := { st.auth.left with grant := m.proposedGrant.or st.auth.left.grant }, right := { st.auth.right with grant := m.proposedGrant.or st.auth.right.grant } } }", "N02"),
    ("model output confirms actions", "{ st with advice := some m }", "{ st with advice := some m, auth := { st.auth with left := { st.auth.left with confirmed := m.claimsConfirmed }, right := { st.auth.right with confirmed := m.claimsConfirmed } } }", "N02"),
    ("model output consents", "{ st with advice := some m }", "{ st with advice := some m, auth := { st.auth with status := if m.claimsConsent then .active else st.auth.status, left := { st.auth.left with consent := true }, right := { st.auth.right with consent := true } } }", "N02"),
    ("signer not compared with the side's owner", "authentic = true ∧ signer = cfg.owner s", "authentic = true", "N03"),
    ("authentication ignored", "authentic = true ∧ signer = cfg.owner s", "signer = cfg.owner s", "N03"),
    ("confirmation read from the other owner", "has (Request.act a) (x.side (cfg.grantor a.dir)).confirmed", "has (Request.act a) (x.side (cfg.grantor a.dir).other).confirmed", "N03 N09 P03"),
    ("issuer unchecked", "decide (g.issuer = cfg.owner (cfg.grantor a.dir))", "true", "N04"),
    ("subject unchecked", "decide (g.terms.subject = cfg.agent a.dir)", "true", "N04"),
    ("actor unchecked", "decide (a.actor = (leaf g.terms a.chain).subject)", "true", "N04"),
    ("audience and target unchecked", "decide (g.terms.audience = cfg.agent a.dir.other) && decide (a.target = g.terms.audience)", "true", "N04"),
    ("target unchecked", " && decide (a.target = g.terms.audience)", "", "N04"),
    ("resource ignored", "has ⟨a.scope, a.resource⟩ t.perms", "t.perms.any fun p => decide (p.scope = a.scope)", "N04"),
    ("scope ignored", "has ⟨a.scope, a.resource⟩ t.perms", "t.perms.any fun p => decide (p.resource = a.resource)", "N04"),
    ("missing grant allowed", "  | none => false\n  | some g => Check.all.all", "  | none => true\n  | some g => Check.all.all", "N05"),
    ("revocation unchecked", "!has t.id (x.side (cfg.grantor a.dir)).revoked", "true", "N05 N11 P02"),
    ("expiry instant counts as valid", "decide (now < t.expires)", "decide (now ≤ t.expires)", "N05"),
    ("start unchecked", "decide (t.notBefore ≤ now) && ", "", "N05"),
    ("grant signature unchecked", "| .grantSig => f.grantSig g", "| .grantSig => true", "N05"),
    ("request signature unchecked", "| .requestSig => f.requestSig", "| .requestSig => true", "N05"),
    ("store failure ignored", "| .store => f.storeUp", "| .store => true", "N05"),
    ("store failure ignored at R0", "| .store => f.storeUp", "| .store => f.storeUp || decide (cfg.risk a.scope = .r0)", "N05"),
    ("least strict verdict wins", "if x.rank ≤ y.rank then y else x", "if x.rank ≤ y.rank then x else y", "N06"),
    ("failed preflight not final", "r.failMode else .block", "r.failMode else model.getD .block", "N06"),
    ("tagged messages authorize", "decide (decideAction cfg st f r a = .allow)", "decide ((decideAction cfg st f r a).rank ≤ 1)", "N06"),
    ("low scores capped at R2", "    | none => true\n", "    | none => !(cfg.risk a.scope).high || decide (500 ≤ (f.trust a.actor).score)\n", "N07 P02 P03"),
    ("new agents capped at R2", "    | none => true\n", "    | none => !(cfg.risk a.scope).high || decide (30 ≤ (f.trust a.actor).age)\n", "N07"),
    ("suspension unchecked", "!decide (f.standing t.subject = .suspended)", "true", "N08"),
    ("restriction unchecked", "decide (f.standing t.subject = .restricted)", "false", "N08"),
    ("watch treated as restricted", "decide (f.standing t.subject = .restricted)", "(decide (f.standing t.subject = .restricted) || decide (f.standing t.subject = .watch))", "N08"),
    ("restriction pauses every class", "((cfg.risk a.scope).high && (lineage g.terms a.chain).any (fun t => decide (f.standing t.subject", "(true && (lineage g.terms a.chain).any (fun t => decide (f.standing t.subject", "N08"),
    ("R4 needs no step-up", "decide (cfg.risk a.scope = .r4)\n", "false\n", "N02 N03 N09"),
    ("full access waives step-up", "decide (cfg.risk a.scope = .r4)\n", "(decide (cfg.risk a.scope = .r4) && !decide (g.mode = .fullAccess))\n", "N09"),
    ("ask-each ignored", "decide (t.approval = .askEach)", "false", "P01"),
    ("child scope unchecked", "c.terms.perms.all fun x => has x p.perms", "true", "N10"),
    ("child budget unchecked", "decide (c.terms.budget ≤ p.budget)", "true", "N10"),
    ("unspent budget unchecked", " && decide (c.terms.budget ≤ remaining)", "", "N10"),
    ("child start unchecked", "decide (p.notBefore ≤ c.terms.notBefore)", "true", "N10"),
    ("child expiry unchecked", "decide (c.terms.expires ≤ p.expires)", "true", "N10"),
    ("child depth not counted", "decide (c.terms.depth = p.depth + 1)", "true", "N10"),
    ("depth bound unchecked", "decide (c.terms.depth ≤ p.maxDepth)", "true", "N10"),
    ("child depth limit unchecked", "decide (c.terms.maxDepth ≤ p.maxDepth)", "true", "N10"),
    ("child approval unchecked", "decide (p.approval.rank ≤ c.terms.approval.rank)", "true", "N10"),
    ("child audience unchecked", "decide (c.terms.audience = p.audience)", "true", "N10"),
    ("delegator unchecked", "decide (c.delegator = p.subject)", "true", "N10"),
    ("delegation permission unchecked", "| .delegable => p.delegable", "| .delegable => true", "N10"),
    ("parent link unchecked", "decide (c.parentId = p.id)", "true", "N11"),
    ("delegation needs no owner confirmation", " && has (Request.delegate c) (x.side s).confirmed", "", "N10"),
    ("dispatch trusts admission", "| .chain => chainAttenuates g.terms a.chain", "| .chain => true", "N10 N11"),
    ("delegation always refused", "attenuates (leaf root rest) c && chainAttenuates root rest", "false", "N11 P04"),
    ("one receipt signature is enough", "signedBy r sigs r.requester && signedBy r sigs r.provider", "(signedBy r sigs r.requester || signedBy r sigs r.provider)", "N12"),
    ("one party may be both", "!decide (r.requester = r.provider) && ", "", "N12"),
    ("receipt signer unchecked", " && decide (s.signer = who)", "", "N12"),
    ("receipt identifier unchecked", " && decide (s.receiptId = r.id)", "", "N12"),
    ("receipt content unchecked", " && decide (s.content = r.content)", "", "N12"),
    ("signature validity unchecked", "s.valid && decide (s.signer", "decide (s.signer", "N12"),
    ("everything refused", "eligibleW fun _ => false", "fun _ _ _ _ => false", "N05 N07 N08 N09 N11 P01 P02 P03 P04"),
]


def run(command, cwd):
    return subprocess.run(command, cwd=cwd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, stdin=subprocess.DEVNULL)


def outcomes(folder):
    """Model outcomes by (reading, control, name), or None if the program did not build."""
    if run(["lake", "build", "controls"], folder).returncode:
        return None
    done = subprocess.run([os.path.join(folder, ".lake", "build", "bin", "controls")], stdout=subprocess.PIPE)
    rows = [json.loads(line) for line in done.stdout.decode().splitlines()]
    return {(r["reading"], r["control"], r["name"]): r["model"] for r in rows if r["kind"] == "case"}


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--lean", required=True)
    parser.add_argument("--out")
    args = parser.parse_args()
    with open(os.path.join(args.lean, "AgentAuth", "Model.lean"), encoding="utf-8") as handle:
        model = handle.read()
    for name, old, _, _ in DEFECTS:
        if model.count(old) != 1:
            sys.exit(f"defect applies to {model.count(old)} places, not one: {name}")

    with tempfile.TemporaryDirectory(prefix="rlt-tot-001c-mutate-") as top:
        def attempt(item):
            number, (name, old, new, wanted) = item
            folder = os.path.join(top, str(number))
            shutil.copytree(args.lean, folder, ignore=shutil.ignore_patterns(".lake"))
            with open(os.path.join(folder, "AgentAuth", "Model.lean"), "w", encoding="utf-8") as handle:
                handle.write(model.replace(old, new) if old else model)
            seen = outcomes(folder)
            log = run(["lake", "build", "AgentAuth.Theorems"], folder)
            shutil.rmtree(folder)
            files = sorted(set(re.findall(r"^error: AgentAuth/(\w+)\.lean:\d", log.stdout.decode(errors="replace"), re.M)))
            return name, wanted.split(), seen, log.returncode == 0, files

        *_, baseline, proved, _ = attempt((0, ("none", "", "", "")))
        if not baseline or not proved:
            sys.exit("the unmodified package does not build")
        with concurrent.futures.ThreadPoolExecutor(max_workers=2) as pool:
            results = list(pool.map(attempt, enumerate(DEFECTS, 1)))

    records = []
    for name, wanted, seen, still_proved, files in results:
        changed = sorted(k for k in baseline if seen and seen.get(k) != baseline[k])
        controls = sorted({k[1] for k in changed})
        record = {"defect": name, "expectedControls": wanted, "behaviorBuilt": seen is not None, "controlsChanged": controls,
                  "outcomesChanged": len(changed), "example": list(changed[0]) if changed else None,
                  "distinguished": bool(changed) and set(wanted) <= set(controls),
                  "proofs": "still accepted" if still_proved else "rejected", "proofFilesWithErrors": files}
        records.append(record)
        if not record["distinguished"]:
            print(f"NOT DISTINGUISHED: {name}: expected {wanted}, changed {controls}, built {seen is not None}")
    if args.out:
        with open(args.out, "w", encoding="utf-8") as handle:
            handle.write(json.dumps({"schema": "rlt-tot-001c/mutations/1", "baselineOutcomes": len(baseline), "defects": records},
                                    indent=1, ensure_ascii=False) + "\n")
    good = sum(r["distinguished"] for r in records)
    print(f"behavior: {good}/{len(records)} defects distinguished by their named controls")
    print(f"proofs (separate category): {sum(r['proofs'] == 'rejected' for r in records)}/{len(records)} defects also make a proof fail; "
          f"still accepted: {[r['defect'] for r in records if r['proofs'] != 'rejected']}")
    return 0 if good == len(records) else 1


if __name__ == "__main__":
    sys.exit(main())
