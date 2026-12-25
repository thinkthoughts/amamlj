#!/usr/bin/env python3
"""Fresh-checkout replay of RLT-TOT-001C, producing a sealed evidence archive.

  python3 -I replay.py --source URL --commit CANDIDATE --out NEW_DIR --role developer|independent

Clones SOURCE, checks out CANDIDATE and runs every step from that checkout, keeping each command, output and exit status. The
deterministic outputs are compared with those committed in results/ and upstream/. Needs Python 3.10+, git, and Lean 4.21.0 on
PATH (lean and lake). Only the clone uses the network. Exit status 0 means every step and comparison passed.
"""
import argparse
import datetime
import gzip
import hashlib
import json
import os
import platform
import re
import subprocess
import sys
import tarfile

BASELINE = "2d28909edf084eb7c4c33e2a32d91598b0b365e1"
REGISTRATION = "1126c7e417d7c4181d04a5b06705ba1ea252f001"
HOME = "research/rlt-tot-001/001C"
SPEC_BLOBS = {"spec/index.html": "ad776f5ed14e9ee4d706469d631d05a5bf4f0ad7", "README.md": "f3c2da76460dd932862c3cf62adc7180bd4467a2"}
RESULTS = ("results/source_pins.json", "results/declarations.jsonl", "results/controls.jsonl", "results/mutations.json", "upstream/formal-agentauth.patch")
FORBIDDEN = re.compile(r"\b(sorry|admit|native_decide|axiom|unsafe|implemented_by|extern|opaque|ofReduceBool|skipKernelTC)\b")


def sha256(path):
    with open(path, "rb") as handle:
        return hashlib.sha256(handle.read()).hexdigest()


def now():
    return datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--source", required=True)
    parser.add_argument("--commit", required=True, help="full 40-character commit ID")
    parser.add_argument("--out", required=True, help="directory to create")
    parser.add_argument("--role", required=True, choices=("developer", "independent"))
    args = parser.parse_args()
    if len(args.commit) != 40:
        parser.error("--commit needs the full 40-character ID")
    out = os.path.abspath(args.out)
    os.makedirs(out)  # refuses to reuse a directory
    evidence, checkout = os.path.join(out, "evidence"), os.path.join(out, "checkout")
    work, lean = os.path.join(checkout, HOME), os.path.join(checkout, HOME, "lean")
    for folder in ("logs", "results", "upstream"):
        os.makedirs(os.path.join(evidence, folder))
    steps, comparisons = [], {}
    isolate = ["unshare", "--map-root-user", "--net"]
    try:
        offline = subprocess.run(isolate + ["true"], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL).returncode == 0
    except OSError:
        offline = False
    isolate = isolate if offline else []

    def record(name, command, started, code, ok):
        steps.append({"step": name, "command": [c.replace(out, "$OUT") for c in command], "started": started, "finished": now(),
                      "exit": code, "result": "PASS" if ok else "FAIL"})
        print(f"{steps[-1]['result']}  {name}", flush=True)
        return ok

    def step(name, command, stdout=None, save=None, cwd=None, accept=None):
        """Passes on exit 0 and, if given, the exact `stdout` or an `accept` test of it."""
        started = now()
        try:
            done = subprocess.run(command, stdout=subprocess.PIPE, stderr=subprocess.PIPE, stdin=subprocess.DEVNULL, cwd=cwd)
            code, text, errors = done.returncode, done.stdout, done.stderr
        except OSError as error:
            code, text, errors = 127, b"", str(error).encode()
        prefix = os.path.join(evidence, "logs", f"{len(steps) + 1:02d}-{name}")
        for path, data in ((prefix + ".stdout", text), (prefix + ".stderr", errors)) + (((os.path.join(evidence, save), text),) if save else ()):
            with open(path, "wb") as handle:
                handle.write(data)
        ok = code == 0 and (stdout is None or text.decode().strip() == stdout) and (accept is None or accept(text.decode()))
        record(name, command, started, code, ok)
        return text if ok else None

    def internal(name, ok, detail):
        with open(os.path.join(evidence, "logs", f"{len(steps) + 1:02d}-{name}.stdout"), "w", encoding="utf-8") as handle:
            handle.write(detail + "\n")
        return record(name, ["(built in)"], now(), 0 if ok else 1, ok)

    git = ["git", "-C", checkout]
    ready = (step("clone", ["git", "-c", "core.autocrlf=false", "clone", "--quiet", "--no-checkout", args.source, checkout]) is not None
             and step("checkout", git + ["-c", "core.autocrlf=false", "-c", "advice.detachedHead=false", "checkout", "--quiet", "--detach", args.commit]) is not None
             and step("head-is-candidate", git + ["rev-parse", "HEAD"], args.commit) is not None)
    if ready:
        # A01
        step("registration-is-ancestor", git + ["merge-base", "--is-ancestor", REGISTRATION, args.commit])
        step("baseline-is-ancestor", git + ["merge-base", "--is-ancestor", BASELINE, REGISTRATION])
        step("upstream-files-unchanged", git + ["diff", "--name-status", BASELINE, args.commit, "--", ".", f":(exclude){HOME}"], "")
        step("registration-unchanged", git + ["diff", "--name-status", REGISTRATION, args.commit, "--", HOME + "/REGISTRATION.md", HOME + "/AMENDMENT-001.md"], "")
        listing = subprocess.run(git + ["ls-tree", "-r", BASELINE], stdout=subprocess.PIPE).stdout.decode().splitlines()
        blobs = {line.split("\t", 1)[1]: line.split()[2] for line in listing}
        pins = {p: {"gitBlob": b, "sha256": sha256(os.path.join(checkout, p))} for p, b in sorted(blobs.items())}
        with open(os.path.join(evidence, "results", "source_pins.json"), "w", encoding="utf-8") as handle:
            handle.write(json.dumps({"schema": "rlt-tot-001c/source-pins/1", "baselineCommit": BASELINE, "files": pins}, indent=1) + "\n")
        internal("registered-spec-blobs", all(blobs.get(p) == b for p, b in SPEC_BLOBS.items()), json.dumps(SPEC_BLOBS))
        # A03, A06
        step("lean-version", ["lean", "--version"], accept=lambda t: t.startswith("Lean (version 4.21.0,"), cwd=lean)
        hits = []
        for folder, _, files in os.walk(lean):
            for name in sorted(files):
                if name.endswith((".lean", ".toml")) and name != "Audit.lean":
                    with open(os.path.join(folder, name), encoding="utf-8") as handle:
                        hits += [f"{name}:{n}: {line.strip()}" for n, line in enumerate(handle, 1) if FORBIDDEN.search(line)]
        internal("no-forbidden-tokens", not hits, "\n".join(hits) or "none")
        step("build", isolate + ["lake", "build"], cwd=lean, accept=lambda t: "warning" not in t)
        step("audit", isolate + ["lake", "env", "lean", "Audit.lean"], save="results/declarations.jsonl", cwd=lean,
             accept=lambda t: json.loads(t.splitlines()[-1])["writtenUsingAxioms"] == 0
             and all(json.loads(x)["axioms"] == [] and json.loads(x)["kind"] != "axiom" for x in t.splitlines()[:-1]))
        # A04, A05
        step("controls", isolate + [os.path.join(lean, ".lake", "build", "bin", "controls")], save="results/controls.jsonl",
             accept=lambda t: all(json.loads(x)["ok"] for x in t.splitlines()))
        step("mutations", isolate + [sys.executable, "-I", os.path.join(work, "mutate.py"), "--lean", lean, "--out", os.path.join(evidence, "results", "mutations.json")])
        # A08: the prepared contribution applies to the baseline and builds alone
        patch, site = os.path.join(evidence, "upstream", "formal-agentauth.patch"), os.path.join(out, "site")
        step("make-upstream-patch", [sys.executable, "-I", os.path.join(work, "make_upstream.py"), "--out", patch])
        step("upstream-worktree", git + ["worktree", "add", "--quiet", "--detach", site, BASELINE])
        step("upstream-applies", ["git", "-C", site, "apply", "--index", patch])
        step("upstream-only-adds", ["git", "-C", site, "diff", "--cached", "--name-status"],
             accept=lambda t: bool(t) and all(line.startswith("A\tformal/agentauth/") for line in t.splitlines()))
        step("upstream-builds", isolate + ["lake", "build"], cwd=os.path.join(site, "formal", "agentauth"))
        step("remove-worktree", git + ["worktree", "remove", "--force", site])
        step("checkout-still-clean", git + ["status", "--porcelain"], "")
        for name in RESULTS:
            mine, committed = os.path.join(evidence, name), os.path.join(work, name)
            comparisons[f"{name} equals the committed file"] = os.path.exists(mine) and os.path.exists(committed) and sha256(mine) == sha256(committed)
    else:
        comparisons["checkout available"] = False

    passed = all(s["result"] == "PASS" for s in steps) and all(comparisons.values())

    def version(*command):
        try:
            return subprocess.run(command, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, cwd=lean if ready else None).stdout.decode().strip()
        except OSError:
            return "unavailable"
    sources = {os.path.relpath(os.path.join(d, f), work): sha256(os.path.join(d, f)) for d, dirs, files in os.walk(work)
               if ".lake" not in d.split(os.sep) and "evidence" not in d.split(os.sep) for f in files} if ready else {}
    summary = {
        "schema": "rlt-tot-001c/replay/1", "role": args.role, "result": "PASS" if passed else "FAIL", "formalAcceptance": "NOT DECIDED BY THIS SCRIPT",
        "candidateCommit": args.commit, "registrationCommit": REGISTRATION, "baselineCommit": BASELINE, "source": args.source,
        "networkDisabled": offline, "comparisons": comparisons, "steps": steps, "candidateFilesSha256": dict(sorted(sources.items())),
        "environment": {"lean": version("lean", "--version"), "lake": version("lake", "--version"), "git": version("git", "--version"),
                        "python": sys.version, "platform": platform.platform(), "machine": platform.machine(), "cpus": os.cpu_count()},
    }
    with open(os.path.join(evidence, "replay.json"), "w", encoding="utf-8") as handle:
        handle.write(json.dumps(summary, indent=1, sort_keys=True) + "\n")
    names = sorted(os.path.relpath(os.path.join(d, f), evidence) for d, _, files in os.walk(evidence) for f in files)
    with open(os.path.join(evidence, "MANIFEST.sha256"), "w", encoding="utf-8") as handle:
        handle.writelines(f"{sha256(os.path.join(evidence, n))}  {n}\n" for n in names)
    archive = os.path.join(out, f"RLT-TOT-001C-{args.role}-evidence.tar.gz")
    with open(archive, "wb") as raw, gzip.GzipFile(filename="", fileobj=raw, mode="wb", mtime=0) as packed, \
            tarfile.open(fileobj=packed, mode="w", format=tarfile.USTAR_FORMAT) as tar:
        for name in sorted(names + ["MANIFEST.sha256"]):
            info = tarfile.TarInfo("evidence/" + name)
            info.size, info.mode = os.path.getsize(os.path.join(evidence, name)), 0o644
            with open(os.path.join(evidence, name), "rb") as handle:
                tar.addfile(info, handle)
    with open(archive + ".sha256", "w", encoding="utf-8") as handle:
        handle.write(f"{sha256(archive)}  {os.path.basename(archive)}\n")
    for name, equal in comparisons.items():
        print(("PASS  " if equal else "FAIL  ") + name)
    print(f"network disabled during builds: {offline}")
    print(f"{summary['result']}  {args.role} replay of {args.commit}\n{sha256(archive)}  {archive}")
    return 0 if passed else 1


if __name__ == "__main__":
    sys.exit(main())
