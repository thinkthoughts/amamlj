#!/usr/bin/env python3
"""Writes the upstream contribution as a patch: the lean/ folder, unchanged, placed at formal/agentauth/.

  python3 -I make_upstream.py --out FILE

Left out: Audit.lean, which serves the research replay. Reads the working tree and changes nothing in the repository.
"""
import argparse
import os
import shutil
import subprocess
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
LEFT_OUT = shutil.ignore_patterns(".lake", "Audit.lean")


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--out", required=True)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as folder:
        shutil.copytree(os.path.join(HERE, "lean"), os.path.join(folder, "formal", "agentauth"), ignore=LEFT_OUT)

        def git(*command):
            settings = ["-c", "core.autocrlf=false", "-c", "core.abbrev=40", "-c", "diff.noprefix=false", "-c", "diff.mnemonicPrefix=false"]
            return subprocess.run(["git", *settings, "-C", folder, *command], check=True, stdout=subprocess.PIPE).stdout
        git("init", "--quiet")
        git("add", "--all")
        patch = git("diff", "--cached", "--no-color", "--no-ext-diff", "--full-index")
    with open(args.out, "wb") as handle:
        handle.write(patch)


if __name__ == "__main__":
    main()
