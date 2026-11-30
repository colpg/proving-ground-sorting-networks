"""Run the opt-in pilot in a disposable checkout using the goal's own sandbox."""

import argparse
from pathlib import Path
import shutil
import subprocess
import tempfile
from urllib.request import urlopen

from generate import generate

HERE = Path(__file__).resolve().parent
BASE = "d61058b6a7ad425671fbc9e59b9d64a972e7f8f2"
SOURCE = "https://zenodo.org/records/23504361/files/lean_s45.tar.gz"


def checked(cmd, cwd):
    return subprocess.run(cmd, cwd=cwd, check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive", type=Path, help="use this local lean_s45.tar.gz (no network)")
    parser.add_argument("--source-checkout", type=Path, default=HERE.parents[1],
                        help="existing sorting goal checkout containing the pinned base commit")
    parser.add_argument("--build-only", action="store_true",
                        help="run the kernel checks and negative controls; skip the independent comparator")
    args = parser.parse_args()
    source = args.source_checkout.resolve()
    version = subprocess.check_output(["lean", "--version"], text=True, cwd=source)
    if "version 4.36.0," not in version or not shutil.which("bwrap"):
        raise SystemExit("Use the pinned Lean 4.36.0 distribution and install bubblewrap.")
    if subprocess.run(["git","cat-file","-e",BASE+"^{commit}"],cwd=source).returncode:
        raise SystemExit("The source checkout lacks the pinned commit. Fetch it or use fetch-depth: 0.")
    with tempfile.TemporaryDirectory(prefix="pg-harder-seven-") as tmp:
        tmp = Path(tmp)
        path = args.archive
        if path is None:
            path = tmp / "lean_s45.tar.gz"
            with urlopen(SOURCE, timeout=45) as resp:
                data = resp.read(1_692_809)
            if len(data) != 1_692_808:
                raise ValueError("unexpected archive length")
            path.write_bytes(data)
        goal = tmp / "goal"
        checked(["git","clone","--quiet","--no-checkout","--no-hardlinks",str(source),str(goal)],tmp)
        checked(["git","-c","advice.detachedHead=false","checkout","--quiet","--detach",BASE],goal)
        proofs = goal / "Proofs"
        for src in sorted((*HERE.joinpath("kernel").glob("*.lean"), *HERE.joinpath("controls").glob("*.lean"))):
            target = proofs / src.name
            if target.exists():
                raise ValueError("refusing to overwrite a base proof: " + src.name)
            shutil.copyfile(src,target)
        generate(path,proofs)
        build = ["bash","tools/build.sh"]
        checked(build + ["--check-sandbox"],goal)
        checked(build + ["Proofs.Packet7Faults", "Proofs.SevenPacketAnswer"],goal)
        if not args.build_only:
            # build.sh copies this local config into the sandbox. Neither the
            # archive nor the original source checkout needs to be visible there.
            checked(build + ["--judge",str(HERE / "controls/judge.json")],goal)
    print("Seven-wire kernel checks passed." if args.build_only else "Seven-wire kernel checks and comparator passed.")


if __name__ == "__main__":
    main()
