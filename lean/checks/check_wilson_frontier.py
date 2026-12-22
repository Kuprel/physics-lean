"""Recheck the Wilson applications with the pinned November public definitions.

Run python3 lean/checks/check_wilson_frontier.py ../yang-mills-existence
from the repository root. The checkout and source tree stay untouched.
Like math/yang-mills/check.sh, this expects an existing Lake installation
or an explicit LEAN_PATH with prebuilt math and physics modules. With --prepared,
LEAN_PATH must also supply freshly checked public and Check* dependencies.
"""

import argparse
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
BRIDGE = ROOT / "math" / "yang-mills"
VALUES = ROOT / "physics" / "yang-mills"
# Other new checks are pulled in by their imports.
ROOTS = (
    "CheckPolynomialCapture",
    "CheckWallMoments",
    "CheckCopyCapture",
    "CheckFiniteCapture",
    "CheckRowLocalization",
    "CheckWallFraction",
    "CheckWallTripletLimit",
    "CheckWallArrayGap",
    "CheckWallArraySpectrum",
    "CheckEnergyCorrected",
    "CheckGapWall",
    "CheckSparseMatch",
    "CheckLoopDyadicForce",
    "CheckBoostScalar",
    "CheckTraceParticle",
    "CheckGapParticle",
    "CheckSectorRates",
    "CheckTraceTwoTimes",
    "CheckGapHeavy",
    "CheckLatticeMass",
)
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
IMPORT = re.compile(r"^(?:public )?import (?:all )?([\w.]+)", re.M)
REPORT = re.compile(r"^'(.+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])$", re.M)


def path(name):
    return Path(*name.split(".")).with_suffix(".lean")


def discover(prepared):
    """Order bridge and frontier checks. Lake handles math.* and physics.*."""
    math, bridge, frontier = set(), {}, {}
    active = set()

    def visit(name):
        if name.startswith(("math.", "physics.")):
            math.add(name)
            return
        if name.startswith("checks."):
            target, directory = frontier, ROOT
        elif name.startswith("Check") and not prepared:
            target = bridge
            directory = BRIDGE if (BRIDGE / path(name)).is_file() else VALUES
        else:
            return
        if name in active:
            raise SystemExit(f"Cyclic check imports at {name}")
        if name in target:
            return
        active.add(name)
        source = (directory / path(name)).read_text(encoding="utf-8")
        for dep in IMPORT.findall(source):
            visit(dep)
        target[name] = directory
        active.remove(name)

    for name in ROOTS:
        visit("checks." + name)
    return sorted(math), bridge, frontier


def audit(source, log):
    expected = len(re.findall(r"^#print axioms ", source.read_text(encoding="utf-8"), re.M))
    found = REPORT.findall(log)
    if not expected or len(found) != expected:
        raise SystemExit(f"{source}: expected {expected} axiom reports, got {len(found)}")
    for theorem, deps in found:
        extra = set(deps.split(", ")) - ALLOWED - {""}
        if extra:
            raise SystemExit(f"Disallowed axioms for {theorem}: {sorted(extra)}")
    return len(found)


def run(args, **kwargs):
    return subprocess.run(args, check=True, text=True, cwd=ROOT, **kwargs)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checkout", nargs="?", type=Path)
    parser.add_argument("--list", action="store_true", help="list the modules without compiling")
    parser.add_argument("--prepared", action="store_true",
                        help="use public and bridge oleans already on LEAN_PATH")
    args = parser.parse_args()
    if args.prepared and args.checkout:
        parser.error("choose a checkout or --prepared")
    math, bridge, frontier = discover(args.prepared)
    if args.list:
        print(*math, *bridge, *frontier, sep="\n")
        return
    if not args.prepared and not args.checkout:
        parser.error("supply the pinned checkout or use --prepared")
    env = dict(os.environ, LEAN_NUM_THREADS="1", OMP_NUM_THREADS="1")
    if args.prepared and not env.get("LEAN_PATH"):
        parser.error("--prepared needs LEAN_PATH")
    with tempfile.TemporaryDirectory(prefix="wilson-frontier-") as directory:
        out = Path(directory).resolve()
        public = out / "public"
        modules = []
        if not args.prepared:
            checkout = args.checkout.resolve()
            if (checkout / "lean" / "YangMills").is_dir():
                checkout = checkout / "lean"
            # matching.py verifies the entire digest before the compatibility edits.
            modules = run([sys.executable, BRIDGE / "matching.py", checkout, public],
                          stdout=subprocess.PIPE, env=env).stdout.splitlines()
            (public / "ChallengeSpec.lean").write_text("import YangMills.Existence\n", encoding="utf-8")
        if not env.get("LEAN_PATH"):
            run(["lake", "build", *math], env=env)
            env["LEAN_PATH"] = run(["lake", "env", "printenv", "LEAN_PATH"],
                                   stdout=subprocess.PIPE, env=env).stdout.strip()
        env["LEAN_PATH"] = str(out) + os.pathsep + env["LEAN_PATH"]

        def compile_one(root, name, flags=(), strict=False):
            src = root / path(name)
            dest = out / path(name).with_suffix(".olean")
            dest.parent.mkdir(parents=True, exist_ok=True)
            print(f"Checking {name}", flush=True)
            cmd = ["lean", "-j1", *flags, "-R", root, "-o", dest, src]
            if not strict:
                run(cmd, env=env)
                return 0
            try:
                log = run(cmd, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT).stdout
            except subprocess.CalledProcessError as e:
                print(e.stdout, file=sys.stderr)
                raise
            print(log, end="")
            return audit(src, log)

        for item in modules:
            name = item.replace("/", ".")
            flags = ["-DmaxRecDepth=4096"]
            if name == "YM.XSpace.OnShell":
                # The original proof elaborates faster at default transparency.
                flags += ["-Dbackward.isDefEq.respectTransparency=true",
                          "-DElab.async=false", "-DmaxHeartbeats=2000000"]
            else:
                flags += ["-Dbackward.isDefEq.respectTransparency=false", "-DmaxHeartbeats=0"]
            compile_one(public, name, flags)
        if not args.prepared:
            compile_one(public, "ChallengeSpec")
        for name, root in bridge.items():
            compile_one(root, name)
        flags = ["-DautoImplicit=false", "-DwarningAsError=true"]
        total = sum(compile_one(root, name, flags, strict=True) for name, root in frontier.items())
        print(f"Verified {len(frontier)} frontier checks and {total} axiom reports.")


if __name__ == "__main__":
    main()
