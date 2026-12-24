#!/usr/bin/env python3
"""Build both foundations, check their compiled proofs and record the exact inputs."""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

from check_wilson_frontier import discover

ROOT = Path(__file__).resolve().parents[1]
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
# Each use of native_decide adds an axiom such as foo._native.native_decide.ax_1_1. Lean wraps long reports.
UNTRUSTED = re.compile(r"sorryAx|depends on axioms: \[[^\]]*(?:Lean\.(?:ofReduce|trustCompiler)|\._native\.)")


def inputs():
    files = [Path(name) for name in ("lean-toolchain", "lakefile.toml", "lake-manifest.json",
                                     "results.tsv", "evidence.tsv")]
    files.extend(p for p in Path("checks").iterdir() if p.suffix in {".lean", ".py", ".sh"})
    modules = sorted(p for folder in ("math", "physics") for p in Path(folder).glob("*.lean"))
    digest = hashlib.sha256()
    for path in sorted(files + modules):
        digest.update(path.as_posix().encode() + b"\0" + hashlib.sha256(path.read_bytes()).digest())
    return modules, digest.hexdigest()


def subfolders():
    """List the Lean sources below math and physics. They are separate builds."""
    return sorted(p for folder in ("math", "physics") for p in Path(folder).glob("*/**/*.lean")
                  if ".lake" not in p.parts)


def require_kernel(paths):
    """Refuse a source that skips the kernel, because no report of axioms shows it."""
    names = [str(p) for p in paths if "skipKernelTC" in p.read_text(encoding="utf-8")]
    if names:
        raise ValueError(f"Remove debug.skipKernelTC from these files: {', '.join(names)}")


def split_checks():
    """Separate the checks that need the public Wilson definitions, which Lake does not build."""
    imports = {path: re.findall(r"^(?:public )?import (?:all )?(\S+)", path.read_text(encoding="utf-8"), re.M)
               for path in sorted(Path("checks").glob("Check*.lean"))
               if path.name != "CheckResultArguments.lean"}
    library = re.compile(r"(?:math|physics|Mathlib|Lean|Init|Std|Batteries)(?:\.|$)")
    local = [path for path, names in imports.items() if all(map(library.match, names))]
    wilson = sorted(set(imports) - set(local))
    # Every remaining check must have a runner, or it would never be compiled.
    _, _, frontier = discover(True)
    covered = {Path(*name.split(".")).with_suffix(".lean") for name in frontier}
    if covered != set(wilson):
        names = ", ".join(str(p) for p in sorted(covered ^ set(wilson)))
        raise ValueError(f"Add these checks to ROOTS in check_wilson_frontier.py or fix their imports: {names}")
    return local, wilson


def audit_index(path, modules):
    """Canonicalize the per-proof export so iteration order does not affect the digest."""
    records = {}
    text = path.read_text(encoding="utf-8")
    for line in text.splitlines():
        if not line.startswith("AXIOMS "):
            continue
        name, axioms = json.loads(line[7:])
        if name in records or not isinstance(axioms, list) or set(axioms) - STANDARD:
            raise ValueError(f"Invalid proof record {name}")
        records[name] = sorted(axioms)
    for key, count in [("project modules checked (excluding the import file)", modules),
                       ("theorems checked, with the ones Lean generates", len(records))]:
        if not count or f"{key}: {count}" not in text.splitlines():
            raise ValueError(f"Incomplete axiom export for {key}")
    data = json.dumps(records, sort_keys=True, separators=(",", ":")).encode()
    return dict(proofs=len(records), logical_axioms=sorted({a for v in records.values() for a in v}),
                proof_axioms_sha256=hashlib.sha256(data).hexdigest())


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--out", type=Path, default=Path(".lake/audit"))
    cli.add_argument("--jobs", type=int, default=1, help="Concurrent independent Lean checks")
    cli.add_argument("--objects", type=Path, help="Use an independently verified build in LEAN_PATH")
    cli.add_argument("--lean", default="lean", help="Lean executable for --objects")
    args = cli.parse_args()
    os.chdir(ROOT)
    modules, digest = inputs()
    separate = subfolders()
    require_kernel([Path("lakefile.toml"), *modules, *Path("checks").glob("*.lean"), *separate])
    if args.objects:
        objects = args.objects
        lean = [args.lean]
        if Path(os.environ.get("LEAN_PATH", "").split(os.pathsep)[0]).resolve() != objects.resolve():
            cli.error("The object directory must be the first entry in LEAN_PATH")
    else:
        subprocess.run(["lake", "build", "math", "physics"], check=True)
        objects = Path(".lake/build/lib/lean")
        lean = ["lake", "env", "lean"]
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    manifest = out / "manifest.tsv"
    manifest.write_text("".join(f"{src}\t{objects / src.with_suffix('.olean')}\n" for src in modules))
    graph = out / "graph.tsv"
    checks, wilson = split_checks()
    index = out / "map.jsonl"
    tasks = [
        ("axioms", ["checks/Audit.lean"], {"LEAN_AXIOM_INDEX": "1"}),
        ("math", ["checks/AuditMath.lean"], {}),
        ("map", ["checks/MapIndex.lean"], {"MAP_OUTPUT": str(index), "MAP_RESULTS": "results.tsv"}),
        ("graph", ["--run", "checks/ProofIndex.lean", manifest, graph], {}),
        ("arguments", ["--run", "checks/CheckResultArguments.lean", objects, "results.tsv"], {}),
        *((p.stem, [p], {}) for p in checks),
    ]

    def run(task):
        name, cmd, env = task
        log = out / f"{name}.txt"
        with log.open("w") as f:
            status = subprocess.run([*lean, "-DwarningAsError=true", *cmd], stdout=f,
                                    stderr=subprocess.STDOUT, env={**os.environ, **env})
        failed = status.returncode or UNTRUSTED.search(log.read_text())
        print(f"FAILED {name}. See {log}" if failed else f"Passed {name}", flush=True)
        return name if failed else None

    # Run every check, so that one release run reports all the failures.
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        failures = [name for name in pool.map(run, tasks) if name]
    if failures:
        sys.exit(f"{len(failures)} of {len(tasks)} checks failed: {', '.join(failures)}")
    subprocess.run([sys.executable, "-B", "checks/results.py", "--graph", graph,
                    "--sources", out / "sources.tsv", "--conditions", out / "conditions.tsv"], check=True)
    subprocess.run([sys.executable, "-B", "checks/check_reduced_inputs.py", graph], check=True)
    if inputs() != (modules, digest):
        sys.exit("Sources changed during verification")
    summary = dict(toolchain=Path("lean-toolchain").read_text().strip(), sources_sha256=digest,
                   modules=len(modules) - 2, check_files=len(checks), wilson_checks_not_run=len(wilson),
                   **audit_index(out / "axioms.txt", len(modules) - 2))
    result = json.dumps(summary, indent=2) + "\n"
    (out / "release.json").write_text(result)
    print(result, end="")
    print(f"Run checks/check_wilson_frontier.py for the other {len(wilson)} checks. "
          "They need the public Wilson definitions.")
    (out / "subfolders.txt").write_text("".join(f"{p}\n" for p in separate))
    print(f"Not covered: {len(separate)} Lean files in subfolders of math and physics. See {out / 'subfolders.txt'}")


if __name__ == "__main__":
    main()
