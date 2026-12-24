#!/usr/bin/env python3
"""Update the proof map's index after a change to some Lean files.

Only the changed files and the files that import them get new entries. This
compiles these files and everything they import, which usually takes minutes.
A full build with leanindex.py takes most of a day. It is still needed after a
change to the audits, the toolchain or Mathlib. This script then stops.

Commit the Lean files, put the compiled files of Mathlib in LEAN_PATH and run
python3 -B map/tools/reindex.py --revision HEAD. Every run tests itself. The
unchanged files that it compiles must get the entries they already have.

--work keeps the compiled files for the next run. --reuse copies them from a
finished build, given by the folder of its sources and that of its objects.
"""
import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import tempfile
import time
from collections import Counter, defaultdict
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from graphlib import TopologicalSorter
from pathlib import Path

import leanindex
from leanindex import HERE, LAYERS, LEAN, results

IMPORT = re.compile(r"^(?:public )?import (?:all )?((?:math|physics)\.\w+)", re.M)
FULL = "Run leanindex.py for a full build."


def reach(start, edges):
    """Everything the edges lead to, together with the start."""
    seen, todo = set(start), list(start)
    while todo:
        for n in edges.get(todo.pop(), ()):
            if n not in seen:
                seen.add(n)
                todo.append(n)
    return seen


def select(changed, edges):
    """Find the files that need new entries, and add the ones that must be compiled for that."""
    importers = defaultdict(list)
    for f, imports in edges.items():
        for d in imports:
            importers[d].append(f)
    affected = reach(changed & edges.keys(), importers)
    return affected, reach(affected, edges)


def import_order(files, edges):
    return TopologicalSorter({f: edges[f] for f in files})


def project_imports(files):
    """The imports of each file inside the project. Every file must be in All.lean."""
    edges = {f: [m.replace(".", "/") + ".lean" for m in IMPORT.findall((LEAN / f).read_text(encoding="utf-8"))]
             for f in files}
    present = {f"{layer}/{p.name}" for layer in LAYERS for p in (LEAN / layer).glob("*.lean") if p.stem != "All"}
    unlisted = present.union(*edges.values()) - files
    if unlisted:
        raise SystemExit("All.lean does not list " + ", ".join(sorted(unlisted)))
    return edges


def changed_files(old, new):
    """Compare the source hashes of two indexes. Say whether the result registry changed too."""
    differ = {f for f in old.keys() | new.keys() if old.get(f) != new.get(f)}
    other = {f for f in differ if not f.startswith(("math/", "physics/")) and f != "results.tsv"}
    if other:
        raise SystemExit(f"{', '.join(sorted(other))} changed. {FULL}")
    return {f for f in differ - {"results.tsv"} if not f.endswith("/All.lean")}, "results.tsv" in differ


def registered_files(old, new):
    """Files with a new, changed or removed result. The entry of a result has more details."""
    rows = [{tuple(row.split("\t")[:3]) for row in text.splitlines()[1:]} for text in (old, new)]
    return {file for _, _, file in rows[0] ^ rows[1]}


def old_registry(old):
    text = b""
    if "snapshot" in old:
        text = subprocess.run(["git", "show", old["snapshot"] + ":lean/results.tsv"],
                              cwd=LEAN, capture_output=True).stdout
    if hashlib.sha256(text).hexdigest() != old["sources"]["results.tsv"]:
        raise SystemExit(f"results.tsv changed, and its old version is not in Git. {FULL}")
    return text.decode("utf-8")


def build_keys(files, edges, sources):
    """A key changes with the file, with anything it imports, and with the version of Lean or Mathlib."""
    versions = "".join(sources[f] for f in ("lean-toolchain", "lakefile.toml", "lake-manifest.json"))
    keys = {}
    for f in import_order(files, edges).static_order():
        text = versions + sources[f] + "".join(keys[d] for d in edges[f])
        keys[f] = hashlib.sha256(text.encode()).hexdigest()
    return keys


def finished(files, edges, sources, objects):
    """The compiled files of another build that are valid here.

    The source must be the same. Lean does not notice when an import was compiled
    again later, so no import and no source may be newer than the compiled file.
    """
    found, ages = {}, {}
    for f in import_order(files, edges).static_order():
        src, obj = sources / f, (objects / f).with_suffix(".olean")
        if src.exists() and obj.exists() and src.read_bytes() == (LEAN / f).read_bytes():
            age = obj.stat().st_mtime_ns
            if src.stat().st_mtime_ns <= age and all(ages.get(d, age + 1) <= age for d in edges[f]):
                found[f], ages[f] = obj, age
    return found


def digest(f):
    return hashlib.sha256((LEAN / f).read_bytes()).hexdigest()


def build(files, edges, sources, spare, work, lean, jobs):
    """Compile each file after its imports. Keep a compiled file whose key is still the same."""
    keys = build_keys(files, edges, sources)

    def make(f):
        target = (work / f).with_suffix(".olean")
        note = target.with_suffix(".key")
        if target.exists() and note.exists() and note.read_text() == keys[f]:
            return "kept"
        target.parent.mkdir(parents=True, exist_ok=True)
        note.unlink(missing_ok=True)  # A file without a key does not count as finished.
        if f in spare:
            for part in spare[f].parent.glob(target.stem + ".*"):
                shutil.copyfile(part, target.parent / part.name)
        else:
            start = time.monotonic()
            lean("-DautoImplicit=false", "-o", target, f, cwd=LEAN)  # The option in lakefile.toml
            print(f"Compiled {f} in {time.monotonic() - start:.0f}s", flush=True)
        if digest(f) != sources[f]:
            raise SystemExit(f"{f} changed during the build")
        note.write_text(keys[f])
        return "reused" if f in spare else "compiled"

    order, running, done = import_order(files, edges), {}, Counter()
    order.prepare()
    with ThreadPoolExecutor(jobs) as pool:
        try:
            while order.is_active():
                running.update({pool.submit(make, f): f for f in order.get_ready()})
                for job in wait(running, return_when=FIRST_COMPLETED).done:
                    done[job.result()] += 1
                    order.done(running.pop(job))
        finally:
            pool.shutdown(cancel_futures=True)
    return done


def export(files, work, root, lean, jobs):
    """Index and audit the files in a copy of the project that lists nothing else."""
    for layer in LAYERS:
        for folder in (root, work):
            (folder / layer).mkdir(exist_ok=True)
        names = [m for m in leanindex.modules(layer) if f"{layer}/{m}.lean" in files]
        for m in names:
            (root / layer / f"{m}.lean").symlink_to(LEAN / layer / f"{m}.lean")
        (root / layer / "All.lean").write_text("".join(f"import {layer}.{m}\n" for m in names))
        lean("-o", work / layer / "All.olean", f"{layer}/All.lean", cwd=root)
    for name in ("checks", "results.tsv", "lean-toolchain"):
        (root / name).symlink_to(LEAN / name)
    rows, axioms = root / "map.jsonl", root / "axioms.txt"
    with ThreadPoolExecutor(jobs) as pool:
        index = pool.submit(lean, "checks/MapIndex.lean", cwd=root, MAP_OUTPUT=str(rows))
        audit = pool.submit(lean, "checks/Audit.lean", cwd=root, LEAN_AXIOM_INDEX="1")
        if any(f.startswith("math/") for f in files):
            pool.submit(lean, "checks/AuditMath.lean", cwd=root).result()
        index.result()
        axioms.write_text(audit.result(), encoding="utf-8")
    return leanindex.read_rows(rows), leanindex.logical_index(axioms)


def by_file(decls):
    files = defaultdict(dict)
    for ref, decl in decls.items():
        files[ref.partition(":")[0] + ".lean"][ref] = decl
    return files


def is_private(ref, decl):
    lines = (LEAN / (ref.partition(":")[0] + ".lean")).read_text(encoding="utf-8").splitlines()
    return "private" in lines[decl["line"] - 1].split()


def check_names(files, affected, closure):
    """Lean refuses two public declarations with one name, but only if it imports both."""
    names = {ref.partition(":")[2]: (ref, decl) for f in affected for ref, decl in files[f].items()}
    for f in files.keys() - closure:
        for ref, decl in files[f].items():
            twin, other = names.get(ref.partition(":")[2], (None, None))
            if twin and not is_private(ref, decl) and not is_private(twin, other):
                raise SystemExit(f"{twin} and {ref} have the same name")


def merge(old, fresh, affected, closure, current):
    """Replace the entries of the affected files, once the others have proved that the method works."""
    before, after = by_file(old), by_file(fresh)
    wrong = sorted(f for f in closure - affected if before[f] != after[f])
    if wrong:
        raise SystemExit(f"{len(wrong)} unchanged files got different entries, among them {wrong[0]}. {FULL}")
    files = {f: (after if f in affected else before)[f] for f in sorted(current)}
    check_names(files, affected, closure)
    return {ref: decl for decls in files.values() for ref, decl in decls.items()}


def named(decls):
    return sum("logicalAxioms" in d for d in decls.values())


def runner(command, work):
    """Run Lean on one thread. Its first folder of compiled files is the one of this script."""
    path = [str(work), *(os.path.abspath(p) for p in os.environ["LEAN_PATH"].split(os.pathsep) if p)]
    env = {**os.environ, "LEAN_PATH": os.pathsep.join(path), "LEAN_NUM_THREADS": "1"}

    def lean(*args, cwd, **extra):
        done = subprocess.run([command, "-j1", *map(str, args)], cwd=cwd, env={**env, **extra},
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT, encoding="utf-8")
        if done.returncode:
            raise SystemExit(f"Lean failed on {args[-1]}\n{done.stdout[-4000:]}")
        return done.stdout
    return lean


def main():
    cli = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    cli.add_argument("--index", type=Path, default=HERE / "decls.json", help="Start from this index")
    cli.add_argument("--revision", help="Pin foundation links to a matching git revision")
    cli.add_argument("--plan", action="store_true", help="Only say how many files this would compile")
    cli.add_argument("--work", type=Path, default=LEAN / ".lake" / "reindex", help="Folder for the compiled files")
    cli.add_argument("--reuse", type=Path, nargs=2, metavar=("SOURCES", "OBJECTS"),
                     help="Copy compiled files from this build, which must be finished")
    cli.add_argument("--jobs", type=int, default=3, help="Number of Lean processes at a time")
    cli.add_argument("--lean", default="lean", help="Lean executable")
    args = cli.parse_args()
    if not args.index.exists():
        cli.error(f"There is no index at {args.index}. Pass one with --index")
    for folder in args.reuse or ():
        if not folder.is_dir():
            cli.error(f"There is no folder {folder}")
    snapshot = args.revision and leanindex.pinned(args.revision)
    old, sources = json.loads(args.index.read_text(encoding="utf-8")), leanindex.hashes()
    if not snapshot and old["sources"] == sources:
        snapshot = old.get("snapshot")

    rules = list(results.records())
    changed, registry = changed_files(old["sources"], sources)
    current = {f"{layer}/{m}.lean" for layer in LAYERS for m in leanindex.modules(layer)}
    edges = project_imports(current)
    if registry:
        changed |= registered_files(old_registry(old), (LEAN / "results.tsv").read_text(encoding="utf-8"))
    affected, closure = select(changed, edges)
    print(f"{len(affected)} files need new entries. This takes {len(closure)} compiled files.", flush=True)
    if args.plan:
        return

    fresh, rows = {}, {}
    if closure:
        command, work = shutil.which(args.lean), args.work.resolve()
        if not command or not os.environ.get("LEAN_PATH"):
            cli.error("Put the compiled files of Mathlib in LEAN_PATH and pass Lean with --lean")
        mark = work / "made-by-reindex"
        if work.exists() and any(work.iterdir()) and not mark.exists():
            cli.error(f"{work} has other files in it. Give --work a folder of its own")
        work.mkdir(parents=True, exist_ok=True)
        mark.touch()
        lean = runner(os.path.abspath(command), work)
        spare = finished(closure, edges, *args.reuse) if args.reuse else {}
        done = build(closure, edges, sources, spare, work, lean, args.jobs)
        print(", ".join(f"{n} files {how}" for how, n in sorted(done.items())), flush=True)
        with tempfile.TemporaryDirectory(dir=work) as root:
            rows, logical = export(closure, work, Path(root), lean, args.jobs)
        rules = [r for r in rules if r[0][0] == "L" or r[2] in closure]
        fresh = leanindex.index(rows, logical, rules, closure)
    decls = merge(old["declarations"], fresh, affected, closure, current)

    # Lean also generates proofs that have no entry, and the old index does not count them by file.
    # New files are counted exactly. A changed file is taken to generate as many proofs as before.
    proofs = Counter(r["module"].replace(".", "/") + ".lean" for r in rows.values() if r["theorem"])
    new, entries = affected - old["sources"].keys(), by_file(fresh)
    generated = sum(proofs[f] - named(entries[f]) for f in new)
    checked = old["checked"] + named(decls) - named(old["declarations"]) + generated
    print(f"{len(closure - affected)} unchanged files got the same entries as before")
    leanindex.save(sources, decls, checked, snapshot)


if __name__ == "__main__":
    main()
