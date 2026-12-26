#!/usr/bin/env python3
"""Build the proof map's local index from Lean, without parsing proof scripts.

Run python3 map/tools/leanindex.py after building the two foundations. To
reuse exports from the same build, pass --map-index and --axioms together.
MAP_OUTPUT selects the JSONL output of checks/MapIndex.lean. The axiom file
is stdout from LEAN_AXIOM_INDEX=1 lake env lean checks/Audit.lean.

After a change to a few Lean files, reindex.py updates the index much faster.
"""
import argparse
import hashlib
import json
import os
import re
import subprocess
import sys
import tempfile
from collections import deque
from pathlib import Path

HERE = Path(__file__).resolve().parent
LEAN = HERE.parents[1] / "lean"
sys.path.insert(0, str(LEAN / "checks"))
import results

STANDARD = ("propext", "Classical.choice", "Quot.sound")
LAYERS = ("math", "physics")
# Only attributes, no declarations, so the export has no rows for it.
EMPTY = {"math/Irreducible.lean"}


def run(file, **kwargs):
    subprocess.run(["lake", "env", "lean", "checks/" + file + ".lean"],
                   cwd=LEAN, check=True, **kwargs)


def modules(layer):
    """The modules that All.lean lists, in its order."""
    return re.findall(rf"^import {layer}\.(\w+)$", (LEAN / layer / "All.lean").read_text(), re.M)


def read_rows(path):
    rows = {}
    with path.open(encoding="utf-8") as data:
        for line in data:
            r = json.loads(line)
            if r["id"] in rows:
                raise ValueError(f"Duplicate row for {r['id']}")
            rows[r["id"]] = r
    return rows


def logical_index(path):
    logical = {}
    with path.open(encoding="utf-8") as data:
        for line in data:
            if not line.startswith("AXIOMS "):
                continue
            name, axioms = json.loads(line[7:])
            if name in logical or not isinstance(axioms, list) or set(axioms) - set(STANDARD):
                raise ValueError(f"Repeated declaration or invalid logical axioms for {name}")
            logical[name] = [a for a in STANDARD if a in axioms]
    if not logical:
        raise ValueError("Expected a per-theorem export from checks/Audit.lean")
    return logical


def projection(graph, keys, start):
    """Collapse only intermediate generated declarations. Preserve proof directions."""
    queue = list(graph[start])
    seen, found = {start}, set()
    while queue:
        n = queue.pop()
        if n in seen:
            continue
        seen.add(n)
        if n in keys:
            found.add(keys[n])
        else:
            queue.extend(graph[n])
    return sorted(found)


def input_paths(name, graph, local, targets, found, domains):
    """Find shortest paths to source declarations. Prefer an actual argument when possible."""
    def path_to(start, needed, first):
        q, parent = deque(), {start: None}
        def add(n, children):
            for dep in sorted(children):
                if dep not in parent and not found[dep].isdisjoint(needed):
                    parent[dep] = n
                    q.append(dep)
        add(start, first)
        paths = {}
        while q and needed:
            n = q.popleft()
            if n in targets and targets[n] in needed:
                tag = targets[n]
                route, here = [], n
                while here is not None:
                    route.append(local[here][:-5] + ":" + here)
                    here = parent[here]
                paths[tag] = route[::-1]
                needed.remove(tag)
            add(n, graph[n])
        return paths
    paths = path_to(name, found[name].copy(), domains[name])
    paths.update(path_to(name, found[name].difference(paths), graph[name]))
    if paths.keys() != found[name]:
        raise ValueError(f"Incomplete input paths for {name}")
    return paths


def index(rows, logical, registry, expected):
    local = {n: r["module"].replace(".", "/") + ".lean" for n, r in rows.items()}
    actual = set(local.values())
    if not expected or expected - EMPTY != actual:
        raise ValueError(f"Imported modules differ from the proof index: {(expected - EMPTY) ^ actual}")
    proofs = {name for name, row in rows.items() if row["theorem"]}
    if proofs != logical.keys():
        raise ValueError(f"Logical and dependency exports disagree on {len(proofs ^ logical.keys())} proofs")
    # A body reference proves a theorem link. Type and constructor references
    # count as well when checking the stronger source exclusion rule.
    body = {n: set(r["uses"]) for n, r in rows.items()}
    graph = {n: body[n].union(r["stmt"], r["constructors"]) for n, r in rows.items()}
    domains = {n: set(r["hyps"]) for n, r in rows.items()}
    if any(dep not in graph for deps in graph.values() for dep in deps):
        raise ValueError("Missing declaration in the compiled dependency graph")
    sources = {n: tag for tag, n, *_ in registry if tag[0] in "AEC"}
    selected = {n: tag for tag, n, src, *_ in registry if results.is_result(tag, src)}
    targets = {n for tag, n, src, *_ in registry if results.is_open(tag, src)}
    for tag, n, src, _, line in registry:
        if tag[0] == "L":
            continue
        if local.get(n) != src or rows[n]["line"] != line or rows[n]["name"] != n:
            raise ValueError(f"{tag} does not identify the exact compiled declaration {n} at {src}:{line}")
        if (n in selected) != (n in proofs):
            raise ValueError(f"Wrong declaration kind for {tag}")
    found = results.source_references(graph, local, registry)
    results.check_selection(registry, found, domains)

    # A private declaration can share its visible name with a public one.
    # Use the full compiled name for joins and require its exact source line.
    keys, decls = {}, {}
    for n in sorted(rows, key=lambda n: (local[n], rows[n]["line"] or 0, n)):
        row = rows[n]
        if not row["line"]:
            continue
        key = row["name"].rsplit(".", 1)[-1]
        matches = results.scoped_declarations(local[n]).get(key, ())
        kind = next((k for k, _, line, full in matches
                     if row["line"] == line and row["name"] == full), None)
        if not kind or (kind in ("theorem", "lemma")) != row["theorem"]:
            continue
        ref = local[n][:-5] + ":" + row["name"]
        if ref in decls:
            raise ValueError(f"Ambiguous map reference {ref}")
        keys[n] = ref
        decl = decls[ref] = dict(kind=kind, line=row["line"], lastLine=row["lastLine"])
        if row["signature"]:
            decl["signature"] = row["signature"]
        if n in proofs:
            decl["logicalAxioms"] = logical[n]
            if n != row["name"]:
                decl["private"] = True
            if found[n]:
                on_args = {tag for dep in domains[n] for tag in found[dep]}
                decl["inputs"] = sorted(found[n], key=lambda t: (t[0], int(t[1:])))
                decl["arguments"] = [t for t in decl["inputs"] if t in on_args]
        if n in selected:
            decl["paths"] = input_paths(n, graph, local, sources, found, domains)
    for n in selected.keys() | sources.keys() | targets:
        if n not in keys or ((n in selected or n in targets) and not rows[n]["signature"]):
            raise ValueError(f"Missing selected declaration or signature for {n}")
    for n, ref in keys.items():
        d = decls[ref]
        d["uses"] = projection(body, keys, n)
        # This second relation is only used to measure catalogue coverage.
        d["stmt"] = sorted(set(projection(graph, keys, n)).difference(d["uses"]))
        d["hyps"] = sorted(keys[h] for h in domains[n] if h in keys)
    return decls


def hashes():
    sources = ["results.tsv", "checks/MapIndex.lean", "checks/Audit.lean", "checks/AuditMath.lean",
               "checks/results.py", "lean-toolchain", "lakefile.toml", "lake-manifest.json"]
    for layer in LAYERS:
        sources.extend(f"{layer}/{module}.lean" for module in ["All", *modules(layer)])
    return {f: hashlib.sha256((LEAN / f).read_bytes()).hexdigest() for f in sources}


def pinned(revision):
    """The full name of a commit that has the same Lean files as the working tree."""
    sha = subprocess.check_output(["git", "rev-parse", "--verify", "--end-of-options",
                                   revision + "^{commit}"], cwd=LEAN, text=True).strip()
    if subprocess.run(["git", "diff", "--quiet", sha, "--", "math", "physics"], cwd=LEAN).returncode:
        raise SystemExit(f"The Lean files differ from {revision}. Commit them first.")
    return sha


def save(sources, decls, checked, snapshot):
    if sources != hashes():
        raise ValueError("Lean sources changed while exporting the map")
    out = dict(sources=sources, declarations=decls, checked=checked)
    if snapshot:
        out["snapshot"] = snapshot
    (HERE / "decls.json").write_text(json.dumps(out, separators=(",", ":"), ensure_ascii=False))
    print(f"{checked} proofs checked, {sum('logicalAxioms' in r for r in decls.values())} named proofs")


def write_index(file, audit, before, snapshot):
    rows, logical = read_rows(file), logical_index(audit)
    expected = {f"{layer}/{module}.lean" for layer in LAYERS for module in modules(layer)}
    save(before, index(rows, logical, list(results.records()), expected), len(logical), snapshot)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--map-index", type=Path)
    cli.add_argument("--axioms", type=Path)
    cli.add_argument("--revision", help="Pin foundation links to a matching git revision")
    args = cli.parse_args()
    if bool(args.map_index) != bool(args.axioms):
        cli.error("Use --map-index and --axioms together")
    snapshot = args.revision and pinned(args.revision)
    before = hashes()
    if args.map_index:
        write_index(args.map_index, args.axioms, before, snapshot)
        return
    with tempfile.TemporaryDirectory() as directory:
        file, audit = Path(directory) / "map.jsonl", Path(directory) / "axioms.txt"
        subprocess.run(["lake", "build", "math", "physics"], cwd=LEAN, check=True)
        run("AuditMath")
        with audit.open("w") as f:
            run("Audit", env={**os.environ, "LEAN_AXIOM_INDEX": "1"}, stdout=f)
        run("MapIndex", env={**os.environ, "MAP_OUTPUT": str(file)})
        write_index(file, audit, before, snapshot)


if __name__ == "__main__":
    main()
