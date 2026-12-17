#!/usr/bin/env python3
"""Index the dependencies in Lean's checked proof terms for the proof map.

Run from the repository with python3 map/tools/leanindex.py. The source index
keeps the spelling and locations used by the essay. Only Lean supplies edges.
"""
import hashlib
import json
import os
import re
import subprocess
from pathlib import Path

HERE = Path(__file__).resolve().parent
LEAN = HERE.parents[1] / 'lean'
DECL = re.compile(
    r'^(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+|noncomputable\s+)*'
    r'(theorem|lemma|def|abbrev|structure|inductive|instance|class)\s+([^\s:({\[]+)', re.M)


def lean_rows(file, prefix):
    # Older checkouts have a summary-only Audit.lean. Run that same audit
    # with a per-declaration printer in memory, leaving the Lean tree alone.
    script = None
    if file == 'Audit.lean':
        source = (LEAN / file).read_text(encoding='utf-8')
        if 'LEAN_AXIOM_INDEX' not in source:
            collect = '    let axs ← collectAxioms n'
            if source.count(collect) != 1:
                raise ValueError('Cannot locate the per-theorem axiom check in Audit.lean')
            script = source.replace(collect, collect + '\n' +
                '    IO.println ("AXIOMS " ++ (toJson (n.toString, axs.map toString)).compress)')
    result = subprocess.run(['lake', 'env', 'lean', '--stdin' if script else file], cwd=LEAN, text=True, input=script,
                            env={**os.environ, 'LEAN_AXIOM_INDEX': '1'}, stdout=subprocess.PIPE)
    if result.returncode:
        raise SystemExit(result.stdout)
    return [json.loads(s[len(prefix):]) for s in result.stdout.splitlines() if s.startswith(prefix)]


def compiled():
    subprocess.run(['lake', 'build', 'FromAxioms'], cwd=LEAN, check=True)
    axioms = dict(lean_rows('Audit.lean', 'AXIOMS '))
    rows = lean_rows('MapIndex.lean', 'MAP ')
    for row in rows:
        if row['theorem']:
            # Missing audit data must never be interpreted as an empty axiom set.
            row['logicalAxioms'] = axioms[row['id']]
    return rows


def index(rows, modules):
    # Keep generated helpers and private names distinct when tracing paths.
    deps = {r['id']: r['uses'] for r in rows}
    locations = {}
    for r in rows:
        if r['line']:
            locations.setdefault((r['module'], r['line']), []).append(r)
    names, out = {}, {}
    for mod in modules:
        text = (LEAN / 'FromAxioms' / (mod + '.lean')).read_text(encoding='utf-8')
        module = 'FromAxioms.' + mod
        for match in DECL.finditer(text):
            kind, name = match.groups()
            line = text.count('\n', 0, match.start(2)) + 1
            # Lean supplies the namespace, including nested namespaces.
            candidates = [r for r in locations.get((module, line), ())
                          if r['name'].endswith('.' + name)]
            if not candidates:
                continue  # examples in comments and unnamed instances
            if len(candidates) != 1:
                raise ValueError(f'ambiguous declaration in {mod}:{line}')
            row = candidates[0]
            if kind in ('theorem', 'lemma') and not row['theorem']:
                raise ValueError(f'expected theorem at {mod}:{line}')
            key = mod + ':' + row['name'].removeprefix(module + '.')
            if key in out:
                raise ValueError(f'duplicate declaration {key}')
            names[row['id']] = key
            out[key] = dict(kind=kind, line=line, lastLine=row['lastLine'],
                            signature=row.get('signature', ''))
            if kind in ('theorem', 'lemma'):
                out[key]['logicalAxioms'] = row['logicalAxioms']
                # Check Lean's full list before projecting away anonymous
                # helpers, field projections and other unindexed constants.
                if not row['hyps']:
                    out[key]['noProjectInputs'] = True

    # Project through generated helpers until the next named declaration.
    # check.js can then follow arbitrarily long paths between named theorems.
    for raw, key in names.items():
        uses, seen, pending = set(), {raw}, list(deps[raw])
        while pending:
            dep = pending.pop()
            if dep in seen:
                continue
            seen.add(dep)
            if dep in names:
                uses.add(names[dep])
            else:
                pending.extend(deps.get(dep, ()))
        out[key]['uses'] = sorted(uses)
    # Hypotheses and statement, for translations from axioms and assumptions.
    rows_by_id = {r['id']: r for r in rows}
    for raw, key in names.items():
        row = rows_by_id[raw]
        out[key]['hyps'] = sorted({names[h] for h in row.get('hyps', ()) if h in names})
        out[key]['stmt'] = sorted({names[h] for h in row.get('stmt', ()) if h in names})
        if row['theorem'] and row.get('results'):
            out[key]['results'] = sorted({names[h] for h in row['results'] if h in names})
    # Some hypotheses quantify over a shared embedding or a shared set
    # of devices. Only unpack these reviewed bundles. A predicate in an
    # arbitrary definition or a theorem conclusion need not be an input.
    # Keep the intermediate definitions in the evidence shown on hover.
    # Each entry supplies these predicates (possibly for witnesses). Do not
    # unfold arbitrary definitions: a term can also construct its own table,
    # or require a predicate only on the left of a nested implication.
    a19 = 'PhysicalSources:FromAxioms.SourceNode.A19'
    flux = 'EntropyReadings:FromAxioms.SourceNode.A19.fluxTest'
    bundles = {
        'TestExtension:Subspaces': [f'SourceNode:A{i}' for i in range(15, 19)],
        'MeasurementMixtures:Before': ['SourceNode:A3'],
        'MeasurementMixtures:Faces': ['SourceNode:A15', 'SourceNode:A16'],
        'MeasurementMixtures:Wiring': ['SourceNode:A3', 'SourceNode:A6', 'SourceNode:A14'],
        'MeasuredRegisters:Ports': ['SourceNode:A6', 'SourceNode:A14'],
        'ReadoutReconstruction:Records': ['SourceNode:A6', 'SourceNode:A14'],
        'ObservedTurns:Measured': ['FiniteControls:FromAxioms.SourceNode.A10.actual'],
        'ActionReadings:same': [a19],
        'PolarizationReadings:PickupTest': [a19],
        'TorusReadings:trials': [a19],
        'EntropyReadings:arcTest': [flux],
        'EntropyReadings:beamTest': [flux],
        'SliceReadings:readings': ['SliceReadings:FromAxioms.SourceNode.A19.distantReading'],
        'SpinTwoSpectrum:Stable': ['PremiseLinks:EnergyFloor'],
    }
    constructors = {
        "MeasurementMixtures:Faces": "MeasurementMixtures:Omission",
        "MeasurementMixtures:Wiring": "MeasurementMixtures:Equipment",
    }
    ids = {key: raw for raw, key in names.items()}
    for bundle, predicates in bundles.items():
        if bundle not in out:
            continue
        route = [bundle]
        fields = out[bundle]['uses']
        if bundle in constructors:
            record = constructors[bundle]
            if record not in fields:
                raise ValueError(f'{bundle} no longer supplies {record}')
            fields = [names.get(h) for h in rows_by_id[ids[record] + '.mk']['hyps']]
            route.append(record)
        for key in predicates:
            if key not in fields:
                raise ValueError(f'{key} missing in {bundle}')
            out[bundle].setdefault('components', {})[key] = route + [key]

    found = {k.split(':')[0] for k in out}
    if found != set(modules):
        raise ValueError(f'missing modules: {set(modules) - found}')
    return out


def write_index(rows):
    root = (LEAN / 'FromAxioms.lean').read_text(encoding='utf-8')
    modules = sorted(re.findall(r'^import FromAxioms\.(\w+)$', root, re.M))
    sources = ['FromAxioms.lean', 'MapIndex.lean', 'Audit.lean', 'lean-toolchain', 'lake-manifest.json']
    sources.extend(f'FromAxioms/{mod}.lean' for mod in modules)
    hashes = {f: hashlib.sha256((LEAN / f).read_bytes()).hexdigest() for f in sources}
    out = index(rows, modules)
    data = dict(sources=hashes, declarations=out)
    (HERE / 'decls.json').write_text(json.dumps(data, ensure_ascii=False), encoding='utf-8')
    n = sum(row['kind'] in ('theorem', 'lemma') for row in out.values())
    print(f'{len(out)} declarations; {n} theorems; {len(modules)} modules')


if __name__ == '__main__':
    write_index(compiled())
