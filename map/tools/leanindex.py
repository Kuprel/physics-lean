#!/usr/bin/env python3
"""Index the dependencies in Lean's checked proof terms for the proof map.

Run from the repository with python3 map/tools/leanindex.py. The source index
keeps the spelling and locations used by the essay. Only Lean supplies edges.
"""
import hashlib
import json
import re
import subprocess
from pathlib import Path

HERE = Path(__file__).resolve().parent
LEAN = HERE.parents[1] / 'lean'
DECL = re.compile(
    r'^(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+|noncomputable\s+)*'
    r'(theorem|lemma|def|abbrev|structure|inductive|instance|class)\s+([^\s:({\[]+)', re.M)


def compiled():
    subprocess.run(['lake', 'build', 'FromAxioms'], cwd=LEAN, check=True)
    result = subprocess.run(['lake', 'env', 'lean', 'MapIndex.lean'], cwd=LEAN,
                            text=True, stdout=subprocess.PIPE)
    if result.returncode:
        raise SystemExit(result.stdout)
    return [json.loads(s[4:]) for s in result.stdout.splitlines() if s.startswith('MAP ')]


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
    bundles = {
        "TestExtension:Subspaces": range(15, 19),
        "MeasurementMixtures:Before": [3],
        "MeasurementMixtures:Faces": [15, 16],
        "MeasurementMixtures:Wiring": [3, 6, 14],
    }
    constructors = {
        "MeasurementMixtures:Faces": "MeasurementMixtures:Omission",
        "MeasurementMixtures:Wiring": "MeasurementMixtures:Equipment",
    }
    ids = {key: raw for raw, key in names.items()}
    for bundle, numbers in bundles.items():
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
        for number in numbers:
            key = f'SourceNode:A{number}'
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
    sources = ['FromAxioms.lean', 'MapIndex.lean', 'lean-toolchain', 'lake-manifest.json']
    sources.extend(f'FromAxioms/{mod}.lean' for mod in modules)
    hashes = {f: hashlib.sha256((LEAN / f).read_bytes()).hexdigest() for f in sources}
    out = index(rows, modules)
    data = dict(sources=hashes, declarations=out)
    (HERE / 'decls.json').write_text(json.dumps(data, ensure_ascii=False), encoding='utf-8')
    n = sum(row['kind'] in ('theorem', 'lemma') for row in out.values())
    print(f'{len(out)} declarations; {n} theorems; {len(modules)} modules')


if __name__ == '__main__':
    write_index(compiled())
