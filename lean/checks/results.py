#!/usr/bin/env python3
"""Check and look up result IDs, or rank proofs from ProofIndex.lean.

Ranking is advisory. It never edits the ID registry. Use the graph from
a fresh build to check declarations as well as their source locations.
"""
from __future__ import annotations

import argparse
import csv
import functools
import math
import re
import sys
from collections import defaultdict, deque
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
REGISTRY = ROOT / "results.tsv"
HEADERS = ["id", "declaration", "file", "note"]


@functools.lru_cache(None)
def declarations(source):
    """Find explicit statements. Ignore nested comments and quoted text."""
    lines = (ROOT / source).read_text(encoding="utf-8")
    # Newlines are retained so lookups can show the current source line.
    noise = re.compile(r'--[^\n]*|"(?:[^"\\]|\\.)*"|/-|-/')
    depth = cursor = 0
    code = []
    for token in noise.finditer(lines):
        text = lines[cursor:token.start()]
        code.append("\n" * text.count("\n") if depth else text)
        if token[0] == "/-":
            depth += 1
        elif token[0] == "-/" and depth:
            depth -= 1
        code.append(" " + "\n" * token[0].count("\n"))
        cursor = token.end()
    code.append(lines[cursor:] if not depth else "")
    out = {}
    for line, text in enumerate("".join(code).splitlines(), 1):
        match = re.search(r"\b(theorem|lemma|def|abbrev|structure|inductive)\s+([^\s:({\[]+)", text)
        if match:
            name = match[2].removeprefix("_root_.")
            out.setdefault(name.rsplit(".", 1)[-1], []).append((match[1], name, line))
    return out


def location(source, name, kinds):
    key = name.rsplit(".", 1)[-1]
    for kind, short, line in declarations(source).get(key, ()):
        if kind in kinds and (short == name or name.endswith("." + short)):
            return line
    return None


def layer(source):
    if source.startswith(("math/", "problems/math/")):
        return "M"
    if source.startswith(("physics/", "problems/physics/")):
        return "P"
    raise ValueError(f"Unexpected proof source {source}")


def numerical_inputs():
    """Require an ID and a literal for every independent numerical input."""
    source = "physics/Constants.lean"
    lines = (ROOT / source).read_text(encoding="utf-8").splitlines()
    inputs = {}
    for matches in declarations(source).values():
        for kind, name, pos in matches:
            label = re.fullmatch(r"-- (C[1-9]\d*) (.+)", lines[pos - 2])
            literal = re.fullmatch(
                r"def (\S+) : ℝ := -?\d+(?:\.\d+)?(?:[eE][+-]?\d+)?", lines[pos - 1]
            )
            if not label or kind != "def" or not literal or literal[1] != name:
                raise ValueError(f"{source}:{pos} must be a labelled numerical input. "
                                 "Move derived formulas to the relevant subject file.")
            if label[1] in inputs:
                raise ValueError(f"Repeated input label {label[1]}")
            inputs[label[1]] = ("Theory." + name, label[2])
    return inputs


def physical_inputs():
    """Every numbered predicate has exactly one home, even if it has variants."""
    inputs = {}
    for path in sorted((ROOT / "physics").rglob("*.lean")):
        src = path.relative_to(ROOT).as_posix()
        for tag, matches in declarations(src).items():
            if not re.fullmatch(r"A[1-9]\d*", tag):
                continue
            for kind, name, pos in matches:
                if kind not in {"def", "structure"} or name not in {tag, "Axioms." + tag}:
                    continue
                if not path.name.endswith("Axioms.lean"):
                    raise ValueError(f"Unexpected physical premise {tag} at {src}:{pos}")
                if tag in inputs:
                    raise ValueError(f"Repeated physical premise {tag} at {src}:{pos}")
                inputs[tag] = ("Theory.Axioms." + tag, src)
    if not inputs:
        raise ValueError("Missing physical premises")
    return inputs


def records():
    seen, names = set(), set()
    inputs = numerical_inputs()
    physical = physical_inputs()
    with REGISTRY.open(encoding="utf-8") as f:
        rows = csv.DictReader(f, delimiter="\t")
        if rows.fieldnames != HEADERS:
            raise ValueError("Unexpected result registry header")
        for row in rows:
            tag, name, src, note = (row[k] for k in HEADERS)
            if not re.fullmatch("[LACMPU][1-9][0-9]*", tag) or tag in seen:
                raise ValueError(f"Invalid or duplicate ID {tag}")
            if name in names or not note:
                raise ValueError(f"Duplicate declaration or missing note for {name}")
            seen.add(tag)
            names.add(name)
            if tag.startswith("L"):
                expected = {"L1": "propext", "L2": "Classical.choice", "L3": "Quot.sound"}
                if src != "checks/AuditMath.lean" or expected.get(tag) != name:
                    raise ValueError(f"Invalid logical source {tag}")
                code = (ROOT / src).read_text(encoding="utf-8").splitlines()
                match = f'("{tag}", ``{name})'
                line = next((i for i, s in enumerate(code, 1) if match in s), None)
                if not line:
                    raise ValueError(f"Logical source {tag} absent from the Lean audit")
                yield tag, name, src, note, line
                continue
            if tag.startswith("A"):
                if physical.pop(tag, None) != (name, src):
                    raise ValueError(f"{tag} does not match its physical premise")
                kinds = {"def", "structure"}
            elif tag.startswith("C"):
                if src != "physics/Constants.lean":
                    raise ValueError(f"{tag} is outside the constants file")
                kinds = {"def"}
                if inputs.pop(tag, None) != (name, note):
                    raise ValueError(f"{tag} does not match its source label")
            elif tag.startswith("U"):
                if not src.endswith("/UnsolvedTargets.lean"):
                    raise ValueError(f"{tag} is missing its problem statement")
                kinds = {"def"}
                if f"-- {tag} {note}\n" not in (ROOT / src).read_text(encoding="utf-8"):
                    raise ValueError(f"{tag} is missing its source label")
            else:
                if not tag.startswith(layer(src)):
                    raise ValueError(f"{tag} is in the wrong layer")
                kinds = {"theorem", "lemma"}
            line = location(src, name, kinds)
            if not line:
                raise ValueError(f"Missing {name} in {src}")
            yield tag, name, src, note, line
    if not {"L1", "L2", "L3"}.issubset(seen):
        raise ValueError("The registry must identify all three logical sources")
    for prefix in "ACU":
        ids = sorted(int(tag[1:]) for tag in seen if tag.startswith(prefix))
        if ids != list(range(1, len(ids) + 1)):
            raise ValueError(f"Number {prefix} identifiers consecutively starting at {prefix}1")
    if inputs:
        raise ValueError(f"Unregistered inputs {', '.join(inputs)}")
    if physical:
        raise ValueError(f"Unregistered physical premises {', '.join(physical)}")


def read_graph(path):
    """Use exact compiled names and retain unnamed helpers as intermediate vertices."""
    public, local = {}, {}
    shared = set()
    with path.open(encoding="utf-8") as f:
        for row in f:
            src, name, display, kind = row.rstrip("\n").split("\t", 4)[:4]
            if kind == "A":
                raise ValueError(f"Project axiom {name} in {src}")
            if name in local:
                # Lean can generate the same equation or congruence theorem
                # independently in multiple modules. Its full set of references
                # must agree before it can be shared between layers.
                shared.add(name)
                if layer(local[name]) == "P" and layer(src) == "M":
                    local[name] = src
            else:
                local[name] = src
            if kind != "T" or name != display:
                continue
            if location(src, name, {"theorem", "lemma"}):
                if name in public and public[name] != src:
                    raise ValueError(f"Duplicate public proof {name} in {src} and {public[name]}")
                public[name] = src
    refs = defaultdict(set)
    generated = {}
    with path.open(encoding="utf-8") as f:
        for row in f:
            src, name, display, kind, *used = row.rstrip("\n").split("\t")
            if name in shared:
                key = (display, kind, frozenset(used))
                if name in public or generated.setdefault(name, key) != key:
                    raise ValueError(f"Conflicting definitions of {name} including {src}")
            refs[name].update(d for d in used if d in local)
    return public, refs, local


def source_references(refs, local, results):
    """Follow types, definitions and proof terms through private helpers and cycles.

    A reference can occur in a conclusion. This inventory alone does not show
    which assumptions a particular application of the theorem must supply.
    """
    tags = {name: tag for tag, name, *_ in results if tag[0] in "AC"}
    readers = defaultdict(set)
    found = defaultdict(set)
    for name, deps in refs.items():
        for dep in deps:
            readers[dep].add(name)
            if layer(local[name]) == "M" and layer(local[dep]) == "P":
                raise ValueError(f"Math uses physics through {name} → {dep}")
        if name in tags:
            found[name].add(tags[name])
    queue = deque(found)
    while queue:
        name = queue.popleft()
        for dependent in readers[name]:
            if not found[name].issubset(found[dependent]):
                found[dependent].update(found[name])
                queue.append(dependent)
    for name, tag in tags.items():
        if tag.startswith("C") and found[name] != {tag}:
            raise ValueError(f"Derived input {name} refers to {sorted(found[name] - {tag})}")
    return found


def rank(public, refs):
    """Collapse generated helpers, private proofs and definitions up to the next named proof."""
    needs, readers, premises = defaultdict(set), defaultdict(set), defaultdict(set)
    for n in public:
        stack = list(refs[n])
        seen = {n}
        while stack:
            d = stack.pop()
            if d in seen:
                continue
            seen.add(d)
            if d in public:
                needs[n].add(d)
                readers[d].add(n)
            else:
                match = re.match(r"^Theory\.Axioms\.(A[0-9]+)(\.|$)", d)
                if match:
                    premises[n].add(match[1])
                stack.extend(refs[d] - seen)
    for n, src in sorted(public.items()):
        parents = needs[n]
        uses = readers[n]
        inputs = {public[p] for p in parents} - {src}
        outputs = {public[r] for r in uses} - {src}
        reach = outputs | {public[q] for r in uses for q in readers[r]} - {src}
        # Logarithms prevent a widely used technical lemma from dominating
        # every other result. Conclusions receive credit for synthesis even
        # when no later proof uses them. There is no map membership signal.
        log = math.log2
        reuse = 2 * log(1 + len(outputs)) + log(1 + len(reach)) + .5 * log(1 + len(uses))
        synthesis = 2 * log(1 + len(inputs)) + log(1 + len(parents))
        if not uses:
            synthesis *= 1.3
        score = max(reuse, synthesis) + .35 * min(reuse, synthesis)
        if premises[n]:
            score += min(3, log(1 + len(premises[n])))
        yield (round(score, 3), n, src, len(uses), len(outputs), len(reach),
               len(parents), len(inputs), ",".join(sorted(premises[n], key=lambda a: int(a[1:]))))


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("query", nargs="?", help="Find an ID, Lean name, or subject")
    cli.add_argument("--graph", type=Path, help="Check proof IDs against a ProofIndex export")
    cli.add_argument("--rank", type=Path, help="Write candidate scores from --graph to a separate TSV")
    cli.add_argument("--sources", type=Path, help="Export transitive A and C references for each named proof")
    args = cli.parse_args()
    results = list(records())
    if args.rank or args.sources:
        if not args.graph:
            cli.error("--rank and --sources require --graph")
        outputs = [p.resolve() for p in (args.rank, args.sources) if p]
        if len(set(outputs + [REGISTRY, args.graph.resolve()])) != len(outputs) + 2:
            cli.error("Use separate paths for the registry, graph and outputs")
    if args.graph:
        public, refs, local = read_graph(args.graph)
        for tag, name, source, _, _ in results:
            if tag[0] in "ACU" and local.get(name) != source:
                raise ValueError(f"{tag} lacks a compiled definition in {source}")
            if tag[0] in "MP" and public.get(name) != source:
                raise ValueError(f"{tag} lacks a compiled proof in {source}")
        found = source_references(refs, local, results)
        if args.sources:
            with args.sources.open("w", encoding="utf-8") as f:
                writer = csv.writer(f, delimiter="\t", lineterminator="\n")
                writer.writerow(["declaration", "file", "physical_references", "constant_references"])
                for name, src in sorted(public.items()):
                    tags = sorted(found[name], key=lambda t: int(t[1:]))
                    writer.writerow([name, src] + [",".join(t for t in tags if t[0] == k) for k in "AC"])
        if args.rank:
            with args.rank.open("w", encoding="utf-8") as f:
                writer = csv.writer(f, delimiter="\t", lineterminator="\n")
                writer.writerow(["score", "declaration", "file", "uses", "caller_files",
                                 "two_step_files", "proof_inputs", "input_files", "premise_refs"])
                writer.writerows(sorted(rank(public, refs), key=lambda x: (-x[0], x[1])))
    if args.query:
        exact = re.fullmatch(r"[LACMPU]\d+", args.query.upper())
        hits = 0
        for tag, name, src, note, line in results:
            if (tag == args.query.upper() if exact else
                    args.query.casefold() in (name + " " + src + " " + note).casefold()):
                print(f"{tag}\t{name}\t{src}:{line}\t{note}")
                hits += 1
        if not hits:
            sys.exit("No matching result")
    else:
        print("  ".join(f"{letter} {sum(r[0].startswith(letter) for r in results)}" for letter in "LACMPU"))


if __name__ == "__main__":
    main()
