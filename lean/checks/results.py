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
EVIDENCE = ROOT / "evidence.tsv"
HEADERS = ["id", "declaration", "file", "note"]
TARGET_FILES = ("math/UnsolvedTargets.lean", "physics/UnsolvedTargets.lean")

# Stable IDs for results moved with their fixed numerical specializations.
# check_selection still rejects any A, E or C dependency for these proofs.
SPECIALIZATIONS = {
    "M42": "physics/SectorLabels.lean",
    "M43": "physics/ParticleExchange.lean",
    "M79": "physics/TransferDecay.lean",
    "M89": "physics/ChargedScalarField.lean",
    "M94": "physics/EuclideanWordSU2Fermion.lean",
    "M104": "physics/ThreeConstantRecovery.lean",
    "M112": "physics/NullAreaEntropy.lean",
    "U6": "physics/KitaevStrict.lean",
}
SPECIALIZED_EVIDENCE = {
    ("U6", "physics/Kitaev457.lean"),
    ("U6", "physics/KitaevRestoration.lean"),
    ("U6", "physics/KitaevStrict.lean"),
}


@functools.lru_cache(None)
def scoped_declarations(source):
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
    out, scopes = {}, []
    for line, text in enumerate("".join(code).splitlines(), 1):
        scope = re.match(r"^\s*(?:(?:noncomputable|public|private|meta)\s+)*(namespace|section|end)\b\s*(\S*)", text)
        if scope:
            if scope[1] == "end":
                if scopes:
                    scopes.pop()
            else:
                scopes.append(scope[2] if scope[1] == "namespace" else "")
            continue
        match = re.search(r"\b(theorem|lemma|def|abbrev|structure|inductive)\s+([^\s:({\[]+)", text)
        if match:
            short = match[2].removeprefix("_root_.")
            full = short if match[2] != short else ".".join(filter(None, [*scopes, short]))
            out.setdefault(short.rsplit(".", 1)[-1], []).append((match[1], short, line, full))
    return out


@functools.lru_cache(None)
def declarations(source):
    return {key: [(kind, short, line) for kind, short, line, _ in items]
            for key, items in scoped_declarations(source).items()}


def location(source, name, kinds):
    key = name.rsplit(".", 1)[-1]
    for kind, _, line, full in scoped_declarations(source).get(key, ()):
        if kind in kinds and full == name:
            return line
    return None


def layer(source):
    if source.startswith("math/"):
        return "M"
    if source.startswith("physics/"):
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
            if not re.fullmatch(r"[AE][1-9]\d*", tag):
                continue
            family = "Axioms" if tag[0] == "A" else "ExperimentalConditions"
            for kind, name, pos in matches:
                if kind not in {"def", "structure"} or name not in {tag, family + "." + tag}:
                    continue
                if src != f"physics/{family}.lean":
                    raise ValueError(f"Unexpected physical premise {tag} at {src}:{pos}")
                if tag in inputs:
                    raise ValueError(f"Repeated physical premise {tag} at {src}:{pos}")
                inputs[tag] = (f"Theory.{family}.{tag}", src)
    if not inputs:
        raise ValueError("Missing physical premises")
    return inputs


def is_open(tag, src):
    return tag.startswith("U") and src in TARGET_FILES


def is_result(tag, src):
    # A solved U keeps its number and points to its checked theorem.
    return tag[0] in "MPU" and not is_open(tag, src)


def records():
    open_tags = set()
    seen, names = set(), set()
    inputs = numerical_inputs()
    physical = physical_inputs()
    with REGISTRY.open(encoding="utf-8") as f:
        rows = csv.DictReader(f, delimiter="\t")
        if rows.fieldnames != HEADERS:
            raise ValueError("Unexpected result registry header")
        for row in rows:
            tag, name, src, note = (row[k] for k in HEADERS)
            if not re.fullmatch("[LAECMPU][1-9][0-9]*", tag) or tag in seen:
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
            if tag.startswith(("A", "E")):
                if physical.pop(tag, None) != (name, src):
                    raise ValueError(f"{tag} does not match its physical premise")
                kinds = {"def", "structure"}
            elif tag.startswith("C"):
                if src != "physics/Constants.lean":
                    raise ValueError(f"{tag} is outside the constants file")
                kinds = {"def"}
                if inputs.pop(tag, None) != (name, note):
                    raise ValueError(f"{tag} does not match its source label")
            elif is_open(tag, src):
                open_tags.add(tag)
                kinds = {"def"}
                if f"-- {tag} {note}\n" not in (ROOT / src).read_text(encoding="utf-8"):
                    raise ValueError(f"{tag} is missing its source label")
            else:
                if tag in SPECIALIZATIONS:
                    if src != SPECIALIZATIONS[tag]:
                        raise ValueError(f"Wrong specialization file for {tag}")
                elif layer(src) != ("M" if tag.startswith("U") else tag[0]):
                    raise ValueError(f"{tag} is in the wrong layer")
                kinds = {"theorem", "lemma"}
            line = location(src, name, kinds)
            if not line:
                raise ValueError(f"Missing {name} in {src}")
            yield tag, name, src, note, line
    if not {"L1", "L2", "L3"}.issubset(seen):
        raise ValueError("The registry must identify all three logical sources")
    for prefix in "AECMP":
        ids = sorted(int(tag[1:]) for tag in seen if tag.startswith(prefix))
        if ids != list(range(1, len(ids) + 1)):
            raise ValueError(f"Number {prefix} identifiers consecutively starting at {prefix}1")
    # Closing a question must not change the numbers of other targets.
    active = [tag for file in TARGET_FILES for tag in re.findall(
        r"^-- (U[1-9]\d*) ", (ROOT / file).read_text(encoding="utf-8"), re.M)]
    if len(active) != len(open_tags) or set(active) != open_tags:
        raise ValueError("Register exactly the open questions in UnsolvedTargets.lean")
    if inputs:
        raise ValueError(f"Unregistered inputs {', '.join(inputs)}")
    if physical:
        raise ValueError(f"Unregistered physical premises {', '.join(physical)}")


def evidence(results):
    """One result can have several witnesses, converses and restricted cases."""
    primary = {tag: name for tag, name, *_ in results}
    seen = set()
    kinds = {"application", "model", "equivalence", "converse", "restricted", "obstruction"}
    with EVIDENCE.open(encoding="utf-8") as f:
        rows = csv.reader(f, delimiter="\t")
        if next(rows, None) != ["id", "kind", "declaration", "file", "scope"]:
            raise ValueError("Unexpected evidence header")
        for tag, kind, name, src, scope in rows:
            if tag not in primary or tag[0] not in "MPU" or kind not in kinds or not scope.strip():
                raise ValueError(f"Invalid evidence for {tag} in {src}")
            if (tag, name) in seen or name == primary[tag]:
                raise ValueError(f"Duplicate evidence for {tag} at {name}")
            seen.add((tag, name))
            if not re.fullmatch(r"(?:math|physics)/\w+\.lean", src) or (
                    tag[0] in "MU" and layer(src) != "M" and (tag, src) not in SPECIALIZED_EVIDENCE):
                raise ValueError(f"Invalid evidence file for {tag} at {src}")
            line = location(src, name, {"theorem", "lemma"})
            if not line:
                raise ValueError(f"Missing supporting proof {name} in {src}")
            yield tag, kind, name, src, scope, line


def check_evidence(results, supporting, public, refs):
    primary = {tag: name for tag, name, *_ in results}
    for tag, kind, name, src, *_ in supporting:
        if public.get(name) != src:
            raise ValueError(f"{tag} lacks compiled evidence {name} in {src}")
        if kind == "application":
            todo, seen = [name], set()
            while todo and primary[tag] not in seen:
                dep = todo.pop()
                if dep not in seen:
                    seen.add(dep)
                    todo.extend(refs.get(dep, ()))
            if primary[tag] not in seen:
                raise ValueError(f"{name} does not reference the registered theorem for {tag}")


def read_graph(path, domains=None):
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
            if kind == "T" and "|" in used:
                split = used.index("|")
                if domains is not None and name in public:
                    domains[name] = {arg for arg in used[split + 1:] if arg in local}
                used = used[:split]
            elif domains is not None and name in public:
                raise ValueError("Generate the graph with the current ProofIndex.lean for --conditions")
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
    tags = {name: tag for tag, name, *_ in results if tag[0] in "AEC"}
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


def check_selection(results, found, domains):
    """Only publish physics with a law in an argument or an independent constant.

    An occurrence of a law in a conclusion alone does not make it a premise.
    Exclude experimental conditions even inside a helper or a returned value.
    """
    for tag, name, source, *_ in results:
        if not is_result(tag, source):
            continue
        if not source.startswith(("math/", "physics/")):
            raise ValueError(f"{tag} must select a foundation result")
        deps = found[name]
        if tag[0] in "MU":
            if deps:
                raise ValueError(f"{tag} depends on {sorted(deps)}")
            continue
        conditions = {t for t in deps if t.startswith("E")}
        if conditions:
            raise ValueError(f"{tag} reaches experimental conditions {sorted(conditions)}")
        if not any(t.startswith("C") for t in deps) and not any(
                t.startswith("A") for arg in domains[name] for t in found[arg]):
            raise ValueError(f"{tag} needs a general law as an input or a numerical constant")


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
                match = re.match(r"^Theory\.(?:Axioms|ExperimentalConditions)\.([AE][0-9]+)(\.|$)", d)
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
               len(parents), len(inputs), ",".join(sorted(premises[n], key=lambda a: (a[0], int(a[1:])))))


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("query", nargs="?", help="Find an ID, Lean name, or subject")
    cli.add_argument("--graph", type=Path, help="Check proof IDs against a ProofIndex export")
    cli.add_argument("--evidence", action="store_true", help="Show supporting proofs and their scope")
    cli.add_argument("--rank", type=Path, help="Write candidate scores from --graph to a separate TSV")
    cli.add_argument("--sources", type=Path, help="Export transitive A, E and C references for each named proof")
    cli.add_argument("--conditions", type=Path,
                     help="List public proofs whose argument types contain experimental conditions")
    args = cli.parse_args()
    results = list(records())
    supporting = list(evidence(results))
    if args.rank or args.sources or args.conditions:
        if not args.graph:
            cli.error("--rank, --sources and --conditions require --graph")
        outputs = [p.resolve() for p in (args.rank, args.sources, args.conditions) if p]
        if len(set(outputs + [REGISTRY, EVIDENCE, args.graph.resolve()])) != len(outputs) + 3:
            cli.error("Use separate paths for the registries, graph and outputs")
    if args.graph:
        domains = {}
        public, refs, local = read_graph(args.graph, domains)
        for tag, name, source, _, _ in results:
            if (tag[0] in "AEC" or is_open(tag, source)) and local.get(name) != source:
                raise ValueError(f"{tag} lacks a compiled definition in {source}")
            if is_result(tag, source) and public.get(name) != source:
                raise ValueError(f"{tag} lacks a compiled proof in {source}")
        check_evidence(results, supporting, public, refs)
        found = source_references(refs, local, results)
        check_selection(results, found, domains)
        if args.sources:
            with args.sources.open("w", encoding="utf-8") as f:
                writer = csv.writer(f, delimiter="\t", lineterminator="\n")
                writer.writerow(["declaration", "file", "physical_references",
                                 "experimental_references", "constant_references"])
                for name, src in sorted(public.items()):
                    tags = sorted(found[name], key=lambda t: int(t[1:]))
                    writer.writerow([name, src] + [",".join(t for t in tags if t[0] == k) for k in "AEC"])
        if args.conditions:
            # Inspect *types of arguments* only. Bundle members are included
            # even if this particular proof uses only some of the fields.
            selected = []
            for name, src in public.items():
                conditions = {t for arg in domains[name] for t in found[arg] if t.startswith("E")}
                if conditions:
                    line = location(src, name, {"theorem", "lemma"})
                    ordered = sorted(conditions, key=lambda t: int(t[1:]))
                    selected.append((src, line, name, ",".join(ordered)))
            with args.conditions.open("w", encoding="utf-8") as f:
                writer = csv.writer(f, delimiter="\t", lineterminator="\n")
                writer.writerow(["file", "line", "declaration", "experimental_inputs"])
                writer.writerows(sorted(selected))
            print(f"{len(selected)} public proofs with experimental conditions in their inputs")
        if args.rank:
            with args.rank.open("w", encoding="utf-8") as f:
                writer = csv.writer(f, delimiter="\t", lineterminator="\n")
                writer.writerow(["score", "declaration", "file", "uses", "caller_files",
                                 "two_step_files", "proof_inputs", "input_files", "premise_refs"])
                writer.writerows(sorted(rank(public, refs), key=lambda x: (-x[0], x[1])))
    selected = set()
    if args.query:
        exact = re.fullmatch(r"[LAECMPU]\d+", args.query.upper())
        hits = 0
        for tag, name, src, note, line in results:
            if (tag == args.query.upper() if exact else
                    args.query.casefold() in (name + " " + src + " " + note).casefold()):
                print(f"{tag}\t{name}\t{src}:{line}\t{note}")
                selected.add(tag)
                hits += 1
        if not hits:
            sys.exit("No matching result")
    elif not args.evidence:
        print("  ".join(f"{letter} {sum(r[0].startswith(letter) for r in results)}" for letter in "LAECMPU"))
    if args.evidence:
        for tag, kind, name, src, scope, line in supporting:
            if not args.query or tag in selected:
                print(f"{tag}\t{kind}\t{name}\t{src}:{line}\t{scope}")


if __name__ == "__main__":
    main()
