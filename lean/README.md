# Lean proofs

Use [the placement rule](ORGANIZATION.md) to choose where a proof belongs.
The two foundations are [math](math/) and [physics](physics/). Each imports
its own modules through `All.lean`. The shared namespace is `Theory`.

## Build and check

Run these commands from this directory with the toolchain in [lean-toolchain](lean-toolchain).

```sh
lake exe cache get
lake build math
lake env lean checks/AuditMath.lean
lake build physics
lake env lean checks/Audit.lean
lake env lean checks/CheckAssumptionReadings.lean
python3 checks/results.py
```

For a smaller build, select a module such as `lake build math.SchrodingerPDE`.
Add new foundation modules to the corresponding `All.lean`. Keep the imports
in alphabetical order.

[AuditMath](checks/AuditMath.lean) checks coverage of the math directory,
the import graph and the logical axioms of all mathematical declarations.
[Audit](checks/Audit.lean) checks the two foundations together.
[CheckAssumptionReadings](checks/CheckAssumptionReadings.lean) checks the
physical applications. The [other checks](checks/) cover particular results.

## Read a dependency

[results.tsv](results.tsv) indexes the logical axioms (L), general physical
laws (A), experimental conditions (E), independent numerical inputs (C),
selected math and physics results (M and P) and open targets (U). Search by
topic with `python3 checks/results.py gravity` or look up a particular entry
with `python3 checks/results.py M97`.

An M result uses only mathematical inputs. A P result uses at least one
physical law or constant. The map excludes every result referring to an
experimental condition, even through a helper or definition. See the
[map checks](../ROADMAP.md#proof-map) for how to reproduce this selection.

[General laws](physics/Axioms.lean) apply across the specified class of
systems. [Experimental conditions](physics/ExperimentalConditions.lean)
refer to particular data or setups. Both are predicates. A conditional
proof can depend on them while reporting only the standard logical axioms
under `#print axioms`. Neither class belongs in `math/`.

After building both foundations, export an inventory from the
compiled declarations. Run these commands from `lean/`.

```sh
mkdir -p .lake/audit
for src in math/*.lean physics/*.lean
do
  printf '%s\t%s\n' "$src" ".lake/build/lib/lean/${src%.lean}.olean"
done > .lake/audit/manifest.tsv
lake env lean --run checks/ProofIndex.lean .lake/audit/manifest.tsv .lake/audit/graph.tsv
python3 checks/results.py --graph .lake/audit/graph.tsv \
  --sources .lake/audit/sources.tsv --conditions .lake/audit/conditions.tsv
python3 -B checks/check_reduced_inputs.py .lake/audit/graph.tsv
```

The [assumption check](checks/check_reduced_inputs.py) follows the proofs
of P31–P33 into the math library. It also checks the register routes,
the reductions in the [assumption guide](ASSUMPTIONS.md), and the six
groups of counterexamples for the 25 laws.

The graph check requires a compiled declaration for every U entry in
[the mathematical targets](math/UnsolvedTargets.lean). U18 specifies a
matched construction and a single refinement. The separate
[Wilson check](math/yang-mills/CheckMatched.lean) instantiates it with
the public definitions and proves the equivalence with the criterion
on the bundled model.

`--sources` traces types, constructor fields, definitions and proofs through
private helpers. It includes conditions proved in a conclusion.
`--conditions` lists only public theorems and lemmas with E references
in their argument types, in file and line order. It includes every field
in a required bundle. A smaller set of fields might suffice for the proof.

For example, [finite frame reconstruction](math/FrameReconstruction.lean)
constructs a mathematical model. The [laboratory theorem](physics/FiniteSources.lean)
identifies operations for a supplied family satisfying its stated conditions.
The [Schrödinger equation](math/SchrodingerPDE.lean) and
[Einstein equation](math/Curvature.lean) have mathematical formulations
with explicit hypotheses on the models.

## Questions and separate builds

All [23 open questions](../todo.txt) are stated in
[math/UnsolvedTargets.lean](math/UnsolvedTargets.lean). A target
declaration alone proves nothing.

Two mathematical projects have separate dependencies. The interval area
law uses the QICLean revision pinned in its own [manifest](math/area-law/lake-manifest.json).
The Wilson checks compile the public definitions from the
[October](https://github.com/yang-mills-group/OpenAI-YM-20261028/tree/3456e5e75cf8d4cd558955a5c7638fba2d68f464)
or [November](https://github.com/yang-mills-group/OpenAI-YM-20261104/tree/c1bb5a5566b2bad9d593980d470439f815895317)
checkout. The November check connects U18 to the matched Wilson model.
Its mass gap remains open.

```sh
(cd math/area-law && lake exe cache get && lake build IntervalArea)
bash math/yang-mills/check.sh /path/to/OpenAI-YM-20261028
bash math/yang-mills/check.sh ~/yang-mills-existence
```

Run standalone OQM projects in their own repositories under `~/oqm/solved/`
or `~/oqm/unsolved/`.
