# Lean proofs

Use [the placement rule](ORGANIZATION.md) to choose where a proof belongs.
The two foundations are [math](../lean/math/) and [physics](../lean/physics/). Each imports
its own modules through `All.lean`. The shared namespace is `Theory`.

The [project roadmap](../refactor-plan.md) links the main results. The
[relational geometry roadmap](RelationalRoadmap.md) includes an
[interactive clock and shadow calculation](../relational/ClocksLight.html), the [clock-only inverse theorem](ClocksOnly.md), the
[one-axis prediction](OneAxisSurvey.md) and an [interactive three-receiver test](../relational/OrbitSurvey.html#three) with [twelve probabilities](TwelveProbabilities.md). [Longer runs](FiniteMetric.md) also constrain the radial coefficient. [Matter from clock readings](FiniteMatter.md) compares the density at one point with the mean over a shell. [Crossing probes](CrossingProbes.md) recover the point density from launch limits. [Schwarzschild entropy](OrbitEntropy.md) gives the quarter coefficient under an explicit wave comparison. In [quantum feedback](QuantumFeedback.md) two quantum clocks drive the expansion that relates them, and three of their return probabilities predict a fourth. Under any natural local response, the fourth return also fixes the vacuum term and the coupling, a third event separates the curvature, and seven readings predict an eighth. With inputs known only to within 1/1000, a fourth return outside 594/625 to 608/625 still gives the sign of the vacuum term, or under the calibrated response that of the curvature, and a later event reads the vacuum term about a hundred times more finely. For a small vacuum term the fourth return also gives an explicit interval for it and, in flat space, a window for the sixth return that tests flatness. In curved space the readings put the vacuum term, the curvature and the coupling in explicit intervals, the side of that window gives the sign of the curvature, and a second window detects a vacuum term and gives its sign. An [interactive example](../relational/QuantumFeedback.html) draws the region the proofs allow.
The [U23 roadmap](U23Roadmap.md) tracks the separate AdS/CFT project.
Keep research notes under `docs/` and interactive examples outside the
Lean project.

## Build and check

Run these commands from the [Lean project](../lean/) with the toolchain in [lean-toolchain](../lean/lean-toolchain).

```sh
lake exe cache get
lake build math
lake env lean checks/AuditMath.lean
lake build physics
lake env lean checks/Audit.lean
lake env lean checks/CheckAssumptionReadings.lean
lake env lean --run checks/CheckResultArguments.lean
python3 checks/results.py
```

For a smaller build, select a module such as `lake build math.SchrodingerPDE`.
Add new foundation modules to the corresponding `All.lean`. Keep the imports
in alphabetical order.

[AuditMath](../lean/checks/AuditMath.lean) checks coverage of the math directory,
the import graph and the logical axioms of all mathematical declarations.
It also rejects named, parameter-free scalar definitions, including private ones.
[Audit](../lean/checks/Audit.lean) checks the two foundations together.
[CheckAssumptionReadings](../lean/checks/CheckAssumptionReadings.lean) checks the
physical applications. The [other checks](../lean/checks/) cover particular results.

For a release run `python3 -B checks/release.py`. It builds the two
foundations, runs both audits and the individual checks, checks the
compiled proof graph, and exports the inputs for the map. The default
is one check at a time. On a machine with sufficient memory, use
`--jobs 4`. Keep [the short manifest](../lean/audits/) from
`.lake/audit/release.json` with the release. It identifies the source
files and the logical axioms of each proof by SHA-256 digests. The
full logs, `map.jsonl` and `axioms.txt` stay in the output directory.

The release script lists every failed check at the end. It leaves out the
checks that import the public Wilson definitions, because Lake does not
build those. Run them with
`python3 checks/check_wilson_frontier.py /path/to/checkout`. If a new check
fits neither script, the release stops and names it.

The [argument check](../lean/checks/CheckResultArguments.lean) inspects compiled
proof terms even where the file disables Lean’s unused-variable warning.
It reports unused explicit named parameters and missing theorems. A proof
can still pass a redundant assumption to a helper. The check cannot
establish that an assumption is necessary or that it has a model.

## Read a dependency

[results.tsv](../lean/results.tsv) indexes the logical axioms (L), general physical
laws (A), experimental conditions (E), independent numerical inputs (C),
selected math and physics results (M and P) and questions (U). Open questions
point to their targets. Solved questions point to their proofs. Search by
topic with `python3 checks/results.py gravity` or look up a particular entry
with `python3 checks/results.py M97`.

The [18 December statement review](audits/statement-review.md) compares that revision’s claims
with their Lean hypotheses and conclusions. It includes a closer look at
[the quartic field construction](audits/statement-review.md#m46--the-quartic-scalar-field).

[evidence.tsv](../lean/evidence.tsv) records additional proofs for an ID.
Use `python3 checks/results.py --evidence P5` to see a model and its
application, or omit the ID to list all recorded evidence. The registry
checker resolves each name in its source file. With `--graph` it also
requires a compiled proof and checks that an application reaches the
registered declaration. A model supplies specified inputs. A restricted
case or an obstruction leaves the full question open. Absence of a row
means that no supporting proof is indexed here.

An M result uses only mathematical inputs. A P result uses at least one
physical law or constant. The map excludes every result referring to an
experimental condition, even through a helper or definition. See the
[map checks](../refactor-plan.md#proof-map) for how to reproduce this selection.

[General laws](../lean/physics/Axioms.lean) apply across the specified class of
systems. [Experimental conditions](../lean/physics/ExperimentalConditions.lean)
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

The [assumption check](../lean/checks/check_reduced_inputs.py) follows the proofs
of P31–P33 into the math library. It also checks the register routes,
the reductions in the [assumption guide](ASSUMPTIONS.md), and the six
groups of counterexamples for the 25 laws.

The graph check requires a compiled declaration for every U entry in
the registry. U18 specifies a
matched construction and a single refinement. The separate
[Wilson check](../lean/math/yang-mills/CheckMatched.lean) instantiates it with
the public definitions and proves the equivalence with the criterion
on the bundled model.

`--sources` traces types, constructor fields, definitions and proofs through
private helpers. It includes conditions proved in a conclusion.
`--conditions` lists only public theorems and lemmas with E references
in their argument types, in file and line order. It includes every field
in a required bundle. A smaller set of fields might suffice for the proof.

For example, [finite frame reconstruction](../lean/math/FrameReconstruction.lean)
constructs a mathematical model. The [laboratory theorem](../lean/physics/FiniteSources.lean)
identifies operations for a supplied family satisfying its stated conditions.
The [Schrödinger equation](../lean/math/SchrodingerPDE.lean) and
[Einstein equation](../lean/math/Curvature.lean) have mathematical formulations
with explicit hypotheses on the models.

The [finite measurement benchmarks](../lean/math/HolographyBenchmarks.lean)
cover the [singlet correction](../lean/math/SingletFourPoint.lean),
[scalar resolution](../lean/math/ScalarOptimum.lean), [three clock returns](../lean/math/ThreeReturnClock.lean),
[six-state geometry](../lean/math/SixStateGeometry.lean), [moment thresholds](../lean/math/DropletThreshold.lean),
[finite-height resolution](../lean/math/RadialResolution.lean), [moving clocks](../lean/math/JacobiAmbiguity.lean)
and [recovery of three constants](../lean/physics/ThreeConstantRecovery.lean).
The original Lean names are retained for compatibility with proof checks.
The [benchmark review](HolographyBenchmarks.md) compares all eight
results with earlier work and links to the stronger rank classification.

## Questions and separate builds

Of the [31 open questions](../todo.txt), U13, U16, U19, U30 and U31 use fixed
values in [physics/UnsolvedTargets.lean](../lean/physics/UnsolvedTargets.lean).
The other 26 statements and the shared definitions live in
[math/UnsolvedTargets.lean](../lean/math/UnsolvedTargets.lean). U24–U32
cover Yang–Mills theory, the AdS/CFT correspondence and gravitational
concentration. Lean checks each statement as a proposition. Constructing
the specified models and proving the claims remain open.

[U6](../lean/physics/KitaevStrict.lean) proves the bounds on supersymmetry
restoration for the Kitaev chain. The limiting ground energy per site
first vanishes strictly between $0.457$ and $1/2-\varepsilon$ with
$\varepsilon=10^{-6}$ and [vanishes on $[1/2-\varepsilon,1/2]$](../lean/physics/KitaevRestoration.lean#L532-L538).
Run `lake build physics.KitaevStrict` to check U6, including the integer
certificates. The [proof notes](KitaevLimit.md) describe the stronger
conjecture and an independent Python check.

Two mathematical projects have separate dependencies. The interval area
law uses the QICLean revision pinned in its own [manifest](../lean/math/area-law/lake-manifest.json).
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
