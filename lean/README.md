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
lake build physics problems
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

[results.tsv](results.tsv) lists the three logical axioms (L), physical
axioms (A), independent numerical inputs (C) and open targets (U).
Run `python3 checks/results.py gravity` to search by topic or
`python3 checks/results.py C1` to locate an ID.

Physical axioms are predicates in [physics](physics/). A physical theorem
can take one as a hypothesis and still report only standard logical axioms
under `#print axioms`. Follow definitions, structure fields and proof terms
as well. [ProofIndex](checks/ProofIndex.lean) exports these references,
including private helpers. A reference can appear in the conclusion when
a theorem derives a physical condition.

For example, [finite frame reconstruction](math/FrameReconstruction.lean)
constructs a mathematical model. The [laboratory theorem](physics/FiniteSources.lean)
identifies operations for a supplied family satisfying its stated conditions.
The [Schrödinger equation](math/SchrodingerPDE.lean) and
[Einstein equation](math/Curvature.lean) have mathematical formulations
with explicit hypotheses on the models.

## Problems

[Mathematical](problems/math/UnsolvedTargets.lean) and
[physical](problems/physics/UnsolvedTargets.lean) targets state the
questions. A target declaration alone proves nothing.
The [OQM projects](problems/math/oqm/), [interval area law](problems/math/area-law/)
and [Yang–Mills checks](problems/math/yang-mills/) have separate build
instructions. Keep reusable arguments in the foundations.
