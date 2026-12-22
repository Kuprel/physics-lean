# Release checks

## 18 December 2026

The result codes on this page refer to the [18 December registry](https://github.com/Kuprel/physics-lean/blob/7cea47ee5065dabc222e1b3a134840171c72f625/lean/results.tsv).

The [manifest](../../lean/audits/2026-12-18.json) covers the foundation sources, registries
and checks committed alongside it. The [statement review](statement-review.md)
covers the remaining 87 registered statements and traces the quartic
scalar field construction in M46.

The build compared source and transitive import digests for 3,062 modules.
It reused 3,002 unchanged compiled modules and rebuilt 60 with
`autoImplicit` disabled. Both import lists are excluded from the module
count in the manifest. Lean checked 54,151 proofs including generated
declarations. All used only the three standard logical axioms.
The math audit, 26 individual Lean checks, the registered argument
check and both dependency checks passed. All 133 registered proof terms
use their explicit named arguments.

## Statement review

- The [supporting proofs](../../lean/evidence.tsv) distinguish an example from
  an application of the registered theorem. P5, P11 and P14 use the same
  matrix laboratory. M58 has compactly supported open-line examples for
  all regular external momenta, and for every nonzero mass one with a
  nonzero first-order self-energy. When p and p + q lie on opposite sides
  of the mass shell, both sides of its first-order identity are nonzero.
  Higher orders are empty. For every nonzero mass and spacelike transfer,
  some formal closed loop with one scalar vertex has a nonzero vertex
  correction. Its cutoff repeats along q. For nonzero q, a closed loop
  with a bounded cutoff has zero correction. A single electron line of
  nonzero mass with a continuous weight is a batch only if the weight
  vanishes on the mass shell, so Gaussian damping gives none.
  No limit removing the cutoff is proved.
- P17 and P26 have converses for the stated tests. For P19 the converse
  constructs a preparation model. M11 and M17 have separate generator
  results. The M17 converse concerns matrix semigroups.
- In the previous release, the argument check flagged four unused inputs
  to P24 and two to M53. M53 now selects the unrestricted static criterion.
  P24 uses the energy bounds to derive gauge invariance and the heavy
  longitudinal coefficient. The [two examples](../../lean/physics/FieldCalibration.lean)
  show the role of the lower bound.
- U2 now quantifies over a single finite four-register density matrix.
  The mixed case is open. The [target checks](../../lean/checks/CheckTargetSanity.lean)
  cover the nine closed predicates including U2.
- P30 specifies an example radius. Changing the radius changes the
  calculation. C4 records a central value for the gravitational constant.
  The interval proved at those inputs is not a measurement uncertainty.

The checks establish formal dependencies and detect unused explicit
arguments. They do not measure the strength of a protocol, establish a
model for every conditional theorem, or replace a subject expert's review
of definitions such as those used in M46.

## Reproduce a manifest

From the matching `lean/` directory with the pinned dependencies installed, run
`python3 -B checks/release.py` and compare `.lake/audit/release.json`
with the recorded manifest. The input digest covers the two top-level
foundation directories, the check programs, the toolchain, the Lake
configuration and both registries. The proof digest covers the sorted
mapping from full Lean theorem names to their logical axioms. A different
source digest identifies a different set of inputs even if the counts agree.
