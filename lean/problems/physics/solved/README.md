# Established physics results

These notes record completed entries from the physics section of
[the queue](../../../../todo.txt) in the order they were checked.
Each note gives the argument, links
the Lean proof and identifies the physical model and its assumptions.
The [check file](../../../checks/CheckSolvedPhysics.lean) prints the
principal statements and their logical dependencies.

Run the following from the `lean` directory.

```sh
lake build $(awk '/^import / {print $2}' checks/CheckSolvedPhysics.lean)
lake env lean checks/CheckSolvedPhysics.lean
```

| Order | Problem | Principal Lean results |
|---:|---|---|
| 1 | [Redshift and distance duality](01-geodesic-motion.md) | [`DistanceDuality`](../../../math/DistanceDuality.lean) |
| 2 | [Coulomb energy and force for shrinking sources](02-one-photon-coulomb-law.md) | [`CoulombWork`](../../../math/CoulombWork.lean), [`CoulombCancellation`](../../../math/CoulombCancellation.lean) |
| 3 | [Lorentz force from point stress balance](03-lorentz-force.md) | [`PointStress`](../../../math/PointStress.lean) |
| 4 | [Spherical Gaussian probes and trapped spheres](04-gravitational-resolution-limit.md) | [`GaussianCollapse`](../../../math/GaussianCollapse.lean) |
| 5 | [Hawking–Page action and latent heat](05-hawking-page-transition.md) | [`BTZAction`](../../../math/BTZAction.lean) |
| 6 | [Wedge entropy and the size–energy bound](06-bekenstein-bound.md) | [`WedgeEntropy`](../../../math/WedgeEntropy.lean) |
| 7 | [Strain and quadrupole radiation](07-light-and-gravity-wave-speed.md) | [`QuadrupoleSource`](../../../math/QuadrupoleSource.lean), [`QuadrupoleRadiation`](../../../math/QuadrupoleRadiation.lean), [`QuadrupoleAverage`](../../../math/QuadrupoleAverage.lean), [`QuadrupolePower`](../../../math/QuadrupolePower.lean) |
| 8 | [KMS states and the switched Unruh detector](08-kms-boundary-condition.md) | [`KMSFinite`](../../../math/KMSFinite.lean), [`KMSPersistence`](../../../math/KMSPersistence.lean), [`DetectorModes`](../../../math/DetectorModes.lean), [`UnruhDetector`](../../../math/UnruhDetector.lean) |
| 9 | [A massless mode from a broken global symmetry](09-higgs-potential.md) | [`MixedSpectrum`](../../../math/MixedSpectrum.lean), [`GoldstoneCurrent`](../../../math/GoldstoneCurrent.lean), [`Goldstone`](../../../math/Goldstone.lean) |
| 10 | [CPT for Wightman fields and conjugate particle sectors](10-free-spin-statistics.md) | [`CPTJost`](../../../math/CPTJost.lean), [`CPTBoundary`](../../../math/CPTBoundary.lean), [`CPTAction`](../../../math/CPTAction.lean), [`CPTMass`](../../../math/CPTMass.lean), [`CPTCharge`](../../../math/CPTCharge.lean) |
| 11 | [The electron magnetic moment at one loop](11-electron-g-factor.md) | [`VertexContraction`](../../../math/VertexContraction.lean), [`VertexPauli`](../../../math/VertexPauli.lean), [`VertexParameters`](../../../math/VertexParameters.lean), [`SchwingerMoment`](../../../math/SchwingerMoment.lean) |
| 12 | [Two Virasoro algebras on the AdS₃ cylinder](12-brown-henneaux-central-charge.md) | [`CylinderModes`](../../../math/CylinderModes.lean), [`Virasoro`](../../../math/Virasoro.lean), [`AdSCharges`](../../../math/AdSCharges.lean) |
| 13 | [Two-flavour Gell-Mann–Oakes–Renner relation](13-colour-singlet-charges.md) | [`PionWard`](../../../math/PionWard.lean), [`PionMass`](../../../math/PionMass.lean) |
| 14 | [Quantum corrections in perturbative Einstein gravity](14-collider-gravity-bound.md) | [`GravityMatching`](../../../math/GravityMatching.lean), [`RiemannCounterterm`](../../../math/RiemannCounterterm.lean) |
| 15 | [Scattering states and Poincaré generators](15-particle-hilbert-spaces.md) | [`FilteredScattering`](../../../math/FilteredScattering.lean), [`PoincareGenerators`](../../../math/PoincareGenerators.lean) |
| 16 | [Free scalar modes and boundary data in AdS](16-ads-scalar-modes.md) | [`AdSLog`](../../../math/AdSLog.lean), [`AdSBoundaryModes`](../../../math/AdSBoundaryModes.lean), [`AdSStability`](../../../math/AdSStability.lean), [`AdSRobin`](../../../math/AdSRobin.lean) |
