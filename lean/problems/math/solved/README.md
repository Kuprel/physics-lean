# Proofs of established mathematical results

The numbering records the order of completion in the mathematical proof
queue, including problems moved here as the queue changed. Each entry links the argument to the corresponding Lean
statements. The live [queue](../../../../todo.txt) contains outstanding work.

| Order | Problem | Lean results |
|---:|---|---|
| 1 | [Source coding](01-source-coding.md) | [Achievability and stochastic converse](../../../math/SourceCodingRate.lean), [strong converse](../../../math/PureSourceCoding.lean) |
| 2 | [The canonical representation and its generators](02-weyl-and-generators.md) | [Stone–von Neumann](../../../math/WeylScale.lean), [position and momentum](../../../math/CanonicalDomains.lean) |
| 3 | [Invariant pointer slots](03-pointer-slots.md) | [Invariance](../../../math/PurePointer.lean), [record support and weights](../../../math/PointerRecords.lean) |
| 4 | [Entropic uncertainty with memory](04-quantum-memory.md) | [Uncertainty and sharpness](../../../math/EntropicUncertainty.lean) |
| 5 | [Heat balance with correlations](05-heat-balance.md) | [Gibbs reference, identity and sharpness](../../../math/GibbsBalance.lean) |
| 6 | [Equality and recovery](06-petz.md) | [Petz criterion](../../../math/PetzChannel.lean), [recovery on B](../../../math/PetzMarkov.lean) |
| 7 | [Measurement and disturbance](07-measurement.md) | [Conditional states and orthogonality](../../../math/MeasurementDisturbance.lean), [Helstrom test](../../../math/PureHelstrom.lean), [dephasing](../../../math/PureDephasing.lean) |
| 8 | [Quantum gate synthesis](08-gate-synthesis.md) | [Controlled flips and rotations](../../../math/RegisterInteractions.lean), [exact and approximate synthesis](../../../math/RegisterSynthesis.lean) |
| 9 | [Sharp uncertainty on the line](09-uncertainty.md) | [Finite variances and equality](../../../math/LineGaussians.lean), [SI instance](../../../physics/LineUncertainty.lean) |
| 10a | [Scattering](10a-scattering.md) | [Wave operators](../../../math/ShortRangeScattering.lean), [stationary equation and uniform amplitude](../../../math/BornScattering.lean) |
| 10b | [Harmonic oscillator](10b-oscillator.md) | [Hermite basis](../../../math/HermiteBasis.lean), [self-adjoint closure](../../../math/OscillatorCore.lean), [Gaussian motion](../../../math/OscillatorPackets.lean), [SI instances](../../../physics/SchrodingerUnits.lean) |
| 11 | [Particle representations](11-spin.md) | [Casimir](../../../math/SpinCasimir.lean), [little-group action](../../../math/LittleGenerators.lean), [massive and massless orbits](../../../math/PauliShell.lean) |
| 12 | [Finite-mode displacement](12-displacement.md) | [Domain invariance](../../../math/BosonDomain.lean), [diagonalization](../../../math/BosonSource.lean), [coherent ground state](../../../math/BosonGround.lean) |
| 13 | [CHSH rigidity](13-chsh.md) | [Local factorization](../../../math/CHSHTensor.lean), [robust certification](../../../math/CHSHCertification.lean), [mixed states](../../../math/CHSHMixed.lean) |
| 14 | [Coherently controlled orders](14-orders.md) | [Interference and separate factors](../../../math/PureSwitch.lean), [branch statistics](../../../math/SwitchInstruments.lean) |
| 15 | [Continuous spin](15-continuous-spin.md) | [Rotation weights](../../../math/ContinuousTower.lean), [differential](../../../math/ContinuousDifferential.lean), [invariant on the light cone](../../../math/ContinuousCasimir.lean) |
| 16 | [Global AdS₃](16-ads.md) | [Global kernel](../../../math/AdSAction.lean), [Killing flows](../../../math/AdSIntegration.lean), [universal cover](../../../math/AdSUniversal.lean), [centre](../../../math/AdSCenter.lean) |
| 17 | [Random access codes](17-random-access.md) | [Entropy bound and square code](../../../math/PureRandomAccess.lean), [arbitrary finite decoders](../../../math/RandomAccessDecoders.lean) |
| 18 | [Thermal erasure](18-erasure.md) | [Finite swap trajectory](../../../math/ErasureChain.lean), [ordered limits](../../../math/ErasureLimits.lean), [arbitrary scale](../../../math/ErasureScale.lean) |
| 19 | [Entropy growth in an expanding test gas](../EntropyArrow.md) | [Dynamics](../../../math/GasDynamics.lean), [boundary law](../../../math/GasLaw.lean), [cell probabilities](../../../math/CountCells.lean), [entropy growth](../../../math/GasArrow.lean) |
| 20 | [Three-family threshold and mass ratios](20-families.md) | [Yukawa realizations](../../../math/YukawaRealization.lean), [quartets](../../../math/FamilyQuartets.lean), [threshold](../../../math/FamilyThreshold.lean), [two spectra](../../../math/FamilyRatios.lean) |
| 21 | [Majorana eigenfields and charge](21-majorana.md) | [Unitary congruence](../../../math/TakagiSimple.lean), [eigenfields](../../../math/MajoranaModes.lean), [Dirac and Majorana charge phases](../../../math/MajoranaCharge.lean) |
| 22a | [Flat vacuum and horizon radius](22a-vacuum.md) | [Connection](../../../math/FlatConnection.lean), [Einstein tensor](../../../math/FlatCurvature.lean), [observer horizon](../../../math/VacuumHorizon.lean) |
| 23a | [Unwrapped time and the visible boundary](23a-ads-chart.md) | [Universal cover](../../../math/AdSGlobalTime.lean), [coordinates](../../../math/AdSNullSection.lean), [diamond](../../../math/AdSVisible.lean), [metric](../../../math/AdSInducedMetric.lean) |
| 23b | [AdS Maxwell balance](23b-ads-maxwell.md) | [Induced smooth metric and covariant identities](../../../math/AdSMaxwell.lean) |
| 22b | [Event horizon criterion and acceleration](22b-event.md) | [Reachable interval](../../../math/HorizonCriterion.lean), [counterexample](../../../math/AcceleratingScale.lean) |
| 24 | [Rotating BTZ quotient](24-btz.md) | [Development](../../../math/BTZDevelopment.lean), [angular action](../../../math/BTZCylinder.lean), [signed radii](../../../math/BTZRadii.lean), [generator](../../../math/BTZGenerator.lean), [escape threshold](../../../math/BTZEscape.lean) |
| 22c | [Constant-pressure-ratio cosmology](22c-fluid.md) | [Power law](../../../math/FluidExpansion.lean), [particle horizon](../../../math/ParticleHorizon.lean), [thresholds and exponential branch](../../../math/FluidHorizons.lean) |
| 25 | [Periodic AdS₃ reconstruction](25-cylinder.md) | [Profiles](../../../math/AdSCylinderData.lean), [metric](../../../math/AdSCylinderMetric.lean), [Ward stress](../../../math/AdSCylinderStress.lean), [angular holonomy](../../../math/AdSCylinderHolonomy.lean), [charges](../../../math/AdSHolonomyCharges.lean) |
| 26a | [Smooth evolution for symmetric systems](26a-symmetric-evolution.md) | [Energy bound](../../../math/HyperbolicEstimate.lean), [compactness](../../../math/HyperbolicCompactness.lean), [existence](../../../math/HyperbolicExistence.lean) |
| 26b | [Local causal comparison](26b-local-cone.md) | [Flux](../../../math/HyperbolicFlux.lean), [normal cone](../../../math/HyperbolicCone.lean), [local solution and comparison](../../../math/HyperbolicChart.lean) |
| 26c | [Global Cauchy theorem](26c-cauchy-atlas.md) | [Shadows](../../../math/CauchySlab.lean), [comparison](../../../math/CauchyComparison.lean), [continuation](../../../math/CauchyGlobal.lean), [atlas](../../../math/CauchyAtlas.lean) |
| 26d | [Maxwell fluxes and Gauss laws](26d-maxwell-flux.md) | [Metric](../../../math/MaxwellOpticalMetric.lean), [symmetric reduction](../../../math/MaxwellSymmetricSystem.lean), [constraints](../../../math/CurvedGauss.lean) |
| 26e | [Maxwell tensors and gauge freedom](26e-tensor-fields.md) | [Proof](../../../math/MaxwellTensorLaws.lean) |
| 26f | [Coordinate changes for Maxwell fields](26f-coordinate-changes.md) | [Proof](../../../math/MaxwellNaturality.lean) |
| 26g | [Curved-spacetime Maxwell theorem](26g-curved-maxwell.md) | [Field strength](../../../math/MaxwellFieldStrength.lean), [global theorem](../../../math/CurvedSpacetimeMaxwell.lean) |
| 27 | [Strong CP in a rotor model](27-strong-cp.md) | [Hamiltonian flow](../../../math/ThetaRotor.lean), [matrix and vacuum tests](../../../checks/CheckStrongCP.lean) |
| 28a | [Maxwell characteristics, polarization and intensity](28a-optical-field.md) | [Field equations](../../../math/OpticalCorrection.lean), [optical laws](../../../math/OpticalNormalization.lean) |
| 28b | [Exact optical residuals](28b-residuals.md) | [Arbitrary order](../../../math/OpticalHierarchy.lean), [metric densities](../../../math/OpticalDensity.lean) |
| 28c | [Pointwise stability](28c-optical-stability.md) | [Proof](../../../math/HyperbolicResponse.lean) |
| 28d | [Local Maxwell comparison](28d-optical-comparison.md) | [Proof](../../../math/OpticalComparison.lean) |
| 28e | [Geometric optics before the first caustic](28e-optical-remainder.md) | [Proof](../../../math/MaxwellGeometricOptics.lean) |
| 29a | [Invariance of the solution set](29a-vacuum-shifts.md) | [Proof](../../../math/VacuumShifts.lean) |
| 29b | [Null dust and simultaneous regulator limits](29b-null-dust-vacuum.md) | [Proof](../../../math/NullDustVacuum.lean) |
| 30a | [The two tensor helicities](30a-tensor-helicity.md) | [Proof](../../../math/TensorHelicity.lean) |
| 30b | [The dispersion law and uniform bound](30b-dispersion-law.md) | [Proof](../../../math/DispersiveCutoffs.lean) |
| 30c | [All symmetric sectors and their energy operator](30c-symmetric-energy.md) | [Proof](../../../math/SymmetricEnergy.lean) |
| 30d | [Resolving each mode by packets](30d-tensor-packets.md) | [Proof](../../../math/TensorPackets.lean) |
| 30e | [A unitary spin-two model with uniform dispersion](30e-graviton-dispersion.md) | [Proof](../../../math/GravitonDispersion.lean) |

The [Lean check](../../../checks/CheckSolvedMath.lean) lists the principal
declarations in this order and prints their logical dependencies.
To reproduce that check from the `lean` directory, run

```sh
lake build $(awk '/^import math\./ {print $2}' checks/CheckSolvedMath.lean)
lake env lean checks/CheckSolvedMath.lean
```

The [target check](../../../checks/CheckSolvedTargets.lean) applies the
constructions to the original problem predicates. To check it, run

```sh
lake build $(awk '/^import / {print $2}' checks/CheckSolvedTargets.lean)
lake env lean checks/CheckSolvedTargets.lean
```

The [SI examples](../../../physics/SchrodingerUnits.lean) are checked
separately with `lake build physics.SchrodingerUnits`. The mathematical
theorems use a variable positive scale throughout.
