# Proof and map audit · 15 December 2026

## Original audit scope

For the Lean sources at `65fbc0c`, the [Lean audit](Audit.lean) covered 9,004
theorem declarations across 243 modules, including private and generated proofs.
The audit checked the first 234 modules together and the nine additions in two batches.
No project axiom was declared. The only logical axioms used were `propext`,
`Classical.choice` and `Quot.sound`. The public source index counts 5,027
named theorems and lemmas. Lean's larger count includes generated declarations.

A Lean proof establishes a conditional statement. It can be correct even when a
description silently drops a hypothesis or the hypotheses exclude the physical
example. The review compared the disputed statements, witnesses and counterexamples
with the [map](../index.html), [essay](../info/index.html) and earlier audit lists.
The tables distinguish new proof work from corrections to the stated scope.
The [physics queue](../todo.txt) retains stronger results that still need a proof.

## Findings and resolutions

| Area | Finding | Resolution and limits |
| --- | --- | --- |
| Finite reconstruction | The final family could refer to different tests or normalized states from the original labs. | [Reconstruction](FromAxioms/Reconstruction.lean) defines the observed family from the original cone, total and tests. `same_experiments` checks the identification. `quantum_theory` gives states, reversible gates and effects together at every positive finite size. [QuantumConsequences](FromAxioms/QuantumConsequences.lean) uses the operational reconstruction. |
| Laboratory assumptions | Independent inputs, conditional preparations and a condition on all candidate states could be conflated. | [Postselection](FromAxioms/Postselection.lean) distinguishes keeping an actual outcome from testing arbitrary candidates. [JointProducts](FromAxioms/JointProducts.lean) derives exact product preparations. A4 and A5 specify independent preparations and conditional states. A13 supplies idle extension separately. |
| Bit geometry and spheres | Counting alone does not give the full subspace rule. A number between zero and one need not correspond to an available test. Older comments still called the sphere result open. | The map identifies the finite shape, tomography, operational face rules, pure-state paths and availability of tests separately. [Laboratory.positive](FromAxioms/Laboratory.lean) applies A5 to the joint readings. [SphereRecovery](FromAxioms/SphereRecovery.lean) supplies the pole rotations in the required odd dimensions. [MatrixReconstruction](FromAxioms/MatrixReconstruction.lean) runs the full reconstruction on a single family, including the register and face hypotheses. |
| Dynamics and gates | A11 does not imply regularity in elapsed time. A generating Lie algebra and an exact gate sequence are different results. | The time law and continuity are separated. [Evolution](FromAxioms/Evolution.lean) states the matrix representative needed for projective evolution. [ContinuousLift](FromAxioms/ContinuousLift.lean) supplies it from continuous readings and the time-composition law. The map distinguishes general generator results, exact gate constructions, and the specific z-axis calculation in [Qubit](FromAxioms/Qubit.lean). |
| Measurement and entanglement | State update, a chosen basis and locality were easy to infer from probability statements alone. | The record model, projective faces, singlet bounds, local channels and unconditioned marginal probabilities are stated with their domains. Commutation on separate factors does not prove relativistic microcausality for fields. |
| Frames and particles | The order, clock calibration and possible boosts require precise hypotheses. The old one-axis calculation inserted energy and momentum by definition. | [SignalAccess](FromAxioms/SignalAccess.lean) derives the timelike order from either of two protocols. [RodCalibration](FromAxioms/RodCalibration.lean) derives reciprocal clock rates with a common transverse length standard. [FreeAction](FromAxioms/FreeAction.lean) obtains the charges by endpoint variation of the free proper-time action. [ParticleFrames](FromAxioms/ParticleFrames.lean) proves covariance and reaches the whole positive massive shell from rest using the full group. Signal availability, the standard and the action are physical inputs. |
| Massless polarizations | The old group argument assumed differentiability, a helicity state and trivial action of the shifts. | [FiniteHelicity](FromAxioms/FiniteHelicity.lean) derives all three for finite norm-preserving actions with continuous turns. Irreducibility gives a single integer helicity without mirrors, and either one parity state or a pair of opposite helicities with mirrors. [HelicityCover](FromAxioms/HelicityCover.lean) classifies finite irreducible polarizations on the double cover of the proper little group. [SpinLittle](FromAxioms/SpinLittle.lean) identifies that group with the actual spinor stabilizer. [SpinParticle.light_classification](FromAxioms/SpinParticle.lean) transfers the classification. |
| Frame lifts | The light-ray cover alone did not cover spacetime motions. | [SpinPoincare](FromAxioms/SpinPoincare.lean) proves that the projection is a two-sheeted covering map of topological groups, including translations. [SpinAccess](FromAxioms/SpinAccess.lean) connects the two lifts to calibrated event readings after a possible reflection, and proves the Wigner rotation has the orientation of the original frame change. |
| Massive spin | The ordinary rotation action did not realize half-integer spin. | [SpinPower](FromAxioms/SpinPower.lean) builds the symmetric powers with their inherited norms. [SpinWeights](FromAxioms/SpinWeights.lean) uses rotations about two axes to prove irreducibility in the finite spin space. [SpinParticle](FromAxioms/SpinParticle.lean) recovers all n+1 states at rest for spin n/2. |
| Wavefunctions | A representation on functions can preserve a formal integral even if the integral diverges. | [SpinWave](FromAxioms/SpinWave.lean) and [LightMeasure](FromAxioms/LightMeasure.lean) prove the group law, integral preservation and both directions of the integrability criterion for the two families. The massless case excludes zero momentum. [ParticleHilbert](FromAxioms/ParticleHilbert.lean) uses measurable frame choices to prove strong continuity. [SpinIrrep](FromAxioms/SpinIrrep.lean) and [ContinuousLabels](FromAxioms/ContinuousLabels.lean) prove irreducibility for the three constructed families. [ParticleSpectrum](FromAxioms/ParticleSpectrum.lean) checks the particle conditions. [LittleFiber](FromAxioms/LittleFiber.lean) recovers a strongly continuous unitary little-group action from an eligible particle. [LittleCyclic](FromAxioms/LittleCyclic.lean) proves irreducibility and recovers the particle by induction. [MassiveExhaustion](FromAxioms/MassiveExhaustion.lean) and [LightExhaustion](FromAxioms/LightExhaustion.lean) classify these actions without assuming finite dimension. [AllParticles.all_particles](FromAxioms/AllParticles.lean) proves the equivalence with a unique particle label under the stated continuity, irreducibility and translation spectrum hypotheses. |
| Soft factors | Requiring invariance for every assignment of momenta can force all couplings to vanish. Equality for two species alone does not establish universality. | The map uses fixed collisions and their frame orbits, with nonzero examples. [PhysicalInputs.universal_on_connected_species](FromAxioms/PhysicalInputs.lean) propagates equality over a connected graph of deflecting collisions. A nonzero coupling, the spin and the soft factor are physical inputs. |
| Field equations and signs | The kinetic convention, derivative ansatz and force normalization were understated. The range calculation used a derivative formula without the derivative in its conclusion. | [GravitySign](FromAxioms/GravitySign.lean) bounds the shear kinetic energy and excludes the zero coefficient using a positive source. The sign also uses conservation and reciprocity. [PhysicalLinks](FromAxioms/PhysicalLinks.lean) proves the derivative statement and connects the static exchange to Maxwell's equation. The Yukawa exponential governs the field multiplied by distance. |
| Charge and QED | The neutrino example gave the wrong atomic prediction. The static exchange, spinor and magnetic-moment descriptions could imply more than the calculations. | [Charges](FromAxioms/Charges.lean) and the interactive example agree. At up-quark charge 1 and electron charge −2 with the extra neutrino, hydrogen is neutral and deuterium has charge +1. The map identifies the tree and one-photon inputs, normalization, and the limits of the anomaly and coupling calculations. [DiracMoment](FromAxioms/DiracMoment.lean) proves the uniform-field coefficient g = 2 with the quadratic term. The loop correction remains a separate task. |
| Quantum fields | Finite lattices, polynomial states, operator domains and continuum time evolution were mixed together. | The map now gives the model and domain for each result, including the shifted static sources. The exchange arrow uses `Links.creation_rule_sign`. Covariant interacting fields and an operator continuum limit require more work. |
| Gravity | The old plan treated Einstein's equation as one open item. | [HeatEquation.einstein_from_horizons](FromAxioms/HeatEquation.lean) gives a single cosmological constant on a smooth four-dimensional chart under the local heat and area law, the screen geometry and stress conservation. Self-coupling and uniqueness require separate arguments. A proof of the area law cannot reuse a premise that already assumes it. |
| Thermal physics | Imaginary periodicity alone need not imply a general thermal state. Horizon time, surface gravity and factors of the speed of light needed an explicit link. | [PhysicalLinks](FromAxioms/PhysicalLinks.lean) includes the normalization at infinity and the temperature formula. The map separates the thermal reading, horizon correlator, finite Gibbs bath, KMS identities and geometric period calculation. |
| Area bounds and AdS | Information capacity needs a physical connection to area. A leading Cardy estimate or a restricted surface minimum could read as an unrestricted equality. | The two routes to H retain their crossing and capture conditions, including how the area enters. The map identifies the readout table, beam and slab examples, the allowed pairings, the metric ansatz and the counting input. [PhysicalInputs](FromAxioms/PhysicalInputs.lean) proves a finite-cutoff interval inequality and carries the counting error through the entropy comparison. |

## Current map

The [proof map](https://kuprel.github.io/physics-lean/) starts from
[26 numbered sources](../axioms.txt). The [Status page](https://kuprel.github.io/physics-lean/status/)
and [task list](../todo.txt) track remaining work. A proof arrow follows a
path in the proof term. A premise arrow matches a named input in a Lean
statement. Open problems have separate reading links.

The [combined check](CheckAssumptionReadings.lean) covers the last 22
experiment groups from the assumption list. Run it from the repository root.

```sh
(cd lean && lake lean CheckAssumptionReadings.lean)
```

The check requires the named results for every group and examines the logical
axioms used by their proofs and the other theorems in those modules. It permits
only `propext`, `Classical.choice` and `Quot.sound`. The [derivation table](ASSUMPTION_DERIVATIONS.md)
records the experimental inputs for each result. Emptying the assumption list
does not establish that all the experiments can be realized together.

For example, [the Schwarzschild construction](FromAxioms/BlackHoleReadings.lean)
uses the positive scalar packet readings, the local singularity measurement
and the half-turn comparison in A19. It constructs one state with the exterior
thermal law and the scaling limit at distinct real times. Existence of such
readings from the geometry alone is outside the result.

The map lists the source statement, Lean's elaborated type and the local
definitions named in its input types for the listed declarations. The index includes
section parameters that are absent from the individual source lines.
[The build check](../map/tools/check.js) rejects a theorem whose input types
reference a mapped assumption absent from its ancestry. It checks secondary
theorems as well as the selected one. A match records a use of the named
declaration. Mathematical parameters, domains and regularity conditions
remain part of the type. Deciding which conditions represent independent
physical assumptions requires reading the statement.

[CheckCitedLinks.lean](CheckCitedLinks.lean) follows the 13 original paths
for the three former citations. [CheckCitedNodes.lean](CheckCitedNodes.lean)
checks 105 dependencies and audits 529 theorems across 21 modules.
Later extensions include [PulseStatistics](FromAxioms/PulseStatistics.lean)
and [HistoryStatistics](FromAxioms/HistoryStatistics.lean). These use local
controls, binary no signalling and spectral data. The latter constructs
a state and translations from converging laboratory averages.
[LaboratoryCluster](FromAxioms/LaboratoryCluster.lean) constructs jointly
approximable states without requiring convergence if isometries span the
histories. [The paired-field experiment](FromAxioms/PairReadings.lean)
combines these results with the component scans, compact frequency windows
and two pulse calibrations to obtain the exchange law on that state.

[PolarizationRates](FromAxioms/PolarizationRates.lean) obtains the family
charges from two probes. [FrameDetector](FromAxioms/FrameDetector.lean)
uses frame independence of detector readings on realizable sources.
[PolarizationReadings](FromAxioms/PolarizationReadings.lean) compares the
total crossing current in two frames. The Fourier residue, a bound on the
pickup background and equality of one binary probability imply zero net
charge in the limit. A separate bound on the ordinary detector controls
interference. This follows for fixed geometry and a bounded common offset
from the signs and magnitudes of the individual cell transfers. At areas
6k+3 the usual family still has a finite residual in the first probe. An
offset of three times the area gives a counterexample to the unrestricted
claim. The proof uses neither a guessed convergence rate nor an exchange
of limits.
[IntensityAction](FromAxioms/IntensityAction.lean) combines the polarization
tests with the symmetry and convergence hypotheses to bound the error in
the leading action. [BrokenFamily](FromAxioms/BrokenFamily.lean) uses the
allowed Yukawa terms, a neutral Higgs vacuum and the input matrices to
derive charged fermion masses and the three-family mixing form. The model
does not determine numerical masses or the size of the CP phase.
[InvisibleMixing](FromAxioms/InvisibleMixing.lean) preserves the inclusive
tree-level Z width under unitary mixing when all light channels are counted.
The physical choice of which states are light remains an input.

[MassiveExpansion](FromAxioms/MassiveExpansion.lean) derives convergence
for finite stable quadratic fields with allowed sources and readouts. The
general series estimate retains convergence as an explicit hypothesis.
The finite gap alone gives no Planck-scale bound. [EulerDensity](FromAxioms/EulerDensity.lean)
identifies the four-dimensional Euler polynomial and derives a boundary variation.
[GravityBulk](FromAxioms/GravityBulk.lean) and [MetricDeterminant](FromAxioms/MetricDeterminant.lean)
give an explicit surface current for the first-order variation after a
field redefinition in four-dimensional vacuum gravity. This uses constant
coefficients and zero cosmological constant. Dropping the integrated
boundary contribution requires zero net flux. The collider estimate still
takes the mass scale and mixing bounds as inputs.

[AntiparticleMass](FromAxioms/AntiparticleMass.lean) derives equal masses for
massive scalars and spinors from a spacelike vacuum test. A single phase
law with an invariant vacuum and dual gives opposite charges in
[AntiparticleCharge](FromAxioms/AntiparticleCharge.lean).

[SpacetimePropagators](FromAxioms/SpacetimePropagators.lean) gives the
scalar, spinor and photon contact identities after the momentum integral.
[MaxwellCovariance](FromAxioms/MaxwellCovariance.lean) handles changes of
coordinates. [LocalInertial](FromAxioms/LocalInertial.lean) specifies the
first-order response and flat calibration. [CurvatureCoupling](FromAxioms/CurvatureCoupling.lean)
exhibits the ambiguity when additional curvature dependence is allowed.

[BrownYork](FromAxioms/BrownYork.lean) computes the regulated stress limit
in Bondi gauge. [BTZCount](FromAxioms/BTZCount.lean) bounds the error
in the Cardy count when both energies are large. The shared ground state,
summability and modular identity are premises of [ModularSpectrum](FromAxioms/ModularSpectrum.lean).

[TorusIndex](FromAxioms/TorusIndex.lean) computes the signed chiral index
from magnetic boundary conditions. [FluxPump](FromAxioms/FluxPump.lean)
derives the charge sums for identical minimal families from two flat probes
and constructs compatible electric fluxes for the resulting charges.

[PencilEnergy](FromAxioms/PencilEnergy.lean) gives the leading stress
flux and its remainder for a shrinking null pencil.
[BoostClausius](FromAxioms/BoostClausius.lean) uses the local balance of
heat and area entropy through quadratic order and conservation of stress
to obtain the field equation.

[MetricLightSheets](FromAxioms/MetricLightSheets.lean) extends the local
pencil along a specified null geodesic and controls the area and entropy
limits at the first caustic. [EinsteinSheet](FromAxioms/EinsteinSheet.lean)
applies the integrated bound using the resulting optical data. The matter
flux conditions and integrability remain hypotheses for general matter.
[RadiationSheet](FromAxioms/RadiationSheet.lean) derives the two flux
inequalities for slowly varying radiation with a suitable cut.
[RecordCrossing](FromAxioms/RecordCrossing.lean) derives the crossing
inequality for localized records in the causal past of the sheet from
local entropy balance with no outward leakage. A separate estimate retains
end and side fluxes. Existence of such a sheet at fixed area for every
readable record remains an open question.

[PalatiniDensity](FromAxioms/PalatiniDensity.lean) computes Wald entropy
from the gravitational Noether charge on a stationary bifurcation surface
with nonzero surface gravity. The Einstein action gives the quarter-area
formula. A scalar curvature squared term gives an additional integral.

[BekensteinMass](FromAxioms/BekensteinMass.lean) identifies the energy in
the width bound with the rest mass of an isolated body under the matched,
shear-free light-sheet conditions. The corrected bound keeps the side and
end fluxes and any excess focusing budget.

[ExternalFactorization](FromAxioms/ExternalFactorization.lean) derives external
poles in a finite scattering process. [MixedEmission](FromAxioms/MixedEmission.lean)
applies the calculation to scalar and Dirac particles. The assumptions on
the hard process and the wave still apply.

[WeakResponse](FromAxioms/WeakResponse.lean) derives the two-derivative
approximation with a fourth-order error bound from regularity, symmetry,
Lorentz covariance and conservation. [WeakGravity](FromAxioms/WeakGravity.lean)
uses the energy floor and spectrum coverage to select the Einstein ratio.
[PhysicalSpinTwo](FromAxioms/PhysicalSpinTwo.lean) proves coverage and
covariance for the joint spectrum of helicity and curvature packets.
[WeakFieldPackets](FromAxioms/WeakFieldPackets.lean) transfers the result
to the original response. [MetricResponse](FromAxioms/MetricResponse.lean)
checks regularity, coverage and the energy bound for the response obtained
from the joint variation of metric and connection with nonzero coupling.

[BisognanoWichmann](FromAxioms/BisognanoWichmann.lean) proves the KMS
condition at the Unruh temperature for every pair of observables in the
right wedge algebra. It starts with a cyclic scalar Weyl vacuum and the
specified spectrum. The finite Gibbs trace and the thermal interpretation
of a worldline correlator are separate calculations.

The [map](../index.html) and [status page](https://kuprel.github.io/physics-lean/status/)
use green only when a checked path reaches a mapped source and no branch
depends on an additional premise or an unchecked step. A dotted arrow
indicates that a local proof step does not continue the selected path.

[SourceReconstruction](FromAxioms/SourceReconstruction.lean) uses A11
for transitivity on all pure states of the bit and pair. The two clauses
of A12 give a [perfect readout](FromAxioms/SharpReadout.lean#L18) from A7
and A8 on a nontrivial measured bit. The
[noisy matrix laboratory](FromAxioms/UnsharpObstruction.lean#L143) meets
the former approximation requirement and fails the new discrimination
requirement. A [separate example](FromAxioms/BitTestLimits.lean#L193)
meets A12 while omitting the constant half test.
[FiniteSources](FromAxioms/FiniteSources.lean#L72) constructs the measured
experiment from the strengthened A1–A18. [Family equality](FromAxioms/FiniteLaboratories.lean#L139)
prevents enlargement of the test or control catalogue. The proof constructs
the [register readout](FromAxioms/FiniteRecords.lean#L128) by induction.
It assumes a closed action in centered measured coordinates, access to pair
devices in compatible coordinates and restriction on a twice-omitted face.
An implication from these clauses does not by itself exhibit a model of them.
[StateFromTests](FromAxioms/StateFromTests.lean) derives separation using
A4, A5, A7, A8 and A9 with a nonempty reference bit. The measurement and
face arguments use a calibrated family of experiments. The index retains
the shared face embedding and the fields of the device records when
reporting these dependencies.

[PhysicalConsequences](FromAxioms/PhysicalConsequences.lean) derives the
forward cone, existence of an energy floor and a distant screened signal.
It states the static-response condition, connectedness and collision
tests separately. An energy floor need not be attained. The observer
positivity test adds a choice of normalization.

The [theorem explorer](https://kuprel.github.io/physics-lean/#theorems) lists
the full index, including theorems outside the proof paths.

[Checking instructions](README.md) include the commands for the library, logical
audit, dependency index and per-theorem report. The historical findings were
reviewed by mathematical claim. Repository history did not reliably identify
which assistant wrote a given proof.

## Simplifications

The reconstruction now shares the original lab data. The universality argument
uses connectedness instead of demanding a collision between every pair of species.
The map and audit share the same dependency checks. Two further opportunities
are a common example beam for `AreaCapacity` and `Bekenstein` and a shared
finite-mode setup for the lattice Fock calculations. These are maintenance
opportunities and do not change the stated results.

[InertialWorldlines](FromAxioms/InertialWorldlines.lean) uses straight timelike
lines, a time orientation and reciprocal clocks, including in one spatial dimension.
[BoltzmannCurrent](FromAxioms/BoltzmannCurrent.lean) derives local entropy production.
[GasFreeFlight](FromAxioms/GasFreeFlight.lean) shows why this leaves the null derivative
unbounded. [GasLightSheet](FromAxioms/GasLightSheet.lean) uses separate gradient
and cut estimates. The general matter flux conditions remain open.

[PairFreezeOut](FromAxioms/PairFreezeOut.lean) proves the freeze-out equation
and a uniform error bound in a three-bin model with a prescribed thermal
bath. This completes the former particle-content task. The [driven current test](FromAxioms/LightReadings.lean)
now gives a free light mode in the two-vector model. The [minimal family scan](FromAxioms/FamilyReadings.lean)
of A19 determines the five multiplets up to permutation in the Weyl weight model.
Minimality excludes an inert pair of equal colour and charge. The two-colour
counterexample shows why that restriction matters. The [two-frame pickup tests](FromAxioms/TorusReadings.lean)
of A19 now imply both ordinary polarization limits and the four vanishing
charge sums for the measured family. The proof uses a positive number of
copies. It also supplies compatible fluxes, cell currents for a given meter
and measure invariance in every regulator background for copies of this
family. General regulated tests retain their own inputs.

The [charged species proof](FromAxioms/ChargeReadings.lean) uses the A19
scan alone to find a triplet whose two handedness readings agree for
each colour. At least one of the two triplets has charge magnitude at
least half a weak step. The proof keeps the charge unit arbitrary and
positive. The normalized rest spinor supplies the current. The static
Maxwell energy cross term is positive and the continuum one-photon
force points outward at nonzero separation for positive permittivity.
The polynomial Maxwell–Dirac example with nonzero field is massless.
The extra pickup tests identify the electron charge as minus one unit.
The scan alone allows a neutral paired colourless state.
