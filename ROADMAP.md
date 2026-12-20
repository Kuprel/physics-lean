# Lean refactoring roadmap

Use two proof libraries. The same rule applies to definitions, open
questions, partial results and complete solutions.

- [lean/math](lean/math/) contains pure mathematics. Every dependency must
  use at most Lean’s three standard axioms. This includes all mathematical
  targets, even if the theorem is specific to one question.
- [lean/physics](lean/physics/) contains the physical applications, including
  their laws, experimental conditions and independent constants.
- [lean/checks](lean/checks/) contains the verification tools for both libraries.

Keep a target and its specialized arguments in the appropriate library.
Put its general lemmas in modules that other subjects can import without
importing the target. Link directly to Lean declarations and keep the
question list in [todo.txt](todo.txt).

## Refactoring progress

The counts refer to the [18 December 2026 proof revision](https://github.com/Kuprel/physics-lean/commit/af4d80ce8dc4c9eafd163fb09f42c505aba47472)
and exclude the two `All.lean` files unless indicated. The math library
contains 95.6% of the nonblank, noncomment lines. The 212 physics modules
contain 14,632 such lines. Each of their 1,056 public proofs refers to a
law, condition or constant, including indirect references. Some may still
contain arguments worth proving separately. See the [registry](lean/results.tsv)
for current identifiers.

The [subsequent proof revision](https://github.com/kuprel/physics-lean/commit/7cea47ee5065dabc222e1b3a134840171c72f625)
links the matrix model to P5, P11 and P14. Its [release audit](lean/audits/)
checked 54,151 proofs in 3,060 modules. The [statement review](lean/audits/statement-review.md)
covers the remaining 87 results and takes a closer look at the quartic scalar field. The table
below records the earlier published revision.

| Direction | Verified result | Follow-up |
|---|---|---|
| Physics → math | The math library reached 2,843 modules and 320,380 lines of code. General results include time evolution, quantum channels, broadcasting, tomography and finite-register locality. | Keep checking that no proof in math refers to a physical law, experimental condition or numerical input. All 25,426 public math proofs passed this check. The Lean audit covered 75,246 math declarations, including 52,275 proofs. |
| Physical applications | Calibration, static response and the [gravitational coupling application](lean/physics/GravitationalCoupling.lean) belong in physics. | Check for further arguments shared by distinct physical questions. |
| Mathematical applications | The first pass extracted 197 proofs from four OQM projects. Another 99 public results generalize arguments from the OQM project A43. A [norm condition](lean/math/SpectrumNorm.lean) and a [triple overlap bound](lean/math/TripleInequality.lean) rule out [ten proposed weight distributions](lean/math/MagicStateSpectra.lean) for U1. | Reuse general lemmas across targets. Keep the OQM repositories independent. |
| Axioms → pure math | Proved composition, inverse criteria, finite-clock regularity, the Hamiltonian construction, and calibration results under explicit mathematical conditions. | Derive the conditions on paired readings whenever a model specifies both experiments. |
| Axioms → other axioms | The normalized reconstruction derives five weighted conditions. Two detector contrasts follow from the underlying readings. Transport already implies agreement of every invariant sector label. | Remove redundant physical inputs and check the counterexamples to stronger conclusions. |
| Source nodes → pure math | General definitions, estimates and model constructions are in the math library. The standalone source collection is gone. | Keep the math audit and the check for indirect imports passing. |
| Source nodes → physical laws | [Axioms.lean](lean/physics/Axioms.lean) contains 25 general laws in [seven groups](lean/ASSUMPTIONS.md). | Check for implications between laws and keep the mathematical derivations separate. |
| Experimental conditions → proofs | [ExperimentalConditions.lean](lean/physics/ExperimentalConditions.lean) contains 254 numbered predicates. Two conditions about causal wave readings dropped out when spacelike commutation was proved directly. The [spectral support proof](lean/math/WindowSupport.lean) uses only windows with finite counts. One continuous stress field supplies the two opposed energy profiles. A separate shear check is needed only at a singular final cut. The argument report identifies 297 public proofs that take experimental conditions. Including references through definitions and proofs gives 357. | Reduce broad bundles of conditions at each application. |
| Source nodes → constants | Nine independent numerical inputs have C identifiers. Four derived quantities moved to the subject modules. | Derive combinations where they are used. |
| Verification | All 3,057 foundation modules compiled, including the two import lists. The combined audit checked 54,093 proofs including generated declarations. All 24 additional Lean checks passed. | Repeat after changes to the hypotheses. Check the independent projects against the new imports. |

The reconstruction distinguishes the bit from the pair. Composition follows
from the operations model. The bit inverse follows from its group action.
Recovering the pair inverse uses closure of the **pair** controls, spanning
states and separating tests. The alternative proof takes pair reversibility
directly. A mathematical reconstruction alone makes no claim that any given
laboratory satisfies its hypotheses.

The [finite reconstruction](lean/physics/NormalizedReconstruction.lean)
starts with normalized observations. It derives the five weighted laws.
The [register argument](lean/physics/FiniteRecords.lean) needs A2 on
an unbounded sequence of register sizes. With the other laws, a
[binary detector](lean/math/MeasurementMixtures.lean) and a preceding
unitary give every bounded effect at every positive size. In particular,
A2 then follows for each smaller system. Its validity on large registers
remains a physical input.

## Smaller hypotheses and counterexamples

The [assumption guide](lean/ASSUMPTIONS.md) records the current inputs
to P1, P4, P15, P18, P24, P26 and P31–P33 and their reusable mathematical results.
Six groups of local witnesses cover the 25 registered laws. The settings
vary by group. Independence in one model of all 25 remains open.

| Result | Mathematical reduction | Limit or converse |
|---|---|---|
| P31 | The [width of a binary joint cell](lean/math/ReferenceStates.lean) equals the least of the four marginal probabilities. | A [two-preparation example](lean/physics/StateFromTests.lean) with any mixed reference coordinate satisfies A9 and A11 but fails separation. |
| P32 | [Following the second port](lean/math/IdleRoutes.lean) characterizes all successful sequences of insertions. | The first append fixes the partner site. Later insertions can use either position. This necessity concerns the given two insertion operations. |
| P33 | [One face and a ray exchange](lean/math/TwoOmissions.lean) generate all unitary conjugations. After the first face is available, extending one smaller gate through the second chart is necessary and sufficient. | The gate is a square root of a pulled-back exchange. A single [face-preserving family](lean/math/ControlAscent.lean) can exclude that exchange. |

### Register controls

[Register controls](lean/physics/Axioms.lean) specify where an idle bit
can be placed. For two bits this permits either port to act. Repeated
insertion [routes an implemented pair control](lean/physics/IdlePlacement.lean)
to any partner of the first bit. The [comparison proof](lean/physics/IdleEquivalence.lean)
establishes the converse on a measured apparatus with pair transport.
[Examples](lean/physics/SlotExamples.lean) show why appending alone
does not guarantee routing.

The [matrix proof](lean/physics/RegisterAscent.lean) gives a separate
reduction. With the density matrices already fixed, A13 on a bit and
A18 for [two distinct omitted coordinates](lean/math/TwoOmissions.lean)
per dimension imply all unitary controls, including pair routing.
[One face](lean/math/ControlAscent.lean) can permit extension and
restriction while forbidding a swap. Appending at unbounded widths
excludes extra changes and gives finite-chain A19.

## Selected proofs after the refactor

The counts below include references through definitions and proofs. They
measure the named physical inputs in the indicated statement. A chart or
a calibrated family supplied as mathematical data can take additional
laws to construct.

| Result | Numbered inputs | What the proof starts with |
|---|---:|---|
| [P1 Register control](lean/physics/OperationalRegisters.lean) | 1 | A14 above two bits, pure product tests on the pair, compatible calibrated axes and a zero state. |
| [P2 Bit ball](lean/physics/BitBall.lean) | 7 | A weighted chart, its implemented controls, transport between pure preparations and the tests on the one-level faces. |
| [P3 Register identification](lean/physics/OperationalRegisters.lean) | 3 | A2, A3 and A14 with the calibrated gates on the original pair. |
| [P4 Pair controls](lean/physics/PairOmissions.lean) | 6 | A joint record and compatible coordinates. The proof compares the zero sets of three outcomes. |
| [P5 Finite quantum theory](lean/physics/NormalizedReconstruction.lean) | 19 | Normalized experiments and both idle positions. The measured pair action supplies the base for the induction. |
| [P6 Three dimensions](lean/physics/FiniteQubit.lean) | 12 | The weighted model and both idle placements on two bits only. |
| [P8 Bloch ball](lean/physics/FiniteQubit.lean) | 12 | The same two-bit assumptions as P6. |
| [P9 Pair trace rule](lean/physics/FiniteQubit.lean) | 14 | The two-bit inputs and the two transformation laws on an omitted face. |
| [P11 Schrödinger evolution](lean/physics/SchrodingerEvolution.lean) | 21 | The normalized reconstruction and A20 and A23 for the chosen clock. |
| [P12 Hilbert clock](lean/physics/HilbertClocks.lean) | 2 | A20 and A23 on a specified separable Hilbert space. [Qubit examples](lean/physics/ClockConditions.lean) separate these two clock laws. |
| [P31 State separation](lean/physics/StateFromTests.lean) | 1 | A11 and one common vector of deterministic reference readings. The [binary table](lean/math/ReferenceStates.lean) has just one possible joint cell for each pair of tests. |
| [P32 Pair routing](lean/physics/IdlePlacement.lean) | 1 | A14 at [one position per added bit](lean/math/IdleProducts.lean). A two-bit implementation and aligned partner coordinates up to the target suffice. |
| [P33 Unitary controls](lean/physics/RegisterAscent.lean) | 2 | On complex density matrices, A13 for one bit and A18 for two coordinate faces at each step. The [finite induction](lean/math/ControlAscent.lean) only needs dimensions up to the target. |

In the [two-bit proof](lean/physics/SourceReconstruction.lean),
`Measurements.comparePair` extends the calibration from product probes
to every correlated input. For specified bit coordinates and implemented
controls, `local_representation` uses both two-bit placements of A14 to recover the
unique reversible product action. A [connectedness argument](lean/physics/MeasuredBall.lean)
rules out dimension one before constructing the ball.

The [single chart per dimension](lean/physics/OperationalEntropy.lean)
is fixed before choosing an input or measurement. The mathematical
results include [optimal finite message decoding](lean/math/MessagePacking.lean),
[its asymptotic threshold](lean/math/MemoryRate.lean),
[the equality conditions for entropy inequalities](lean/math/EntropyTriangle.lean)
and the [least free energy at fixed populations](lean/math/Dephasing.lean).
The [binary CHSH optimum](lean/math/BinaryCHSH.lean) concerns one pair
with no postselection. [Bell violations](lean/math/BellInformation.lean)
give lower bounds on correlations, coherence and the free energy excess
in a product energy basis. The [thermal cutoff estimates](lean/math/ModeCutoff.lean)
also give a [finite test of horizon regularity](lean/math/HorizonCutoff.lean).

The [22 unsolved questions](todo.txt) retain their original numbers
U1–U5 and U7–U23. Green borders mark the proved [Kitaev chain
bounds](docs/KitaevLimit.md) at U6 and the eight results U24–U31.
The [mathematical targets](lean/math/UnsolvedTargets.lean) include U18,
the Yang–Mills mass gap. The separate
[Wilson check](lean/math/yang-mills/CheckMatched.lean) specializes U18
to the public definitions and proves the equivalent statement for a
matched model. The mass gap itself remains open.

The mathematical library includes [entropy growth in an expanding test
gas](lean/math/GasArrow.lean) and [dispersion in the free spin-two
model](lean/math/GravitonDispersion.lean). The [interval area
law](lean/math/area-law/) and [Yang–Mills](lean/math/yang-mills/) have
separate builds under the same library.

## Links inside the mathematical foundation

The [clock construction](lean/math/ClockHamiltonian.lean) and
[current algebra](lean/math/ModeCurrents.lean) give a common
[equation of motion](lean/math/ModeEvolution.lean) for bosons and fermions.
[Graph flux](lean/math/GraphFlux.lean) gives the electrostatic energy minimum.
[Gauge transport](lean/math/LatticeGauge.lean) gives the
[edge current](lean/math/LatticeQED.lean) and
[local conservation law](lean/math/LatticeBalance.lean). The
[charged sector](lean/math/DressedParticle.lean) has an
[exact reduction](lean/math/ElectricStrings.lean) and
[unitary evolution](lean/math/StringEvolution.lean) on a finite tree.
These results concern the specified mathematical models. Construction
of interacting continuum electrodynamics is a separate problem.

The same graph supports [thermal dissipation](lean/math/GraphThermodynamics.lean),
[classical mode frequencies](lean/math/NetworkModes.lean) and the
[free scalar excitation gap](lean/math/GraphQuanta.lean). A
[closed region](lean/math/IsolatedRegion.lean) has zero net flux and
zero charge rate. A circuit on that graph starting in the all-zero state
has zero min-entropy across the closed cut after postselection. The
[moving-cut estimate](lean/math/MovingCut.lean) applies to measured
separators and [Born averages](lean/math/BornEnsemble.lean).

In smooth spacetime, a [single action](lean/math/ElectromagneticVariation.lean)
gives the Maxwell equation, the stress contribution to Einstein's equation
and the force on matter. [Exact waves](lean/math/EinsteinMaxwell.lean)
satisfy [both variations](lean/math/RadiationAction.lean). Their
[transverse curvature](lean/math/WaveTides.lean) determines both
gravitational polarizations and the coupling times the electromagnetic
intensity.

For smooth compactly supported currents on flat spacetime, conservation
is necessary and sufficient for a [unique causal Maxwell field](lean/math/CausalMaxwell.lean).
The field gives the [four component laws](lean/math/MaxwellComponents.lean),
[charge and energy balance](lean/math/MaxwellBalance.lean) and
[momentum transfer](lean/math/MaxwellMomentum.lean). The
[Gauss constraints propagate](lean/math/MaxwellConstraints.lean)
from one time slice. The same [evolution operator](lean/math/DysonEvolution.lean)
used for time-dependent linear systems constructs the
[Jacobi fields](lean/math/JacobiEvolution.lean) for a continuous tidal matrix.

The [signed cone integral](lean/math/SignedCone.lean) solves the
[driven scalar wave equation](lean/math/DrivenWave.lean) for any smooth source.
Using it for three potentials gives a [global Maxwell solution](lean/math/MaxwellCauchy.lean)
for arbitrary smooth data in flat spacetime exactly when charge is conserved
and both Gauss constraints hold on the initial slice. Its [domain of
dependence](lean/math/MaxwellDomain.lean) is the intervening light cone.

The [stress tensor](lean/math/MaxwellTensor.lean) obeys the
[dominant energy condition](lean/math/MaxwellRainich.lean). For this field
the ten [slab conditions](lean/math/MaxwellSlab.lean) follow from Maxwell
evolution. The [sharp flux bound](lean/math/MaxwellLight.lean) gives the
exact equality criterion on the light ray.

For a smooth current on all of flat spacetime, [conservation](lean/math/GaugeConservation.lean)
is equivalent both to invariance of the action under compact gauge changes
and to existence of a stationary potential. The [variation](lean/math/MaxwellStationary.lean)
uses differences of actions, so the total action need not be finite.
The [component and spacetime equations](lean/math/MaxwellClosure.lean)
are equivalent. [Compatible initial fields](lean/math/StationaryMaxwell.lean)
determine one gauge class. In [Lorenz gauge](lean/math/LorenzCauchy.lean)
the ambiguity consists of gradients of free waves. Fixing the entire
potential on the initial slice [removes this ambiguity](lean/math/GaugeChoice.lean).

The [central light ray](lean/math/WaveAxis.lean) of an Einstein–Maxwell
wave carries a parallel frame. Its projected curvature supplies the tidal
matrix. For continuous symmetric tidal matrices of nonnegative trace,
an initially parallel beam [focuses](lean/math/JacobiRigidity.lean)
exactly when the future tidal field is nonzero somewhere.
The [Jacobi evolution](lean/math/JacobiPhase.lean) is canonical.
In a regular irreducible Weyl representation it admits a
[continuous unitary evolution](lean/math/WeylPropagator.lean)
with unique transition probabilities. The geometry remains classical.

The [quantized free Maxwell field](lean/math/PhotonLocality.lean) is a
pure construction. The [Fourier maps](lean/math/PhotonLaunch.lean) supply
both helicities and a nonzero, positive vacuum state. The weak
[Maxwell and wave equations](lean/math/PhotonEquations.lean) apply to
arbitrary spacetime Schwartz test matrices. The construction treats
the free field on flat spacetime.

The [light-cone chart](lean/math/PhotonChart.lean) has Jacobian 4π times
the energy. The [invariant integral](lean/math/PhotonIntegral.lean) and
[phase cancellation](lean/math/PhotonKernel.lean) give both two-point
pairings and [all ordered vacuum moments](lean/math/PhotonCovariance.lean)
in every frame. The [one-particle action](lean/math/PhotonReconstruction.lean)
fixes the orthogonal complement of the emitted modes. For this model the
binary interference comparison follows.

For [spacelike commutation](lean/math/PhotonExchange.lean), the
[regulated scalar kernel](lean/math/PhotonAxis.lean) is evaluated before
taking the limit. [Quadratic vanishing](lean/math/PhotonDecay.lean) controls
tests approaching the light cone and permits [removal of the cutoff](lean/math/PhotonScalar.lean).
Transferring two factors of momentum to derivatives of the tests exchanges
the chiral terms. No wave support or wave convergence measurement enters.

The [translation spectrum](lean/math/PhotonSpectrum.lean) starts with
lightlike, positive-energy photon amplitudes. [Ordered Wick contractions](lean/math/WickSpectrum.lean)
extend the bound to every word and the Hilbert completion. The
[Poincaré action](lean/math/PhotonContinuity.lean) is strongly continuous.
[Momentum projections](lean/math/PhotonPoincare.lean) transform with
the frame and the distribution of invariant mass is unchanged.

[Clustering](lean/math/PhotonCluster.lean) along any nonzero direction,
including a null ray, singles out the [vacuum line](lean/math/PhotonVacuumLine.lean).
For each timelike observer the [Hamiltonian spectrum](lean/math/PhotonHamiltonian.lean)
is exactly the nonnegative real axis. Only zero is an eigenvalue.
[Common resolvent estimates](lean/math/OperatorResolvent.lean) apply
both here and to the scalar theory with a gap.

[One field insertion and two](lean/math/PhotonPair.lean) have different
momentum support. Given any finite energy ceiling, one real test
covers the null boundary with a single insertion and the entire
future cone below the ceiling with two, after vacuum subtraction.
The single-photon squared mass is zero. The [two-photon law](lean/math/PhotonMasses.lean)
has no mass atoms. A [superposition](lean/math/PhotonPole.lean) retains
the weight at zero alongside a continuum reaching zero. Its
[vertical resolvent limit](lean/math/MassResponse.lean) detects the atom
without presupposing an isolated pole.

The [detector application](lean/physics/MaxwellReadings.lean) uses E104
and E105 to identify the emission and absorption maps. E106 also
identifies the test action, sufficient for vacuum unitaries. A20 is
used to compare the actual detector's transport of the polynomial field.

The [production test](lean/math/ProductionTest.lean) with freely chosen
gain is equivalent to a nonnegative entropy deficit. The
[quantum decoding bound](lean/math/QuantumDecoding.lean) accounts for
errors and the entropy within each message. When the entropy of the
basis measurement equals the assigned entropy of a region, it gives
an [area bound](lean/math/QuantumSheet.lean) and a
[slab bound](lean/math/QuantumSlab.lean) with momentum, shear, boundary
fluxes and entropy production. These links require the stated geometric
balances and optical inequalities.

[Clock interference](lean/math/ClockInterference.lean) reduces the time action
to stationarity of a two-time kernel and measurability of
[one scalar reading](lean/math/OrbitReading.lean). The proof supplies
strong continuity and a self-adjoint generator on a separable complex
Hilbert space. Its [physical application](lean/physics/HilbertClocks.lean)
uses A20 and A23. For photons the action on [test functions](lean/math/PhotonTests.lean)
is unique, with a [Fourier transformation law](lean/math/PhotonFourier.lean)
and a [square-integrable restriction](lean/math/PhotonShell.lean)
to the two massless modes.

[Quantum Pinsker](lean/math/QuantumPinsker.lean), the
[relative entropy identity](lean/math/MutualDivergence.lean) and
[Araki–Lieb](lean/math/Entanglement.lean) control the trace distance
from the product of the marginals by the square root of either
subsystem entropy. The [bound](lean/math/QuantumIsolation.lean)
survives joint processing and arbitrary finite measurements.

For [shrinking spheres](lean/math/QuantumCenter.lean) the Schwarzschild
tidal curvature diverges as the area goes to zero. **If** the mean
state entropy stays within the area budget, even one perfect binary
message eventually fails, and equiprobable messages become as hard to
decode as random guessing. The [quantum version](lean/math/InteriorCollapse.lean)
gives decoupling from an arbitrary reference. A [sweep](lean/math/HorizonChannel.lean)
gives sufficient conditions for the budget. With outward flux one must
account for the lost entropy separately. These theorems neither extend
the spacetime through the singularity nor establish a physical area law.

## Holography in finite quantum systems

An [isometric code](lean/math/HolographicCode.lean) recovers the logical
state on one boundary region exactly when its complement reveals no
information about the input. One [maximally entangled test](lean/math/HolographicReference.lean)
or [d + 1 relative entropy tests](lean/math/BoundaryRelativeEntropy.lean)
suffice for a d-dimensional input. [Wiring in a reference](lean/math/EntanglementWedge.lean)
extends these tests to operators on one logical subsystem.

For two complementary logical factors the following conditions are
equivalent, with all states allowed, including mixed and entangled ones.

* Both operator algebras can be [reconstructed](lean/math/BoundaryAlgebra.lean)
  on their respective boundary regions.
* Both [boundary entropies](lean/math/HolographicConverse.lean) equal
  the respective logical entropies plus the same affine correction.
* Both pairs of corresponding [relative entropies](lean/math/HolographicBalance.lean)
  agree for every pair of input states.

The [correction](lean/math/HolographicArea.lean) is forced to be constant
on this factor code. It is the entanglement entropy of any encoded product
basis vector. An error of at most ε nats for all states gives a
[trace distance bound](lean/math/ChannelRigidity.lean) of 2√ε between
outputs above the same logical marginal.

[Explicit codes](lean/math/HolographicEncoding.lean) realize any correction
s ≥ 0 with [exactly ⌈exp s⌉ extra levels per side](lean/math/BoundaryDimension.lean)
at minimum. Matching the correction to the geodesic length divided by
4G on a [regulated AdS interval](lean/math/BoundaryScaling.lean) gives the
power law (ℓ/ε)^(c/3) with a ratio tending to one. Each cutoff can have
its own code. This leaves the independent continuum theories and the
exact duality in U23 open.

## Thermal probes

For a finite isometry and a Gibbs reference at positive inverse temperature,
[one pure probe](lean/math/HolographicThermal.lean) detects exact recovery
for every such encoding precisely when the energies are distinct and the
probe occupies every energy level. An [undetected dephasing](lean/math/BoundaryProbe.lean)
shows why both conditions matter. The positive direction uses the
[fixed points of a quantum channel](lean/math/CyclicChannel.lean).

Two scalar relative entropy comparisons with a shared product reference
therefore certify both logical algebras. A different test works even with
degenerate energies. A thermal entropy defect δ bounds the trace distance
between the joint reference and lost output and the product of the reference
marginal with the lost thermal output by √(δ/(2 p_min)). Here p_min is
the smallest Gibbs weight. The estimate covers every mixed input and every
finite reference.

A [thermofield double](lean/math/Thermofield.lean) has two Gibbs marginals.
Its mirror operators reverse products and fix the joint density uniquely.
The same construction realizes the entropy correction β⟨E⟩ + log Z when
the pair is inserted across the cut.

## Exact dictionaries

The [U23 predicate](lean/math/UnsolvedTargets.lean) now uses
the [same exact matching condition](lean/math/VacuumDictionary.lean)
as the general theorem. For cyclic vacua, paired adjoints and strongly
continuous time evolution, scalar responses of ordered words at rational
times determine a unique intertwining unitary. Equality of source
functionals follows if each is a limit of the same prescribed linear
combinations of responses. Both limits must be proved.

With the time group law, [two time steps](lean/math/BoundaryDuality.lean)
of irrational ratio and their inverses suffice. In finite dimensions
it is enough to compare words shorter than the sum of the two dimensions.
This is a finite test for a finite alphabet. A finite rank parameter in
U23 does not by itself give finite-dimensional state spaces.

An [explicit pair of models](lean/math/FlatResponses.lean) on the complex
line agrees to every inverse power of the index, even for words varying
with the index, but admits no dictionary at any index.
[Analytic interpolation](lean/math/AsymptoticDictionary.lean) in the
inverse index through zero removes this obstruction. Constructing the
two independent theories and proving the comparison remain open.

For [positive tridiagonal ladders](lean/math/JacobiDynamics.lean) of
dimension \(d\), the first \(2d\) moments starting at zero and two sets
of \(d\) time readings suffice. The general [word length bound is
sharp](lean/math/JacobiResponses.lean). In another [pair of
ladders](lean/math/JacobiSeparation.lean), every scalar response differs
by at most \(4^{-n}\) but every isometry incurs error at least \(1/6\)
on one of two operators. With a [mean energy budget](lean/math/JacobiEnergy.lean)
the worst squared error for the identity identification is exactly
\((r-s)^2\min(1,B/n)\), even with a finite reference.

For unbounded fields, [the graph projection](lean/math/GraphDictionary.lean)
retains domain information. Agreement of vacuum correlations determines
[a unique unitary for the field closures](lean/math/FieldDictionary.lean).
The [generator graph](lean/math/HamiltonianDictionary.lean) determines
the time evolution. With compatible time translations and a common
convergent source prescription, one can compare [all correlation orders
on a dense test set](lean/math/WightmanDictionary.lean).
For Gaussian data the [ordered pairing series](lean/math/WickSeries.lean)
sums to an exponential. [Two pulse strengths](lean/math/GaussianDuality.lean)
per ordered pair of dense labels then suffice. These reductions do not
establish that the finite-rank interacting theories of U23 exist or have
identical correlations.

## Proof map

The [registry](lean/results.tsv) selects 128 M results, 64 P results
and nine solved questions (U6 and U24–U31) across 31 topics. Each review starts from
all public proofs in the indexed math library. The [ranking script](lean/checks/results.py)
counts how many other proofs and modules use each result and how many
earlier results it brings together. The final choice also weighs connections
to physics, relevance to open questions and overlap with other selections.
For example, [geometric optics](lean/math/MaxwellGeometricOptics.lean)
connects Maxwell’s equations to geodesics and the focusing of light rays.

The selection includes [Gisin’s theorem](lean/math/GisinTheorem.lean)
for pure states, [geometry from clock readings](lean/math/EventReconstruction.lean),
[BTZ entropy from mode counts](lean/math/ThermalEntropy.lean) and
[finite-rank holography](lean/math/FiniteHolography.lean). The last result
concerns a matrix oscillator. The full AdS/CFT question U23 remains open.
Proofs outside the selection stay in the [theorem explorer](https://kuprel.github.io/physics-lean/#theorems)
under their Lean names without a result code.

The M and P codes follow dependency order within each group. Use theorem
names for durable links because the numbers change with the selection.
Read M1–M128 from left to right within each row, starting at the top.
Each row pairs four mathematical results with two physical results.
P1–P64 cover individual consequences of physical laws and constants,
including [oscillator levels](lean/physics/SchrodingerUnits.lean) and
[the Bose occupation](lean/physics/ThermalReadout.lean).
Every selected prerequisite comes before its uses. For example, the
[entropy chain rule](lean/math/Fano.lean) at M56 feeds into Fano’s
inequality at M66. No M number is reserved for a particular proof.

[U6](lean/math/KitaevStrict.lean) asks for nontrivial bounds on the first
zero $a_*$ of the Kitaev chain’s limiting ground energy per site. Its two
incoming proof links are [M7 and M23](lean/math/ManyBitPauli.lean), the
adjoint rule for tensor products and the Pauli basis. The proof gives
$0.457<a_*<1/2-\varepsilon$ with $\varepsilon=10^{-6}$ and
[zero density on the entire final interval](lean/math/KitaevRestoration.lean#L617-L623)
$[1/2-\varepsilon,1/2]$. It requires no assumption of a single transition.

[U24](lean/math/SingletFourPoint.lean) gives the exact connected correction
to a singlet four-point function. [U25](lean/math/ScalarOptimum.lean)
gives the sharp error threshold and unique optimal separation for a scalar
return. [U26](lean/math/ThreeReturnClock.lean) recovers a clock from three
returns. [U27](lean/math/SixStateGeometry.lean) recovers the dimension and
distances from six states and exhibits an ambiguity for five.

[U28](lean/math/DropletThreshold.lean) locates the first failure of a
common positive moment fit at rank seven, or rank 26 with only two readings.
[U29](lean/math/RadialResolution.lean) bounds the error in the squared
ratio at finite height and identifies two regimes in which the observation
intervals must be disjoint or must overlap.

[U30](lean/math/JacobiAmbiguity.lean) gives upper and lower bounds of
the same order for density recovery from two moving clocks.

[U31](lean/math/ThreeConstantRecovery.lean) proves a uniform stability
bound for recovering three constants from two clocks at three events.

The eight proofs use the following mathematical results.

| Question | Proof dependency |
| --- | --- |
| U24 | [M111](lean/math/SingletFourPoint.lean) counts each balanced binary pattern four times among the 24 permutations. |
| U25 | [M113](lean/math/ScalarSeparation.lean) strictly orders scalar returns at interior points once they agree at the endpoint. |
| U26 and U27 | [M119](lean/math/ShellRigidity.lean) recovers the exponent and scaled distances from a return table. Its proof uses [M114](lean/math/FractionalGram.lean) on strict negative type. |
| U28 | [M30](lean/math/DropletMomentOrder.lean) orders the ratios of moments of a positive measure. |
| U29 | [M108](lean/math/RadialResolution.lean) bounds the quadratic error in a squared ratio. |
| U30 | [M104](lean/math/JacobiReading.lean) bounds the cubic remainder in a Jacobi clock reading. |
| U31 | [M117](lean/math/OrderedVolume.lean) bounds the reconstruction error for three linear measurements using a determinant lower bound. |

Only solved U nodes have arrows. Lean checks the statements of the other
22 questions. Their sidebars link to those statements.

There are 98 links between M results, 143 from M to P, 41 between P
results and ten from M to solved U nodes. For example, M76
gives the exact noisy singlet threshold and M64 controls trace distance
by relative entropy. Both enter P14, which relates an observed CHSH
violation to lower bounds on mutual information and coherence.
The graph traces compiled proofs through intermediate results to the
standard logical axioms, physical laws and independent constants. It
excludes any result with a direct or indirect experimental condition.
The full proof catalogue still includes conditional results.

After building the [Lean libraries](lean/README.md), run these commands
from the repository root. For a committed source tree, add
`--revision HEAD` to the index command to pin the source links.

```sh
node map/tools/registry.js
python3 -B map/tools/leanindex.py
node map/tools/check.js
node map/tools/routes.js
node map/tools/status.js
python3 -B tools/insert_checked.py
node --test map/tools/*.test.js
node map/tools/audit.js M56 M66 U6 U24 U25 U26 U27 U28 U29 U30 U31
```

To export the full graph, run
`node map/tools/proof-graph.js > lean/.lake/proof-graph.jsonl`.
Each line names a proof and lists the paths from its body to its immediate
prerequisites. The export includes private lemmas. Both graphs omit a direct
link when another route already reaches the same prerequisite. The original
Lean references remain available in the index.

The local Lean index is ignored by Git. Use `--check` with each of
`registry.js`, `check.js`, `routes.js`, `status.js` and `tools/insert_checked.py` to
verify the generated files without rewriting them. The mathematical
steps linked from P31–P33 must occur in the compiled proof bodies.
Theorem names open the checked source line on GitHub. The **Read here**
links open the [source viewer](https://kuprel.github.io/physics-lean/info/essay.html#fig-lean)
in the full essay. It loads one source file at a time and uses the
theorem index for declarations outside the essay and registry.

## Next mathematical work

| Order | Area | Question to resolve before choosing physical inputs |
|---:|---|---|
| 1 | Electromagnetism | Operator covariance, locality and the source-free identity are in [MaxwellOperators](lean/math/MaxwellOperators.lean). Extend the results to weaker field regularity where useful. |
| 2 | Relativity and optics | [Finite slabs](lean/math/FiniteSlab.lean) give the mass bound with an explicit shear correction. Relate focusing to quantum wave packets. |
| 3 | Quantum fields and electrodynamics | Derive propagation, symmetries and conservation directly from operators. Specify the domain and the role of any cutoff. |
| 4 | Statistical mechanics | Derive relaxation, equilibrium and energy estimates for the same dynamics. |
| 5 | Measurement and reconstruction | Prove implications between physical predicates. Separate model identities from claims about actual observations. |

## Shared mathematical arguments for the open questions

Look first for a proof applicable in several fields. Each row is a direction
for research. Establishing a criterion leaves the work of verifying its
hypotheses in the specified models.

| Order | Fields | Mathematical objective | Targets |
|---:|---|---|---|
| 1 | Statistical mechanics and gravity | Derive limiting energies from log partition functions with successive regulator limits. | U16, U20 |
| 2 | Spectral theory and quantum fields | Relate energy thresholds, Euclidean decay and spectral gaps. | U11, U18, U20 |
| 3 | Lattice gauge theory and scattering | Preserve positivity in continuum limits and bound errors in extracting masses and form factors. | U17–U20 |
| 4 | Critical phenomena and field theory | Detect non-Gaussian limits using connected four-point functions. | U13, U17, U23 |
| 5 | Relativity and scattering | Relate unitary symmetries, particle sectors and estimates for low-energy radiation. | U7, U14, U22 |
| 6 | Geometry and quantum information | Transfer area inequalities and bound the dimensions of reconstructible codes. | U4, U10, U21 |
| 7 | Error correction and horizons | Test distinguishability and recovery with a reference system and a common time evolution. | U8, U10, U21–U23 |
| 8 | Entropy and decoding | Use entropy inequalities and conditional distributions to bound information loss. | U2, U5, U8 |
| 9 | Entanglement and Bell tests | Reduce tensor-power questions to bounds on low-rank matrices and measurement tables. | U3, U9 |
| 10 | Stabilizers and coding theory | Express postselected Clifford amplitudes as signed weight sums. | U1, U5 |
| 11 | Many-body theory and statistical mechanics | Relate local operator identities to energy density, gaps and pairing. | U11, U12 |
| 12 | Matrix models and geometry | Determine when symmetry survives the order of limits. | U15, U16 |
| 13 | Quantum fields and holography | Test exact dictionaries with convergent higher correlations beyond Gaussian models. | U13, U17, U23 |

## Full roadmap

| Step | Work | Completion criterion |
|---:|---|---|
| 1 | Organize the foundation | Keep the two proof libraries and their checks under `lean/`. Configure the roots in Lake. |
| 2 | Place each target | Classify each statement and its proofs by their dependencies. Keep standalone OQM projects under `~/oqm/solved/` or `~/oqm/unsolved/` using the OQM codes. |
| 3 | Extract reusable mathematics | General theorems can be imported without importing an OQM project, a specific conjecture or a physics module. |
| 4 | Extract reusable physics | State the premises for each physical deduction. Share general results across applications in physics. |
| 5 | Split physics proofs | Factor out generic algebra, geometry, probability and analysis. Keep the proof that the physical data satisfy the mathematical hypotheses in physics. |
| 6 | Derive what can be proved about each axiom | Prove the mathematical part, identify any model conditions and retain only the physical claim that still needs an input. |
| 7 | Minimize the physical premises | For each active law in A1–A25, seek a derivation from the others or a countermodel satisfying the other laws on the same data. Identify the model class and record unresolved cases. |
| 8 | Extract mathematics from source nodes | Move independently defined mathematical objects and proven consequences into math. Check the entire dependency chain. |
| 9 | Derive experimental conditions | Use mathematical proofs or general laws for the actual experiment wherever possible. Replace duplicate conditions with theorems and update downstream proofs. |
| 10 | Isolate independent constants | Give each external numerical input a C number in [the registry](lean/results.tsv). Derive conversions, combinations and bounds elsewhere. Use variables for quantities that do not require a fixed input. |
| 11 | Revise the remaining axioms | Combine equivalent formulations, separate logically independent claims and number any genuinely new physical premises. State exactly what each experiment assumes. |
| 12 | Delete the old source collection | Keep the obsolete source collection and its imports out of the project. Track logical axioms, general laws, experimental conditions and independent constants separately. |
| 13 | Number laws and experiments | Order A and E separately by subject and dependency. Update declarations, references, documentation and checks together. Old numbers need not be preserved. |
| 14 | Connect fields through pure mathematics | Link quantum mechanics, field theory, electrodynamics, relativity, gravitation and statistical mechanics by sharing proofs of evolution, symmetry and conservation laws. Verify the links in math before using any physical predicate or numerical input. |
| 15 | Repeat the passes | Use new results to simplify earlier proofs. Compare the conclusions and assumptions before and after each replacement. |
| 16 | Verify the whole repository | Build both proof libraries and check the nested mathematical projects separately. Run the logical axiom and dependency checks, including private helpers and definitions. |
| 17 | Check identifiers | Register L1–L3, the final A, E and C sets and a single U series for open targets. Match open OQM targets to existing U entries before adding any. |
| 18 | Update navigation and documentation | Keep [the organization note](lean/ORGANIZATION.md), [Lean instructions](lean/README.md), [the registry](lean/results.tsv) and [the problem list](todo.txt) consistent with the sources. |
| 19 | Publish the verified work | Review the scoped diff, record checks and remaining limitations, then commit and push. Keep unrelated changes separate. |
| 20 | Review the proof map | Review M and P together after substantial changes. Prefer shared mathematical results and applications with explicit inputs. Exclude all experimental conditions and reserve U for open targets. Run the compiled dependency checks. Keep the overview below 1,000 selected results. |

## Using the roadmap

Apply [the placement rule](lean/ORGANIZATION.md) after each pass.
Run the [Lean checks](lean/README.md) before publishing. Use the Math Solved,
Physics Solved and Unsolved sections of [todo.txt](todo.txt).
Select the next foundational results by their use in other proofs, including
both solved lists. Coordinate changes to the map separately.
