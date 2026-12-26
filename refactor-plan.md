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
checked 54,151 proofs in 3,060 modules. The [statement review](docs/audits/statement-review.md)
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
| Source nodes → physical laws | [Axioms.lean](lean/physics/Axioms.lean) contains 25 general laws in [seven groups](docs/ASSUMPTIONS.md). | Check for implications between laws and keep the mathematical derivations separate. |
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
[binary detector](lean/physics/MeasurementMixtures.lean) and a preceding
unitary give every bounded effect at every positive size. In particular,
A2 then follows for each smaller system. Its validity on large registers
remains a physical input.

## Smaller hypotheses and counterexamples

The [assumption guide](docs/ASSUMPTIONS.md) records the current inputs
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
laws to construct. A law inside a laboratory record or in weighted form
is not counted. P1, P2, P4, P6, P8 and P9 also assume A1 and A9–A11 in
this way, and P3 and P32 also assume A1, A9 and A11.

| Result | Numbered inputs | What the proof starts with |
|---|---:|---|
| [P1 Register control](lean/physics/OperationalRegisters.lean) | 1 | A14 above two bits, pure product tests on the pair, compatible calibrated axes and a zero state. |
| [P2 Bit ball](lean/physics/BitBall.lean) | 7 | A weighted chart, its implemented controls, transport between pure preparations and the tests on the one-level faces. |
| [P3 Register identification](lean/physics/OperationalRegisters.lean) | 3 | A2, A3, A14 and mixing of tests, with the calibrated gates on the original pair. |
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

The [31 unsolved questions](todo.txt) are U1–U5 and U7–U32.
A green border marks the proved [Kitaev chain bounds](docs/KitaevLimit.md)
at U6, the only solved result in the Unsolved row.
The [mathematical targets](lean/math/UnsolvedTargets.lean) include U18,
the Yang–Mills mass gap. The separate
[Wilson check](lean/physics/yang-mills/CheckMatched.lean) specializes U18
to the public definitions and proves the equivalent statement for a
matched model. The mass gap itself remains open.
For SU(n) on the infinite lattice at fixed spacing and
$0\le\beta\le1/1152$, a [mass gap and an area law](docs/WilsonStrongCoupling.md)
are proved. That is strong coupling, the opposite end from the continuum limit.
At every $\beta>0$ the lattice mass is finite, with an explicit upper bound.
The bound grows with $\beta$, so it does not limit the continuum mass.
At every $\beta\ge0$ one step in time is a positive operator.
At every $\beta>0$ the gauge-invariant states have exactly one Hamiltonian.
As $\beta\to\infty$ the lattice mass [tends to zero](docs/WilsonStrongCoupling.md),
as a continuum limit needs. No rate is proved.

The physics library includes [entropy growth in an expanding test
gas](lean/physics/GasArrow.lean). The mathematical library includes [dispersion in the free spin-two
model](lean/math/GravitonDispersion.lean). The physics library also has an [area
law](lean/physics/IntervalAreaLaw.lean) for gapped spin chains. The
[Yang–Mills checks](lean/physics/yang-mills/) have a separate build.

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

For [one Gaussian initial state](docs/PacketGeometry.md), the Fourier
powers of its position density at two axial frequencies and one diagonal
frequency recover the exact wave metric in the given coordinates.
[Three frequencies are necessary](lean/math/WaveTomography.lean), and
the [global reconstruction](lean/math/WaveSampling.lean) requires a dense
set of observation times. On a general smooth four-dimensional chart,
the [initial acceleration of the packet width](lean/math/EinsteinPacketTest.lean)
gives the null Ricci contraction after correcting for free spreading. Nine null
directions per event and stress conservation then test Einstein's equation
up to a cosmological constant.

The [converse](docs/ProbabilityGeometry.md) starts with three transition
probability histories. Smooth positive definite width data with the
specified launch conditions give a [unique plane-wave metric](lean/math/ProbabilityPlane.lean)
in the fixed chart. A [trace condition](lean/math/ProbabilitySource.lean)
characterizes the Einstein–Maxwell subclass. For anti-de Sitter metrics,
[all null Jacobi transition tables](lean/math/NullPacketScale.lean) miss
the curvature radius. [One timelike history](lean/math/TimelikePacketScale.lean)
with a calibrated proper-time parameter recovers it.

[Time from transition probabilities](docs/RelationalTime.md) uses three
comparisons at each event with no input chronology. For a scalar Jacobi
probe, the [consistency test](lean/math/ProbabilityClockTest.lean) determines
elapsed time and the tidal coefficient on a regular branch. Two such
curves agreeing on time [recover the observed plane-wave metric](lean/math/UntimedPlane.lean)
with fixed, unmixed transverse axes. One nondegenerate timelike triple
fixes the [anti-de Sitter radius](lean/math/UntimedRadius.lean) even when
the cycle count is unknown. The probe normalization supplies the unit.

The [research roadmap](docs/RelationalRoadmap.md) tracks the extension to
[coupled transverse motion](docs/CoupledGeometry.md). Ten untimed comparisons
per event determine the affine parameter, the observed plane-wave metric
and [other quantum transitions](lean/math/CoupledPredictions.lean#L53)
on a regular branch. [Overlapping experiments](lean/math/ClockAtlas.lean#L87)
give one clock exactly when the measured differences around closed routes
sum to zero, assuming a connected cover and a chosen origin.
[Full coverage](lean/math/GlobalClock.lean#L123) fixes the global metric
in this chart. The [source ambiguity](lean/math/CoupledSource.lean#L42)
leaves the positive coupling free unless the intensity is calibrated.

[Event geometry](docs/EventGeometry.md) starts with paired preparations
and comparisons on a set of events. Local reading tests give charts,
dimension and a signed tangent metric when the consistency conditions
hold. A four-dimensional example has no single global chart. A time
orientation still requires extra information.

[Clocks and light](docs/ClocksLight.md) tests a three-axis clock on a
circular orbit. In the Schwarzschild model, 42 probabilities at a usable
endpoint predict elapsed proper time and the shadow's angular radius.
At a tidal ratio of one half, the orbiting and hovering radii are about
40.89° and 45°. The [interactive example](relational/ClocksLight.html)
shows how identical local data can give different optical predictions
when the assumed geometry deeper inside is changed.

The [orbit survey](docs/OrbitSurvey.md) first relates the time and radial
metric coefficients. Under dominant energy, [two distinct orbits](docs/TwoClockArea.md)
with equal area estimates force the Schwarzschild exterior in that class.
[Finite error bounds](docs/ClockForecast.md) give testable shadow angles.

With independent metric coefficients, [local quantum clocks](docs/ClocksOnly.md)
recover both functions on and outside the photon sphere given dense
coverage, regularity, dominant energy and finite mass. They predict
[light arrivals](docs/FlashClocks.md) at an omitted orbit. A
[hidden matter layer](docs/RadialGeometry.md#an-invisible-shell) leaves an
interval of possible inner areas.

With [one probe axis](docs/OneAxisSurvey.md), the first and fourth gaps
between arrivals can predict a greater than 391-fold contrast between
two later probability ratios. The [viewer](relational/OrbitSurvey.html#predict)
also shows the test with measurement error. A dense survey with complete
arrival records recovers both outer metric functions up to choice of
static time unit. With [three receivers](docs/TwelveProbabilities.md), twelve
probabilities can bound the middle radius and shadow angle. [The example](relational/OrbitSurvey.html#three)
gives 19.45–20.58 and 34.1°–36.5°, respectively. Under an additional
phase bound and radial monotonicity, [48 selected entries](docs/FiniteMetric.md)
can constrain both metric coefficients at the orbit to any target precision.
The choice of orbits and the required precision can vary with the target.
[The matter calculation](docs/FiniteMatter.md) bounds radial pressure and
a shell average while admitting unbounded density at an interior point.
[Crossing probes](docs/CrossingProbes.md) recover the local effective density
from untimed short-run limits at two velocities. The [entropy calculation](docs/OrbitEntropy.md)
relates a unitary exchange to Schwarzschild area from clock tables.
Agreement with a specified wave signal forces a leading coefficient of ¼.
Deriving the exchange from microscopic black hole physics remains open.

The [quantized free Maxwell field](lean/math/PhotonLocality.lean) is a
pure construction. The [Fourier maps](lean/math/PhotonLaunch.lean) supply
both helicities and a nonzero, positive vacuum state. The weak
[Maxwell and wave equations](lean/math/PhotonEquations.lean) apply to
arbitrary spacetime Schwartz test matrices. The construction treats
the free field on flat spacetime.

[Limits of photon packets](lean/math/PhotonLimits.lean) give a field on
the same finite-particle polynomial domain. For a complex test, keep the
square-integrable packets of both the test and its adjoint. Two
[vacuum readings](lean/math/PhotonLimits.lean#L87) of a test difference
determine the distance between the packet pairs. Every Cauchy family
has a unique limit. Frame covariance, the source-free identity for limits
of divergence tests and [all finite vacuum correlations](lean/math/PhotonLimits.lean#L109)
pass to these limits.

For [locality](lean/math/PhotonLimits.lean#L132), simultaneous norm limits
need only eventual spacelike separation of the paired tests. Independent
[weak limits](lean/math/PhotonLimits.lean#L156) suffice when each sufficiently
late test in the first family is spacelike separated from all sufficiently
late tests in the second. These statements assign no spacetime support to
an arbitrary pair of square-integrable packets.

There is also a sufficient [spacetime condition](lean/math/PhotonRestriction.lean#L152).
Take compactly supported components that are integrable with three
integrable derivatives along time lines. No spatial derivatives are
required. Both light-cone restrictions are square integrable. Every
shrinking bump family along a countably generated filter gives
[the same limit](lean/math/PhotonSmoothing.lean) for the packets and
all finite vacuum correlations. Spacelike separated compact supports
stay separated for independently small smoothing radii, so the limiting
fields commute on the polynomial domain. This includes
[measurable spatial cuts](lean/math/PhotonSharp.lean) and an explicit
half-space test with no continuous representative even up to null sets.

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

### U23 roadmap for AdS/CFT

[Combined roadmap for holography and relational clocks](docs/HolographyAndClocks.md)

**20 December 2026 · U23 remains open.** The [global AdS₅ scalar modes](docs/AdSCylinder.md)
match the relative two-point weights of the four-dimensional cylinder
at every radial and angular level. A [unitary on the scalar sectors](lean/math/CylinderDictionary.lean)
transports the vacuum, time evolution and bounded packet transitions.
Earlier Lean results concern
exact reconstruction from separated amplitudes, an oscillator
dictionary, reduced models of gravity and interaction tests. Stage 6
compares two excitations on a cyclic trace
with two waves traveling in opposite directions on a string.
[Scope, checks and next calculations](docs/U23Roadmap.md) give the
assumptions behind each result.

| Stage | Status | Concrete progress or next test |
|---|---|---|
| 1. Exact dictionary | Proved for oscillators | At every finite rank $N\ge 2$, a [unitary map](docs/FiniteHolography.md) matches states, time evolution and the specified probes. |
| 2. Classical geometry | Proved in the reduced model | The [circular hole](docs/ClassicalGiant.md) predicts the leading matrix signal. At half charge and order two its [far-field power error](docs/GiantCorrections.md) is $3/(4N)+o(1/N)$. |
| 3. Quantize the moving hole | **First correction explained** | **The leading power error fell from $3/(4N)$ to $1/(8N^2)$** in that same [half-charge test](lean/checks/CheckHoleMotion.lean). At maximal charge the [quantized hole](docs/HoleMotion.md) also recovers the first nonzero signal. |
| 4. Several heights and harmonics | Proved in the large-rank limit | Both [quantum calculations](lean/math/FluxProbeComparison.lean) give $32/6561$ at half charge, order two and height one. Their limiting powers [obey](lean/checks/CheckFluxSpacing.lean) $9I_3^2=8I_2I_4$. |
| 5. Finite-rank tests | **Proved for emission paths** | The matrix and [vacancy](docs/VacancyWords.md) agree on signed far-field sequences. At [finite height](docs/FiniteHeight.md), the matrix and quantum bulk give the same signal. For rank eight and charges six and eight, the cross-ratio for $[4]$ versus $[2,2]$ goes from $1$ far away to about $1.48009$ at height one in the separate numerical calculation. |
| 6. Coupling-dependent dynamics | **Fourth-order energies agree in the models** | The [BES phase](docs/BMNBES.md) recovers the string correction $-2gn^2/J$ and the cubic coefficient **336**. [Longer rings](docs/BMNFour.md) and [particle diagrams](docs/BMNDiagrams.md) independently select $\beta=4\zeta(3)$. On four letters a [finite-size correction](docs/BMNWrapping.md) of about $-130.599$ is essential at fourth order. |
| 7. Full AdS/CFT | **Open** | [Separated amplitudes](docs/EuclideanWord.md) determine a cyclic quantum system for bounded positive probes. When they converge as a regulator is removed, [every smooth source response converges](lean/math/SmoothedLimit.lean). Two regulated theories whose amplitudes approach each other [make the same smooth predictions](lean/math/SmoothedLimitAgree.lean). [Lattice gauge theory](lean/math/EuclideanWordLattice.lean) supplies such amplitudes at every spacing, and in two dimensions those of U(1) and SU(2) on a circle [converge as the spacing goes to zero](lean/math/EuclideanWordFlux.lean). For U(1) the Fourier series is an [exact dictionary](lean/math/EuclideanWordAbelian.lean) between Wilson's theory and the flux model, and [on any number of links](lean/math/EuclideanWordLinks.lean) the holonomy gives an isometric one. For SU(2) the [characters of the holonomy](lean/math/EuclideanWordSU2Links.lean) give the same dictionary, with the Bessel factors computed from Wilson's integral. In the continuum, a [sum over windings of the circle](lean/math/EuclideanWordWinding.lean) gives a second theory with the same tables. For SU(2) the continuum theory is also [a free fermion on the circle](lean/physics/EuclideanWordSU2Fermion.lean), whose propagator is the winding kernel minus its mirror image. For U(N) on a torus, Migdal's partition function [converges at large N](lean/math/EuclideanWordStrings.lean) to a sum over covering maps of the torus. That limit is the leading term of Gross and Taylor's string expansion. It equals [two free chiral bosons](lean/math/EuclideanWordBosons.lean) and a U(1) charge, and for SU(N) [only the strings remain](lean/math/EuclideanWordSUStrings.lean). The free energy [sums over connected worldsheets](lean/math/EuclideanWordConnected.lean). The [classification of connected covers](lean/math/EuclideanWordCovers.lean) gives the number of covers and the symmetry factor for each. At [higher genus](lean/math/EuclideanWordGenus.lean) each extra handle suppresses the nonconstant weights by at least a factor of $N^2$. For SU(N) the [first correction](lean/math/EuclideanWordGenusFirst.lean) is $2e^{-t/2}N^{2-2g}$ for $g\ge2$. The [two physical theories](todo.txt) must still supply matching data at every finite rank and coupling. |
| 8. Quantum matter and gravity | **Open** | Start with quantum rules alone and derive how spacetime bends and how that bending changes the next quantum measurement. [Prediction test](docs/QuantumGravity.md) |

Power means the squared magnitude of a normalized amplitude. The
stage 3 error is the matrix power minus the bulk prediction as
$N\to\infty$. [Centering the vacuum](docs/AffineCalibration.md)
accounts for the $1/(8N^2)$ term. [Occupied orbitals](docs/CellCalibration.md)
change the half-charge orders 4–6 prediction
[from $+1$ to $-3$](lean/checks/CheckDropletCell.lean), matching the
matrix. The nesting cutoff still affects individual powers.

At $N=k=4$ and $q=2$ the stage 3 power is
[at most $1/16$](lean/checks/CheckHoleMotion.lean) and the recalibrated
circular hole gives [at most $1/15$](lean/checks/CheckDropletAffine.lean).
The [vacancy prediction](lean/checks/CheckVacancyPrediction.lean) and
[matrix calculation](lean/checks/CheckFluxRank.lean) both give $10/123$.
The vacancy changes how the quantum states are constructed.
[No common normalization](lean/math/DropletCellGain.lean) fixes the
circular model at two distinct limiting charge fractions.
A [second test](docs/VacancyOrder.md) rules out **any** common positive
position measure at $N\ge26$ for charges five and six with monomial
states and one quadratic multiplier.

**A parallel black hole test.** The [particle count](docs/ThermalCircle.md)
and [gravity calculation](docs/BlackHole.md) agree on the leading
quarter-area coefficient for rotating BTZ and a particular charged
spherical solution in three space dimensions. In the latter model,
[three calibrated clocks](docs/ClockEntropy.md) determine the area and
predict a fourth probability. Counting compatible states still
gives $1/4$. For ordinary Schwarzschild the microscopic count is open.

In stage 6, $J$ counts background letters and $g=\lambda/J^2$.
The [particle calculation](lean/math/BMNTrace.lean) starts with local
swaps. The [string calculation](lean/math/BMNSphereExpansion.lean)
starts with a metric and constraints. At fixed positive mode number $n$,
the two-loop coefficient approaches $-n^4/4$ with leading error
$n^4(5/2+\pi^2n^2/6)/J^2$. Dropping a contact term would leave an
error of order $1/J$. This tests a planar weak coupling expansion.
It does not control the full energy at fixed coupling or finite rank.

[Pair scattering](docs/BMNModes.md) changes the basis comparison.
At fixed bandwidth, the first correction to the entire matrix agrees
after a rotation built using both matrices, giving a [probability
bound](lean/math/BMNDynamicsBorn.lean). The [derivative of the map](lean/math/BMNUnitaryTail.lean)
cannot be extended directly to all modes. For the projected string
Hamiltonian with a growing number $L$ of pairs, a level retains the
first energy correction [exactly when](docs/BMNCutoff.md) $L^2/J\to0$.
The [three schedules](lean/math/BMNCutoffExample.lean) at $g=n=1$
give $-2$, $-17/4$ and $+1/4$ for the coefficient of $1/J$.
Keeping $g$ fixed while diagonalizing the [entire two-loop ring](docs/BMNFull.md)
gives $-3/2$ in the same example. [No growing sharp cutoff](lean/math/BMNFullObstruction.lean)
on the projected string produces it. The high modes probe the limits
of these approximations.

The [two scattering rules](docs/BMNBethe.md) agree on both weak
coefficients at every allowed charge. At fixed $g>0$, the extra
string-motivated phase changes the first correction by
$-2gn^2(1-1/\sqrt{1+gn^2})^2$. Only the full phase in this family
[agrees with the projected string](lean/math/BMNBetheMatch.lean)
when $L^2/J\to0$.

At fixed charge, the [three-loop operator](docs/BMNThree.md) requires
the extra phase to have zero strength at this order. For four letters
the two nonzero predictions are $12t-48t^2+336t^3$ and
$12t-48t^2+264t^3$ through cubic order, with $t=\lambda/(16\pi^2)$.
At every allowed positive mode [no single constant](lean/checks/CheckBMNThree.lean)
between 0 and 1 passes both tests. The string limit holds $g$ fixed and takes
$\lambda$ to infinity.

The [coupling-dependent calculation](lean/checks/CheckBMNBES.lean)
starts from the double Fourier integral for the BES phase. At fixed
$J$ it agrees with both three-loop particle operators. At fixed $g>0$
it gives the string coefficient. When $J$ grows and $g$ tends to zero,
the [leading fraction of the discrepancy removed](docs/BMNBES.md)
runs strictly from zero to one with $\sqrt{\lambda}/(4\pi)$.

The [fourth-order test](docs/BMNFour.md) determines the required
coefficient in the particle operator at every length from five up.
On four letters the [sum over virtual charges](docs/BMNWrapping.md)
equals the difference between the cyclic particle calculation and
the asymptotic scattering prediction. [Twelve charges with a tail
bound](lean/physics/BMNWrapPrecision.lean) fix that difference within
$2\times10^{-13}$. Two [regulated particle diagrams](docs/BMNDiagrams.md)
give $\beta=4\zeta(3)$ without fitting any string energy. A
[dependency check](lean/checks/CheckBMNDiagram.lean) enforces
this separation. Deriving the whole phase from particle dynamics
remains open.

#### Quantum matter and gravity

Change the quantum state of the matter and keep the detector fixed.
Can we derive a change in curvature from the quantum dynamics, then
use that curvature to predict the probability of a detector click?
[Stage 8](docs/QuantumGravity.md) requires an independent calculation
of the same probability directly from the quantum rules. Keep the
detector reading out of the reconstruction and show that the predicted
change exceeds the error bound.

This goal can progress alongside U23. The [clock example](docs/ClockEntropy.md)
already predicts a fourth reading from three others. It still assumes
a family of spacetime geometries and a law for the clock.

#### Evidence for the reduced models

For every \(N\ge 2\) the [traceless matrix and relative fermion
oscillators](docs/OscillatorDictionary.md) realize the exact comparison
predicate on two separately constructed Hilbert spaces. The
[unitary](lean/math/OscillatorUnitary.lean) matches the vacua, the
[time groups and generators](lean/math/SingletDynamics.lean) and
[all closed trace fields](lean/math/TraceDomains.lean) with degrees
2 through \(N\). The connected ordered quadratic
[four-point value](lean/math/TraceMoments.lean) is \(16(N^2-1)\).
There are normalized functionals for every smooth compact time source
on the [bounded graph blocks](lean/math/TraceDuality.lean) and for
[direct driving of the unbounded quadratic pair](lean/math/TraceScattering.lean).
A single nonzero [resonant pulse](lean/math/TraceSurvival.lean) even
determines the rank from the vacuum survival probability.

These [specializations](lean/checks/CheckOscillatorDuality.lean) address
a model of the half-BPS sector. U23 still requires independent constructions
of the full type IIB and super Yang–Mills theories at matched couplings,
a dictionary beyond the oscillator sector and equality for the physical
source class.

There is a [large-rank vacuum calculation](docs/DropletDictionary.md)
for the same filled states. Moments of the fermionic transition density
recover all [trace readings](lean/math/HusimiBulk.lean). The finite
occupations have a gray region of positive area. Rescaling lengths by
\(\sqrt N\) gives a [unit disk limit with exact integrated error](lean/math/VacuumDisk.lean).
The [scalar and one-form equations](lean/math/LLMEquations.lean) hold
at every positive height. With the classical Lin–Lunin–Maldacena
metric prescription the [limiting line element](lean/math/VacuumGeometry.lean)
agrees along every differentiable interior path with the induced metric
of the unit \(\mathrm{AdS}_5\) time cover times \(S^5\). This argument
uses a specific metric prescription and a large-rank limit. Neither
supplies the missing finite-rank type IIB theory.

The [bounded quantum occupation](docs/QuantumDroplet.md) is reconstructed
from matrix traces and their Laplacian. Its [operator dictionary](lean/math/DropletDuality.lean)
identifies the outgoing states for every smooth compact spacetime source
on the upper half-space, with a calculated plane current on the matrix
side. [Vacuum products](lean/math/QuantumDroplet.lean) and the
[time-ordered response](lean/math/DropletResponse.lean) converge to those
of the classical disk field. These results concern one linear observable
of the two oscillators. Deriving their physical interpretation and
constructing additional independent observables remain open.

A [single real smooth source](docs/SourceRecovery.md) in any nonempty
open spacetime region distinguishes all positive ranks of these models
given the exact complex vacuum amplitude. With any fixed source, all
sufficiently large ranks give readings within any prescribed positive
tolerance. Operator readings dense in one [open spatial patch](lean/math/PatchCyclicity.lean)
and the vacuum already determine the unitary uniquely. These readings
are nonlocal averages on the plane.

For [cyclic systems with nonnegative energy](docs/SourceDictionary.md)
and norm-continuous bounded observables, agreement on weak real sources
in any open time interval determines the full time and operator dictionary.
The [proof](lean/math/SourceWords.lean) uses positive energy to recover
arbitrary operator order from time-ordered measurements. For the
[droplet kernel](lean/math/KernelDictionary.lean), one open spacetime
patch suffices. U23 still requires constructing the two physical systems
and proving the source comparison.

In the traceless oscillator, [projecting a trace away from products
of lower traces](docs/SingleTrace.md) gives a nonzero single-particle
state exactly for \(2\le p\le N\) among charges \(p\ge2\).
The [unitary image](lean/math/MatrixSingleParticle.lean) is an explicit
weighted sum of excited determinants. Its [two-point function in
time](lean/math/TraceTime.lean) has the finite-rank coefficient in
[Aprile et al., equation (60)](https://arxiv.org/abs/2007.09395).
At rank two the [raw quartic](lean/checks/CheckTraceExclusion.lean)
is nonzero and lies entirely in the space of products.

The [energy multiplicities](docs/TraceSpectrum.md) count partitions
into parts from 2 through \(N\). The boson tower with these modes
matches the vacuum, time evolution and [transitions among the vacuum
and single particles](lean/math/TowerDictionary.lean). Including all
integer modes from 2 upwards produces one extra state at \(N+1\) and
a [finite-time error](lean/math/TowerSeparation.lean) for every isometry.
The [giant-graviton expansion](lean/math/GiantExpansion.lean) of the
character holds coefficient by coefficient with a sharp first error
for each truncation. The physical interpretation of the signed terms
remains open here.

For the [quadratic trace](docs/QuadraticTower.md) the same unitary
matches the unbounded operators and the [driven vacuum states](lean/math/PairScattering.lean).
At charge \(p\) with \(k\) pairs the squared raising amplitude is
\(2(k+1)(N^2-1+2p-2k)\). [Linear creation](lean/math/LinearPairObstruction.lean)
already fails at the second step. Its relative error on number states
[tends to zero](lean/math/PairRateLimit.lean) exactly when
\(p/(N^2-1)\) does.

The [linearized scalar calculation](docs/ScalarModes.md) derives
one mode at every \(E=J=k\ge2\) in a separated family on
\(\mathrm{AdS}_5\times S^5\). Its free quantization has the same
[excess state](lean/math/ScalarTower.lean) at \(N+1\). Imposing a
one-particle cutoff gives a [transition dictionary](lean/math/ScalarDictionary.lean).
With the quadratic-action normalization, the [interior two-point
kernel](lean/math/ChiralTraceLimit.lean) is the large-rank limit of
rescaled packets of projected matrix traces. The starting scalar
equations and the kinetic coefficient are physical inputs.

For [vacuum-to-packet transitions](docs/PacketSources.md), the
finite-rank dictionary matches every smooth compact current on the
interior chart. [Outgoing states](lean/math/PacketLimit.lean) converge
in norm to the uncut scalar experiment at large rank. A [single weak
real current](lean/math/PacketRank.lean) in any open patch separates
all ranks and the limit when the complex amplitudes are read exactly.

The [spherical D3 probe](docs/SphericalGiant.md) has \(E=J=Nr^2\)
on its expanded circular branch. Projective quantization gives
[one wave per charge](lean/math/D3Harmonics.lean) from zero through
\(N\). The [quantum expectation](lean/math/D3Coherent.lean) of the
charge in an evaluation state equals the classical moment map.
[Requiring both scalar and brane spectra](lean/math/D3Bridge.lean)
keeps exactly \(2,\ldots,N\). Whether the full theory implements
that joint test remains open.

For [symmetric parallel branes](docs/SymmetricGiants.md) the
[vacuum and time comparison](lean/math/D3Rigidity.lean) forces
precisely \(2,\ldots,N\) among selections acting separately on
each brane. The slot regulator is [exact below energy
\(2(m+1)\)](lean/math/D3Stability.lean) for \(m\) slots.
[Elementary transitions](lean/math/D3Dictionary.lean) match for
every smooth compact time source. The comparison leaves room for
constraints mixing occupation patterns and for different microscopic
operators.

The [signed brane dictionary](docs/BraneFields.md) couples
occupation patterns. Only the vacuum survives the center test
as an [individual determinant](lean/math/D3ClosedTest.lean).
An explicit [orthogonal projection](lean/math/D3Projector.lean)
implements matrix trace subtraction. Signed jumps give a
[unique implementing unitary](lean/math/D3Fields.lean) for all
closed trace fields. Deriving these bulk rules from the interacting
theory remains open.

A [projected spherical giant](docs/SingleGiant.md) gives a principal-minor
sum of the traceless matrix. Its [line](lean/math/D3Coincidence.lean)
coincides with the single-particle trace line only at charges two and
three. If \(k\to\infty\) with \(k/N\to a\), their
[squared overlap](lean/math/D3Alignment.lean) tends to \(a e^{1-a}\).

A [light trace between two projected giants](docs/GiantEmission.md)
has an exact finite-rank three-point coefficient. At fixed trace
charge \(q\) and \(k\to\infty\) with \(k/N\to a\), its limit is
\((-1)^{q-1}\sqrt{(1-a)^q/q}\). The [rotating scalar profile](lean/math/D3ProbeLimit.lean)
gives the same dependence on the orbit radius. Deriving the
interaction from the bulk action is a separate step.

[Horizontal derivatives of the interior droplet](docs/BulkMultipoles.md)
give bounded measurements at each positive height. In the far field
they [recover creation and annihilation in norm](lean/math/DropletStrong.lean)
on every polynomial state. The [giant transition](lean/math/D3Scan.lean)
then gives the finite-rank matrix three-point coefficient directly.

[Finite-rank scalar reconstruction](docs/FiniteHolography.md)
gives the unique oscillator unitary, the full domains of the closed
trace fields and all compact time drives of the bounded graph probes.
The [connected four-point signal](lean/math/InteriorCorrelations.lean)
distinguishes every rank. The particle construction supplies the
scalar field. Deriving it from independent gravity dynamics remains open.

[At two fixed heights](docs/FixedHeight.md) the projected giant
transition determines its limiting charge fraction below maximal
charge. At half charge and order two, the magnitude ratio between
heights 1 and 2 [tends to 81/256](lean/checks/CheckFixedHeight.lean).
The theorem includes finite-rank bounds for the two approximations.

[A classical circular hole](docs/ClassicalGiant.md) with one flux
quantum gives the same ratio as a weighted trace calculation at all
positive heights for \(0<a<1\). [At half charge and order two](lean/checks/CheckFluxGiant.lean)
the ratio from height 1 to height 3 is \((19/27)^4\). The stationary
probe shares this charge and fixes its wrapped radius.

[Quantizing a circular boundary wave](docs/DropletEdge.md) fixes the
light-state norm from the reduced symplectic form. The calibrated
classical and matrix intensities agree at large rank. At half
charge, order two and height one both [tend to 32/6561](lean/checks/CheckDropletEdge.lean).

[The first finite-rank difference](docs/GiantCorrections.md) in
far-field squared magnitude is \((q+1)(1-a)^{q-1}/(2N)\) for a
positive limiting charge fraction \(a<1\). At maximal charge the
classical moment vanishes, while the [rank-four matrix example](lean/checks/CheckFluxRank.lean)
has squared magnitude \(10/123\) at order two.

[Quantizing the hole position](docs/HoleMotion.md) recovers the
first correction and the magnified maximal-charge limit. At half
charge and order two the remaining power difference has coefficient
\(1/8\) at order \(1/N^2\). The [rank-four test](lean/checks/CheckHoleMotion.lean)
gives a positive bulk power at most \(1/16\), below \(10/123\).

[Quantizing the missing orbital](docs/Vacancy.md) retains the
geometric moment polynomial and changes the space of states. The
vacancy and the matrix agree at [two charges with one probe](lean/checks/CheckVacancyComparison.lean)
and at all allowed ranks, charges and orders for this family.
The value zero at residual charge one records an absent state.
The [direct calculation with matrix entries](lean/math/MinorWords.lean)
extends the comparison to products of traces. The
[finite-height theorem](lean/math/HeightForecast.lean) uses the full
intermediate state in the quantum bulk. For one emission of order
$a+b$ and two of orders $a,b\ge2$, and distinct admissible charges,
the determinant vanishes at infinity and is nonzero at every
sufficiently large finite height. The first correction to the power
ratio [identifies the charge difference](lean/math/HeightInference.lean).
Deriving the orbital and center rules from gravity remains open.

## Proof map

The [registry](lean/results.tsv) selects 128 M results, 64 P results
and the proved Kitaev bounds (U6) across 29 topics. Each review starts from
all public proofs in the indexed math library. The [ranking script](lean/checks/results.py)
counts how many other proofs and modules use each result and how many
earlier results it brings together. The final choice also weighs connections
to physics, relevance to open questions and overlap with other selections.
For example, [geometric optics](lean/math/MaxwellGeometricOptics.lean)
connects Maxwell’s equations to geodesics and the focusing of light rays.

The selection includes [Gisin’s theorem](lean/math/GisinTheorem.lean)
for pure states, [geometry from clock readings](docs/RelationalRoadmap.md),
[BTZ entropy from mode counts](lean/math/ThermalEntropy.lean) and
[finite-rank holography](docs/FiniteHolography.md). The last result
concerns a matrix oscillator. The full AdS/CFT question U23 remains open.
Proofs outside the selection stay in the [theorem explorer](https://kuprel.github.io/quantum/#theorems)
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

[U6](lean/physics/KitaevStrict.lean) asks for nontrivial bounds on the first
zero $a_*$ of the Kitaev chain’s limiting ground energy per site. Its two
incoming proof links are [M7 and M23](lean/math/ManyBitPauli.lean), the
adjoint rule for tensor products and the Pauli basis. The proof gives
$0.457<a_*<1/2-\varepsilon$ with $\varepsilon=10^{-6}$ and
[zero density on the entire final interval](lean/physics/KitaevRestoration.lean#L532-L538)
$[1/2-\varepsilon,1/2]$. It requires no assumption of a single transition.
Whether there is one, between $0.46$ and $0.47$, [remains open](lean/math/KitaevBound.lean#L56-L62).

The [finite measurement benchmarks](lean/math/HolographyBenchmarks.lean)
are part of the mathematics library. All eight proofs remain in the
catalogue. At M104, [two clocks](lean/physics/ThreeConstantRecovery.lean)
recover matter coupling, the vacuum term and curvature with a uniform
error bound even when the two fits use different event times.
The [rigidity theorem](lean/math/ShellRigidity.lean) at M119 supports
both the three-return and six-state results. It uses the
[strict negative type theorem](lean/math/FractionalGram.lean) at M114.

The [new statements](lean/math/UnsolvedTargets.lean) U24–U29 concern
localization of odd wall correlations, the infinite-volume limit, the
lightest scalar glueball, the confining force, large-rank expansions
and decoupling of heavy matter. [U30–U31](lean/physics/UnsolvedTargets.lean) and U32 ask about the lowest unprotected
scalar dimension, the count of exact black-hole states and near-trapping
in five-dimensional AdS. Lean checks that all 31 open problems are well
formed. Twelve (U1–U3, U5, U8, U9, U11–U13, U15, U22 and U32) are complete
propositions. The other nineteen are conditions on data that a solution
must construct first. The sidebars of all 31 give the formulas and link to the declarations.
Only U6 has proof arrows in this row. Model witnesses show that the U27
and U30 predicates are not vacuous: a
[free Gaussian string](docs/WilsonLoopPositivity.md#a-free-string-meets-the-target)
has force σ + π/(12R²) with U27's order of limits, and the
[lattice theta function](docs/MinimalTheta.md) is smallest at the
hexagonal point. Neither touches the gauge theories the targets name.
For U32 an [exact analytic solution](docs/AdSAnalyticSolution.md) other
than empty anti-de Sitter space proves the statement for ε ≥ 1 and
reduces it to 0 < ε < 1, the instability question, which stays open.

There are 113 links between M results, 143 from M to P, 41 between P
results and two from M to U6. For example, M76
gives the exact noisy singlet threshold and M64 controls trace distance
by relative entropy. Both enter P14, which relates an observed CHSH
violation to lower bounds on mutual information and coherence.
The graph traces compiled proofs through intermediate results to the
standard logical axioms, physical laws and independent constants. It
excludes any result that refers to an experimental condition by name,
directly or indirectly. P58, P63 and P64 spell out such conditions in
their statements.
The full proof catalogue still includes conditional results.

After building the [Lean libraries](docs/README.md), run these commands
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
node map/tools/audit.js M56 M66 M104 M117 M119 U6
```

The second command builds the whole library, which can take most of a day.
After a change to a few Lean files, use this command instead:

```sh
python3 -B map/tools/reindex.py --revision HEAD
```

It starts from the current index and usually takes minutes. It compiles only
the changed files, the files that import them and everything these import.
The compiled files of Mathlib must be in `LEAN_PATH`. Add `--plan` to see the
number of files first. A new worktree has no index of its own, so pass one
from another checkout with `--index`. `--reuse SOURCES OBJECTS` copies compiled
files from a finished build. The total that includes generated proofs can be
slightly off until the next full build. A change to the audits, the toolchain
or Mathlib always needs the full build.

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
links open the [source viewer](https://kuprel.github.io/quantum/info/essay.html#fig-lean)
in the full essay. It loads one source file at a time and uses the
theorem index for declarations outside the essay and registry.

## Next mathematical work

| Order | Area | Question to resolve before choosing physical inputs |
|---:|---|---|
| 1 | Electromagnetism | [Time derivatives alone](lean/math/PhotonRestriction.lean) suffice for [local fields with sharp spatial cuts](lean/math/PhotonSharp.lean). Find the weakest time regularity compatible with arbitrary measurable spatial cuts. |
| 2 | Relativity and optics | [Finite slabs](lean/math/FiniteSlab.lean) give the mass bound with an explicit shear correction. Bound the error in [tidal recovery](lean/math/JacobiCovariance.lean) from noisy packet data under explicit regularity assumptions, including at a [classical focus](lean/math/PacketFocus.lean). |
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
| 13 | Quantum fields and holography | Follow the [U23 roadmap](#u23-roadmap-for-adscft) from the [finite-height comparison](docs/FiniteHeight.md) through [pair dynamics](docs/BMNModes.md) and the [two limits of the dressing phase](docs/BMNBES.md) to the [four-loop test](docs/BMNFour.md), [finite-size correction](docs/BMNWrapping.md) and [particle diagrams](docs/BMNDiagrams.md). Derive the [spectrum](docs/SphericalGiant.md) and [amplitudes](docs/QuadraticTower.md) from interacting dynamics and extend [source reconstruction](docs/SourceDictionary.md) to physical fields. | U13, U17, U23 |
| 14 | Yang–Mills theory and spectral theory | Control reflection estimates through the continuum and volume limits, then isolate the first mass. | U18, U24–U27, U29 |
| 15 | Large-rank limits and holography | Estimate large-rank correlations and state counts, and locate spectral extrema at fixed rank. | U23, U28, U30, U31 |
| 16 | Nonlinear evolution and gravity | Bound scalar concentration up to the first near-trapping event for small smooth data. | U32 |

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
| 18 | Update navigation and documentation | Keep [the organization note](docs/ORGANIZATION.md), [Lean instructions](docs/README.md), [the registry](lean/results.tsv) and [the problem list](todo.txt) consistent with the sources. |
| 19 | Publish the verified work | Review the scoped diff, record checks and remaining limitations, then commit and push. Keep unrelated changes separate. |
| 20 | Review the proof map | Review M and P together after substantial changes. Prefer shared mathematical results and applications with explicit inputs. Exclude all experimental conditions and reserve U for open targets. Run the compiled dependency checks. Keep the overview below 1,000 selected results. |

## Using the roadmap

Apply [the placement rule](docs/ORGANIZATION.md) after each pass.
Run the [Lean checks](docs/README.md) before publishing. Use the Math Solved,
Physics Solved and Unsolved sections of [todo.txt](todo.txt).
Select the next foundational results by their use in other proofs, including
both solved lists. Coordinate changes to the map separately.
