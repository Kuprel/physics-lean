# Checking a proof and publishing its dependencies

The library consists of the modules imported by [FromAxioms.lean](FromAxioms.lean).
The [physics list](../todo.txt) tracks outstanding physical results. The [audit report](AUDIT.md) records the scope of the checks. Each map entry names the declarations supporting
its claims and describes the physical hypotheses in ordinary language.

To verify the [experiment-based derivations](CheckAssumptionReadings.lean)
together, run the following from the repository root.

```sh
(cd lean && lake lean CheckAssumptionReadings.lean)
```

Lake builds the required imports. The audit checks all 22 groups in
one run, including downstream results and generated and private helper
theorems. It checks the 35 measurement predicates and fails on missing
results, repeated groups or unexpected logical axioms. The [measurements](../axioms.txt) are still physical
premises. The [derivation table](ASSUMPTION_DERIVATIONS.md) describes
the scope of each result.

[UnsolvedTargets.lean](UnsolvedTargets.lean) numbers the open research statements in todo.txt order.
It also retains the statements of questions moved to either solved section.
They are propositions to investigate. Where a model is an input, constructing it
from the conditions in todo.txt is part of the problem. The file is separate from
the proved library. Check it from this directory with `lake build FromAxioms`
followed by `lake env lean UnsolvedTargets.lean`.

The [free scalar QNEC](FromAxioms/NullGeodesicFocusing.lean) bounds entropy
curvature on a Minkowski null plane under the [state hypotheses](FromAxioms/NullEnergyDomain.lean).
The [stationary focusing theorem](FromAxioms/NullAreaEntropy.lean) adds the
area of an initially parallel light bundle. If its tidal trace is at least
`8πG Tᵤᵤ`, the combined upper second variation per unit area is nonpositive.
This comparison assumes the curvature bound and uses the flat-space field.
Run `lake lean CheckNullGeodesicFocusing.lean` here to [audit the proof](CheckNullGeodesicFocusing.lean)
and its [equality cases](FromAxioms/NullVacuumCheck.lean).

The [massive quartic field](FromAxioms/ChargedScalarField.lean) in one space
and one time dimension has a [written proof](ChargedScalarReconstruction.md)
and a [focused audit](CheckChargedScalar.lean). Run
`lake lean CheckChargedScalar.lean` from this directory to check the
construction, the mass gap, locality and the nonzero connected four-point function.

[Vacuum energy and expansion](VacuumEnergy.md) constructs a generally
covariant model of a spherical radiation pulse. Gravity couples to the
trace-free stress. A constant vacuum shift leaves the metric unchanged,
and the pulse has a nonzero exterior tidal field. The cosmological constant
is selected in the supplied interval. The [focused check](CheckVacuumEnergy.lean)
verifies this classical benchmark. Both [predicting the sign and size of
the constant](../todo.txt#L538) and [establishing its stability under
quantum corrections](../todo.txt#L550) remain open. See the
[verification commands](VacuumEnergy.md#scope-and-verification).

The [dependency audit](BLUE_NODES.md) traces 18 applications to numbered premises.
The [hydrogen notes](HydrogenMoments.md) separate the independent states
from the remaining spectral questions.

[The evaporation problem](EvaporationProblem.md) proposes two goals for
a fixed microscopic theory and describes the low-energy and radiation tests.
The [roadmap](EvaporationRoadmap.md) lists the missing parts of the full Lean audit.
The [endpoint tests](EvaporationEndpoint.md) explain why energy accounting
and radiation purity alone can miss lost phases. The [finite packet
construction](ShellEvaporation.md) solves the earlier encoding benchmark.
Realizing the collapse hypotheses and deciding recovery remain open.

For a new result, add its import and table row to FromAxioms.lean and its module
to [mksources.py](../tools/mksources.py). Update the relevant map data, essay
and [proof list](../tools/checked.html). Run these commands from the repository root.

```sh
python3 map/tools/leanindex.py
(cd lean && lake env lean Audit.lean && lake env lean CheckCitedLinks.lean && lake env lean CheckCitedNodes.lean)
node map/tools/check.js --strict
node map/tools/audit.js --all
node map/tools/status.js
node --test map/tools/*.test.js
python3 tools/mksources.py
python3 tools/insert_checked.py THEOREMS FILES LINES
```

The first command builds the library. Substitute the counts printed by mksources.py
in the last command. Commit the generated map, status and essay data with their sources.
GitHub Pages serves the [map](https://kuprel.github.io/physics-lean/),
[status](https://kuprel.github.io/physics-lean/status/) and
[essay](https://kuprel.github.io/physics-lean/info/) from main.

## Reading the checks

* Audit.lean reports declared axioms and the logical dependencies of theorems.
  Expect no project axioms and only propext, Classical.choice and Quot.sound.
  Physical premises appear in theorem arguments and structures.
* [CheckCitedLinks.lean](CheckCitedLinks.lean) follows the proof terms for the
  original 13 links involving the three former citations. Each link names a pair
  of theorems in `via`, with the source first and the destination second.
  The map checks the pair against the Lean index.
* [CheckCitedNodes.lean](CheckCitedNodes.lean) checks the conclusions and
  proof dependencies for spin and statistics, anomaly cancellation and the
  leading action. Each theorem states the hypotheses of its model.
* A checked arrow identifies a particular path between declarations. Open the
  theorem to check its hypotheses, direction and scope. Different statements in
  the same box can have different inputs. The per-theorem matches appear under
  each Lean statement and in the output of audit.js.
* The map displays every direct input by default. Each listed Lean declaration
  gives its source, elaborated type including section parameters, and the
  project definitions named in its inputs. Green requires a checked path to
  the named sources with no extra inputs on any mapped branch.
* [axioms.txt](../axioms.txt) gives the numbered predicates, A1 through A26.
  [SourceNode](FromAxioms/SourceNode.lean) defines the operational sources,
  and [PhysicalSources](FromAxioms/PhysicalSources.lean) defines the other eight.
  [FiniteClock](FromAxioms/FiniteClock.lean#L47) adds the finite clock clause
  of A19. The earlier frame comparison retains its original scope.
  These are predicates. Their scope is the experiment supplied to a theorem.
* [Separate controls and charts](FromAxioms/LaboratoryNames.lean) use
  the A10 device topology and the A6 complementary chart measurements.
  [Finite applications](FromAxioms/LaboratoryApplications.lean) apply
  information bounds and matrix dynamics to the reconstructed experiments.
* [Scattering probes](FromAxioms/ScatteringProbes.lean) give the regular
  inverses. [Two phase readings](FromAxioms/ScatteringReadings.lean)
  identify the measured response in A19. A [scalar example](FromAxioms/ScatteringExample.lean)
  has a detectable pole in every tested frame.
* [Hilbert clocks](FromAxioms/HilbertClocks.lean) derive unitary evolution
  and its generator from the phase-sensitive comparisons in A19.
* [Channel readings](FromAxioms/ChannelReadings.lean) identify a nonzero source
  from A25 and A26 and test deflections using A19.
  [Closed-cell readings](FromAxioms/CollisionCell.lean) use A19 to derive
  connectivity from momentum exchange. On this same network the spin-two
  tests imply one nonzero coupling. A three-species chain suffices in the
  example, while two isolated pairs can have different couplings.
* [Weak metric measurements](FromAxioms/MetricReadings.lean) derive the
  unique linear response, its four momentum derivatives and the long-wave
  error bound from A19. [Wave readings](FromAxioms/WaveReadings.lean)
  construct a covariant spectrum covering the observable waves. A22
  applies to one clock for all packets. Its common energy floor selects
  the linearized Einstein operator up to scale. The long-wave limit
  agrees with the geometric tensor for a single plane wave. The theorem
  `realized_iff` constructs both experiments for every allowed coefficient
  pair and rules out all other pairs in the quadratic family.
* [Local generators](FromAxioms/LocalGenerators.lean) construct and transport
  a null ray from A19 chart data on a positive local interval.
* [Vector readings](FromAxioms/VectorReadings.lean) use the A19 flux rule and
  A22 energy trials. [Applications](FromAxioms/VectorApplications.lean)
  use the derived equation for electromagnetic waves and static currents.
* [Light readings](FromAxioms/LightReadings.lean) use the same probe and
  energy trials with a unit transverse current. A19.currentTest gives
  detectable flux at arbitrarily long finite wavelengths. This selects the
  massless branch and yields a free null wave. Below the heavy pole the
  free equation agrees with Maxwell's. Driven solutions retain a bounded
  correction.
* [Family readings](FromAxioms/FamilyReadings.lean) reconstruct the five
  multiplets of a minimal family from A19.familyTest. The count and weak
  weights give one coloured doublet with three colours and a colourless
  doublet. Flips give the three right-handed weak singlets. The anomaly
  sums or two further intensity tests fix the remaining charges.
* [Polarization readings](FromAxioms/PolarizationReadings.lean) compare a
  single binary event in two frames on a pickup carrying the array's net
  crossing charge. One sequence of runs fixes the limiting net. A fixed
  geometry and common bounded offset keep the unshifted detector below
  saturation. Both individual polarization differences then tend to zero.
  A growing offset can violate this conclusion even at the usual charges.
* [Torus readings](FromAxioms/TorusReadings.lean) use the finite requests
  of A19.polarization to prove both intensity limits on both arrays. Together
  with A19.familyTest they yield the measured family's anomaly sums,
  charges, neutral Yukawa terms, compatible cell fluxes and detector sources.
  Regulated tests for general multiplets have separate hypotheses.
* The [charge proof](FromAxioms/ChargeReadings.lean) derives a matched
  triplet with charge magnitude at least half a weak step from the A19
  family scan. For every positive charge unit its static Dirac current
  gives positive like-charge exchange. The pickup tests identify the
  charged lepton. The scan alone allows a neutral colourless pair.
* [Horizon thermometry](FromAxioms/HorizonReadings.lean) computes
  both rate orderings for one scalar mode. Narrow continuum packets
  converge to their ratio. A Gibbs detector with a common nonzero
  contact balances at the same temperature at every positive gap.
* [AdS vacuum](FromAxioms/AdSReadings.lean) computes the unique Λ for the
  smooth metric and its dimension-dependent sign. Two boundary profiles
  determine a unique subleading Bondi solution in three dimensions. Their
  values propagate along the two ends of the attainable signal interval.
* [Horizon heat](FromAxioms/CaptureReadings.lean) uses the A19 experiment.
  CaptureReadings.heat obtains the local exterior heat inequality from A19
  and the finite relative entropy estimate. The geometric law is separate.
  On a twist-free horizon segment ending at a stationary cut, the exact
  area balance gives the first-order Killing flux law and a quadratic
  bound on integrated squared shear under uniform first-order controls.
* [Closed capture](FromAxioms/ShellReadings.lean) uses the A19 experiment.
  ShellReadings.fixed_area_capture derives the entropy transferred by
  a uniform code and bounds the horizon by the area of the enclosing
  shell. ShellReadings.capacity uses both A19.closedCapture and the
  independent A19.captureTest to bound the largest readable count.
* [Entropy flux](FromAxioms/EntropyReadings.lean) compares two finite
  probability distributions. The same estimate gives the initial cut
  and the rate bound after taking the limits of calibrated readings.
* [Finite quadratic energy](FromAxioms/WorkReadings.lean) derives
  symmetry from work around a rectangle, positivity from a single
  closed trial spectrum and the massive response from the frequency test.
* [Localized memory](FromAxioms/StorageReadings.lean) recovers the
  uniform message bound from the joint entropy in finitely many cells
  and places those cells in the causal past of the light sheet.
* [Sealed array](FromAxioms/SealedReadings.lean) derives the local
  second law from finite readouts and cancels transverse transfers.
  It proves crossing for the cell memory and an area estimate when
  the beam geometry and flux tests apply.
* [Two slab scans](FromAxioms/SlabReadings.lean) derive equal entropy
  totals and construct the least common focusing allowance. Minimizing
  the energy fixes the rest frame. The width bound retains the excess
  over measured stress and reduces to the rest-mass formula without shear.
* [Local heat](FromAxioms/RindlerReadings.lean) proves the entropy
  and energy variation identities for finite thermal probes, then takes
  limits of the measured derivatives. The horizon calibration remains open.
* [Radiation scans](FromAxioms/RadiationReadings.lean) uses a thermal
  clock to bound both gradients and gives an explicit cut. The scan
  and window controls are physical inputs.
* [Local action convergence](FromAxioms/ExpansionReadings.lean) bounds
  positive and negative parts of both measured quadratures separately.
  A19.fixedGain applies at unit scale. Smaller rescalings preserve the bound.
* [Local action tests](FromAxioms/ActionReadings.lean) recover the
  contraction, gauge and reversal rules from two calibrated readings.
  The same tests on a finite list of sources construct linear maps.
  The leading estimate consumes these results and the finite-selection bound.
* [Chiral arrays](FromAxioms/ChiralArrays.lean) construct exact
  cell fluxes from A19 for charges with finite phase periods.
  Irrational charges can pass both pickup tests without exact fluxes.
  A second example with unit charges fails the colour test.
* [ScaleReadings](FromAxioms/ScaleReadings.lean) derives the stationary heavy equation and operator bounds from the A19
  work test. The Planck energy enters the calibration.
* [BathReadings](FromAxioms/BathReadings.lean) derives the expanding abundance and freeze-out bound from the measured
  radiation clock and a late reaction budget.
* [HeatReadings](FromAxioms/HeatReadings.lean) derives the local horizon heat law from finite transition tests and
  separate limits of two readouts. The same file derives both radiation
  controls from a measured thermal clock and intensity scan.
* [FlightReadings](FromAxioms/FlightReadings.lean) uses dominated convergence on short flights to derive the weak kinetic
  equation and the Boltzmann entropy production law.
* [WeakReadings](FromAxioms/WeakReadings.lean) derives the Yukawa matrices and mass separation from resolved weak
  vertices. Equal sampling of three polarizations and a common energy
  window give the inclusive neutral width.
* [ReplicaReadings](FromAxioms/ReplicaReadings.lean) computes the entropy derivative from positive probabilities and proves
  the minimal length rule using the measured action and homologous
  length comparisons.
* [ArrayReadings](FromAxioms/ArrayReadings.lean) derives the regulated measure identity from five settings. The
  independent whole-turn calibration gives compatible electric fluxes
  and crossing currents.
* [GasReadings](FromAxioms/GasReadings.lean) derives the gas controls and focusing geometry at an interior cut. A22
  fixes the sign of each particle energy in the area estimate.
* [SurfaceReadings](FromAxioms/SurfaceReadings.lean) derives the field equations, chart covariance and constant nonzero
  surface gravity from local tests and transport. The Wald charge then
  gives the Einstein area law.
* [ModeReadings](FromAxioms/ModeReadings.lean) For a massless scalar, a massive scalar, a massive spinor and the
  photon, insert the calculated contraction in the two tag sectors.
  Causal locality then fixes the exchange sign and equal particle and
  antiparticle weights.
* [MaxwellReadings](FromAxioms/MaxwellReadings.lean) Both helicities of the photon act on the same finite-particle domain.
  The strength field is linear on spacetime tests, transforms
  covariantly, annihilates divergence tests and commutes for spacelike-
  separated supports.
* [MassBins](FromAxioms/MassBins.lean) Finite refinement and exhaustion of counts give a positive measure.
  Comparing constant bounds on measurable bins recovers the response of
  the detector as a density.
* [LehmannReadings](FromAxioms/LehmannReadings.lean) One positive measure gives the connected two-point integral for every
  smearing. A vacuum-subtracted vector sees that measure weighted by the
  gain of its detector. Dividing by the gain recovers exactly the masses
  the detector sees.
* [InteriorReadings](FromAxioms/InteriorReadings.lean) Any finite word in interior sources keeps a common positive translation
  margin. Weak additivity and global cyclicity yield the generation
  condition. Positive energy then gives local cyclicity.
* [SliceReadings](FromAxioms/SliceReadings.lean) Linear combinations of the three types of pulse reduce to one of each.
  Integrating the common sample grid and taking a dominated limit gives
  the spacelike identities used to transfer the free equation.
* [HistoryReadings](FromAxioms/HistoryReadings.lean) The matrix readings determine a representation at each resolution.
  Summable differences give the limiting state. Translation of bounded
  supports and positive energy in both clock directions then give the
  cyclic vacuum. For bounded algebras there is also a construction using
  finite sets of averages.
* [GaussianReadings](FromAxioms/GaussianReadings.lean) Positive two-point readings give a positive exponential kernel by taking
  its finite powers entry by entry and then summing their series.
  Complete the span of packets after removing the null vectors to obtain
  a cyclic Gaussian vacuum.
* [WedgeReadings](FromAxioms/WedgeReadings.lean) Agreement of intensities for compact packets identifies the boosted and
  rotated measures. The repeated energy test fixes the forward cone. A
  positive packet covariance then gives a cyclic Weyl vacuum and the
  thermal law on the wedge algebra.
* [ComponentReadings](FromAxioms/ComponentReadings.lean) Reversing a history twice identifies the original component. Counting
  the spinor indices fixes the spin parity. Expanding frequency windows
  recover the vacuum norms. Real probe pairs supply the spacelike tests
  at every measured width.
* [PairReadings](FromAxioms/PairReadings.lean) Subtract the idle fringe and divide by pulse strength. Quadratic error
  vanishes in both phase readings. Support separation and the speed
  bound prohibit a remote change. Applying these tests to the fields
  built from finite histories gives the exchange law for every spin.
* [SchwarzschildPackets](FromAxioms/SchwarzschildPackets.lean) The packet space covers both exteriors and the horizons. The
  Klein-Gordon operator uses radial derivatives in divergence form and
  rotations tangent to the angular sphere. The clock preserves the line
  element.
* [HorizonModes](FromAxioms/HorizonModes.lean) The two half-turn factors multiply to give the weight for exchanging the
  order of the packets. The intensity budget bounds the analytic
  continuation across the strip.
* [KillingReadings](FromAxioms/KillingReadings.lean) Positive finite readings give a Gaussian vector state. The derivative of
  its normalized overlap is the measured two-point function. The thermal
  identity extends from the exterior packet generators to all bounded
  observables in the algebra they generate.
* [PacketContinuity](FromAxioms/PacketContinuity.lean) On every real line of packet strengths the Weyl operators form a
  strongly continuous unitary group. The proof uses the cyclic family to
  extend continuity to every vector.
* [ScalarPatches](FromAxioms/ScalarPatches.lean) Smear the regulated local singularity against smooth spacetime probes in
  the measured volume. The limiting two-point function differs from it
  by the same smooth remainder that is measured with shrinking packets.
* [ScalarScaling](FromAxioms/ScalarScaling.lean) The quadratic term of the squared interval controls the pole. On a
  timelike radial pair the sign of the time ordering is fixed under
  positive rescaling.
* [KruskalReadings](FromAxioms/KruskalReadings.lean) The advanced chart fixes the normalized time. Multiplying the
  correlation by the square of the spatial scale removes the logarithmic
  and smooth terms and leaves the Rindler correlation at distinct real
  times.
* [BlackHoleReadings](FromAxioms/BlackHoleReadings.lean) One regular Gaussian state on the extended Schwarzschild packet space
  supplies the exterior thermal law and the near-horizon scaling limit.
  Its thermal period gives the Hawking temperature. The result uses the
  A19 measurements of a free scalar, including the smooth remainder and
  the half-turn comparison.
* [BTZ thermal reference](FromAxioms/BTZReadings.lean) computes the
  temperature from the regular corotating circle. The A19 boundary
  count yields the first law under common rescaling, the zero-radius
  limit and the Hawking-Page comparison at positive temperature.
* [Boundary spectrum](FromAxioms/BoundaryReadings.lean) evaluates the
  stress anomaly and rotates local weights on finite periodic grids.
  Their trace limits give modular symmetry and the two-temperature
  identity used in the large-energy BTZ count.
* [Tagged insertions](FromAxioms/TaggedReadings.lean) combine two
  single-site pulse tests on orthogonal tag sectors. A19 supplies
  calibration. A20 and A21 give the spacelike exchange law.
* [Diagonal vacuum words](FromAxioms/WordReadings.lean) use Fourier
  inversion and smooth momentum tests to prove the spectral support
  condition. Repeated window trials give it on the reconstructed space.
  Each smeared connected field vector has a unique mass distribution.
* [Observer energy](FromAxioms/ObserverReadings.lean) derives both the
  compact-window and normalized particle bounds from A22 and its
  repeatability clause. It applies them to future momentum support,
  excluded projections and uniqueness of particle labels.
* [Record transfers](FromAxioms/RecordSignals.lean) use the shared experiment
  clauses of A19 and A21 and the forward-time rule of A20. The attainable
  speeds have a positive maximum. The event labels in each frame are
  bijective. Two incomparable intermediate events distinguish a timelike
  interval from a light ray, giving a frame-independent relay test.
* [Rod comparisons](FromAxioms/FrameReadings.lean) remove the uniform
  dilation and give reciprocal rates and affine Lorentz maps in finite
  spatial dimension at least two. [Massive clocks](FromAxioms/MassReadings.lean)
  turn a rest rate into the action and measured energy and momentum of
  a free flight in three spatial dimensions.
* [Particle readings](FromAxioms/ParticleReadings.lean) fit the two spin
  lifts to proper frame changes. [Chart symmetries](FromAxioms/ChartSymmetries.lean)
  give irreducibility and label equivalence under symmetries of the
  measured signal and rod tests. The available laboratory changes can
  form a smaller group.
* [BitBall](FromAxioms/BitBall.lean#L130) puts the original preparations
  in bijection with the closed ball. The pure states fill the sphere.
  Two states can be distinguished with certainty if and only if they
  occupy opposite poles. [FiniteQubit](FromAxioms/FiniteQubit.lean)
  uses the pair experiment to fix dimension three and gives the trace
  rule for the original separating tests in the same coordinates.
* [Measured turns](FromAxioms/ObservedTurns.lean) classifies the connected
  group of actual one-bit actions before the two-bit dimension bound.
  The choice of pure state at the pole is arbitrary. The proof gives
  both directions of the stabilizer equality, including the exceptional
  SU(3) case, and applies those turns to the shared face of a pair.
* [State symmetries](FromAxioms/MeasuredSymmetries.lean) start with
  functions on preparations that preserve mixtures and reach every state.
  One chart for the measured pair gives the unitary or transposed form
  before register reconstruction. At every finite size, a laboratory
  control implements the function exactly when it has the unitary form.
  Transposition supplies an explicit example of an unavailable symmetry
  in dimension two or higher.
* [Schrödinger evolution](FromAxioms/SchrodingerEvolution.lean#L125) uses
  A1–A18 and the strengthened A19. Each reading specifies a reversible
  change from one reference. A common clock shift preserves all observed
  probabilities, which are Borel measurable in elapsed time. A1 and A9
  give a finite preparation basis and separating tests.
  [Steinhaus's theorem](FromAxioms/MeasurableClock.lean#L19) then gives
  continuity. One Hamiltonian describes the original evolution on
  every interval. The separate Hilbert clock clause covers general spaces.
* [FiniteSources](FromAxioms/FiniteSources.lean#L72) proves
  `FiniteData.finite_quantum_reconstruction` under the strengthened A1–A18.
  The bit has weighted dimension four. For every positive size the
  **original** states, tests and reversible changes have a quantum
  representation. The proof constructs the [laboratories](FromAxioms/FiniteLaboratories.lean#L139),
  [pair controls](FromAxioms/FiniteControls.lean#L103) and
  [register readouts](FromAxioms/FiniteRecords.lean#L128) for the
  [measured theorem](FromAxioms/SourceReconstruction.lean#L284).
  `reconstructed_readings` also gives exact tests and mixtures at every
  positive level. No lift from observable controls to device names is needed.
  A11 now supplies one pure sector and paths for every pure pair. The
  [identity-only example](FromAxioms/IdentityControls.lean#L138) fails A11.
  [A12](FromAxioms/SourceNode.lean#L58) retains uniform approximation and
  requires perfect discrimination of any pair distinguishable with
  arbitrarily small error. This excludes the
  [noisy laboratory](FromAxioms/UnsharpObstruction.lean#L143). The
  [ordinary matrix bit](FromAxioms/MatrixControlPaths.lean#L71) satisfies
  A10–A12 together. [A12 alone](FromAxioms/BitTestLimits.lean#L193)
  permits a missing test.
* [Test closure](FromAxioms/FiniteTests.lean#L129) follows from A1–A18.
  At each positive finite size, convergence on a basis of actual preparations
  gives a unique limiting test. [Every measured bit chart](FromAxioms/FiniteTests.lean#L151)
  realizes the exact affine rules. A separately supplied chart still needs
  [agreement on the weight](FromAxioms/FiniteTests.lean#L142). See the
  [derivation ledger](ASSUMPTION_DERIVATIONS.md) for the scope of each result.
* [Locality on finite ports](FromAxioms/FiniteLocality.lean#L124) uses
  A1, A4, A5, A6 and A9. A finite list of independent inputs and remote
  tests detects every change of the remote marginal by a linear operation.
  Two maps acting on opposite ports on this basis
  [commute on the joint span](FromAxioms/FiniteLocality.lean#L150).
* [Finite channels](FromAxioms/FiniteChannels.lean#L301) start with a
  mixture-preserving state map. A1 through A18 give its matrix coordinates,
  and positivity with an idle input-sized reference tests whether it is a
  channel. [Broadcasting and cloning](FromAxioms/FiniteChannels.lean#L317)
  use an encoded pair in those coordinates. Identifying that encoding with
  a particular pair of physical ports would require a further argument.
* [Spacelike field commutation](FromAxioms/FieldLocality.lean#L167)
  uses the field clause of A20 and the speed bound of A21. A change in
  either binary phase test would require a link outside the forward cone.
  The proof covers weak limits on a common domain with the stated adjoint.
  For [represented unital C*-algebras](FromAxioms/FieldLocality.lean#L217)
  every element is generated by local unitaries. Complete local operations
  preserve remote matrix elements when all outcomes are included.
  [Spin and statistics](FromAxioms/PulseCausality.lean) still requires the
  field model, including the geometry of paired pulses or the local
  realization of the free modes with the specified exchange convention.
* Each map assumption has an entry in [todo.txt](../todo.txt). Status uses
  one column per distinct input, even if several tasks share it.
  [PhysicalConsequences](FromAxioms/PhysicalConsequences.lean) distinguishes
  the static signal from the assumptions used to infer universal coupling.

## Updating the map and research list

Give each new physical claim a stable MapID in the relevant map data file.
Use a descriptive ID with hyphens. The `given-` prefix identifies an assumption.
The [ID changes](../map/ID-changes.md) list the former and current IDs.
Use the current ID in todo.txt, dependencies, and links. [ids.js](../map/ids.js)
keeps supported bookmarks working. The status generator reads prior ID changes
from Git to preserve the dates of first proofs when a redirect is retired.
Place each result, assumption or citation once in [branches.js](../map/branches.js).
Each subject has five landmarks and a list of further results. Use `d` for
proof dependencies and `related` for useful reading links. The theorem explorer
includes every indexed theorem and lemma, even those outside the map.

List the physical premises of each proof, including alternative proofs.
For a matched premise, `via` can pin both the input definition and the
theorem that takes it as a hypothesis. The dependency check rejects uses of
a mapped assumption missing from the result's ancestry. Inspect the Lean
type and any bundled model fields when deciding whether a newly introduced
physical input needs a separate box.

[todo.txt](../todo.txt) separates established results awaiting formalization
from open questions. Each group has a section for pure mathematics.

* **Solved Pure** and **Solved** list established results. Within each section,
  put prerequisites first, even when the dependency runs through another
  section.
  * In **MATH SOLVED** (Solved Pure), start with results that other entries
    depend on, then move from general theorems to specialized applications.
    The generator preserves this order among tasks whose prerequisites are ready.
  * In **Solved**, rank ready topics by how many distinct open questions link
    to the topic or a downstream result. Break ties by direct links, then by
    downstream topics in the section. Keep the existing order for equal scores.
* **Unsolved Pure** and **Unsolved** list open questions. In **MATH UNSOLVED**
  (Unsolved Pure), rank them from easiest to hardest by the estimated work
  to prove or disprove the full statement. Keep the numbered Lean comments
  and the U numbers in the [map registry](../map/registry.js) in the same
  order as the two open sections.

Use **Pure** when the full task calls for only the three standard Lean
axioms as sources. Ordinary mathematical hypotheses and definitions are
allowed. For example, the Moore–Read Hamiltonian defines a sequence of
matrices. The Yang–Mills task asks us to construct a theory and prove its
properties. Both tasks can be posed without assuming a physical law.
When a target takes data such as a spectrum or correlation functions as
arguments, the proof must derive those data from the specified definitions.
A supplied physical law, model assumption or experimental measurement
keeps the entry in the general section. Keep mixed entries together.

This classification describes the task. An open claim might be false. A
related map result may prove a narrower statement from different sources.

Keep these section headings, with no subject headings. Put the
MapID on its own line and indent the description by two spaces. Proof tasks
may share a MapID. When moving a question into Solved, preserve its ID
and register its related result, Lean target and bookmarks in `proofTargets`
in [ids.js](../map/ids.js).
For each research question use its permanent ID in todo.txt and define the same
ID once in [research.js](../map/research.js). Specify the title, map labels,
related results and the definition name in [UnsolvedTargets.lean](UnsolvedTargets.lean).
The map reads the full problem from todo.txt. Keep older topic bookmarks in
`MAP_TOPICS`. Research links never supply a premise to a proof.

After editing todo.txt, regenerate both `map/status-data.js` and
`map/catalogue-data.js` with `node map/tools/status.js`. Run the catalogue
and ledger tests to compare the generated entries with the source.
