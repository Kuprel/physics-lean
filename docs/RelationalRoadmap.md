# A research roadmap from probabilities to spacetime

The target is a theory that specifies admissible experiments, infers time
and geometry from their results, determines how matter and geometry affect
each other, and makes predictions for experiments outside the input data.

**Proved** means Lean verifies the implication under the stated hypotheses.
**Open** marks a goal for this program. Neither label settles whether the
model describes nature. The stages below are organized by what each adds.

**Current benchmark** · [Quantum feedback](QuantumFeedback.md) · [Black hole entropy](OrbitEntropy.md) · [Crossing probes](CrossingProbes.md) · [Pressure, point density and a shell](FiniteMatter.md) · [Both coefficients](FiniteMetric.md) · [Twelve probabilities](TwelveProbabilities.md) · [Interactive example](../relational/OrbitSurvey.html#three) · [One quantum axis](OneAxisSurvey.md)

Two quantum clocks can also act on the geometry that relates them. In a
homogeneous model with a calibrated Einstein response, [three return
probabilities predict a fourth](QuantumFeedback.md) with no time label
or coupling supplied. In the worked example the returns 499/625 and
577/625 at one event and 247/625 at another force **601/625**. A fixed
background would give 577/625. With each input known to within 1/1000
the fourth return stays within 7/625 of 601/625. The calibration can
also be dropped: under any natural local response in flat space, the fourth return
lies above, at or below 601/625 as the vacuum term is positive, zero or
negative. Across natural responses a larger vacuum term gives exactly a
larger fourth return, so four readings fix both constants of the
response. An open space shifts the return like a positive vacuum term
and a closed space like a negative one. A third event separates the two,
so readings at three events fix the coupling, the vacuum term and the
curvature, and with them the launch rates and every later reading. The
response of geometry to mean quantum energy remains an input.

The [Schwarzschild count theorem](OrbitEntropy.md) relates the growth in
the number of quantum states to area from orbiting clocks. If the ratio
of emission to net absorption agrees asymptotically with the specified
wave signal, the logarithm of the count divided by area in Planck units
tends to **¼**. Two finite models with the same leading coefficient
predict different area steps. Identifying the microscopic states of the
black hole and deriving that signal comparison remain open.

In a spherical model with three space dimensions and one time dimension,
48 selected probabilities can constrain the radial pressure as closely as
desired. Even granting all four geometric outputs exactly, the density at
the receiver can be arbitrarily large. In the worked example the allowed
scaled densities fill **the whole interval from 77/1280 upwards**.
Two groups of 48 can constrain the average over a shell.

A [passing probe](CrossingProbes.md) resolves that ambiguity. Compare
two specified launches at the same event, each using one direction
and two probabilities per run. In the limit of short runs they determine
the local density without supplying radius or timestamps. In the example
the radial launch increases the tide by **1/256000** over the rest launch.
At the lowest allowed density it would give no increase.

Stress components in the orbit and shell examples include the positive
Einstein coupling and squared areal radius. Direct crossing measurements
can recover the components with the coupling alone. We have not identified
microscopic matter or tested these models experimentally.

Give each of three orbiting receivers two pairs of transition probabilities.
In the worked example, Lean bounds the middle radius to **19.45–20.58**
and the angular radius of its shadow to **34.1°–36.5°**. No timestamps,
station coordinates or images enter the calculation. With suitably placed
neighbors, a sufficiently late second gap and adequate precision, twelve
entries suffice for any target accuracy on these quantities and the
normalized time coefficient. The choices can depend on the target.

In a separate [contrast test](OneAxisSurvey.md), a small quantum system follows a circular free-fall orbit. Start and
stop it with two arrivals of light from the same flash. At the first and
fourth such intervals against the motion, measure two transition
probabilities each. If their ratios pass two tests, the ratios in the two
directions at a later interval must differ by **more than a factor of 391**.
No timestamps, distances or images enter that prediction. It assumes a
specified spherical geometry class, calibrated probe settings, initial
alignment and identification of the arrivals.

With complete records from a dense set of orbits, the same single probe
axis determines both outer metric functions in a fixed time convention.
The receiver radii and the common source radius can be left out of the
data. The reconstruction reaches the photon sphere.

A different [survey theorem](ClocksOnly.md) starts with local clocks
alone. It predicts a shadow and two light signals at an omitted orbit.
At radius 20 in the example, one comparison has probability below 6%
and its opposite above 98% for the specified arrival indices.

## Current roadmap

| Stage | Status | Result or next test |
|---|---|---|
| 1. Time without an external clock | Proved for calibrated probes | [Two probabilities](OneAxisSurvey.md#recovering-an-outer-metric) recover elapsed time between successive images traveling against the orbit. Probe calibration fixes the unit. |
| 2. Geometry without supplied coordinates | Conditional proof | [Consistency tests](EventGeometry.md) recover charts, dimension and metric. A Gaussian rank test excludes certain lower-dimensional descriptions. The spherical example assumes 3+1 dimensions. |
| 3. Predict light from clocks | Proved | [Twelve probabilities](TwelveProbabilities.md) give radius 19.45–20.58 and shadow angle 34.1°–36.5° in the example. [Two short runs](OneAxisSurvey.md#the-finite-test) can predict a contrast greater than 391 in later ratios. |
| 4. Both metric coefficients | Proved within the model | [48 selected entries](FiniteMetric.md) can bound both at one orbit to any target accuracy under a phase condition and radial monotonicity. [Complete surveys](OneAxisSurvey.md) recover both functions throughout the outer region without those extra conditions. |
| 5. Matter at one point | Sharp range proved | The [pressure formula](../lean/math/EventFinitePressure.lean) is continuous in the four outputs. At radius 20, pressure is −77/1280. Even at the exact outputs, finite data admit [every scaled density at least 77/1280](../lean/physics/EventDensityBoundary.lean). |
| 6. Matter across a region | Finite bound proved | [96 entries](../lean/math/EventNinetySix.lean) can pin down an integral and radial mean to any target precision. Between radii 16 and 24 the [example](../lean/physics/EventMeasuredShell.lean) gives mean 3497/53760. [All 144 entries](../lean/physics/EventDensityContrast.lean) can be held fixed as the middle density varies. |
| 7. Resolve the local ambiguity | Proved in a launch limit | [Two velocities](CrossingProbes.md) recover density. Four directions at one specified velocity also recover both pressures. [Six settings](../lean/math/EventCrossingNoSpeed.lean) can recover an unknown speed and squared direction fractions too, under a nondegeneracy condition. |
| 8. Black hole entropy | Conditional ¼ proved | [Two agreeing estimates](TwoClockArea.md) fix Schwarzschild area in a restricted class. [Unitary exchange](OrbitEntropy.md) and a wave comparison give ¼. Derive that comparison from the physical states. |
| 9. Quantum matter and gravity | Proved in a homogeneous model | [Two quantum clocks](QuantumFeedback.md) source the expansion that relates them. Three return probabilities predict a fourth, 601/625 in the example, without a time label or coupling. The prediction tolerates input errors and, in a history that reaches light time π, a small unknown vacuum term and curvature. Under any natural response in flat space the fourth return determines the vacuum term and the coupling. With inputs known to within 1/1000, a fourth return outside 594/625 to 608/625 gives the sign of the vacuum term in flat space, and so does a return at light time 5π/3 outside 580/625 to 617/625. In a numerical integration the later return detects a vacuum term about a hundred times smaller. With the calibrated response the fourth return gives the sign of the spatial curvature, also from inputs known to within 1/1000. A third event separates the curvature from the vacuum term, and seven readings predict an eighth, 529/625 in the example. For a small vacuum term in flat space the fourth return gives an interval for it, with ends within 11%, and bounds the sixth return within a window, so a sixth return outside it shows curvature. In curved space the readings put the vacuum term, the curvature and the coupling in explicit intervals, the side of the window gives the sign of the curvature, and a second window detects a vacuum term and gives its sign. Derive the metric response from the probabilities themselves. |

## Verification

| Scoped Lean check | Math modules | Proofs including dependencies |
|---|---:|---:|
| [Relational clocks](../lean/checks/CheckRelationalTime.lean) | 94 | 2,632 |
| [Tidal probes](../lean/checks/CheckTidalProbes.lean) | 83 | 2,272 |
| [Event geometry](../lean/checks/CheckEventGeometry.lean) | 137 | 3,408 |
| [Clocks and light](../lean/checks/CheckClocksLight.lean) | 95 | 2,627 |
| [Spherical survey](../lean/checks/CheckSphericalSurvey.lean) | 96 | 2,756 |
| [Clock signals and area](../lean/checks/CheckClockArea.lean) | 233 | 4,683 |
| [One-axis survey](../lean/checks/CheckGateSurvey.lean) | 273 | 5,051 |
| [Finite receivers](../lean/checks/CheckFiniteSurvey.lean) | 255 | 4,813 |
| [Both metric coefficients](../lean/checks/CheckFiniteMetric.lean) | 274 | 4,948 |
| [Finite ambiguity](../lean/checks/CheckFiniteObstruction.lean) | 291 | 5,126 |
| [Sharp density bound](../lean/checks/CheckSharpDensity.lean) | 301 | 5,223 |
| [Shell and point](../lean/checks/CheckDensityContrast.lean) | 306 | 5,264 |
| [Crossing probes](../lean/checks/CheckCrossingProbes.lean) | 309 | 5,310 |
| [Launch precision](../lean/checks/CheckLaunchPrecision.lean) | 86 | 2,619 |
| [Unknown motion](../lean/checks/CheckCrossingMotion.lean) | 313 | 5,390 |
| [Black hole entropy](../lean/checks/CheckOrbitEntropy.lean) | 132 | 3,995 |
| [Finite steps](../lean/checks/CheckEntropySpectrum.lean) | 139 | 4,109 |
| [Quantum feedback](../lean/checks/CheckEventFeedback.lean) | 46 | 2,467 |

These counts are from 20 December 2026, before the results with fixed numbers
moved to `lean/physics`. Ten of the checks now import modules from both libraries.
The eighteen checks overlap. The [combined audit](audits/feedback-turns-2026-12-20.json)
counts **11,052 distinct proofs across 540 math modules**, before the
feedback check gained its counting module. It permits only
`propext`, `Classical.choice` and `Quot.sound`. Counts include existing
proofs and generated declarations. The audit verifies the preceding
source hashes, rebuilds all 45 modules that the feedback check imports
and runs that check. It replaces that check's previous counts in the
combined count by its new ones, since no other check imports a feedback
module.
Previous reports cover [five](audits/relational-2026-12-19.json),
[six](audits/clock-area-2026-12-19.json), [seven](audits/one-axis-2026-12-19.json),
[eight](audits/finite-receivers-2026-12-19.json), [nine](audits/finite-metric-2026-12-19.json),
[ten](audits/finite-obstruction-2026-12-19.json), [eleven](audits/sharp-density-2026-12-19.json),
[twelve](audits/density-contrast-2026-12-19.json), [thirteen](audits/crossing-probes-2026-12-19.json),
[fourteen](audits/launch-precision-2026-12-19.json), [fifteen](audits/crossing-motion-2026-12-19.json),
[sixteen](audits/orbit-entropy-2026-12-19.json) and [seventeen](audits/entropy-spectrum-2026-12-19.json) checks.
Thirteen earlier reports cover the same eighteen checks with a shorter feedback
check: [one](audits/event-feedback-2026-12-19.json) before the tolerance, matter-share,
launch and vacuum modules, [one](audits/feedback-vacuum-2026-12-19.json) before
the curvature and identification modules, [one](audits/feedback-identify-2026-12-20.json)
before the separation module, [one](audits/feedback-separate-2026-12-20.json)
before the prediction module, [one](audits/feedback-predict-2026-12-20.json)
before the interval module, [one](audits/feedback-interval-2026-12-20.json)
before the window module, [one](audits/feedback-window-2026-12-20.json)
before the curved-space modules, [one](audits/feedback-sign-2026-12-20.json)
before the interval and coupling module, [one](audits/feedback-locate-2026-12-20.json)
before the robust forecast, [one](audits/feedback-robust-2026-12-20.json)
before the which-constant module, [one](audits/feedback-single-2026-12-20.json)
before the both-signs module, [one](audits/feedback-signs-2026-12-20.json)
before the records module and [one](audits/feedback-record-2026-12-20.json)
before the margin, later-event and counted-turns modules.

## Detailed proof sequence

| Stage | What we have established | Status and next test |
|---|---|---|
| 1. Probabilities and quantum dynamics | A [regular irreducible Weyl system](../lean/math/WeylPropagator.lean) gives unitary dynamics for a specified canonical motion. The transition probabilities are independent of the phase choice. | **Proved within the model.** Derive the required representation and probe family from weaker operational conditions. |
| 2. Time from unordered events | [Three labelled probabilities](../lean/math/ProbabilityClockTest.lean) per event recover order, elapsed time and a scalar tidal coefficient on a complete regular branch. | **Proved.** Preparation, signed shifts and the kinetic normalization fix the origin, orientation and unit. |
| 3. Geometry and its ambiguities | [Light-ray probes](../lean/math/NullPacketScale.lean) cannot determine the anti-de Sitter radius. [One nondegenerate timelike triple](../lean/math/UntimedRadius.lean) can. | **Proved for this family.** A single periodic mode leaves a cycle ambiguity. |
| 4. Two independent transverse directions | [Agreement of the two inferred times](../lean/math/UntimedPlane.lean) determines the observed four-dimensional metric when the axes do not mix. | **Proved in a plane-wave chart.** The affine parameter on a null ray differs from proper time. |
| 5. Coupled directions | [Displaced Gaussian comparisons](../lean/math/CoupledReadout.lean) recover two signed matrices. Their [area formula](../lean/math/CoupledClock.lean) recovers time in every positive transverse dimension. | **Proved on a regular interval.** No fixed polarization or inverse of a position matrix is required. |
| 6. Which coupled reports are possible | [Local differential conditions](../lean/math/CoupledDynamics.lean) and continuous extendibility characterize the reports of a symmetric Jacobi force. They determine that force throughout the observed interval. | **Proved.** The continuation outside the interval can differ. |
| 7. Metric and sources | [Ten comparisons per event](../lean/math/CoupledPlane.lean#L81) determine the four-dimensional plane-wave metric on the observed interval, including the mixed term. A [trace test](../lean/math/CoupledPlane.lean#L106) characterizes Einstein–Maxwell realizations. | **Proved for smooth plane waves.** The metric and its possible sources have different uniqueness properties. |
| 8. Predictions for other experiments | All compatible realizations give the same [transition probabilities](../lean/math/CoupledPredictions.lean#L53) between any two observed events for arbitrary normalized states of this probe. | **Proved.** These are predictions within the observation interval. Experimental validation remains open. |
| 9. Many local clocks | [Zero accumulated time around every loop](../lean/math/ClockAtlas.lean#L87) gives a unique clock on a connected network after fixing its origin. A [common force test](../lean/math/ClockAtlas.lean#L159) checks agreement across experiments. | **Proved with known overlaps.** The events, common frame, kinetic normalization and orientation are inputs. |
| 10. Global prediction | [Every continuous symmetric force admits a cover](../lean/math/GlobalClock.lean#L76) by local experiments. With full time coverage the [global smooth metric and all probe probabilities](../lean/math/GlobalClock.lean#L123) are determined. | **Proved with complete ideal coverage.** A covering family may require infinitely many preparations. |
| 11. Source identification | [Rescaling an unknown source](../lean/math/CoupledSource.lean#L42) preserves all these predictions at any positive coupling. [One independent measurement](../lean/math/CoupledSource.lean#L53) of positive source intensity determines the coupling. | **Proved ambiguity and calibration.** Determine which additional experiments recover the source's polarization. |
| 12. Events without supplied coordinates | [An atlas test](EventGeometry.md) gives a smooth space and its dimension from reading profiles. Polarization determines the metric where the regularity tests hold. [A compact example](../lean/math/EventTorus.lean) requires several charts. | **Proved conditionally.** A single family of normalized self-overlaps cannot give negative tangent squares. [Time orientation](../lean/math/EventOrientation.lean) can remain ambiguous. |
| 13. Time and curvature together | [Two families of comparisons](../lean/math/EventReconstruction.lean) recover four-dimensional plane-wave geometry and a unique calibrated affine clock under connected coverage. | **Proved within the family.** Distinguish finite samples from continuum hypotheses. |
| 14. Dimension and the extra direction | [Minimum column rank](../lean/math/EventExtraDimensions.lean) is bounded below by the intrinsic dimension plus two. In the Lorentzian equality case the columns give an [AdS hyperboloid](../lean/math/EventAdS.lean) and [free scalar profiles](../lean/math/EventColumnWave.lean). | **Proved geometric construction.** The radius and the number of spatial dimensions in nature remain free. |
| 15. Clocks and light | [One usable table of 42 probabilities](ClocksLight.md) gives proper time, mass, areal radius, horizon area and the angular radius of an ideal shadow. The light threshold follows from [null paths](../lean/math/EventRayThreshold.lean). | **Proved in a circular Schwarzschild model.** Two opposite shadow centers remain possible. [A changed inner barrier](../lean/math/EventShadowFreedom.lean) tests the exterior assumption. |
| 16. Finite precision | [An error bound](../lean/math/EventShadowTolerance.lean) compares the angular predictions of two admissible fits. [A rank test](../lean/math/EventPairTolerance.lean) can exclude a two-pair Gaussian explanation at finite tolerance. | **Partial.** Very early records are poorly conditioned. For [recurrent examples](../lean/math/RelationalCycles.lean), finite probes cannot bound the time error uniformly over the whole future. |
| 17. Unlabelled circular orbits | [Two readings per table](../lean/math/EventSphericalReading.lean) determine a tangent line. Its [crossings](../lean/math/EventEnvelope.lean) locate orbits. [Dense coverage](../lean/math/EventSphericalSurvey.lean) determines the radial function on and outside the photon sphere and predicts the angular threshold. | **Proved for a strictly concave profile in squared radius.** The inside of the photon sphere is outside this reconstruction. |
| 18. Finite survey | [Six records and one angle](OrbitSurvey.md#the-six-record-test) give a second angle between 21.93° and 22.48°. | **Proved.** Allowing 40 parts per million on the input coefficients gives 21.50°–22.94°. |
| 19. An area criterion | In the reciprocal metric under dominant energy [the area is unique exactly when two different slopes agree on the estimate](TwoClockArea.md). Otherwise a whole interval is possible. | **Proved.** [One indistinguishable pair](../lean/physics/EventTwinClock.lean) has areas differing by [about 36.47%](../lean/physics/EventTwinBounds.lean). |
| 20. Uncertain clocks | [Two reference orbits](ClockForecast.md) constrain the area to 98.95%–100.016025% of the nominal value. At a third orbit two further readings give an angular radius between 28.49° and 28.82°. | **Proved with explicit tolerances.** Accuracy requirements depend on each table's numerical conditioning. |
| 21. Light from one event | [Oriented null paths](FlashClocks.md) hit a moving receiver. Both sequences of proper gaps grow strictly. Two local probabilities predict the difference of the limiting inverse gaps. | **Proved for the specified outgoing paths.** Their brightness and detectability remain outside the model. |
| 22. Independent radial geometry | [One-direction arrival records](RadialGeometry.md) recover the outer metric and Einstein source with dense coverage. The radial null inequality has an equivalent ordering test on the records. | **Proved.** The limit allows arbitrary omissions and finitely many spurious tables per site. |
| 23. Local clocks without light input | [The vertical tide orders the sites](ClocksOnly.md). The other two tides give relative distances. A pressure bound and finite mass determine the absolute scale. | **Proved for the stated family.** The scale limit uses arbitrarily distant observations. |
| 24. Missing orbit | [Two local marks](../lean/physics/EventClockMarker.lean) identify the omitted receiver. The survey predicts the sky and light-triggered probability bands. | **Proved in a nonvacuum example.** The two signals differ by more than 92 percentage points from winding index three onward for sources from radius 6 up to the photon sphere. |
| 25. Inner ambiguity | A [single survey](../lean/math/EventShellClocks.lean) admits all areas from 95.0625% to 100% of its sharp ceiling, even with dominant energy. | **Proved.** These are compatible areas. A smaller possible area is not excluded. |
| 26. Finite light test | [Two normal comparisons per direction](FourProbabilities.md) give a gain-independent conditional bound with no energy condition beyond a mild pressure bound at the orbit. | **Proved in the model.** The direction and the arrival indices must be distinguished. |
| 27. One normal axis | A [single sequence of pairs](OneAxisSurvey.md#recovering-an-outer-metric) at each station gives both exterior functions. An additional pair at an omitted station gives its radius, shadow and asymptotic arrival gaps. | **Proved under dense coverage.** The full statistic uses an infinite sequence at every station. |
| 28. Two selected gaps | [The first and fourth gaps](OneAxisSurvey.md#the-finite-test) can force a large difference between later readings in opposite directions. A [finite estimate](../lean/math/EventPhasePrecision.lean) of the rate ratio works for any later gap. | **Proved within the model.** Counting the intervening images and identifying their direction remain inputs. |
| 29. Twelve selected probabilities | [Twelve comparisons](TwelveProbabilities.md) suffice for arbitrary target accuracy on three outputs. The [strict test](../lean/math/EventTwelveProbabilities.lean) remains valid in an open neighborhood of all twelve entries. | **Proved in the model.** Finding the stations can require additional measurements. The bound is local and the required accuracy can depend on the inputs. |
| 30. Both coefficients from finite data | [Two long runs](FiniteMetric.md) reveal the difference between accumulated phase and a multiple of the last gap. [Three groups of stations](../lean/math/EventFortyEightErrors.lean) then constrain the inverse radial coefficient too. | **Proved under additional conditions.** The 48 entries suffice for arbitrary target precision, with the station choices, image index and tolerance allowed to change. |
| 31. Radial ambiguity | [Finite images](../lean/math/EventFiniteObstruction.lean) allow a neighborhood of the halo's true radial coefficient with dominant energy. Removing monotonicity admits every positive value below it. | **Proved.** Arbitrary precision with changing observations can coexist with ambiguity for every fixed finite choice. |
| 32. Pressure and density | [The finite inverse problem](FiniteMatter.md) controls pressure. In the example the density can take every value allowed by its lower bound, including equality. | **Proved.** Position, probe axis and class of allowed observations matter. |
| 33. Density averaged over a shell | [Two endpoint groups](../lean/math/EventNinetySix.lean) control the radial mean even without a known density profile. | **Proved.** A local observation can resolve what is missed by the endpoints. |
| 34. A passing observer | [Every circular history](../lean/physics/EventCircularBlind.lean) can miss the density. [Two launches](../lean/math/EventCrossingDensity.lean) recover it. [Four projections](../lean/math/EventTiltSource.lean) recover every spherical tidal contraction. | **Proved with specified local settings.** A sequence of runs probes the launch limit. |
| 35. Required precision | [Either reading in isolation](../lean/math/EventSingleRead.lean) can be ambiguous. [Matching displacements](../lean/math/EventLaunchScale.lean) reveals the quadratic scale of the difference between models. | **Proved.** A finite error bound needs more information about changes along each trajectory. |
| 36. Unknown crossing motion | [Two directions of travel and a rest frame](CrossingProbes.md) suffice for a reconstruction under a nonzero tide contrast. | **Proved with six measurement settings.** Signs of the motion can remain ambiguous. |
| 37. Relative state counts | [Two-sector unitarity](OrbitEntropy.md) gives dimension ratios. A late-time signal comparison forces the leading coefficient ¼ relative to area in Planck units. | **Conditional.** Absolute multiplicity is undetermined. The separate [U23 project](U23Roadmap.md) studies other sectors. |
| 38. Finite mass changes | [Path consistency](../lean/math/EventEntropySoft.lean) fixes all continuous ratios from a small-jump response. Two [finite memory models](../lean/math/EventEntropySpectrum.lean) separate the upper-mass and midpoint rules. | **Proved in the models.** Find which microscopic dynamics would enforce either rule. |
| 39. Dynamical quantum matter | [Two-level clocks](QuantumFeedback.md) give a conserved source from their Born populations. It drives a calibrated Einstein expansion, which sets their later readings. | **Proved in a homogeneous model.** Three readings predict a fourth and recover the coupling, also at finite precision and, in a history that reaches light time π, with a small unknown vacuum term and curvature. Four readings measure the matter share. Under any natural response in flat space the launch fixes both response constants, and so does the fourth reading. With inputs known to within 1/1000, a fourth reading outside 594/625 to 608/625 gives the sign of the vacuum term in flat space, and so does a reading at light time 5π/3 outside 580/625 to 617/625. In a numerical integration the later reading detects a vacuum term about a hundred times smaller. With the calibrated response the fourth reading gives the sign of the spatial curvature. Under any natural response, readings at three events fix the coupling, the vacuum term and the curvature, and with them the launch rates. Seven readings predict an eighth. For a small vacuum term in flat space the fourth reading bounds it explicitly and bounds the sixth, which tests flatness. In curved space the readings put the vacuum term, the curvature and the coupling in explicit intervals, the side of that window gives the sign of the curvature, and a second window detects a vacuum term and gives its sign. The metric response to mean energy is an input. A single periodic reading needs its half cycle. Records of the returns since the launch supply it for both clocks at the first two events and for the light clock at the third. |
| 40. A candidate fundamental theory | Specify a state space, dynamics, observables, known limits and a distinguishing prediction. | **Open.** The reconstruction results alone cannot settle the physical theory. |

## What changed in the coupled model

Previously each of two independent scalar probes supplied a clock.
Now the axes can mix. A [worked vacuum example](../lean/math/CoupledSource.lean#L89)
has the matrix

$$
K(u)=\begin{pmatrix}1&u\\u&-1\end{pmatrix}.
$$

The matrices at $0$ and any $u\ne 0$ fail to commute. A fixed rotation
cannot diagonalize all of them. The reconstruction applies to this wave
and obtains the metric without supplied timestamps. The proof covers
general smooth symmetric $2\times 2$ histories as well.

## The next theoretical test

Under any natural local response in flat space, the
[feedback test](QuantumFeedback.md) now bounds the vacuum term. When
$|\Lambda|\pi^2\le1/10$, the fourth return puts it in an explicit
interval whose ends differ by at most 11%. Polynomial barriers on the
sourced equations, which have no closed form, carry the readings from one
event to the next. In flat space the same barriers put the sixth return
in a window fixed by the fourth, so a sixth return outside it shows
curvature. Barriers that include the curvature term show that, when
$|\Lambda|\pi^2\le1/30$ and $|k|\pi^2\le1/3$, the fourth and sixth returns
put both constants in explicit intervals, one pair for each sign case,
and the side of the window gives the sign of the curvature. A second
window gives the sign of the vacuum term, and the first two events pin
the coupling. Records of the returns since the launch replace the
half-cycle conditions of both clocks at the first two events and that of the
light clock at the third; at a later event they count turning points. In flat space, readings known to within $1/1000$
give the sign of the vacuum term whenever the fourth return falls outside
$594/625$ to $608/625$, with no bound on the vacuum term; under the
calibrated response the same readings give the sign of the curvature. A
later event, at light time $5\pi/3$, gives the same signs from inputs
known to within $1/1000$. In a numerical integration it detects a vacuum
term about a hundred times smaller, over a narrower range. For
curvature alone, a numerical example puts $k$ within about 8% of its
value. Tighter barriers, larger ranges and curved-space readings known
only to a tolerance are the next steps. A harder step
would replace the classification of natural responses with a condition
on the probabilities themselves.

## How to read the results

The [coupled derivation](CoupledGeometry.md) gives the full test and its limits.
The [scalar derivation](RelationalTime.md) explains the experiment and a
worked example. The [geometry discussion](ProbabilityGeometry.md) shows
why a universal metric cannot be recovered from arbitrary tables of overlaps.
The [project roadmap](../refactor-plan.md) tracks the broader Lean development.
