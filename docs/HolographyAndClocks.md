# From quantum readings to a bulk theory

**Combined research roadmap · 20 December 2026**

The [clock program](RelationalRoadmap.md) asks how much geometry can be
recovered from probabilities. [U23](U23Roadmap.md) asks for an exact
equivalence between two specified quantum theories. They meet in a concrete
test. Prepare quantum states on a four-dimensional cylinder, infer distances
from some of their transition probabilities and predict a probability kept
out of the inference. Compare that prediction with the one obtained from
waves in the interior.

**Proved** means a Lean theorem under the hypotheses in the linked statements.
**Conditional** calls attention to a physical or mathematical input still
needed for the larger claim. **Open** denotes a task. The last rows specify
what would count as completing the program. A model can pass a test while
the corresponding physical question remains open.

| # | Question | Status | What has been established | What remains |
|---:|---|---|---|---|
| 1 | Which assumptions enter? | Proved in named models | [Axiom reports](../lean/checks/CheckAdSKleinGordon.lean) trace proof dependencies to subsets of the three standard Lean axioms. | Inspect definitions, hypotheses, existence and limiting arguments separately. Recheck the precise release used in any paper. |
| 2 | Can probabilities tell time? | Conditional | [Calibrated probes](OneAxisSurvey.md) infer elapsed time without a supplied timestamp. | Separate clock calibration from intrinsic time and resolve ambiguities across successive cycles. |
| 3 | Can the data identify geometry? | Conditional | [Consistency tests](EventGeometry.md) recover charts, dimension and a metric under regularity and separation assumptions. | Derive those hypotheses for the microscopic states used below. |
| 4 | Can clocks predict a different measurement? | Proved in a spherical model | [Twelve probabilities](TwelveProbabilities.md) bound an orbital radius and a shadow angle in a worked example. | Make the predictions from quantum states whose geometry has yet to be identified. |
| 5 | What information can a finite survey miss? | Proved in a spherical model | [48 entries](FiniteMetric.md) constrain both metric coefficients. [Point density](FiniteMatter.md) can still be arbitrarily large. Two sets of 48 can constrain a shell average. | Quantify what independent measurements remove this ambiguity at finite resolution. |
| 6 | How can a probe resolve local matter? | Proved in a limit | [Crossing probes](CrossingProbes.md) at two velocities distinguish density in a short-run limit. | Bound the error for runs of nonzero duration and identify the microscopic source. |
| 7 | What form can a local metric response take? | Conditional | [Four-dimensional classification](../lean/math/Lovelock.lean) restricts natural, regular, symmetric, conserved second-order responses to the Einstein and metric terms. | Obtain a response and its coefficients from quantum dynamics. The classification assumes a metric and a class of operators. |
| 8 | Can clocks source their own evolution? | Conditional | The [coupled model](../lean/math/EventFeedbackCoupled.lean) computes stress from two quantum spins and imposes a local response in a homogeneous spacetime. | Derive that response and control the accuracy of sourcing a classical metric by mean stress. |
| 9 | Can three returns predict a fourth? | Proved in the calibrated flat model | [499/625, 577/625 and 247/625](../lean/math/EventFeedbackReadout.lean) force **601/625** and $\kappa=75/\pi^2$ in the stated phase ranges. An admissible history exists. | The [packet protocol](AdSCylinder.md#two-clocks) now realizes these clocks. Remove the assumed calibration or test it independently. |
| 10 | Does finite precision destroy the prediction? | Proved in the model | [Input errors up to 1/1000](../lean/math/EventFeedbackTolerance.lean) put the fourth return within 7/625 in the worked case. | Prove a bound as a function of input precision, including phases near turning points. |
| 11 | Can curvature mimic a vacuum term? | Proved in the model | [Three paired events](../lean/math/EventFeedbackSeparate.lean) separate coupling, curvature and vacuum term under the stated hypotheses. [Seven readings](../lean/math/EventFeedbackPredict.lean) predict an eighth of **529/625**. | Recover the constants with simultaneous error bars on all inputs. |
| 12 | Can a missed oscillation imitate curvature? | Conditional | [Counting extrema](../lean/math/EventFeedbackCount.lean) gives sign tests even outside the small-parameter regime, given the stated record conditions. | Infer or bound missed counts from finite samples. Keep the counting assumptions visible. |
| 13 | What can entropy measurements establish? | Conditional | [Orbiting clocks](OrbitEntropy.md) and a separate [charged family](ClockEntropy.md) recover quarter-area growth under different assumptions. | Derive the microscopic count and the emission comparison for the physical black hole. |
| 14 | Does a boundary description exist at finite rank? | Proved for oscillators | A [unitary](FiniteHolography.md) matches a matrix oscillator and a constrained fermion model, including time, closed fields and specified drives. | Derive the oscillator restriction and its observables from the physical theories. |
| 15 | Does the droplet give finite-rank physics? | Partial | [Quantizing a hole](HoleMotion.md) improves the leading discrepancy. An [orbital vacancy](Vacancy.md) gives exact far-field transition data in the model. | Derive the occupied-orbital and center prescriptions from bulk dynamics. |
| 16 | Where does a simple classical model fail? | Proved obstruction | [Two high charges](VacancyOrder.md) exclude a common positive position measure with the specified waves from rank 26. [Finite height](FiniteHeight.md) retains charge information. | Find a microscopic prescription that passes these distinct tests simultaneously. |
| 17 | Can a linear field match all matrix transitions? | Proved obstruction | [Quadratic raising](QuadraticTower.md) has a nonzero second-step discrepancy $16(N^2-1)$ from linear creation under the specified normalization. | Account for the extra term in an independently derived bulk observable. |
| 18 | What survives interactions? | Partial | [Spin-chain and string calculations](BMN.md), [dressing](BMNBES.md), [four-loop energies](BMNFour.md) and [wrapping](BMNWrapping.md) agree in specified regimes. | Evaluate the remaining [diagram integral](BMNDiagrams.md) and control the order of limits. |
| 19 | How much scalar information determines a quantum theory? | Conditional | [Separated imaginary-time words](EuclideanWord.md) recover a cyclic theory and its real-time responses for the specified bounded probes. | Construct admissible data on each physical side and prove equality. Control domains of unbounded fields. |
| 20 | Will the source comparison survive removal of cutoffs? | Conditional | [Stability](../lean/math/SmoothedLimitAgree.lean) transfers agreement of regulated tables to smooth responses under the stated conditions. | Obtain convergence and prevent loss of physical states in the limiting construction. |
| 21 | Do independent examples work? | Proved in two dimensions | [Wilson loops, flux, winding and fermion descriptions](EuclideanWord.md) give controlled continuum examples on a spatial circle. | Treat propagating four-dimensional gauge and matter fields. |
| 22 | Can a gauge partition function count strings? | Proved for specified surface sums | [Connected covers](../lean/math/EuclideanWordCovers.lean) and [higher-genus corrections](../lean/math/EuclideanWordGenusFirst.lean) follow in two-dimensional Yang–Mills. | Obtain higher corrections and identify the appropriate string theory for U23. |
| 23 | Which waves on AdS₅ × S⁵ are actually present? | Proved for linearized equations | [Metric and four-form modes](ScalarModes.md) have dimensions $k$ and $k+8$. Their time and circle charges come from differentiation and translations. | Derive the sector and its interactions from the full ten-dimensional theory. |
| 24 | Does the finite rank cutoff follow? | Proved obstruction | The [uncapped free tower](../lean/math/ScalarTower.lean) already has an extra protected state at energy $N+1$. A specified cap gives a [dictionary](../lean/math/ScalarDictionary.lean). | Derive the rank constraint rather than supplying it as a rule. |
| 25 | Do the excited modes carry the right weights? | Proved | [Radial integrals](AdSCylinder.md) and independent binomial coefficients give the same relative weight for every integer $\Delta\ge2$, radial index and angular momentum, including the double root. | Tie the overall scale to an independently normalized microscopic operator. |
| 26 | Does the entire two-point sum agree? | Proved for the scalar kernel | The [uncut sum](../lean/math/AdSCylinderSum.lean) gives $[q/(1-2qt+q^2)]^\Delta$ for complex time ratio of norm below one and all angular cosines $t$. | The [two constructions](AdSCylinder.md#two-hilbert-space-constructions) agree on the generated scalar sector. Compare observables that create several excitations. |
| 27 | Can the same clock run on both sides? | Proved with a supplied response | [Two scalar clocks](../lean/math/CylinderForecast.lean) use gaps 3 and 4. Three boundary returns force a bulk return of **601/625**. Input errors of 1/1000 leave a gap of at least 16/625 from the fixed-scale forecast. | Derive the relation between clock time and geometry. The auxiliary expanding universe and the AdS slice have different roles. |
| 28 | Can quantum probabilities recover an AdS slice? | Proved at fixed dimension | [Normalized packet probabilities](AdSCylinder.md#recovering-an-equal-time-slice) recover the distance on the entire unit hyperbolic sheet. Equal tables are equivalent to a single global isometry matching the labelled points. | Recover the dimension without calibration. Spatial distances alone leave the length unit and dynamics unspecified. |
| 29 | **Paper candidate. Can finite data identify the scalar and predict another return?** | Open | An unknown scaling dimension can be confused with an unknown radial scale if one has only a single return. | Use equalities among measured probabilities to determine directions up to rotation. Prove uniqueness for the dimension and radius, predict one withheld probability and exhibit a failure when a hypothesis is dropped. |
| 30 | Would that test distinguish close models? | Open | [Finite clock tolerances](QuantumFeedback.md) show why exact identities alone are insufficient. | Derive an explicit perturbation bound, separate neighboring dimensions under bounded noise and identify badly conditioned regimes. |
| 31 | Does the model reproduce the finite-$N$ boundary field? | Open | The [traceless oscillator](QuadraticTower.md) has the correct color multiplicity for a quadratic probe. | Construct spacetime-smeared color singlets, match the two-point normalization and calculate a connected four-point test that can disprove a Gaussian extension. |
| 32 | Where do fermions enter? | Open for U23 | [Mass and charge results](../lean/math/MajoranaCharge.lean) and the two-dimensional fermion map answer separate questions. | Supply four adjoint Weyl fermions on the [gauge side](https://arxiv.org/pdf/hep-th/9712211#page=3), the chiral [type IIB content](https://arxiv.org/pdf/1006.1536#page=80), and their supersymmetry relations with bosons. |
| 33 | Do all smooth spacetime sources agree? | Open for U23 | [Source reconstruction](SourceDictionary.md) covers specified probes. The [scalar unitary](../lean/math/CylinderDictionary.lean) also intertwines time, Hamiltonian graphs and driven packet transitions. | Prove convergence for local composite operators, contact terms and arbitrary smooth compactly supported spacetime sources. |
| 34 | Can a quantum state change a measured bulk tide? | Open | The [gravity test](QuantumGravity.md) specifies how to compare a direct quantum prediction with a geometric prediction at fixed detector calibration. | Derive the change in geometry from the same quantum system and verify a prediction outside the reconstruction data. |
| 35 | **Holy grail · Physical boundary theory** | Open | U23 fixes the gauge group, rank and field content. | Construct four-dimensional $\mathcal N=4$ $SU(N)$ super Yang–Mills at every required coupling, including its physical Hilbert space and observables. |
| 36 | **Holy grail · Physical bulk theory** | Open | Linearized ten-dimensional modes and reduced models give consistency tests. | Construct the interacting type IIB theory on AdS₅ × S⁵ with $N$ units of flux, independently of the proposed boundary dictionary. |
| 37 | **Holy grail · Exact AdS/CFT (U23)** | Open | The [target](../todo.txt) and [equivalence predicate](../lean/math/UnsolvedTargets.lean) specify the comparison. | For every finite $N\ge2$ and matched coupling prove one vacuum-preserving unitary intertwines time and the specified observables. Match all normalized smooth-source functionals. |
| 38 | **Holy grail · Quantum gravity from quantum dynamics** | Open | Relational inference, semiclassical feedback and holographic reconstruction each provide part of the test. | Derive dynamical geometry, backreaction, coupling and a regime of validity without putting a bulk metric or its field equation into the starting rules. Check the same detector by independent quantum evolution. |
| 39 | **Holy grail · Black-hole information (U22)** | Open | The [evaporation question](../todo.txt) specifies the asymptotic radiation, remnant and reference-system tests. | Exhibit a qualifying physical model and prove universal recovery or give a qualifying counterexample, with the specified order of limits. |

## What could make a paper

The useful claim to investigate is a **finite inverse problem**. Which
return probabilities would suffice to identify an unknown scaling
dimension, which geometric ambiguities survive, and when can a different
reading be predicted with a certified error? A useful theorem should
include existence, uniqueness up to the actual symmetries, a prediction
withheld from the hypotheses and a counterexample to a weaker protocol.

There is substantial prior work on [generalized free fields in
AdS/CFT](https://arxiv.org/abs/math-ph/0209035), [conformal-state
geometry](https://arxiv.org/abs/2103.06920), [information metrics in
holography](https://arxiv.org/abs/1908.09939) and [hyperbolic distance
matrices](https://arxiv.org/abs/2005.08672). Those are the baselines for
a novelty review. The Lean implementation and the mathematical novelty
of a theorem are separate questions. No priority claim is made.
