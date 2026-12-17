# Derivations in assumption order

This table preserves the original 67 entries and their numbering for reference.
[The current TODO](../todo.txt) lists the outstanding work. Each result links to its Lean declaration.
The last column gives its scope and names the remaining inputs.
The [source predicates](../axioms.txt) are separate propositions about experiments.
A theorem can use only the sources it needs, and every additional model premise still has to be justified.

## Finite quantum reconstruction

[Finite quantum reconstruction](FromAxioms/FiniteSources.lean#L72) now follows from the **strengthened finite forms of A1 through A18**.
For a family of finite real preparation spaces the weighted bit has dimension four.
At every positive size the theorem gives a faithful matrix representation of the original states, effects and reversible changes.
The extra clauses are explicit in [axioms.txt](../axioms.txt). They are new assumptions, not results about the old axioms.

1. A1 and A4 through A9 fix the weights, marginals, available tests and joint tables.
   Lean [identifies the resulting operations](FromAxioms/FiniteLaboratories.lean#L139) with the input family.
2. A10 requires a centered, closed action in the span of the measured probabilities.
   The [span construction](FromAxioms/MeasuredBit.lean#L51) alone would permit an origin moved by the devices.
   A2 supplies inverse devices. The [pair action](FromAxioms/FiniteControls.lean#L103) then realizes exactly the physical changes.
3. A13 permits either idle port. A15 through A18 apply to the same embedding for every complete readout.
   The strengthened A18 also covers a device preserving only the final face of two successive omissions.
4. The [register induction](FromAxioms/FiniteRecords.lean#L128) appends measured bits and proves equality with the diagonal readings,
   including on correlated inputs. [Grouping and routing](FromAxioms/FiniteRecords.lean#L156) use A6 and A14.
   A14 specifies device access whenever the coordinates agree with the observed pair states. The reconstruction establishes such coordinates.

The theorem proves an implication. A simultaneous model of all the strengthened clauses would be a separate existence result.

[Revised A11](FromAxioms/SourceNode.lean#L127) requires a common sector for all pure states of a system and a continuous path of reversible controls between any two of them.
Lean [separates those conclusions](FromAxioms/ControlAssumptions.lean#L22) and transports them through faithful changes of coordinates.
The [former sectorwise rule](FromAxioms/SourceNode.lean#L120) allowed an [identity-only laboratory](FromAxioms/ReconstructionObstruction.lean#L150).
The stronger rule [excludes that example for every labelling](FromAxioms/IdentityControls.lean#L138).
The measured proof no longer needs countability of sector labels, a movable preparation whose label is conserved or a separate common-sector premise for pairs.

**A12 now requires exact discrimination when both errors can be made arbitrarily small.**
Its [approximation clause](FromAxioms/SourceNode.lean#L45) concerns a single test on every preparation at each tolerance.
Its [attainment clause](FromAxioms/SourceNode.lean#L51) concerns a single pair of preparations.
Together they [supply a perfect discriminator](FromAxioms/SourceNode.lean#L68) for any pair on which a valid rule takes the values zero and one.
The [converse](FromAxioms/BitTestLimits.lean#L139) uses compactness of the readings of all valid rules on the span of the preparations.
[Compactness of the two available readings](FromAxioms/BinaryDiscrimination.lean#L20) also suffices for attainment.

Three examples distinguish the claims.

* The [ordinary matrix bit](FromAxioms/MatrixControlPaths.lean#L71) satisfies A10, A11 and the revised A12 together.
* The [noisy matrix laboratory](FromAxioms/UnsharpObstruction.lean#L147) has all density matrices and all unitary controls.
  It satisfies the earlier source list with approximation-only A12, before the finite refinements.
  Its tests [approximate every bit rule](FromAxioms/UnsharpLaboratory.lean#L129) but never distinguish two states perfectly.
  The [new A12 excludes it](FromAxioms/UnsharpObstruction.lean#L143).
* A [test set omitting only the constant half probability](FromAxioms/BitTestLimits.lean#L193) satisfies the revised A12
  and fails uniform closure. This example concerns A12 alone. It makes no claim about the joint experiments.

The proof now obtains a [sharp bit readout](FromAxioms/SharpReadout.lean#L18) directly from A7, A8 and A12 on a nontrivial measured bit.
For [uniqueness of a probability-one state](FromAxioms/BinaryDiscrimination.lean#L62), distinguish the midpoint of two candidates
from a preparation with probability zero. Linearity makes the test certain on both candidates and the omission rule forces them to coincide.
Neither step requires full test closure. The [ranked hypotheses](#ranked-hypotheses-h001h044) record the scope of the earlier results.

The conditional [reconstruction theorem](FromAxioms/SourceReconstruction.lean#L284)
supplies the coordinates used by [operational entropy](FromAxioms/OperationalEntropy.lean#L31).
It builds the [calibrated chart](FromAxioms/MeasuredBit.lean#L71) from the finite A7–A8 readings.
For normalized laboratory tables, the [joint experiment](FromAxioms/LaboratoryPairs.lean#L51)
satisfies A4, A5 in both orders and A9. With the recorded outcomes, it
[extends a complete readout](FromAxioms/JointOutcomes.lean#L120).
The proof derives [exact tests, mixtures and compact test readings](FromAxioms/SourceReconstruction.lean#L268)
at every positive size. It works on the observed operators and needs no path lift to device names.

The source proof constructs the following intermediate data.

* [ReferenceBit](FromAxioms/MeasuredBit.lean#L18) identifies the laboratories and the finite linear readings of a nontrivial bit.
* [Apparatus](FromAxioms/SourceReconstruction.lean#L173) includes A10–A12 on the measured bit,
  normalized joint records, both one-bit idle extensions,
  physical control identifications and [restriction after two omissions](FromAxioms/PairOmissions.lean#L22).
* [Experiments](FromAxioms/SourceReconstruction.lean#L249) applies A11 to the pair group and requires
  [register records and routing](FromAxioms/MeasuredRegisters.lean#L88) in the same coordinates.

**Items 1 and 9 now follow from A11 in the measured model.** Item 1 is the common-label clause.
For item 9 the actions of the actual pair group fix the center, so the A11 paths in linear operators give paths of those same pair actions.
The proof of item 8 uses the actual device group.

**Items 3, 4, 5 and 12 were removed from the TODO.** Item 3 constructs weighted laboratories in the recorded probability tables.
Item 12 now follows from finite reconstruction. Item 4 uses it to give exact tests in the measured chart.
Item 5 uses A15 for the no outcome of each complete binary readout, as in the existing [family of subspaces](FromAxioms/TestExtension.lean#L111).
A15 for a single unrelated test would be insufficient.
Independent charts and arbitrary device labels can still require additional assumptions in alternative proofs.

The reconstruction audit checked the combined Lean sources of 106 modules, including the counterexamples for the former axioms and downstream results.
It covered 751 theorem declarations with source locations, excluding projections, and 1,335 with generated theorems included.
Only `propext`, `Classical.choice` and `Quot.sound` appeared in their logical axiom dependencies.
The main theorem names its source premises directly. The ledger below distinguishes earlier conditional versions.

## Bit states, controls and registers

[The ball theorem](FromAxioms/BitBall.lean#L130) uses A1, A4–A12 and the shared
omissions of A15–A18. It is independent of the full register theorem.
[The geometry](FromAxioms/MeasuredBall.lean) uses mixtures of observed probabilities,
observable control paths and the uniqueness of a maximizing state. A12 supplies
an [available test for every pole](FromAxioms/BitBall.lean#L153). The catalogue
need not contain every valid probability rule.

[Measured pole turns](FromAxioms/ObservedTurns.lean) use the A10 image of
the devices and A11 paths on that image. The measured count makes the
dimension odd. In dimension three transitivity gives the full rotation
group. In higher dimensions the weights give the full group or the
seven-dimensional exceptional action. For any pure state, the proof
identifies all the matrices in the connected group fixing it. The
stabilizer is SO(d−1) or a copy of SU(3) in a frame fixing that pole.
Every matrix in this group is available. The pair bound then uses
independent pole turns, nonnegative probabilities and the dimension of
the shared face. The stabilizer proof uses none of these pair conditions.

[The dimension proof](FromAxioms/FiniteQubit.lean#L114) adds the joint outcomes,
inverse controls, size, local actions and nested omissions needed for the pair
model. Its count fixes the dimension of the original ball. In those coordinates
pure preparations give projectors and the probability of a separating test is
the [trace against its pole projector](FromAxioms/FiniteQubit.lean#L131).
Adding A11 for the pair gives a [single chart for all two-bit effects](FromAxioms/FiniteQubit.lean#L151).

[State symmetries](FromAxioms/MeasuredSymmetries.lean) use this same
orientation for every change of the original pair preparations. Joint
readings separate the states. A1 and the mixture rule extend a proposed
change to a linear map on matrices. Reaching every preparation suffices
for injectivity, overlap preservation and a single choice of orientation.
Conversely, pulling each form back through the chart gives a symmetry
of the preparations. The pair theorem uses no A14 or register
reconstruction. The later `finite_automorphisms` identifies the
implementable branch at every positive size. From dimension two on,
a transpose followed by a unitary conjugation cannot agree with a control
on all preparations.

| Order | Assumption | Lean results | Scope and outstanding inputs |
| --- | --- | --- | --- |
| 1 | `given-single-sector` | [Common label](FromAxioms/SourceNode.lean#L133), [measured bit](FromAxioms/SourceReconstruction.lean#L209) | The revised A11 includes equality of the prescribed labels of any pure pair. It leaves mixed-state labels unrestricted. |
| 2 | `control-lifting` | [`control_lifting`](FromAxioms/LaboratoryNames.lean) | A10.named supplies a compact locally path-connected control group. The image of the reachable settings is clopen in the operator image. The lift concerns the endpoint. See also [disconnected](FromAxioms/BitSectors.lean#L67). |
| 3 | `given-weighted-laboratories` | [`weighted_laboratories`](FromAxioms/OrderedLaboratories.lean#L94), [`local_test`](FromAxioms/OrderedLaboratories.lean#L32) | A1, A4, A5 in both orders and A6 construct the cones, normalized probabilities, conditioning and readout for nonempty labs in their recorded probability tables. Identifying a different laboratory space with these tables takes a calibration. |
| 4 | `given-exact-bit-tests` | [Measured chart](FromAxioms/FiniteTests.lean#L151), [independent chart](FromAxioms/FiniteTests.lean#L142) | A1–A18 construct a reduced chart and realize every valid affine rule in every measured reduction. A separate chart requires agreement on the weight. |
| 5 | `given-single-level-face` | [`unique_yes`](FromAxioms/OneLevel.lean#L136), [`omit_complement`](FromAxioms/BinarySubspaces.lean#L44), [`single_level_face`](FromAxioms/BinarySubspaces.lean#L96) | A1, A4 and A7 for the one-level system beside the bit give at most one one-level state. Apply A15 to the complementary outcome. If the test attains both endpoints, its probability-one state exists and is unique. |
| 6 | `given-pair-face-calibration` | [Recorded cells](FromAxioms/JointOutcomes.lean#L130), [products](FromAxioms/PairRecords.lean#L70), [agreement face](FromAxioms/CalibratedPair.lean#L139), [restriction](FromAxioms/PairReadout.lean#L59) | A6 for the normalized joint table fixes the product probabilities. Omitting 01 and then 10 gives the weighted face, the measured bit test and the A17 extension. Restriction by adjacent applications of A18 works for controls that preserve both faces. |
| 7 | `given-local-pair-actions` | [`all_sizes`](FromAxioms/LocalTableActions.lean#L48), [`characterization`](FromAxioms/LocalTableActions.lean#L103) | Independent action is equivalent to the two idle extensions. The strengthened A13 supplies both orderings starting at a single bit. |
| 8 | `given-pair-control-extension` | [Nested omissions](FromAxioms/PairOmissions.lean#L39), [measured axes](FromAxioms/PairOmissions.lean#L113), [extension](FromAxioms/PairExtensions.lean#L43) | The proof builds the required faces from the measured readout. Actual controls are identified by the device construction. A18 now applies to the composite embedding when the intermediate face moves. |
| 9 | `given-pair-paths` | [Operator paths](FromAxioms/SectorPaths.lean#L19), [pair actions](FromAxioms/PairOperators.lean#L48), [measured paths](FromAxioms/SourceReconstruction.lean#L262) | A11 on the pair control image gives a path through available actions for every ordered pair of pure states. The proof identifies the linear parts with the original centered actions. |
| 10 | `given-proper-level-faces` | [Measured faces](FromAxioms/SourceReconstruction.lean#L162), [complete readouts](FromAxioms/CompleteReadouts.lean#L146), [weighted faces](FromAxioms/CompleteReadouts.lean#L158) | A7, A8 and A12 supply the first readout on a nontrivial measured bit. Normalized joint experiments with A6 extend it to registers. A15 and A16 give the smaller levels and an omitted outcome of probability one somewhere at every step. Matching the normalized records remains an input. |
| 11 | `given-register-calibration` | [Faithfulness](FromAxioms/JointReadings.lean#L64), [prepared inputs](FromAxioms/MeasuredRegisters.lean#L72), [records](FromAxioms/MeasuredRegisters.lean#L94) | The product basis is physically preparable at unit weight if the complete readout agrees on a finite basis of laboratory preparations. Agreement of those readings, A6 and A14 in the same coordinates remain inputs. |
| 12 | `given-test-limit-closure` | [Closure from A1–A18](FromAxioms/FiniteTests.lean#L129), [finite basis](FromAxioms/FiniteTests.lean#L23), [A12 alone](FromAxioms/BitTestLimits.lean#L193) | At every positive finite size the original tests have compact readings. Limits on one physical basis determine a unique available test. This proves both closure predicates after reconstruction. A12 alone permits omission of the constant half test. |
| 13 | `weight-calibration` | [`weight_calibration`](FromAxioms/LaboratoryNames.lean) | A6.chart checks a test and its complement on a spanning set. Linearity fixes the total on the whole preparation space. [Changing the unit](FromAxioms/LaboratoryCalibration.lean) can defeat calibration without this check. |
| 14 | `given-laboratory-dynamics` | [Composition](FromAxioms/LaboratoryCalibration.lean#L101), [circuits](FromAxioms/MeasuredCircuits.lean#L72) | After reconstruction, every finite circuit of unitary gates has a unique action on the laboratory span. This uniqueness concerns the action alone. The result depends on the earlier control inputs. |

## Ranked hypotheses H001–H044

These IDs refer to the [ranked snapshot](../hypotheses.txt) through `0757bf1`.
Several entries describe alternative ways to prove the same result.
The scope column identifies where each statement holds and what still has to be supplied.

| IDs | Lean results | Scope |
| --- | --- | --- |
| H001 | [Continuity on mixtures](FromAxioms/SectorContinuity.lean#L31) | Under A1, continuity into a totally disconnected space is equivalent to constancy on every preparation. A11 specifies labels only on pure states. |
| H002–H003 | [Pure-state continuity](FromAxioms/SectorContinuity.lean#L112), [connectedness](FromAxioms/SectorContinuity.lean#L120) | A11 makes the prescribed label continuous on pure states. Convexity, invariance and the A11 path give a connected subset of pure states through any two of them. No local resolution or dimension bound is needed. |
| H004–H006 | [Observed controls](FromAxioms/ControlReadings.lean#L114), [continuity](FromAxioms/ControlReadings.lean#L88), [lifting](FromAxioms/ControlReadings.lean#L98), [faithfulness](FromAxioms/ControlReadings.lean#L104) | All three hold on the realized operator group. On the original devices, A10 and finite geometry turn continuous separating readings into H004–H005. When the readings determine the topology, paths lift even with duplicate implementations. H006 also needs distinguishable device names. |
| H007 | [Constructed chart](FromAxioms/ProbabilityChart.lean#L111) | For a nonempty normalized laboratory with matching linear A7 and A8 readings, the chart has full-dimensional compact image and exactly the laboratory total. All the original coordinates can be recovered. |
| H008 | [Joint table](FromAxioms/JointReadings.lean#L52), [faithfulness](FromAxioms/JointReadings.lean#L64) | With a test on each side and matching four-outcome records, A6 builds the linear table and A9 makes it faithful. H008 holds in this presentation. An arbitrary outside table must still be identified with the experiment. |
| H009–H012, H023 | [Normalization and span](FromAxioms/RegisterProbes.lean#L20) | These hold for the actual observed family at every size with its own weights. They require no independent calibration of those weights. |
| H013, H015 | [Weight criterion](FromAxioms/RegisterProbes.lean#L83), [normalized records](FromAxioms/RegisterReadout.lean#L43) | At each width the product weight identity is equivalent to unit weight on a finite product basis. Normalized recorded probabilities agreeing on product inputs also imply it. |
| H014, H016 | [Pauli correlations](FromAxioms/RegisterProbes.lean#L95), [diagonal readout](FromAxioms/RegisterProbes.lean#L117) | Full matrix equality follows from Hermiticity and matching real Pauli correlations on that basis. The [register proof](FromAxioms/FiniteRecords.lean#L128) derives the diagonal probabilities on the whole span. |
| H017–H019 | [Routing](FromAxioms/RegisterProbes.lean#L106), [linear comparisons](FromAxioms/RegisterProbes.lean#L71) | Agreement of all laboratory test readings on the outputs of the finite basis gives H017. H018 and H019 are equivalent to agreement on the same basis. Agreement of the recorded probabilities follows from the register proof. A14 supplies the pair routing law. |
| H020–H022 | [Original finite family](FromAxioms/FiniteTests.lean#L129), [all positive sizes](FromAxioms/ReadoutReconstruction.lean#L67), [compactness criterion](FromAxioms/EffectReadings.lean#L34) | The measured reconstruction derives exact mixtures, limit closure and compact test readings from the finite clauses. With A12, H021 implies H022 even if the preparations span only a subspace. The reverse implication uses H023. |
| H024, H026 | [Settings](FromAxioms/EffectReadings.lean#L40) | H022 and H023 yield a compact parameter space of measured responses with continuous evaluation on every preparation. |
| H025, H027 | [Finite menu obstruction](FromAxioms/EffectReadings.lean#L63), [continuous settings](FromAxioms/FaceMotion.lean#L18) | H027 follows for a fixed affine response after an operator. H025 remains open in general. A finite menu of fixed tests preceded only by onto controls cannot approximate every constant probability on a nonempty normalized system. |
| H028 | [Transfer](FromAxioms/FaceMotion.lean#L54), [direct omission](FromAxioms/BinarySubspaces.lean#L63) | The transfer follows for a sharp reference test when A11 actions are implemented in the calibrated bit. Applying A15 separately to each binary readout bypasses this transfer for item 5. |
| H029 | [Recorded disagreement](FromAxioms/JointReadings.lean#L132), [products](FromAxioms/PairRecords.lean#L70), [weighted agreement face](FromAxioms/CalibratedPair.lean#L139) | The grouped unequal outcomes define the disagreement test. The normalized laboratory table and A6 supply the product probabilities and identify the same test throughout the embedding. |
| H030–H032 | [Generators](FromAxioms/MeasuredCircuits.lean#L54), [finite words](FromAxioms/MeasuredCircuits.lean#L60), [execution](FromAxioms/MeasuredCircuits.lean#L72) | The reconstructed coordinates are injective and implement every unitary circuit and subsequent test. This proves the three conditions for those circuits. Using the conclusion to supply the original control data would be circular. |
| H033–H039, D01 | [Local actions](FromAxioms/PairOperators.lean#L68), [joint action](FromAxioms/LocalTableActions.lean#L81), [reverse order](FromAxioms/LocalTableActions.lean#L65), [swap](FromAxioms/LocalTableActions.lean#L74) | H033–H034 give idle extensions on both sides. Together with bit lifts and the identification of actual pair devices they give H038 for the composed action. A10 supplies the exact bit action. The [device construction](FromAxioms/FiniteControls.lean#L103) proves both directions for pairs. H035 and H039 are alternative ways of supplying the right idle action. |
| H040–H044 | [Presentation](FromAxioms/PairOperators.lean#L75), [omissions](FromAxioms/PairOmissions.lean#L39), [axes](FromAxioms/PairOmissions.lean#L113), [stabilizer](FromAxioms/PairExtensions.lean#L43) | H040 follows from physical identification, normalization and the fixed center. A15 gives H041 and the recorded zeros give H042. For H043, A17 extends through each of the two inclusions. Restriction to the final face uses [nested A18](FromAxioms/FiniteControls.lean#L36). H044 follows from faithfulness for a change stabilizing the indicated chart face. |

## Signals, interactions and matter

| Order | Assumption | Lean results | Scope and outstanding inputs |
| --- | --- | --- | --- |
| 15 | `signal-access` | [`maximum`, `signal_access`](FromAxioms/RecordSignals.lean), [one-way example](FromAxioms/SignalCalibration.lean#L45) | A19.records supplies local handoff, event separation and relay. A21.trials supplies a moving record, closed speeds and replay. With A20 and the general A21 bound this gives a sharp speed and the closed cone. |
| 16 | `inertial-frame-action` | [`signal_relay`, `inertial_frame_action`](FromAxioms/RecordSignals.lean), [time reversal](FromAxioms/SignalCalibration.lean#L82) | The general A19 comparison makes the derived relay bit common to all observers. Each chart is bijective and every generated change preserves and reflects time order. The [A19 rod test](FromAxioms/FrameReadings.lean) gives reciprocal rates and the boost formula for aligned changes. The [massive clock](FromAxioms/MassReadings.lean) supplies rest frames and the rest rate. It gives the free action and the mass shell in moving frames. |
| 17 | `scattering-process` | [`scattering_process`](FromAxioms/ScatteringReadings.lean) | A19.scattering gives isolated external and internal probes and two phase readings. The inverses, hard differentiability and measured first variation follow. The A19 frame comparison yields TreePoles.Scattering for a detectable hard signal. [Resonant internal fields](FromAxioms/InternalResponse.lean) can add poles. |
| 18 | `static-response` | [`static_response`](FromAxioms/ChannelReadings.lean) | The A26 bound persists in the isolation limit. A25 then forces a nonzero coupling without a perfect screen or an exact expansion of the bare signal. |
| 19 | `collision-tests` | [`collision_tests`](FromAxioms/ChannelReadings.lean) | A19 equates calibrated binary readings for one transverse shift. Nonzero deflection gives equality along each tested link and the full tests in both directions. Connectivity remains separate. |
| 20 | `connected-collisions` | [`connected_collisions`, `universal`](FromAxioms/CollisionCell.lean) | A19.closedCell measures a common profile after a unit impulse. Isolated components would retain a two-unit difference. The same links enter the A19 collision test. Two separated pairs show why that test alone is insufficient. |
| 21 | `regular-metric-response` | [`regular_metric_response`, `low_energy`](FromAxioms/MetricReadings.lean), [`contact`](FromAxioms/FieldCalibration.lean#L21) | A19.metric supplies finite drive tests and a jointly C⁵ detector near zero. Its derivative is the unique measured response. The weak limit removes quadratic imbalances. An identity contact term fails these tests. [Packet translations](FromAxioms/WaveReadings.lean) give coverage for this same detector. |
| 22 | `wave-spectrum` | [`wave_spectrum`, `reciprocity`, `linearized_einstein`, `tensor_limit`](FromAxioms/WaveReadings.lean), [`uncovered`](FromAxioms/FieldCalibration.lean#L30) | For A19.metric, each observable wave appears up to sign in a helicity or curvature packet. An arbitrary invariant singleton can miss waves. A22.packetClock identifies the time distributions with one physical generator. A22 gives a common floor, fixing the linearized Einstein operator up to a nonzero factor. |
| 23 | `two-derivative-electromagnetism` | [`two_derivative_electromagnetism`](FromAxioms/VectorReadings.lean) | A19.flux determines the flat response from first derivatives of field strength. Closedness and A22.vectorTrials give the exact trial bound. The current experiment in row 25 determines the light mass. |
| 24 | `stationary-time-law` | [`stationary_time_law`](FromAxioms/HilbertClocks.lean) | Overlap preservation and measurable, countably resolved comparisons in A19 give a strongly continuous unitary group and its unique generator. |
| 25 | `free-light-mode` | [`test_iff`, `free_light_mode`, `flat`, `examples`](FromAxioms/LightReadings.lean), [`static_iff_light`](FromAxioms/FieldCalibration.lean#L117) | With A19.flux and A22 trial calibration, a positive light mass squared u bounds the reading by q²/u. A19.currentTest rules this out. Zero mass gives both the homogeneous solution and a free wave with nonzero field strength. The older tests alone allow either mass branch. |
| 26 | `fermion-family` | [`fermion_family`, `minimal_needed`, `measured_cancellation`](FromAxioms/FamilyReadings.lean), [`content`](FromAxioms/MatterCalibration.lean#L18) | The minimal 15-state scan of A19 determines the five multiplets up to permutation. A removable inert pair permits two colours. The extra right-handed neutrino passes the anomaly test for some charges but fails the census. The two A19 pickup tests supply the polarization limits in row 27. |
| 27 | `polarization-intensities` | [`trials_iff`, `polarization_intensities`, `cancellation`, `measured_charges`](FromAxioms/TorusReadings.lean), [`calibrated`, `saturation_counterexample`](FromAxioms/PolarizationReadings.lean) | The finite A19 pickup trials force zero net charge in the limit. The two reference margins control interference. Both signs on both ordinary arrays follow, even away from the sampled sizes. A growing offset can defeat this without a margin. |
| 28 | `horizon-thermometry` | [`rates`, `equilibrium`, `thermometry`, `continuum`, `horizon_temperature`](FromAxioms/HorizonReadings.lean) | The accelerated scalar mode gives both vacuum orderings. A resonant two-level detector with the same contact in both directions has a unique Gibbs equilibrium. Finite packets attain the ratio in the narrow-band limit. The Schwarzschild state remains separate. |
| 29 | `charged-species` | [`charged_species`, `sharp`, `like_charge_exchange`, `maxwell_energy`, `coulomb`, `electron_exchange`](FromAxioms/ChargeReadings.lean) | A19 gives a matched charge with magnitude at least half a weak step and positive static exchange for like charges. The pickup tests identify the electron. The absolute charge unit is free. |

## Geometry, entropy and fields

| Order | Assumption | Lean results | Scope and outstanding inputs |
| --- | --- | --- | --- |
| 30 | `ads-einstein-equation` | [`equation_iff`, `negative_iff`, `ads_einstein_equation`, `bondi_vacuum`, `unique_metric`, `boundary`](FromAxioms/AdSReadings.lean) | The smooth AdS metric fixes Λ uniquely. It is negative exactly in spacetime dimension at least three. In the three-dimensional Bondi family the two profiles determine a unique subleading vacuum solution. A19 to A21 fix the signal units for its propagation. |
| 31 | `null-generator` | [`null_generator`](FromAxioms/LocalGenerators.lean) | A19.nullChart supplies initial data. Local metric evolution gives an arc of positive length and its transported screen. An arbitrary prescribed length would need continuation. |
| 32 | `given-stationary-horizon-correlator` | [`period`](FromAxioms/HorizonCalibration.lean#L73) | The Rindler scaling identity determines the least positive Killing-time period. Existence and regularity of the full Hartle–Hawking state remain open here. |
| 33 | `modular-spectrum` | [`exponential`, `rotate_cell`, `finite_sum`, `cycle`, `modular`, `thermal`, `modular_spectrum`, `horizon`](FromAxioms/BoundaryReadings.lean) | A19.boundaryTest gives the conformal stress rule, a common plane vacuum, convergent thermal traces and rotating local weights on finite grids. The Schwarzian gives the shift. A bijection of sites and faces gives cycle exchange in the limit, for complex moduli and independent real temperatures. The BTZ estimate uses the resulting spectrum at large chiral energies. |
| 34 | `spacelike-commutation` | [Field locality](FromAxioms/FieldLocality.lean#L167), [represented algebras](FromAxioms/FieldLocality.lean#L217), [timing alone](FromAxioms/FieldLocality.lean#L237) | A20 now counts changes in binary field experiments as controlled influences. A21 excludes them outside one common cone. Two phases recover the complex expectation. The unitary span gives commutation, and summing all local outcomes preserves remote matrix elements. The previous timing clauses alone allow an empty link list and a changed bit. |
| 35 | `entropy-flux-bounds` | [`relative`, `bound`, `smooth`, `rate`, `entropy_flux_bounds`, `stationary`, `integrated`, `conditions`, `projection`](FromAxioms/EntropyReadings.lean) | A19.fluxTest calibrates the entropy and reference readings on cuts and small steps. Finite relative entropy and passage to the limit give the two inequalities. Metric stationarity, regular geometry and integrability remain explicit in the applications. |
| 36 | `capture-heat-bound` | [`identity`, `estimates`, `error_bound`, `first_law`, `heat`, `capacity`](FromAxioms/CaptureReadings.lean) | On a regular twist-free affine interval starting at the bifurcation surface and ending at a stationary cut, uniformly first-order expansion and shear give a quadratic optical error. The independent A19.captureTest compares the entropy lost outside with the inverse Hawking temperature and gives the local heat law. |
| 37 | `fixed-area-capture` | [`erased`, `fits`, `fixed_area_capture`, `capacity`](FromAxioms/ShellReadings.lean) | A19.closedCapture provides an available protocol, conserved mass and the exterior entropy balance. The common final readout has zero entropy. The enclosing shell bounds the final area, and A19.captureTest then gives the capacity estimate. |
| 38 | `given-free-field-modes` | [`copies`](FromAxioms/EnergyTests.lean#L29), [`test_current`](FromAxioms/MaxwellModes.lean#L170), [`spacelike_locality`](FromAxioms/PhotonField.lean#L122), [`uniqueness`](FromAxioms/WightmanDomain.lean#L189), [`isolated_pole`](FromAxioms/ConnectedSpectrum.lean#L157), [`reeh_schlieder`](FromAxioms/LocalVacuumCyclicity.lean#L124), [`rigidity`](FromAxioms/HaagRigidity.lean#L141) | [Smooth Fourier tests](FromAxioms/WordReadings.lean) imply forward support of every diagonal word. A22.repeatable on its compact windows supplies those tests in the reconstructed model. The connected mass measure is unique for each smearing. The common unsmeared representation remains open. Earlier results cover current coupling, locality, reconstruction, poles, cyclicity and rigidity under their own hypotheses. A derivation covering all the listed field models remains open. [TaggedReadings.realizes and exchange](FromAxioms/TaggedReadings.lean) construct the tagged observables from separate A19 pulse tests, then apply A20 and A21 to the calibrated free modes. |
| 39 | `action-symmetries` | [`contractions`, `action_symmetries`, `covariant`, `source_readings`, `finite`, `leading`](FromAxioms/ActionReadings.lean) | The A19 spin, gauge and reversal tests supply the symmetries of supported terms and conjugate Yukawa evaluations. Separate source comparisons construct the linear readouts and allowed vertices. The leading estimate uses the A19 finite-selection bound. |
| 40 | `convergent-local-expansion` | [`absolute_real`, `absolute_complex`, `convergent_local_expansion`, `rescaled`](FromAxioms/ExpansionReadings.lean) | A19.fixedGain bounds both quadratures of every finite selection. Splitting by sign gives absolute convergence and the bound persists across both unit rescalings. |
| 41 | `stable-quadratic-energy` | [`symmetric`, `kinetic`, `trial`, `stable_quadratic_energy`, `heavy_mass_expansion`](FromAxioms/WorkReadings.lean) | A19.work compares paths and calibrates inertia. A22.finiteTrials approximates the measured work with a fixed closed spectrum. Its floor gives stability. On the massive subspace the convergent response solves the measured equation uniquely. |
| 42 | `localized-record` | [`bound`, `positive`, `cover`, `localized_record`, `crosses`](FromAxioms/StorageReadings.lean) | For a finite array the A19.storage test reads joint entropy in cells within the ray lengths. The uniform message marginal bounds individual probabilities. This supplies the record used in the crossing theorem. |
| 43 | `closed-entropy-current` | [`second_law`, `along`, `sides`, `closed_entropy_current`, `crosses`, `area`](FromAxioms/SealedReadings.lean) | On an A19.sealedArray, finite entropy probes give the local second law. End flow vanishes and transverse exchanges cancel in pairs. The resulting closed current transports the stored message and supports the area estimate with the separate optical tests. |
| 44 | `opposing-light-sheets` | [`boost`, `opposing_light_sheets`, `budgets`, `least`, `width_bound`, `shear_free_width`](FromAxioms/SlabReadings.lean) | The two A19 scans agree on initial entropy and production. Sealed balance gives equal totals. The maximum of the two reflected focusing profiles gives their least common allowance. A finite boost rescales the two fluxes and width. |
| 45 | `given-jacobson-heat-law` | [`Probe.relative`, `Probe.variations`, `Probe.identify`, `Probe.heat_variation`, `balance`, `jacobson_heat_law`, `einstein`](FromAxioms/RindlerReadings.lean) | Finite positive smooth channels give two-sided derivatives and nonnegative relative entropy. Pairwise thermal ratios identify the modular response up to a constant that cancels. Applying this to a horizon still requires the thermal probe and its stress and area readings. |
| 46 | `btz-thermal-reference` | [`regular_iff`, `count_limit`, `scaled`, `btz_thermal_reference`, `page`](FromAxioms/BTZReadings.lean) | For a nonextremal BTZ hole the corotating circle has a unique regular temperature. In the A19 boundary experiment the entropy is the limiting log window count per unit scale. This gives the first law along every positive scaling ray, continuity down to zero and the two-saddle comparison. |
| 47 | `given-ryu-takayanagi` | [`replica`](FromAxioms/EntropyVariations.lean#L71), [`interval`](FromAxioms/EntropyVariations.lean#L81) | Stationarity and the replica defect formula yield length divided by 4Gℏ. The action decomposition and selection of the homologous minimum are hypotheses. |

## Field tests, spectra and particle models

| Order | Assumption | Lean results | Scope and outstanding inputs |
| --- | --- | --- | --- |
| 48 | `given-interacting-field-model` | [`involution`](FromAxioms/FieldPulses.lean#L18) | For injectively labelled bounded operators, adjoint closure makes the component map involutive. The interacting domain, cyclicity, spin data and spectrum still need construction. |
| 49 | `given-paired-field-access` | [`two_phases`](FromAxioms/FieldPulses.lean#L42) | Two unitary pulse derivatives recover a bounded operator. Local implementation, spatial translations and the experimental interference readout remain inputs. [Paired no-disturbance](FromAxioms/PulseCausality.lean#L31) follows from A20 and A21 when separated supports lie outside the resulting cone. |
| 50 | `given-spacelike-field-tests` | [`profile`](FromAxioms/FieldPulses.lean#L59) | A Gaussian supplies a bounded continuous normalized transverse profile and the required pointwise limit. The longitudinal Fourier condition and real spacelike test pairs remain. |
| 51 | `given-convergent-laboratory-data` | [`convergent`](FromAxioms/LaboratorySpectra.lean#L25) | Summable successive errors imply convergence of every history average for supplied finite representations and preparations. |
| 52 | `given-history-translation-spectra` | [`stationary`](FromAxioms/LaboratorySpectra.lean#L35), [`positivity`](FromAxioms/WindowEnergy.lean#L44) | Vanishing average shifts imply translation invariance of the limit. The spectral-window result needs realizable energies. Separation, generation and integrable spectral representations remain inputs. |
| 53 | `given-electroweak-parameters` | [`distinct_iff`](FromAxioms/LaboratorySpectra.lean#L51) | For positive vacuum scale, distinct masses are equivalent to distinct Yukawa singular values. The field content, couplings, vacuum and matrices still require input. |
| 54 | `given-collider-response-scale` | [`coupled`](FromAxioms/LaboratorySpectra.lean#L66), [`collider_bound`](FromAxioms/LaboratorySpectra.lean#L85) | The heavy equation, Planck-scale gap and mixing bound yield the response estimate through 13.6 TeV. The gap and mixing bound are physical hypotheses. |
| 55 | `given-scalar-wedge-vacuum` | [`vacuum`](FromAxioms/WeylConstruction.lean#L61) | A total family of vectors with the Gaussian Gram kernel yields Weyl operators and a cyclic Gaussian vacuum. The kernel realization and invariant tempered spectrum remain inputs. |
| 56 | `given-stationary-horizon-geometry` | [`zeroth_law`](FromAxioms/StationaryGeometry.lean#L14), [`fixed`](FromAxioms/StationaryGeometry.lean#L31) | Parallel transport of the squared boost rate with a fixed orientation gives constant surface gravity. The local boost model supplies a fixed surface. The field equations and full Wald geometry remain. |
| 57 | `given-neutral-decay-model` | [`at_resolution`](FromAxioms/InclusiveDecay.lean#L21), [`total_width`](FromAxioms/InclusiveDecay.lean#L26) | For the specified channel rates, the inclusive sum is invariant under unitary mixing at finite resolution and has the stated width limit. The rate model and accessible species require input. |

## Transport, observers and charge probes

| Order | Assumption | Lean results | Scope and outstanding inputs |
| --- | --- | --- | --- |
| 58 | `given-radiation-background` | [`abundance`](FromAxioms/GasCalibration.lean#L57), [`nonnegative`](FromAxioms/GasCalibration.lean#L22) | The expanding abundance remains nonnegative for positive rates, given expansion, balance and an equilibrium start. The bath law and residual-rate bound remain inputs. |
| 59 | `given-boltzmann-equation` | [`boltzmann`](FromAxioms/GasCalibration.lean#L86) | An explicit positive stationary Gibbs distribution solves the elastic collision equation, has integrable collision terms and constant entropy current. General nonequilibrium transport requires more. |
| 60 | `given-gas-sheet-controls` | [`controls`](FromAxioms/GasCalibration.lean#L104), [`gas_conditions`](FromAxioms/FluxCalibration.lean#L44) | A finite stationary gas supplies finite moments and derivative controls using A22, level inclusion, the mass shell and an initial cut bound. The focusing geometry still needs proof. |
| 61 | `given-radiation-profile` | [`rate`, `radiation_profile`](FromAxioms/RadiationReadings.lean) | For varying radiation, a thermal clock bounding fractional changes gives both derivative estimates. The smooth scan and clock comparisons are inputs. |
| 62 | `given-radiation-cut` | [`choose`, `radiation_cut`, `flux`](FromAxioms/RadiationReadings.lean) | A sufficiently long scan with a thermal frequency floor and a twofold cap on intensity growth has an explicit cut. It gives both flux bounds for a regular sourced beam. The duration and intensity controls remain inputs. |
| 63 | `isolated-rest-frame-slab` | [`conserved`, `minimizing`, `isolated_rest_frame_slab`, `reflected`](FromAxioms/SlabReadings.lean) | Local calibrated stress readings give conservation. Paired internal transfers cancel. A future timelike body in an energy-minimizing frame has zero spatial momentum. The two beams sample the same cells in reverse order. |
| 64 | `observer-energy-positivity` | [`nonnegative`, `positivity`, `support`, `particle_floor`, `spectrum`, `forbidden`, `classification`, `single_insufficient`](FromAxioms/ObserverReadings.lean) | A22.repeatable permits arbitrarily large preparations in a fixed bounded spectrum. A negative reading would violate its lower bound. This gives the window test and normalized particle floor. The original single-window counterexample fails repeatability. |
| 65 | `given-chiral-measure-invariance` | [`charges`](FromAxioms/ChiralExperiments.lean#L29), [`measure_iff`](FromAxioms/ChiralExperiments.lean#L57), [`experiments`](FromAxioms/ChiralExperiments.lean#L69), [`colour_test`](FromAxioms/ChiralArrays.lean) | The static pair’s neutrality determines the minimal family charges if its two particle count vectors are independent and charge is additive. This gives invariance for identical copies in every background. [The measured family](FromAxioms/TorusReadings.lean) now has invariance in all backgrounds from A19. General multiplet selection remains open. A triplet and three opposite-handed singlets with unit hypercharge pass both A19 polarization tests and admit both fluxes. Their regulated measure fails a colour rotation. |
| 66 | `given-chiral-flux-balance` | [`experiments`](FromAxioms/ChiralExperiments.lean#L69), [`dependent`](FromAxioms/ChiralExperiments.lean#L90), [`flux_of_periods`](FromAxioms/ChiralArrays.lean) | [A19](FromAxioms/TorusReadings.lean) supplies compatible fluxes for copies of the measured family and arbitrary normalized profiles. A19.polarization gives exact fluxes if each phase returns after some whole number of turns. The proof constructs a common denominator. With 1 ± √2 and fourteen opposite-handed unit charges, irrational_test passes the two A19 probes but no exact flux is possible. |
| 67 | `given-frame-detector-sources` | [`experiments`](FromAxioms/ChiralExperiments.lean#L69), [`reconstructed`](FromAxioms/ChiralExperiments.lean#L124), [`detector_sources`](FromAxioms/ChiralArrays.lean) | The calibrated charges give both A19 probe constructions. With the reconstruction rules, one meter suffices for every positive number of copies. [A19](FromAxioms/TorusReadings.lean) also gives currents on compatible arrays of the measured family for any such meter. Availability of sources outside that model remains separate. For rational hypercharges the A19 polarization experiment gives both fluxes, hence both detectors by FrameDetector.gauss. The same equivalence rules out both detectors for the irrational example. |
