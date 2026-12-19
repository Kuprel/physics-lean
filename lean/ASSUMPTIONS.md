# Which assumptions do the proofs use?

The [registry](results.tsv) names **25 physical laws**. Each is a
predicate applied to specified experimental data. Lean checks which
conclusions follow from the inputs of each theorem. The three logical
axioms used by Lean are counted separately.

## Seven groups of physical laws

| Group | IDs | What is specified |
|---|---|---|
| Preparations and tests | A1–A3 | Mixing states, testing after a change and grouping recorded outcomes |
| A reference bit | A4–A8 | Distinguishing states, closure of the readings, approximation and exact discrimination |
| Composite systems | A9–A11 | Joint preparations, conditional states and local tomography |
| Physical controls | A12–A14 | Control limits, continuous motion of pure states and placement of an idle bit |
| Removing an outcome | A15–A19 | A faithful map onto the zero-outcome face, test restriction and the two directions of control transfer |
| Spacetime and clocks | A20–A23 | Frame agreement, forward influences, a common speed bound and measurable readings |
| Energy | A24–A25 | Spectral lower bounds and repeated preparations |

The [finite reconstruction](physics/NormalizedReconstruction.lean) uses
the first five groups. The [clock theorem](physics/SchrodingerEvolution.lean)
also uses A20 and A23. Each experiment specifies which systems, tests
and changes the laws apply to. A consequence in one model may still
require a hypothesis for another class of experiments.

The [normalized matrix laboratory](physics/MatrixNormalized.lean)
uses trace weights and joint matrix tables. Its
[control and omission proofs](physics/MatrixReconstructionInputs.lean)
apply P5 to that same family in every positive dimension. The
[clock and CHSH examples](physics/MatrixApplications.lean) apply P11
to a rotating qubit and P14 to noisy singlets. These examples establish
that the listed assumptions can hold together. The general theorems
remain conditional on the laws of the laboratory under consideration.

The number of laws used does not measure their strength. A20 equates
readings across frames for a specified protocol. Even a single equality
of complex numbers can be expressed this way, as
[`ActionReadings.same_iff`](physics/QuadratureReadings.lean) shows.
For bundled inputs, compare the individual equations exposed by
[`experiment_iff`](physics/EntropyReadings.lean),
[`heat_iff`](physics/CaptureReadings.lean) and
[`family_test_iff`](physics/FamilyReadings.lean).

## Reusable results behind the P nodes

The second column lists A references of a reusable entry point. An
empty list still leaves the mathematical hypotheses in the last column.
A coordinate calibration or a specified family of devices can carry
substantial information about the experiment.

| Application and registered laws | Reusable entry point and remaining laws | What suffices |
|---|---|---|
| P1 · A14 | [`gates_of_pure_readings`](math/OperationalRegisters.lean) · none | At the requested width, realize every two-site unitary between bit zero and each other site on pure product inputs. Keep the one-bit calibration, units and zero preparation. The [Pauli expansion](math/LocalExperiments.lean) extends the action to all Hermitian matrices. |
| P4 · A3, A15–A19 | [`extension_of_readout`](physics/PairOmissions.lean) · A16, A18, A19 | Supply the calibrated joint readout. Use the exact face images and extensions only for omitting 00 followed by 01 or 11. Restriction is needed on the composite face. [Transporting zero sets](math/PairOmissions.lean) needs no injectivity of the inclusion. The chart still has to be faithful. |
| P15 · A24, A25 | [`A25.samples_nonnegative_of_tail`](physics/SampleBounds.lean) · A25 | For every positive tolerance, sufficiently large prepared batches lose at most that tolerance per copy relative to the vacuum. [`noLinearLoss_iff`](math/RepeatedSamples.lean) characterizes this condition by the signs of all approachable rates. The example with total loss m at size m² rules out even a floor on all prepared totals. |
| P18 · A20 | [`causal_iff_certain`](math/SignalCalibration.lean) · none | Given calibrated relay tests, a pair of charts preserves and reflects strict causal order exactly when their probability-one events agree. [Two identity charts](physics/SignalCalibration.lean) can disagree on other probabilities. |
| P24 · A24 | [`static_iff_light_general`](math/FieldCalibration.lean) · none | The static and propagating tests both mean that the light mass coefficient is zero. P24 uses the lower bounds on the six probe spectra for gauge invariance and the heavy longitudinal coefficient. [Two examples](physics/FieldCalibration.lean) show that one generator suffices and that the comparisons alone allow a static mode without gauge invariance. |
| P26 · A20 | [`family_of_two_shifts`](math/FrameDetector.lean) · none | For each of the two family probes in arbitrarily large volumes, neither of the two opposite shifts may increase the detector probability along its own sequence of positive frequencies approaching zero. The contrast forces zero net charge. A single shift can miss a charged beam. For any allowed matter list and a positive number of copies, the probes at weak weights u = 0 and u = 1 (no colour background) force the cubic and weak sums to vanish, by [`sums_of_two_shifts`](math/FrameDetector.lean). They need not see the gravitational sum, as [`gravity_unseen`](physics/FrameDetector.lean) shows, so P26 keeps the two-parameter family. |
| [P31](physics/StateFromTests.lean) · A11 | [`deterministic_reference`](math/ReferenceStates.lean) · none | Joint cells with marginals p and b fill the interval from max(0, p+b−1) to min(p, b). Its width is min(p, 1−p, b, 1−b). A fixed deterministic reading vector collapses each interval, even if the reference label varies. Recovering just the first marginal on these records is equivalent to separation of the original preparations. |
| [P32](physics/IdlePlacement.lean) · A14 | [`lift_to`](math/IdleProducts.lean) · none | Starting with an implemented pair device, insert before its second port until that port reaches the chosen partner. Append the other bits. This needs one extension per step and common axes only through the chosen site. |
| [P33](physics/RegisterAscent.lean) · A13, A18 | [`turns_to`](math/ControlAscent.lean) · none | On matrix state spaces, all bit gates and extensions from two distinct coordinate faces per step give all unitary gates through the target dimension. The [bit result](math/BitTurns.lean) derives its starting gates from transitive unitary motion. |

### What the three new results require

**P31.** The [binary table proof](math/ReferenceStates.lean) shows that
the marginals force the product probability exactly when at least one
event is deterministic. For a sharp example, fix the first marginal at
one half. Let two preparations use opposite endpoints of each allowed
interval. A single mixed reference reading distinguishes their joint
tables. They satisfy [A9 and A11](physics/StateFromTests.lean) while
the first system's tests give the same readings for both preparations.
This describes the limit of separation by pairing and tomography alone.

**P32.** The [site calculation](math/IdleRoutes.lean) characterizes
every sequence of the two allowed insertions. Until the second port
reaches the target, each insertion must precede the last site. The next
insertion, if needed, must be an append. Thereafter either position
preserves that site. Appending for the remaining steps avoids any extra
coordinate matching in the [product proof](math/IdleProducts.lean).

**P33.** Once the first face supports every unitary action on it,
[one specified gate](math/TwoOmissions.lean) on the second face is
enough. Choose a retained ray distinct from the two omitted rays. In
the second face exchange it with the first omitted ray, pull this
action back through the chart and choose a square root. Extending
that one gate is equivalent to having every unitary conjugation in
the larger space. The gate is chosen before the larger controls are
known. A18 on the second chart supplies this extension.

## Independence within a specified experiment

Each row has Lean witnesses violating each listed clause in turn while
satisfying the other clauses **in that row**. These results concern the
indicated instances of the laws. They do not provide a model satisfying
24 laws while violating the remaining one.

| Laws | Common setting and limits of the result |
|---|---|
| [A1, A2, A3, A7, A8](physics/TestConditions.lean) | Two endpoint preparations, states contained in their segment and a fixed fair binary readout. A3 concerns that readout. |
| [A4, A5, A6, A9, A10, A11](physics/BinaryConditions.lean) | Normalized binary tables with inhabited state types and the same one-test list. A10 is applied to both labels through `ConditionalStates`. The missing-limit witness has infinitely many preparations. |
| [A12, A13](physics/CompactDevices.lean) | The same scalar space, group and distinct endpoints. A12 concerns the image of the action and A13 concerns reachability of this pair. Transport of all extreme states would be stronger. |
| [A14 and pair access](physics/RegisterConditions.lean) | The two ports and pair access have all eight truth assignments with the same states, tests, charts, one-bit controls and requested pair subgroup. Only the two-bit controls vary. A1, A2, A3, A7 and A8 hold throughout. |
| [A15–A19](physics/OmissionConditions.lean) | One inclusion with three fixed large preparations and a witnessed omitted outcome. The small system always contains two distinct preparations. This tests the single-inclusion A19. |
| [A20–A25](physics/LocalIndependence.lean) | A qubit clock, timed links and a single spectrum with exact unit samples. The two clock clauses share one evolution, the two link clauses share travel times, and the two sample clauses share a spectrum. The three experiments may vary independently. |

## How the idle bit routes an existing device

### What the general proof assumes

[A14](physics/Axioms.lean) takes a width and a position. A laboratory can
extend an existing device by inserting one untouched bit in that position.
`AppendIdle` specifies the final position alone. The reconstruction uses the last **and** next-to-last positions.

| Result | Register inputs | What Lean proves |
|---|---|---|
| [Second-port action](physics/Axioms.lean) | A14 with the first of two bits idle | `IdlePair.second` reads the tensor table in the opposite order. The first bit stays fixed while the device acts on the second. This is the second placement specialized to two bits. |
| [Pair routing](physics/IdlePlacement.lean) | An actual two-bit device, compatible axes and A14 above two bits | `WiderIdle.implemented` builds its action between the first and any chosen partner. Insert idle bits before the partner to move it to its target. Append any remaining bits afterwards. |
| [P1 and P3](physics/OperationalRegisters.lean) | Pure-product tests at width two, consistent partner axes and both placements at larger widths | P1 recovers the register states and unitary gates. P3 adds the tests using A2 and A3. |
| [P6, P8 and P9](physics/FiniteQubit.lean) | Only the two-bit instance `IdlePair` | The bit and pair proofs use 12, 12 and 14 numbered laws respectively. |
| [P5](physics/NormalizedReconstruction.lean) and [P11](physics/SchrodingerEvolution.lean) | `IdleSlots` at each width | The pair group is implemented by the measured controls. The [detector proof](physics/FiniteRecords.lean) calls P1. P5 references A1–A19. P11 adds A20 and A23. |

The [pure induction](math/IdleProducts.lean) acts on product inputs and
uses [the two-bit implementation](math/PairImplementation.lean) as its
base. It does not require a physical swap, a matrix model for the larger
register or an independent assumption that pair gates can be routed.
The induction permits the same change of axes for every partner and
handles [both pair orientations](math/PairCoordinates.lean).

The [converse](physics/IdleEquivalence.lean) proves an equivalence
for a measured apparatus with pair transport. One may supply both idle
positions at every step, or append at each step and supply second-port
use and pair routing. [Exchanges through the first site](math/IdleConverse.lean)
implement the missing placement. Appending alone is weaker.

### Stronger result with the matrix state spaces already fixed

[RegisterAscent](physics/RegisterAscent.lean) allows arbitrary actual
control monoids on the normalized density matrices. For the register
conclusions use the standard product tables, site axes and quantum pair
chart. The following inputs suffice.

| Conclusion | Physical inputs in this model |
|---|---|
| All unitary conjugations and pair routing | A13 on one bit and A18 on standard charts for two distinct omitted coordinates at each step from two levels upwards |
| Same routing with freely chosen face charts | A13 on one bit and A16 and A18 on the same chart for each of the two faces |
| Second-port action | The first row and just the one-bit append rule |
| Exact unitary controls at every positive capacity, both idle placements and finite-chain A19 | The first row and append tests at an unbounded set of register sizes |
| Exact control groups from one spectator test | The first row, the one-bit append rule and one selected A16 and A19 restriction per successive pair of capacities |

The first row needs no idle test, pair transport, closure of the control
image or restriction law. At each step, choose two outcomes of the
same basis measurement. Omit each in turn. The choices can vary with
dimension. [One omission alone](math/ControlAscent.lean) can fail even
at a single step. Preserving that face permits every smaller unitary to
extend and every face-preserving unitary to restrict, while excluding
a swap across the face.

1. A [path from the identity](math/ControlOrientation.lean) stays in the
   unitary component. Its inverse is available from the group action.
2. On the [bit](math/BitTurns.lean), interchange of orthogonal rays
   gives a reflection up to phase. Transport gives every reflection,
   and pairs of reflections give every unitary conjugation.
3. [Lift a square root](math/UnitaryLifts.lean) of a smaller unitary,
   then square the lift. Even an orientation-reversing extension gives
   a unitary this way. The [face argument](math/FaceGeneration.lean)
   allows either orientation of the chart itself.
4. A lifted transposition can have unknown phases. A
   [cyclic permutation](math/RayPermutations.lean) gives its inverse by
   finite products. A [commutator](math/BlockGeneration.lean) cancels
   the omitted phase. [Opposite phases](math/PhasePairs.lean) give
   the diagonal corrections in that basis.
5. [One face and an exchange](math/TwoOmissions.lean) supply all
   coordinate exchanges and every action fixing either omitted ray. Every unitary
   [factors into three such actions](math/RayFactorization.lean).
   [Induction](math/ControlAscent.lean) gives all positive capacities.
6. This proves availability. To exclude additional controls,
   [append tests and downward propagation](math/ControlDescent.lean)
   rule out transpose. [Nested omissions](physics/NestedOmissions.lean)
   then give A19 even for a composite inclusion whose intermediate
   faces the transformation need not preserve.

A separate [descent proof](physics/RegisterDescent.lean) starts with
pure pair tests at arbitrarily large widths and one selected restriction
per step. Once the unitary controls are present everywhere, selected
extension and restriction imply a uniform choice between exactly the
unitary controls and all symmetries.

### Counterexamples and limits

- The [three register conditions](physics/RegisterConditions.lean)
  separate on a restricted requested subgroup. Fixing $\lvert 0+\rangle$
  forbids a first-bit flip, fixing $\lvert +0\rangle$ forbids a
  second-bit flip, and fixing $\lvert ++\rangle$ forbids controlled Z.
  The subgroup excludes exchange. With exchange and aligned charts,
  [conjugation](math/RegisterExchange.lean) implements either port from
  the other.
- [`missing_previous`](physics/SlotExamples.lean) keeps the append
  rule, second-port action and all two-bit requests. At the selected
  larger width the next-to-last placement fails. The first bit can still
  reach [every partner except the last](math/IdleConverse.lean). With
  only identity controls both placements hold and general two-bit gates
  are unavailable.
- [`one_missing_width`](math/RegisterAccess.lean) permits
  transposition at one width. Appending there fails even with every
  pair gate. [`one_missing_pair_width`](physics/RegisterWidths.lean)
  suppresses access at a single width while retaining appending and
  second-port use.
- [Transport](physics/RegisterTransport.lean) excludes the
  pointwise stabilizer examples on a bit. [Omission](physics/RegisterOmissions.lean)
  also excludes them. At the three-level to two-level step A15–A18 can
  hold with A19 false. These are tests of individual implications,
  with no claim of a countermodel satisfying all other numbered laws.

## Other conditional reductions

- [A7 and uniform closure](physics/TestConditions.lean) give A2, A3 on a
  normalized readout, and A8. Closure is an additional assumption.
- [State separation](physics/StateFromTests.lean) needs only one reference
  with an extreme full probability vector, the ability to pair with that
  reference, A10 and A11. For a deterministic reference even A10 drops
  out. In the reverse direction, a deterministic left preparation, A9 and
  A11 give A4 if the selected coordinates determine all bit readings.
- [A16 gives A15](physics/OmissionConditions.lean) when the small state
  set is finite and its cardinality equals that of the face. It gives
  A17 if every bounded linear test on the small state set is available.
- [Appending one copy](physics/SampleBounds.lean) suffices for A25.
  A fixed generator per sample is still part of the statement.

## Open questions

Whether append-only A14 suffices in the **general**
reconstruction, with all its other hypotheses and without assuming a
matrix state space, requires another derivation or a countermodel on the
same data. Local examples alone do not settle it. The [matrix result](physics/RegisterAscent.lean)
cannot be used to justify the state spaces it starts from.

## Checking the dependencies

[ProofIndex.lean](checks/ProofIndex.lean) exports references from compiled
Lean objects. From the Lean project directory, run
`python3 -B checks/check_reduced_inputs.py graph.tsv` on that export.
Use the full library or the complete import closure of the listed proofs
and all registered laws. The checker rejects exports with missing laws.
The check follows definitions and proof terms as well as theorem types.
It separately checks the laws referenced by the argument types.
The laws in an independence theorem occur in the claim being proved.
They are not premises of that theorem.
