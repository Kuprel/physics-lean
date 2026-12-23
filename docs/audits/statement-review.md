# Statement review, 18 December 2026

This pass covered the 65 mathematics and 22 physics results outside the
[earlier review](README.md#statement-review). Together the two passes
covered the 100 M and 33 P entries in the [18 December registry](https://github.com/Kuprel/physics-lean/blob/7cea47ee5065dabc222e1b3a134840171c72f625/lean/results.tsv).
The numbers below refer to that revision. The [current selection](https://github.com/Kuprel/quantum/blob/7cea47ee5065dabc222e1b3a134840171c72f625/lean/results.tsv) has changed.
[M46](#m46--the-quartic-scalar-field) received a separate, deeper review.

I compared each title and proof-map description with the compiled statement
and read the definitions that determine its scope. Links point to the
registered source. This was a check of meaning and assumptions. The
[release checks](README.md) cover compilation, dependencies and logical
axioms. Neither check establishes that every set of physical premises has
an experimental realization.

## Changes that affect interpretation

- **M15** requires a joint reference test to get a quantum channel.
  Transposition preserves states and mixtures but fails this test.
- **M59** identifies an inverse-momentum coefficient. A zero coefficient
  leaves a finite limit, so the expansion alone cannot establish a pole.
- **M94** derives the matter force law under the metric field equation.
  A different theorem gives the electromagnetic stress identity.
- **P8** gives the trace rule for a test attaining both extremes. The
  quantifier over all bounded affine tests appears in the pair result P9.

[Executable examples](https://github.com/Kuprel/quantum/blob/7cea47ee5065dabc222e1b3a134840171c72f625/lean/checks/CheckStatementScope.lean) check the
two-dimensional transpose, the zero amplitude allowed by the expansion,
and a limitation of P13. A two-outcome measurement with effects 1 and 0
and equal energies always has the Gibbs mean energy. Its second probability
is zero while the Gibbs weight is positive. A bound with an equality
criterion need not give a maximizer within the chosen readout.

The tables distinguish 61 entries kept as written, nine clarifications
to the explanation, 13 titles narrowed to their hypotheses or conclusion
and four corrections above. The counts describe this pass only.

## Mathematics

| Result | Decision | Scope |
| --- | --- | --- |
| [M1](https://github.com/Kuprel/quantum/blob/7cea47ee5065dabc222e1b3a134840171c72f625/lean/math/TwoQubitGroup.lean#L101) | Keep | The diagonal is real and the change of basis unitary. The equality is for finite complex Hermitian matrices. |
| [M2](https://github.com/Kuprel/quantum/blob/7cea47ee5065dabc222e1b3a134840171c72f625/lean/math/Averaging.lean#L273) | Clarify | The action is linear over the reals and continuous on every orbit. The output is an invariant positive definite symmetric bilinear form. |
| [M3](https://github.com/Kuprel/quantum/blob/7cea47ee5065dabc222e1b3a134840171c72f625/lean/math/CyclicIsometry.lean#L27) | Keep | Totality of the first family makes the extension an isometry on all of the source Hilbert space. Surjectivity onto the second space is not claimed. |
| [M4](https://github.com/Kuprel/quantum/blob/7cea47ee5065dabc222e1b3a134840171c72f625/lean/math/Counting.lean#L270) | Keep | Multiplicativity and strict growth apply to positive integers. The integer exponent is at least one, with no restriction on the count at zero. |
| [M5](https://github.com/Kuprel/quantum/blob/7cea47ee5065dabc222e1b3a134840171c72f625/lean/math/Capacity.lean#L211) | Keep | Both factors are positive semidefinite. The product has real nonnegative trace even when the factors do not commute. |
| [M6](https://github.com/Kuprel/quantum/blob/7cea47ee5065dabc222e1b3a134840171c72f625/lean/math/Universal.lean#L1347) | Keep | The weights are nonnegative and sum to one. The vectors are mutually orthonormal, so the outer products are rank-one projectors. |
| [M7](https://github.com/Kuprel/quantum/blob/7cea47ee5065dabc222e1b3a134840171c72f625/lean/math/StateCount.lean#L35) | Retitle | `System.Space` is defined as the span of preparations. No hypothesis says the original carrier is spanned. |
| [M8](https://github.com/Kuprel/quantum/blob/7cea47ee5065dabc222e1b3a134840171c72f625/lean/math/TwoQubitGroup.lean#L139) | Keep | The matrix is exactly exp(iS) for a Hermitian S. There is no uniqueness or choice of logarithm branch. |
| [M9](https://github.com/Kuprel/quantum/blob/7cea47ee5065dabc222e1b3a134840171c72f625/lean/math/Shannon.lean#L441) | Keep | Spectral reduction holds at arbitrary trace, including zero eigenvalues, with the same entropy scale on both sides. |
| [M10](https://github.com/Kuprel/quantum/blob/7cea47ee5065dabc222e1b3a134840171c72f625/lean/math/RelativeEntropy.lean#L233) | Keep | The value lives in the extended reals. Failure of the support condition gives positive infinity, which also satisfies nonnegativity. |
| [M12](https://github.com/Kuprel/quantum/blob/7cea47ee5065dabc222e1b3a134840171c72f625/lean/math/LaboratoryApplications.lean#L139) | Retitle | The registered result exports composition, gate availability, series convergence and the truncation bound. [Dyson.propagator](https://github.com/Kuprel/quantum/blob/7cea47ee5065dabc222e1b3a134840171c72f625/lean/math/DysonFlow.lean) proves unitarity and the differential equation used in the construction. |
| [M14](https://github.com/Kuprel/quantum/blob/7cea47ee5065dabc222e1b3a134840171c72f625/lean/math/Entanglement.lean#L24) | Keep | The purifying vector has norm one. Its second index is another copy of the original finite index set. |
| [M15](https://github.com/Kuprel/quantum/blob/7cea47ee5065dabc222e1b3a134840171c72f625/lean/math/IdentifiedChannels.lean#L171) | Correct | `Process` preserves preparations and mixtures. [Analysis](https://github.com/Kuprel/quantum/blob/7cea47ee5065dabc222e1b3a134840171c72f625/lean/math/FiniteChannels.lean) gives a unique positive trace-preserving extension. It is a channel iff the reference test passes. [Transposition](https://github.com/Kuprel/quantum/blob/7cea47ee5065dabc222e1b3a134840171c72f625/lean/math/StateExtension.lean) preserves mixtures but fails the idle-reference test in dimension at least two. |
| [M18](https://github.com/Kuprel/quantum/blob/7cea47ee5065dabc222e1b3a134840171c72f625/lean/math/ClockInterference.lean#L145) | Retitle | Stationarity concerns the entire two-time kernel. The reading encodes a countable dense sequence of displacement tests. An arbitrary single observable does not have this role. |
| [M20](https://github.com/Kuprel/quantum/blob/7cea47ee5065dabc222e1b3a134840171c72f625/lean/math/Shannon.lean#L199) | Keep | For normalized probabilities and a positive scale k the bound is k times the natural logarithm of the alphabet size. |
| [M21](https://github.com/Kuprel/quantum/blob/7cea47ee5065dabc222e1b3a134840171c72f625/lean/math/Thermal.lean#L288) | Keep | The reference is a finite Gibbs state at positive temperature. The input may have off-diagonal entries. The displayed difference is divided by kT. |
| [M22](https://github.com/Kuprel/quantum/blob/7cea47ee5065dabc222e1b3a134840171c72f625/lean/math/SeparateLabs.lean#L177) | Keep | The contradiction uses a composite with the specified product preparations as well as local tomography. The two counts would have to give both 36 and 28. |
| [M23](https://github.com/Kuprel/quantum/blob/7cea47ee5065dabc222e1b3a134840171c72f625/lean/math/SphereRecovery.lean#L242) | Clarify | The coordinate chart is produced from a compact bit action, extension and reachability premises. Equality is with the Bloch image of two-qubit densities, possibly after a local reflection. |
| [M24](https://github.com/Kuprel/quantum/blob/7cea47ee5065dabc222e1b3a134840171c72f625/lean/math/RankOneUpdates.lean#L80) | Keep | For a rank-one projective readout and a sharp finite instrument the iff is about the unnormalized outcome map on all matrices. |
| [M25](https://github.com/Kuprel/quantum/blob/7cea47ee5065dabc222e1b3a134840171c72f625/lean/math/QuantumDecoding.lean#L54) | Keep | `Reader` supplies a trace-preserving Kraus family and a complete finite POVM. The bound includes the mean entropy of the input states. |
| [M29](https://github.com/Kuprel/quantum/blob/7cea47ee5065dabc222e1b3a134840171c72f625/lean/math/Locc.lean#L934) | Keep | `LabReachable` is inductive. Each finite protocol preserves decomposition as a finite sum of positive product matrices. |
| [M30](https://github.com/Kuprel/quantum/blob/7cea47ee5065dabc222e1b3a134840171c72f625/lean/math/Composite.lean#L275) | Retitle | The sum over all outcomes is essential. A complete local Kraus operation preserves the other partial trace without a claim about conditioning on communicated outcomes. |
| [M32](https://github.com/Kuprel/quantum/blob/7cea47ee5065dabc222e1b3a134840171c72f625/lean/math/Entanglement.lean#L88) | Retitle | The quantified input is one bipartite vector. The statement equates the entropies of its two reductions, without assuming a match of spectra for arbitrary matrices. |
| [M33](https://github.com/Kuprel/quantum/blob/7cea47ee5065dabc222e1b3a134840171c72f625/lean/math/Bell.lean#L63) | Keep | Four measurable functions on one probability space take values in the unit interval in absolute value. The bound is on the absolute CHSH combination of their correlations. |
| [M34](https://github.com/Kuprel/quantum/blob/7cea47ee5065dabc222e1b3a134840171c72f625/lean/math/BinaryCHSH.lean#L259) | Keep | The maximum ranges over all four Hermitian contractions on one pair. The constant strategy gives the floor of two. Violation occurs strictly above 1/√2. |
| [M35](https://github.com/Kuprel/quantum/blob/7cea47ee5065dabc222e1b3a134840171c72f625/lean/math/Spin.lean#L436) | Keep | The matrix fixes the unit time vector and preserves the metric. The spatial columns are orthonormal, with no determinant-one claim. |
| [M37](https://github.com/Kuprel/quantum/blob/7cea47ee5065dabc222e1b3a134840171c72f625/lean/math/Causality.lean#L283) | Keep | The input is a linear map preserving the quadratic form on every vector. Polarization recovers the bilinear form, with no time-orientation assumption. |
| [M39](https://github.com/Kuprel/quantum/blob/7cea47ee5065dabc222e1b3a134840171c72f625/lean/math/QuantumField.lean#L1010) | Retitle | The Fock space in this identity is the polynomial representation. Multiplication and formal partial differentiation act on all polynomials. There is no domain assertion for an unbounded Hilbert-space operator. |
| [M40](https://github.com/Kuprel/quantum/blob/7cea47ee5065dabc222e1b3a134840171c72f625/lean/math/Soft.lean#L250) | Keep | The explicit four gamma matrices anticommute to twice the corresponding entry of the Minkowski metric times the identity. |
| [M41](https://github.com/Kuprel/quantum/blob/7cea47ee5065dabc222e1b3a134840171c72f625/lean/math/SpinPoincare.lean#L114) | Retitle | `Ordinary` uses translations and the determinant-one subgroup of time-preserving frames. The two lifts differ by the sign of the spin matrix. |
| [M42](https://github.com/Kuprel/quantum/blob/7cea47ee5065dabc222e1b3a134840171c72f625/lean/math/InertialWorldlines.lean#L109) | Keep | The map and its inverse preserve timelike lines. A positive clock rate and equality with the inverse rate remove dilation and time reversal. |
| [M43](https://github.com/Kuprel/quantum/blob/7cea47ee5065dabc222e1b3a134840171c72f625/lean/math/CausalFrames.lean#L370) | Keep | The causal subgroup must contain a nonzero boost along the selected unit vector. The result concerns the corresponding boosts in that direction and bounds their velocities strictly by c. |
| [M49](https://github.com/Kuprel/quantum/blob/7cea47ee5065dabc222e1b3a134840171c72f625/lean/math/SectorLabels.lean#L48) | Clarify | The dimension and rest-frame phases belong to the symmetric spin power of index n at positive mass. The frame interpretation uses the signal and rod calibrations and the two lifts. |
| [M51](https://github.com/Kuprel/quantum/blob/7cea47ee5065dabc222e1b3a134840171c72f625/lean/math/QEDCoulomb.lean#L218) | Keep | The equality holds after pairing with Schwartz tests. Gauge independence concerns this static exchange kernel. No pointwise Fourier integral at the origin is claimed. |
| [M53](https://github.com/Kuprel/quantum/blob/7cea47ee5065dabc222e1b3a134840171c72f625/lean/math/FieldCalibration.lean#L115) | Keep | In the quadratic two-vector model both criteria detect the same vanishing coefficient. The static test requires a nonzero light component. Neither a lower bound on energy nor gauge invariance is needed. |
| [M54](https://github.com/Kuprel/quantum/blob/7cea47ee5065dabc222e1b3a134840171c72f625/lean/math/Exchange.lean#L106) | Keep | Interchanging distinct arguments reverses the sign. When their coordinates coincide the swapped input is the same. |
| [M55](https://github.com/Kuprel/quantum/blob/7cea47ee5065dabc222e1b3a134840171c72f625/lean/math/FreeAction.lean#L117) | Keep | The charges are specified by the directional derivative of the free action. The mass shell and positive energy follow for future timelike displacements and positive m and c. |
| [M57](https://github.com/Kuprel/quantum/blob/7cea47ee5065dabc222e1b3a134840171c72f625/lean/math/QEDGauge.lean#L316) | Keep | The commutative differential algebra has commuting derivations. The phase is a unit with the prescribed derivative. The theorem maps solutions of the coupled equations to solutions. |
| [M59](https://github.com/Kuprel/quantum/blob/7cea47ee5065dabc222e1b3a134840171c72f625/lean/math/ScatteringReadings.lean#L200) | Correct | [Expansion](https://github.com/Kuprel/quantum/blob/7cea47ee5065dabc222e1b3a134840171c72f625/lean/math/TreePoles.lean) gives a scaled limit and a finite remainder from the right. The coefficient can vanish. The calibration includes the detector response to the perturbed lines. |
| [M60](https://github.com/Kuprel/quantum/blob/7cea47ee5065dabc222e1b3a134840171c72f625/lean/math/Forces.lean#L86) | Keep | The equivalence tests every polarization and every multiple of the soft momentum with all momentum denominators nonzero. The charge sum is signed. |
| [M61](https://github.com/Kuprel/quantum/blob/7cea47ee5065dabc222e1b3a134840171c72f625/lean/math/FieldNoether.lean#L74) | Keep | This is an off-shell identity for a smooth autonomous first-order density and a smooth field. The Euler term measures the failure of the translation current to be conserved. |
| [M63](https://github.com/Kuprel/quantum/blob/7cea47ee5065dabc222e1b3a134840171c72f625/lean/math/FluxPump.lean#L235) | Keep | Two specified flux probes test admissibility for arbitrarily large sizes. The parameters are fixed within the chosen family of identical copies. The number of copies is positive. |
| [M65](https://github.com/Kuprel/quantum/blob/7cea47ee5065dabc222e1b3a134840171c72f625/lean/math/FieldEuler.lean#L110) | Keep | [Stationary](https://github.com/Kuprel/quantum/blob/7cea47ee5065dabc222e1b3a134840171c72f625/lean/math/FieldEuler.lean) tests the derivative of the integrated action difference against every smooth compactly supported perturbation. Both directions are proved. |
| [M67](https://github.com/Kuprel/quantum/blob/7cea47ee5065dabc222e1b3a134840171c72f625/lean/math/Curvature.lean#L229) | Keep | The cyclic curvature identity needs symmetry of the connection coefficients. No metric or field equation enters. |
| [M68](https://github.com/Kuprel/quantum/blob/7cea47ee5065dabc222e1b3a134840171c72f625/lean/math/AnomalyTraces.lean#L73) | Keep | Cancellation quantifies over all the anomaly trace parameters. Only two charges vary in the fixed list of representations. |
| [M69](https://github.com/Kuprel/quantum/blob/7cea47ee5065dabc222e1b3a134840171c72f625/lean/math/HiggsTerms.lean#L69) | Keep | Symmetry forces radial dependence. The degree bound on the real axis is a separate assumption and allows a constant or lower-degree potential. |
| [M70](https://github.com/Kuprel/quantum/blob/7cea47ee5065dabc222e1b3a134840171c72f625/lean/math/ChiralCharges.lean#L34) | Keep | Four consistency sums vanish for the chosen family. The charge list, including the variant with an extra neutral entry, follows in that normalization. |
| [M71](https://github.com/Kuprel/quantum/blob/7cea47ee5065dabc222e1b3a134840171c72f625/lean/math/GaugeMasses.lean#L70) | Clarify | The neutral change of variables leaves the photon coordinate free. Only g and the breaking scale v must be positive. The other coupling can be any real number. |
| [M73](https://github.com/Kuprel/quantum/blob/7cea47ee5065dabc222e1b3a134840171c72f625/lean/math/CarrierSelection.lean#L143) | Clarify | A nonzero inverse-radius tail excludes positive mass. A nonzero soft factor invariant under splitting selects spin two. The collision tests and graph connectivity then force equality of couplings. |
| [M75](https://github.com/Kuprel/quantum/blob/7cea47ee5065dabc222e1b3a134840171c72f625/lean/math/Curvature.lean#L639) | Keep | This contraction uses commuting derivations and a torsion-free connection compatible with a symmetric invertible metric. |
| [M76](https://github.com/Kuprel/quantum/blob/7cea47ee5065dabc222e1b3a134840171c72f625/lean/math/MetricMotion.lean#L173) | Retitle | [StationaryComponent](https://github.com/Kuprel/quantum/blob/7cea47ee5065dabc222e1b3a134840171c72f625/lean/math/MetricMotion.lean) requires a weighted integral identity on every interval along every parameter line. The proof localizes those tests. It does not construct an action functional. |
| [M78](https://github.com/Kuprel/quantum/blob/7cea47ee5065dabc222e1b3a134840171c72f625/lean/math/HiggsTerms.lean#L32) | Retitle | The iff enumerates neutral triples among a fixed list of fields under anomaly cancellation. It imposes no nonzero value or magnitude for any coupling. |
| [M81](https://github.com/Kuprel/quantum/blob/7cea47ee5065dabc222e1b3a134840171c72f625/lean/math/HorizonCutoff.lean#L98) | Retitle | Regularity is the limiting circumference-to-distance ratio. The five equivalent conditions include two cutoff tests and the model detector ratio at one positive frequency. They do not assert a smooth extension of a metric. |
| [M83](https://github.com/Kuprel/quantum/blob/7cea47ee5065dabc222e1b3a134840171c72f625/lean/math/Curvature.lean#L769) | Keep | Covariant conservation is a curvature identity for a compatible torsion-free connection with commuting derivations. It holds without the Einstein equation. |
| [M87](https://github.com/Kuprel/quantum/blob/7cea47ee5065dabc222e1b3a134840171c72f625/lean/math/QuantumSheet.lean#L39) | Retitle | The assumption equating a basis reading entropy to the region entropy links the code to the sweep. [Beam conditions](https://github.com/Kuprel/quantum/blob/7cea47ee5065dabc222e1b3a134840171c72f625/lean/math/LightSheets.lean) include the entropy gradient and initial bounds. The inequality includes production and two flux terms. |
| [M91](https://github.com/Kuprel/quantum/blob/7cea47ee5065dabc222e1b3a134840171c72f625/lean/math/BoundaryAlgebra.lean#L76) | Keep | For a finite isometric encoding, representing every operator of the second input factor on the second output is equivalent to the first output depending only on the first marginal. |
| [M92](https://github.com/Kuprel/quantum/blob/7cea47ee5065dabc222e1b3a134840171c72f625/lean/math/HolographicThermal.lean#L32) | Keep | The universal test ranges over isometries retaining the original dimension and erasing a qubit. For positive inverse temperature, distinct energies and nonzero overlap with each level are necessary and sufficient. |
| [M93](https://github.com/Kuprel/quantum/blob/7cea47ee5065dabc222e1b3a134840171c72f625/lean/math/QuantumIsolation.lean#L43) | Keep | The square of the trace distance to the product of the two actual marginals is bounded by the first marginal entropy at unit scale. Both factors are finite. |
| [M94](https://github.com/Kuprel/quantum/blob/7cea47ee5065dabc222e1b3a134840171c72f625/lean/math/Maxwell.lean#L1318) | Correct | The registered theorem assumes the metric field equation with nonzero coupling and constant cosmological term. Its conclusion is the divergence of the matter stress. [The electromagnetic divergence](https://github.com/Kuprel/quantum/blob/7cea47ee5065dabc222e1b3a134840171c72f625/lean/math/Maxwell.lean#L1297) is a separate identity with the opposite sign. |
| [M95](https://github.com/Kuprel/quantum/blob/7cea47ee5065dabc222e1b3a134840171c72f625/lean/math/HolographicConverse.lean#L109) | Keep | One affine correction must work on both sides for every input density. Complementary reconstruction supplies a constant correction, and the converse allows an affine one. |
| [M96](https://github.com/Kuprel/quantum/blob/7cea47ee5065dabc222e1b3a134840171c72f625/lean/math/HolographicBalance.lean#L77) | Keep | Both marginal relative entropy equalities are required for all state pairs, including singular states. The theorem concerns finite isometries. |
| [M97](https://github.com/Kuprel/quantum/blob/7cea47ee5065dabc222e1b3a134840171c72f625/lean/math/HolographicThermal.lean#L109) | Keep | The two equalities use distinct-level Gibbs references at positive inverse temperature and one superposition probe per factor. Arbitrary pairs of probes would need a separate argument. |
| [M98](https://github.com/Kuprel/quantum/blob/7cea47ee5065dabc222e1b3a134840171c72f625/lean/math/VacuumDictionary.lean#L114) | Keep | Both cyclic models, their regularity and a common convergent source prescription are inputs. Equality of ordered vacuum responses then characterizes the unitary dictionary. |
| [M99](https://github.com/Kuprel/quantum/blob/7cea47ee5065dabc222e1b3a134840171c72f625/lean/math/WightmanDictionary.lean#L152) | Keep | The tests cover every finite word in a dense family. Continuity, the motions of the two given field models and generation of both functionals by one prescription are required. |
| [M100](https://github.com/Kuprel/quantum/blob/7cea47ee5065dabc222e1b3a134840171c72f625/lean/math/InteriorCollapse.lean#L15) | Keep | The limit is along a filter approaching the Kruskal boundary. The marginal entropy budget is a premise. The two smallness bounds are uniform over finite dimensions. |

## Physics

| Result | Decision | Scope |
| --- | --- | --- |
| [P1](https://github.com/Kuprel/quantum/blob/7cea47ee5065dabc222e1b3a134840171c72f625/lean/physics/OperationalRegisters.lean#L46) | Clarify | The pair premise supplies each two-bit unitary on pure product inputs. The reference, readouts, matching partner axes and idle placements yield all unitary gates on registers of at least two bits. This inclusion alone does not exclude additional changes. |
| [P2](https://github.com/Kuprel/quantum/blob/7cea47ee5065dabc222e1b3a134840171c72f625/lean/physics/BitBall.lean#L27) | Keep | The calibrated bit chart is a bijection on states, maps extreme points onto the sphere and records antipodal discrimination. The dimension is still a parameter. |
| [P3](https://github.com/Kuprel/quantum/blob/7cea47ee5065dabc222e1b3a134840171c72f625/lean/physics/OperationalRegisters.lean#L85) | Keep | [Identifies](https://github.com/Kuprel/quantum/blob/7cea47ee5065dabc222e1b3a134840171c72f625/lean/math/ModelOperations.lean) gives both directions for changes and tests. The theorem needs register readout and test laws, compatible preparations and the pair and idle operations. |
| [P4](https://github.com/Kuprel/quantum/blob/7cea47ee5065dabc222e1b3a134840171c72f625/lean/physics/PairOmissions.lean#L118) | Keep | The chart, pole, joint readout and presentation of controls are supplied. Nested restriction and the subspace law yield the particular extensions in the pair model. |
| [P6](https://github.com/Kuprel/quantum/blob/7cea47ee5065dabc222e1b3a134840171c72f625/lean/physics/FiniteQubit.lean#L76) | Keep | The conclusion fixes dimension three for the original measured bit under the weighted laboratory, bit motion, joint records, idle rule and measurement faces. |
| [P7](https://github.com/Kuprel/quantum/blob/7cea47ee5065dabc222e1b3a134840171c72f625/lean/physics/OperationalEntropy.lean#L156) | Keep | The upper bound allows separate yes-or-no tests. The exact average success formula assumes a normalized reader and uniform prior. The experiment is the same reconstruction interface as P14. |
| [P8](https://github.com/Kuprel/quantum/blob/7cea47ee5065dabc222e1b3a134840171c72f625/lean/physics/FiniteQubit.lean#L90) | Correct | [QubitReadings](https://github.com/Kuprel/quantum/blob/7cea47ee5065dabc222e1b3a134840171c72f625/lean/math/FiniteQubit.lean#L50) gives a density bijection and a purity criterion. Its trace equality requires a test that attains both one and zero. A general affine effect is outside this projection. |
| [P9](https://github.com/Kuprel/quantum/blob/7cea47ee5065dabc222e1b3a134840171c72f625/lean/physics/FiniteQubit.lean#L123) | Keep | One orientation works for every bounded affine probability on the pair state set. The conclusion produces positive effects bounded by the identity in the recovered pair chart. |
| [P10](https://github.com/Kuprel/quantum/blob/7cea47ee5065dabc222e1b3a134840171c72f625/lean/physics/OperationalEntropy.lean#L97) | Retitle | Nonnegativity of the entropy scale suffices for the inequality. The equality criterion requires a strictly positive scale. The recovery channel acts on B, with A left idle. |
| [P13](https://github.com/Kuprel/quantum/blob/7cea47ee5065dabc222e1b3a134840171c72f625/lean/physics/OperationalEntropy.lean#L205) | Retitle | The observed distribution is compared to a Gibbs vector with the same mean energy. A fixed measurement need not be able to produce that vector. Equality forces the two distributions to agree. |
| [P15](https://github.com/Kuprel/quantum/blob/7cea47ee5065dabc222e1b3a134840171c72f625/lean/physics/SampleBounds.lean#L61) | Keep | Each sample must admit arbitrarily large batches on one fixed generator with arbitrarily small excess per copy. The floor is on that generator. [The additive model](https://github.com/Kuprel/quantum/blob/7cea47ee5065dabc222e1b3a134840171c72f625/lean/physics/SampleBounds.lean) also gives an iff in its special case. |
| [P16](https://github.com/Kuprel/quantum/blob/7cea47ee5065dabc222e1b3a134840171c72f625/lean/physics/OperationalEntropy.lean#L179) | Keep | The dimension and output bounds concern uniformly distributed messages, a finite normalized reader and its chosen guess. The error term uses natural logarithms. |
| [P18](https://github.com/Kuprel/quantum/blob/7cea47ee5065dabc222e1b3a134840171c72f625/lean/physics/SignalCalibration.lean#L26) | Clarify | A20 equates readings between frames. Calibration already identifies the value one with precisely the relay relation in each chart. The proof transfers certainty and needs no binary range for the other values. |
| [P23](https://github.com/Kuprel/quantum/blob/7cea47ee5065dabc222e1b3a134840171c72f625/lean/physics/QEDCoulomb.lean#L19) | Keep | The two strict bounds are conditional on containment in the specified permittivity interval. No confidence level follows from the calculation. |
| [P25](https://github.com/Kuprel/quantum/blob/7cea47ee5065dabc222e1b3a134840171c72f625/lean/physics/Charges.lean#L22) | Keep | The theorem compares the two coefficients at two charges using fixed input values. It does not constrain the actual net charge of hydrogen. |
| [P27](https://github.com/Kuprel/quantum/blob/7cea47ee5065dabc222e1b3a134840171c72f625/lean/physics/Scales.lean#L47) | Clarify | The strict bounds compare the squared Planck length with squared endpoints at the registered central value of G. |
| [P28](https://github.com/Kuprel/quantum/blob/7cea47ee5065dabc222e1b3a134840171c72f625/lean/physics/Scales.lean#L55) | Clarify | The comparison is between squares in SI units after converting the GeV endpoints. It uses the registered central value of G. |
| [P29](https://github.com/Kuprel/quantum/blob/7cea47ee5065dabc222e1b3a134840171c72f625/lean/physics/Scales.lean#L62) | Keep | This bounds a ratio of squares at one energy. There is no premise connecting that number to an amplitude or interaction rate. |
| [P30](https://github.com/Kuprel/quantum/blob/7cea47ee5065dabc222e1b3a134840171c72f625/lean/physics/Edge.lean#L27) | Keep | The interval uses the example radius and registered constants. It is an evaluation of a spherical area formula at one input. |
| [P31](https://github.com/Kuprel/quantum/blob/7cea47ee5065dabc222e1b3a134840171c72f625/lean/physics/StateFromTests.lean#L60) | Keep | The reference must have the same zero-or-one test readings for every preparation. Joint tomography then separates first marginals without assuming that the first-system readings are injective. |
| [P32](https://github.com/Kuprel/quantum/blob/7cea47ee5065dabc222e1b3a134840171c72f625/lean/physics/IdlePlacement.lean#L33) | Keep | The input is a working pair device. Matching intervening charts and the indicated idle placements give the desired action on products for any nonfirst partner. |
| [P33](https://github.com/Kuprel/quantum/blob/7cea47ee5065dabc222e1b3a134840171c72f625/lean/physics/RegisterAscent.lean#L67) | Keep | The states are already matrix densities. Two distinct standard face lifts at each size and bit transport imply availability of every unitary conjugation. Additional transformations are allowed. |

## M46 — The quartic scalar field

**Finding.** [The construction](https://github.com/Kuprel/quantum/blob/7cea47ee5065dabc222e1b3a134840171c72f625/lean/math/ChargedScalarField.lean#L135)
builds a local field with a translation gap and a failure of Gaussian
four-point factorization. The statement has no external field, gap or
nonzero witness as input. The revised title names the interaction test
explicitly. Scattering amplitudes and a nontrivial S-matrix are outside
the statement.

The [Lean check](https://github.com/Kuprel/quantum/blob/7cea47ee5065dabc222e1b3a134840171c72f625/lean/checks/CheckChargedScalar.lean) takes the positive
upper endpoint of the constructed interval. It obtains continuation,
locality, joint spectral support, the energy gap, centering and a compact
four-point witness for **the same** field, Hilbert space and motion.

### Where the coupling and cutoffs enter

- The [lattice](https://github.com/Kuprel/quantum/blob/7cea47ee5065dabc222e1b3a134840171c72f625/lean/math/QuarticLattice.lean#L21) has two periodic axes,
  each with (n + 1)² sites at spacing 1/(n + 1). The physical side length
  is n + 1. The reference Gaussian has inverse covariance given by the
  massive discrete precision matrix at mass parameter one.
- [Schwinger samples](https://github.com/Kuprel/quantum/blob/7cea47ee5065dabc222e1b3a134840171c72f625/lean/math/SchwingerGrowth.lean#L44) use
  [normalized tilted expectations](https://github.com/Kuprel/quantum/blob/7cea47ee5065dabc222e1b3a134840171c72f625/lean/math/SmearFourth.lean#L204).
  The [tilt](https://github.com/Kuprel/quantum/blob/7cea47ee5065dabc222e1b3a134840171c72f625/lean/math/StableTilt.lean#L62) weights by exp(−tV), where
  [V](https://github.com/Kuprel/quantum/blob/7cea47ee5065dabc222e1b3a134840171c72f625/lean/math/QuarticGibbs.lean#L32) sums the cell area times
  [y⁴ − 6cy² + 3c²](https://github.com/Kuprel/quantum/blob/7cea47ee5065dabc222e1b3a134840171c72f625/lean/math/GaussianVertex.lean#L192), with c the
  free variance at the site.
- [Weak](https://github.com/Kuprel/quantum/blob/7cea47ee5065dabc222e1b3a134840171c72f625/lean/math/SmearFourth.lean#L291) imposes numerical bounds on t.
  The following interval lemma proves a strictly positive upper bound
  using the positive smear estimate. [SchwingerAxioms.construction](https://github.com/Kuprel/quantum/blob/7cea47ee5065dabc222e1b3a134840171c72f625/lean/math/SchwingerAxioms.lean#L101)
  takes its minimum with half the clustering radius. This choice precedes
  the cutoff limit. It requires no choice of t depending on n.
- [Convergence](https://github.com/Kuprel/quantum/blob/7cea47ee5065dabc222e1b3a134840171c72f625/lean/math/SchwingerFunctions.lean#L165) supplies a limit
  for the joint Euclidean Schwartz tests. This matters because a definition
  using a limit operator alone would give no convergence guarantee.
  [Reflection positivity](https://github.com/Kuprel/quantum/blob/7cea47ee5065dabc222e1b3a134840171c72f625/lean/math/SchwingerPositive.lean#L152) is for
  finite sums with future support. [Continuation](https://github.com/Kuprel/quantum/blob/7cea47ee5065dabc222e1b3a134840171c72f625/lean/math/ChargedScalarField.lean#L64)
  connects the same analytic moments to [Euclidean products](https://github.com/Kuprel/quantum/blob/7cea47ee5065dabc222e1b3a134840171c72f625/lean/math/TimeAllEuclidean.lean#L84)
  and the [real-time boundary](https://github.com/Kuprel/quantum/blob/7cea47ee5065dabc222e1b3a134840171c72f625/lean/math/TimeEuclidean.lean#L90).
  Sorting removes time-order and compact-time restrictions from the
  Euclidean product test formula. [Exhaustion](https://github.com/Kuprel/quantum/blob/7cea47ee5065dabc222e1b3a134840171c72f625/lean/math/BulkRotation.lean#L321)
  requires full cell weights eventually on every fixed ball. This covers
  the stated regions along the prescribed lattice sequence. It leaves
  independence of arbitrary regulator choices open.

### Which field is obtained

[ScalarTransfer.build](https://github.com/Kuprel/quantum/blob/7cea47ee5065dabc222e1b3a134840171c72f625/lean/math/ScalarTransfer.lean#L107) completes the
space built from the reflected pairing. The construction takes the
representation of its moment sequence and obtains the motion from
[invariance](https://github.com/Kuprel/quantum/blob/7cea47ee5065dabc222e1b3a134840171c72f625/lean/math/TimeCovariance.lean#L56).
[Equivalent](https://github.com/Kuprel/quantum/blob/7cea47ee5065dabc222e1b3a134840171c72f625/lean/math/ChargedScalarField.lean#L123) gives an onto complex
linear isometry preserving the vacuum and intertwining time and space
translations. The generator comparison is an iff for membership in the
two graphs, so it includes their domains.

[Field](https://github.com/Kuprel/quantum/blob/7cea47ee5065dabc222e1b3a134840171c72f625/lean/math/ScalarAxioms.lean#L62) uses real Schwartz tests on
[the plane](https://github.com/Kuprel/quantum/blob/7cea47ee5065dabc222e1b3a134840171c72f625/lean/math/BulkDistribution.lean#L20) with complex-linear
operators on a common dense cyclic domain. Symmetry is asserted on that
domain. Essential self-adjointness of each smeared field would require a
further argument. The [group](https://github.com/Kuprel/quantum/blob/7cea47ee5065dabc222e1b3a134840171c72f625/lean/math/PlanePoincare.lean#L17) consists
of translations and boosts with real rapidity. Covariance includes the
transformed test. [Separation](https://github.com/Kuprel/quantum/blob/7cea47ee5065dabc222e1b3a134840171c72f625/lean/math/PlaneSeparation.lean#L17) means
strict spacelike separation of every pair of support points. The
[swap identity between arbitrary surrounding words](https://github.com/Kuprel/quantum/blob/7cea47ee5065dabc222e1b3a134840171c72f625/lean/math/TimeLocality.lean#L113)
gives [commutation on the domain](https://github.com/Kuprel/quantum/blob/7cea47ee5065dabc222e1b3a134840171c72f625/lean/math/TimeRealization.lean#L88).
The vacuum has norm one and spans the translation-invariant subspace.

### Two independent questions about the conclusion

**Does the gap refer to invariant mass?** The transfer estimate comes from
[decay](https://github.com/Kuprel/quantum/blob/7cea47ee5065dabc222e1b3a134840171c72f625/lean/math/TransferDecay.lean#L557) with factor exp(−s/16).
[The Hamiltonian bound](https://github.com/Kuprel/quantum/blob/7cea47ee5065dabc222e1b3a134840171c72f625/lean/math/ScalarHamiltonian.lean#L66) passes to
[each boosted clock](https://github.com/Kuprel/quantum/blob/7cea47ee5065dabc222e1b3a134840171c72f625/lean/math/TimeGenerators.lean#L58).
[TimeSpectrum.massive](https://github.com/Kuprel/quantum/blob/7cea47ee5065dabc222e1b3a134840171c72f625/lean/math/TimeSpectrum.lean#L24) places the
[operator spectrum](https://github.com/Kuprel/quantum/blob/7cea47ee5065dabc222e1b3a134840171c72f625/lean/math/OperatorResolvent.lean#L20) in zero and
the real interval starting at 1/16. There is also a
[joint measure for each vector](https://github.com/Kuprel/quantum/blob/7cea47ee5065dabc222e1b3a134840171c72f625/lean/math/PlaneMomentum.lean#L101)
with the translation matrix coefficient as its Fourier transform. Its
[support bound](https://github.com/Kuprel/quantum/blob/7cea47ee5065dabc222e1b3a134840171c72f625/lean/math/PlaneMass.lean#L17) allows the origin and
future momenta with E² − p² ≥ (1/16)². This gives a lower bound.
It does not assert a particle exactly at mass 1/16.

**Could the fourth moment come entirely from pairings?**
[SmearFourth.strict](https://github.com/Kuprel/quantum/blob/7cea47ee5065dabc222e1b3a134840171c72f625/lean/math/SmearFourth.lean#L311) bounds the finite
connected moment above by a strictly negative quantity uniform in n.
[BulkState.strict](https://github.com/Kuprel/quantum/blob/7cea47ee5065dabc222e1b3a134840171c72f625/lean/math/BulkState.lean#L179) carries the margin to
the limit. [Removing equal-time support](https://github.com/Kuprel/quantum/blob/7cea47ee5065dabc222e1b3a134840171c72f625/lean/math/SchwingerSeparation.lean#L150)
and [ordering the supports](https://github.com/Kuprel/quantum/blob/7cea47ee5065dabc222e1b3a134840171c72f625/lean/math/SchwingerBoxes.lean#L176) provide a
Euclidean witness. [SignalWitness.nonzero](https://github.com/Kuprel/quantum/blob/7cea47ee5065dabc222e1b3a134840171c72f625/lean/math/SignalWitness.lean#L37)
shows that real-time factorization would contradict this witness.
[TimeExcitation.interacting](https://github.com/Kuprel/quantum/blob/7cea47ee5065dabc222e1b3a134840171c72f625/lean/math/TimeExcitation.lean#L54) passes to
compact tests by continuity. The [cumulant](https://github.com/Kuprel/quantum/blob/7cea47ee5065dabc222e1b3a134840171c72f625/lean/math/ScalarAxioms.lean#L28)
subtracts all three pairings. The one-point functions vanish, as required
for this centered formula.

### Scope of this review

The import closure including the top file contains 336 project modules
and 79,297 lines at this revision. Following the exported statement and
proof references from the registered theorem reaches 5,376 declarations
in 264 modules, including 4,017 marked as theorems. These are counts from
the project map export. They count dependencies. This review traced the chains above
without rereading every proof. Before making
a broader physical claim, a constructive field theorist should review the
cutoff prescription, reflection positivity and boundary-value arguments
against the intended continuum model.
