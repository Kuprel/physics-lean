# Lean proof checklist

Updated 2026-12-14 UTC. The aim of [the essay](info/index.html) is to derive
the laws of physics from simple axioms. Formalize the published results and
prove that each step supplies the hypotheses of the next.

## Still to prove

**Rule** · Prove every item that a paper or a textbook has already proved
before attempting any other. Work in dependency order with the main sequence
first. Open items wait until then, including
[Derive H from the nine axioms](#derive-h-from-the-nine-axioms) and [Bonus](#bonus).

**Next proof in the main sequence** · [From the qubit to two qubits](#from-the-qubit-to-two-qubits).
Every arrow from the axioms to the qubit has a Lean proof or a stated premise,
except one argued in words (`A2>link-needs-three`) and the cited classification
`given-turns`. Next is the pair step of `quantum-theory`: from the qubit to two
qubits.

**Deferred mission** · [Derive H from the nine axioms](#derive-h-from-the-nine-axioms).
The only starting axioms are A1 to A5 and S1 to S4. H names a conditional
result on the [proof map](index.html#H). Its two proofs and the conditions
for equality are in [Area-limited information](#area-limited-information).
The step from the nine to the physical conditions is open. No paper
derives it from these nine axioms.

At each milestone move the proved item next to its prerequisites in
[Checked proofs](#checked-proofs), name the theorem and update the local
proof map. Follow [Verification and handoff](#verification-and-handoff).

Each box below is a theorem to prove or an assumption to discharge. A cited
box becomes checked when Lean proves the stated claim with its actual
hypotheses. For an assumed box, first try to derive it from the axioms.
If a separate input is needed, state it explicitly and record why.

### Work in progress and plans

If a job below stops, restart it from its plan. Finished milestones are
kept in `lean/drafts/`, which Lean does not build. To install one, move it
into `lean/FromAxioms`, register it in `FromAxioms.lean` and
`tools/mksources.py`, and follow [Verification and handoff](#verification-and-handoff).

- [ ] **Pair step of `quantum-theory`, the rest** (Masanes and Müller 2011).
  Plans: [lean/drafts/pairs/PLAN.md](lean/drafts/pairs/PLAN.md) (M1 to M4,
  done and installed) and [main-next](lean/drafts/plans/main-next.md).
  `PairStates.pair_is_two_qubits` gives the states of two bits as the 4×4
  density matrices up to a mirror of one chart, and
  `PairStates.measurement_trace_rule` gives the trace rule, from named inputs
  (box `two-qubits`). Still open: prove Masanes and Müller's Lemma 7, the
  hypothesis `hsc` (`PairLength.SwapAndCnot`), from A3 and A4 (their
  Appendix A); obtain the invariant form `B` (`hBpos`, `hBinv`) from
  `Averaging.exists_invariant_inner` for the compact group of reversible
  changes of the pair, after carrying the triples to a Euclidean space (their
  Lemma 2); derive `hlocG`, that every pair of local rotations is a
  reversible change, from `Turns` and locality; and the dynamics: the
  reversible changes are exactly the unitary conjugations, the group `PU(4)`,
  so an interaction between the bits is forced (their Section IV I).
  `PairStates.pair_keeps_trace` gives the hypothesis of Wigner's theorem for
  that step, in the first case.
- [ ] **`given-action`.** The weak-field equation now takes Feynman's input
  that the spin-2 equation comes from an action (Feynman 1995, sections
  3.5-3.7), stated as `Reciprocity.Reciprocal` on the new assumed box
  `given-action`. `Reciprocity.gauge_of_reciprocal` derives blindness to
  changes of coordinates from it and a conserved source, and
  `reciprocal_iff_gauge` shows that with a conserved source the two are
  equivalent, so the input is a restatement, not a weaker demand. Formalize
  a published route that gives it (van Nieuwenhuizen 1973 was proposed), or
  keep it as a named input.
- [ ] **Four written plans, each to be corrected before proving.** Each file
  ends with a skeptic's findings, some major; fix the plan first.
  - [main-next](lean/drafts/plans/main-next.md): the main sequence after the
    pair step, in 14 milestones. The bridge from the bit of Step 3 to the pair
    model, proving Masanes and Müller's Lemma 7 and the reversible group
    `PU(4)` (with Wigner's theorem proved, not cited), then many bits and any
    number of levels, ending in `quantum_theory_from_axioms`.
  - [vertex](lean/drafts/plans/vertex.md): `given-vertex`, tree rules from a
    named interaction through the Dyson series, in 8 milestones.
  - [einstein](lean/drafts/plans/einstein.md): Lovelock's theorem in four
    dimensions, through jets of the metric, in 7 milestones.
  - [turns](lean/drafts/plans/turns.md): the scope of `given-turns`: which
    weaker statement the uses need, in 3 milestones.
- [ ] **Four more plans, checked and revised.** A skeptic checked each one
  and the planner revised it; points not adopted are listed at the end.
  - [two-derivatives](lean/drafts/plans/two-derivatives.md): allow any number
    of derivatives; for one wave, conservation and gauge invariance leave
    Einstein's operator plus one curvature-squared term, whose exchange
    correction is a contact term suppressed at low energy. 4 milestones.
  - [horizon-fields](lean/drafts/plans/horizon-fields.md): the massless
    two-point function, the KMS condition and the counting rule for mixed
    modes, joined in `HorizonFields`. 8 milestones.
  - [rays](lean/drafts/plans/rays.md): geodesics and Jacobi fields in
    coordinates, a screen bundle along each light ray, and `given-rays`
    from them. 6 milestones.
  - [entropy-flow](lean/drafts/plans/entropy-flow.md): the Flanagan, Marolf
    and Wald conditions for a fluid in local equilibrium. 3 milestones and 3
    optional.
- [ ] **Plans being written,** read-only, each checked and revised, into
  `lean/drafts/plans/`: `given-cardy`, `given-field` (Weinberg's free
  fields), `given-slab` (without gravity) and the three items for
  `E² = (pc)² + (mc²)²`.

### From the qubit to two qubits

- [ ] `quantum-theory`, the pair step: from the qubit to two qubits. The
  states of two bits in Pauli coordinates are the 4×4 density matrices, an
  interaction between the bits is forced, and the trace rule holds (Masanes
  and Müller 2011). In progress; see Pair step in
  [Work in progress and plans](#work-in-progress-and-plans).
- [ ] Prove the two inputs that `PairStates.pair_is_two_qubits` names as
  `haff` and `hfix`: reversible changes act as affine maps on the Pauli
  coordinates of a pair (Masanes and Müller, Lemma 1), and they fix the
  maximally mixed state, the zero triple (their eq. 12). Together they make
  each change linear, which `PairLength.reversible_keeps_length` still takes
  through the type of its set `𝒢`. Both are named on the `two-qubits` box.
  Both follow from A1 to A5 in the paper.

### Assumptions that can be proved

Twelve boxes, ten assumed, the cited `given-turns` and the checked
`given-linear` (for its remaining inputs, in part), have a published or
textbook proof: five in full and seven in part. They come right after the
main sequence, in this order: most checked results resting on them first. Each
line names the box, the proof to formalize and where its item is below. If a
shorter or more elementary proof turns up, use it instead and say how it differs.

1. `given-turns` (64 results). Not proved: the map cites the classification
   of compact groups that move every point of a sphere to every other
   (Montgomery and Samelson 1943, Borel 1949), and `Turns` takes it as the
   hypothesis `TurnsFromTransitivity`. Proving it, or the weaker statement
   the uses need, is the `turns` plan in
   [Work in progress and plans](#work-in-progress-and-plans).
2. `given-linear` (45), in part. Now a checked box: `Causality.relativity_iff`
   and `poincare_of_relativity` prove that every change of frame is a
   Poincaré map, from S1 read as a group and S2 read as the strict light-cone
   order. Three inputs stay open: that every speed below `c` is possible in
   every direction (the order reading), clock-rate reciprocity (Einstein 1905,
   Section 3, fixes the same factor by symmetry), and at least two space
   dimensions. Items in Relativity and particles.
3. `given-vertex` (29). Perturbation theory on the free fields, from the Dyson
   series. Item in Relativity and particles.
4. `given-two-derivatives` (23), in part. The exact form is false, since the
   axioms allow more derivatives; prove that those terms are suppressed by
   powers of the energy over the Planck energy. Item in Forces and geometry.
5. `given-horizon-fields` (10). The massless two-point function, the KMS
   condition and the counting rule for mixed modes are standard computations.
   Item in Horizon fields and thermodynamics.
6. `given-rays` (9). Geodesic deviation is a theorem of differential geometry;
   build geodesics first. Item in Forces and geometry.
7. `given-entropy-flow` (7), in part. Prove the two conditions for a gas or
   fluid in local equilibrium (Flanagan, Marolf and Wald 2000; Bousso,
   Flanagan and Marolf 2003). They fail for general matter. Item in Light
   sheets and the gravity argument.
8. `given-horizon-state` (6), in part. Hawking's calculation for a collapsing
   star derives the thermal outgoing modes at late times. Hartle and Hawking
   (1976) and Unruh (1976) build such states; that the fields near a given
   hole are in one stays assumed. Item in Horizon fields and thermodynamics
   (the Hawking temperature for collapse).
9. `given-capture` (4), in part. The heat cost of erasing a record is a theorem
   (Landauer; Reeb and Wolf 2014); a black hole as a succession of heat baths
   is open. Item **Heat cost** in Supply one route to the upper bound.
10. `given-cardy` (4), in part. The temperature `κ/(2π)` follows from the
    horizon fields, and Cardy's formula is a theorem of two-dimensional
    conformal field theory. `AdSSymmetry.central_charge` gives
    `c = 3L/(2G)` once the stress is normalized by the BTZ mass and spin
    (`btz_scale`). That theorem holds in three-dimensional AdS gravity, which
    on the map is `given-ads-gravity` (three dimensions and Λ < 0, a model
    choice), so this part is not from the nine axioms. Cite the theorem
    itself, not the `central-charge` box, which rests on `cardy` and so on
    `given-cardy`. Entropy equal to area over `4G` stays an input. Item in
    Horizon fields and thermodynamics.
11. `given-field` (2). Weinberg 1964 and 1995, chapter 5: free fields from
    relativity and causality. Item in Relativity and particles.
12. `given-slab` (2), in part. Exact without gravity, from conservation of
    energy and the divergence theorem; only the weak-gravity version is
    published with gravity. Item in Light sheets and the gravity argument.

Not provable from the nine: `given-cast` (experiment supplies it),
`given-local-heat` (Jacobson's physical input), `given-ads-gravity` (4; the
map calls three dimensions and Λ < 0 a choice of model) and `given-rt`
(rests on the [AdS/CFT conjecture](#measurement-and-holography)).
`given-crossing` is a physical argument whose version for every closed
surface fails; whether the version for readable records holds is open.

### Quantum theory and dynamics

- [ ] `quantum-theory`. Complete the Hardy and Masanes-Müller reconstruction
  for pairs and then for arbitrary finite capacity. Identify states, effects,
  reversible dynamics and the trace rule. The existing `obeys-axioms` box
  starts with quantum theory and checks the reverse implication.
- [ ] Extend `QuantumField.slow_packet_obeys_schrodinger` from finite sums
  in one dimension to wave packets in three dimensions. Bound the error
  after removing the rest phase and identify the Hamiltonian `p²/(2m)`.
- [ ] Add the potential from `QEDCoulomb.coulomb_from_exchange`. Derive the
  hydrogen bound energies proportional to `-1/n²`. Use spin and exclusion
  to count two electrons per spatial orbital and `2n²` places in shell `n`.
  The periodic table, bonds and reactions remain outside the scope.

### Relativity and particles

- [ ] `given-linear`: derive the order reading of S2. S2 alone says that
  influence stays inside the closed light cone. `Causality.Relativity` reads
  it as the strict order `BeforeC c` (`q` can be reached from `p` by a signal
  slower than `c`), which also takes every speed below `c` to be possible in
  every direction, the same in every frame. Derive this from an operational
  model of signals. Or start from light signals: by Zeeman's Lemma 1 a
  bijection that keeps the light-like relation both ways keeps the order
  (`CausalCone.lightBefore_iff_order` is its key step), and
  [Borchers and Hegerfeldt 1972](https://doi.org/10.1007/BF01645780) treat
  maps that keep only light-like separation. That route takes light to reach
  every direction in place of every slower speed.
- [ ] `given-linear`: derive clock-rate reciprocity (`ClockReciprocity`, the
  field `reciprocity` of `Causality.Relativity`), or replace it. Without it
  the result is a Lorentz map times a stretch, plus a shift
  (`CausalLorentz.zeeman`; `Causality.dilation_not_relativity`). Einstein
  (1905, Section 3) fixes the same factor from `φ(v)φ(-v) = 1` and the
  symmetry `φ(v) = φ(-v)` of a rod across the motion.
  `CausalFrames.poincare_of_fixed` already fixes the stretch of one map that
  keeps a place across its motion, and `boostFrames_relativity` uses it for
  the boosts along one direction. Find a condition on the whole group, read
  from S1, under which every member has stretch 1, and prove that it turns
  `CausalFrames.Causal c G` into `Causality.Relativity c G`.
- [ ] `given-linear`: the number of space dimensions is an input.
  `poincare_of_relativity` needs at least two (`plane_relativity`: it fails
  in one) and `relativity_iff` is stated for three. No box derives it.
  Müller and Masanes (2013), cited in the essay, relate three dimensions of
  space to the bit under assumptions of their own.
- [ ] Fix the stretch from a mass in place of clock-rate reciprocity
  (`ClockReciprocity`, an extra input of `given-linear`). A uniform
  stretch by `λ` multiplies every clock rate by `1/λ`. If some particle has
  mass `m`, its Compton frequency `mc²/ħ` is a law of physics, so by S1 it is
  the same in every frame, and `λ = 1`. This uses a massive particle, which the
  map reaches only in Step 7; name that dependency on the box.
- [ ] One theorem for `E² = (pc)² + (mc²)²` from the readings of S1 and S2.
  Compose `Causality.poincare_3d` (the stretch fixed by clock-rate
  reciprocity) or `CausalFrames.boost_along_apply` and the four-momentum
  theorems of audit B3-1 (`fourMomentum_mass_shell`,
  `energy_momentum_of_frames`): for every change of frame, the energy and
  momentum of a body of mass `m` satisfy the relation. Its only further input
  is the definition of four-momentum as `m` times the rate of change of
  position and of `c²` times time per unit of the body's own time. Cite it on
  `top-speed` and in the essay's Step 6 item (~1272).

- [ ] `all-particles`. Every elementary system is one of the families already
  built, labelled by a mass and a spin or a helicity. Use the integral over
  the mass shell already proved (`Wigner.integral_shell_invariant`,
  `Wigner.massiveParticle_total_probability`) and include the half-integer
  spin. This is the second half of Wigner's theorem.
- [ ] A one-particle state of `QuantumField.lattice_fock_model` satisfies
  `QuantumField.lattice_klein_gordon`. A one-particle state of the exterior
  algebra satisfies the free Dirac equation whose square is
  `QED.dirac_square_iff_clifford`, with the mass on the mass shell. The tree
  rules remain the `given-vertex` item.
- [ ] Finish the uniform-field part of `QEDMagnetic`. For a uniform field along
  z in the symmetric gauge, the linear term is the orbital generator plus
  twice the spin generator, the quadratic term stays, and the tree-level
  ratio is g = 2. Until then the `QEDMagnetic` module docstring must not
  claim this result (also audit B10-8).
- [ ] Prove the one-loop contribution `(g - 2)/2 = α/(2π)`. Move `g-two`
  to checked once both the tree and one-loop results are proved.

- [ ] `QuantumField.fock_canonical` is the rule `qp - pq = i` for the field and
  its partner on the lattice, and `QuantumField.rate_position` shows that
  under the lattice energy the partner is the rate of change of the field.
  The continuum limit of the lattice is proved for the relation between `ω`
  and `k`. Extend that limit to the field itself.
- [ ] `given-field`. A free field is a sum over the states of its particle and
  its antiparticle. The two-point combination sums over spin at each momentum,
  the antiparticle sum matches the particle sum at reversed momentum up to one
  sign, and the combination is nonzero at spacelike separation.
- [ ] `every-spin`. For every finite spin, a whole spin commutes and a half-whole
  spin anticommutes. The same conclusion holds for a field that interacts,
  once it obeys the locality hypothesis already used for spin 0 and spin 1/2.
  That extension is published. Spin 0, spin 1/2 and the parity of the spin-1
  sum are already proved here.
- [ ] `given-vertex`. A carrier attaches to one line of a collision at a single
  vertex, and the particle travels with the propagator `1/(p² + m²)`. The
  propagator is the inverse of the free wave operator. The vertex is the
  coupling the covariant derivative adds. Derive both from the field already
  built.
- [ ] `Composite.no_signalling` and `Composite.spacelike_commute` say that a
  change on one of two systems leaves the other system's odds fixed, and that
  the two changes commute. Extend both facts to field operators supported in
  regions that no signal can connect. Until then the `no-signal` box, essay
  line ~1299 and the `Composite` header call `spacelike_commute` the
  commuting of operators on separate factors, not S2 (also audit B2-8).
- [ ] Specialize Maxwell to the Poincaré metric in `AntiDeSitter`: the
  source-free equation, charge conservation and the field stress, using that
  metric's Levi-Civita connection.
- [ ] `AdSScalar` classifies the radial solutions of a free field on the Poincaré
  patch. A free bulk scalar at a point is an integral of its boundary values
  against an explicit kernel. This is the smearing of Hamilton, Kabat,
  Lifschytz and Lowe.
- [ ] `given-rt`. On a static slice in three bulk dimensions, the least length
  of an admissible curve divided by `4G` is the boundary entanglement entropy.
  This is the identification the AdS holographic theory has to discharge.
  The published way to discharge it is the replica argument of Lewkowycz and
  Maldacena.
- [ ] `AdSScalar.mass_dimension` says a radial power `z^Δ` solves the wave
  equation when `Δ(Δ - d) = m^2 L^2`. The larger root is the dimension of the
  boundary operator the field creates, and the value of the field at the
  boundary is the source for that operator. This is the rule of Gubser,
  Klebanov, Polyakov and Witten for one free scalar. If the proof will not
  close, it is an input of the holographic theory, beside `given-rt`. The
  existence of the boundary theory stays the Bonus item.
- [ ] A black hole in anti-de Sitter space, joined to an auxiliary system, has
  a quantum extremal surface: the least area plus the bulk entropy. That
  surface makes the entropy of the radiation rise and then fall. This is the
  2019 calculation. It uses the length rule in `given-rt`. The same fall for
  a universe with no anti-de Sitter boundary stays in Bonus.

### Forces and geometry

- [ ] `given-two-derivatives`. Derive the two-derivative approximation for
  the linearized equations. Bound the errors from higher terms using
  `Scales.suppression_identity`. Suppression alone does not imply vanishing.

- [ ] `Forces.charges_form_lie_algebra` assumes that the commutator of two charge
  matrices is a sum of those matrices. Prove that assumption from the soft
  factor for two spin-1 carriers at once, the same demand as
  `Forces.charge_conservation`. The sign change of `f` and the Jacobi identity
  are already proved from the assumption.
- [ ] `Forces.spin_one_and_two_opposite` gives the static spin-1 exchange and
  the static spin-2 exchange opposite signs.
  `Forces.masses_attract_like_charges_repel` proves attraction for any
  `0 < m₁` and `0 < m₂`, and
  `Links.like_charges_repel_and_masses_attract` covers every pair of positive
  masses through `0 < m₁ * m₂`. `PremiseLinks.masses_attract_of_floor` takes
  S3 as `EnergyFloor` and derives both masses positive for bodies whose
  energy is not the floor itself. Left: fix the sign of `a` in
  `Links.newton_weight_from_weak_field_equation`, now a normalization (also
  audit B4-4).
- [ ] A freely falling lab sees the flat-space laws. Written so that they hold in
  every coordinate system, those laws are the laws in curved spacetime.
  `maxwell-curved` makes part of this step in Lean
  (`Links.light_falls_so_curved_maxwell_is_unique`, under the named
  assumption `SeenWithSpinTwoCoupling`) and the rest in words. Prove the
  rest. The tensor items then carry an identity from one chart to every chart
  on a patch.
- [ ] `Maxwell.fieldStrength` and `Maxwell.current` are tensors. If the equation
  holds in one coordinate system on a patch, it holds in every coordinate
  system on that patch. When the connection vanishes and the metric is
  Minkowski, `Maxwell.current` reduces to the divergence in
  `Forces.maxwell_unique`. The flat case is already checked for one plane wave.
- [ ] Derive the transformation law for connection coefficients, including
  second derivatives of the coordinate change. Show that the extra terms
  cancel in the Riemann and Einstein tensors.

- [ ] The metric is the geometry every particle experiences. A free particle
  follows a geodesic of that metric, and a light ray is a geodesic of zero
  length. Those directions are the light cones of the metric. A charge that
  feels the field follows the Lorentz force law instead;
  `Maxwell.lorentz_force_from_field_equations` gives it as a balance of
  stress, and the path of a point charge is an item below. The next item
  derives `given-rays`, the law for how neighboring geodesics separate. In
  flat space the geodesic is uniform straight-line motion. That is Newton's
  first law.
- [ ] `given-rays`. Lean has no geodesics on a curved spacetime yet. Build them.
  The separation of two neighboring light rays is a Jacobi field, and it obeys
  `J'' = -KJ` in a frame moving with the rays. The trace of that law is
  already identified with the Ricci tensor.
- [ ] `Maxwell.lorentz_force_from_field_equations` says the divergence of the
  matter stress is minus the current contracted with the field. Derive the
  path of one point charge from that balance.
- [ ] A mass `M` at rest produces the potential `-G M / r`. A slow mass `m` then
  accelerates by `-G M / r²` along the line between them. This is Newton's
  second law with the inverse-square force. `Forces.static_spin_two` is the
  weight of the exchange, and the sign is the push-and-pull item above.
  `QEDCoulomb.coulomb_force` is the same inverse-square statement for charges,
  and it is already checked. The geodesic equation is the exact path this
  approximates. The force of `A` on `B` is minus the force of `B` on `A`,
  because the potential depends only on the separation. That is Newton's
  third law.
- [ ] `einstein`. Iterating the weak-field equation on its own energy produces
  Einstein's full equation (Deser 1970), and the flat background used to start
  that argument does not appear in the result. Only the metric does. The same
  equation is the only one with two derivatives that conserves energy and
  momentum (Lovelock 1971). Conservation of Einstein's tensor, and the match
  at first order, are already proved.
- [ ] `black-hole-radius`: Birkhoff's theorem (the Schwarzschild solution is
  the only spherically symmetric vacuum solution), and that the horizon is
  the boundary of what can signal to infinity. The solution (in coordinate
  patches), the radius `2GM/c²` and `no_escape` are checked.
- [ ] Prove Penrose's theorem for a noncompact Cauchy hypersurface,
  null convergence and a closed future trapped surface. Conclude future
  null geodesic incompleteness.

### Horizon fields and thermodynamics

- [ ] The vacuum two-point function of a massless free field is
  `1/(4π² × interval)`. This is the first fact of `given-horizon-fields`.
- [ ] A mixing of wave modes with Bogoliubov coefficients `α` and `β` obeying
  `α² - β² = 1` puts `β²` quanta in the mode.
  `Unruh.planck_from_bogoliubov` turns that number into Planck's law. This is
  the counting rule in `given-horizon-fields`.
- [ ] The KMS condition for the field state: a state at temperature `T`
  repeats in imaginary time with period `ℏ/(k_B T)`. The finite Gibbs case
  is `Thermal.kms_boundary`.
- [ ] `given-horizon-fields`. The vacuum two-point function is the massless-field
  item above, the KMS period is the KMS item above, and the counting rule is
  the Bogoliubov item above. That number in each mode is Planck's distribution at
  that temperature.
- [ ] `Unruh.hawking_temperature` gives the temperature by matching the horizon
  to an accelerating observer. Prove the same temperature for a star that
  collapses to a black hole. This is the published derivation behind
  `given-horizon-state`.
- [ ] Cardy's count. In a two-dimensional conformal theory the number of states
  at high energy is the leading square-root formula. The central charge
  `c = 3L/(2G)` is `AdSSymmetry.central_charge`, with the stress normalized
  by the BTZ mass and spin (`btz_scale`) in three-dimensional AdS gravity
  (`given-ads-gravity`, a model choice). `BTZ.rotating_cardy` is the
  comparison that uses this count.
- [ ] The classical mass of empty thermal anti-de Sitter space is `-1/(8G)`.
  `BTZ.thermalAdS` defines that value. Compute it.
- [ ] `given-cardy`. The horizon temperature is `κ/(2π)`, the Unruh temperature
  of the near-horizon acceleration. For Schwarzschild,
  `Unruh.hawking_temperature_of_no_cone` gets the period `2πc/κ` from the
  absence of a cone point (audit B8-2). Apply it to the surface gravity `BTZ`
  already computes. The entropy is the circumference divided by `4G`, as in
  `BTZ.entropy` and `BTZ.first_law`. `Scales.quarter_is_forced_three` shows
  that, given the mass and the temperature of the nonrotating hole and an
  entropy proportional to the circumference, the first law holds only with
  the quarter (also audit B5-8). Cardy's leading count and the vacuum energy `-1/(8G)`
  are the two items above.

### Light sheets and the gravity argument

- [ ] `given-entropy-flow`. Give a matter model with a differentiable flux
  and derive `s' ≤ (2π/ℏ) T(k,k)` on each generator. Show when the starting
  inequality holds for cuts with nonzero flux. The empty cut is checked.
- [ ] `given-slab`. Two opposite light sheets through one slab use equal initial
  area units and zero initial expansion, measure the same total entropy, and
  have matching focusing budgets. With no shear and nonnegative null energy
  the budget is the energy density.
- [ ] `Bekenstein.bekenstein_bound` bounds the entropy by the integral of the
  focusing budget over a slab of width `2R`. Prove that this integral is the
  mass of an isolated body.
- [ ] One theorem: the hypotheses of
  `Raychaudhuri.clausius_on_every_light_ray_gives_einstein` imply the
  conclusion of `Curvature.einstein_equation_with_cosmological_constant`.
  The light-ray match and the step that makes the multiple a constant are
  proved apart.
- [ ] Einstein's equation with a positive cosmological constant and nothing
  else has the solution whose scale factor is `exp(t √(Λ/3))`. Its observer
  horizon is finite. This is de Sitter space. Anti-de Sitter space, the
  negative case, is already checked.
- [ ] A homogeneous isotropic metric reduces Einstein's equation to an equation
  for the scale factor `a(t)`. This is the Friedmann equation. de Sitter is
  the case with nothing in it but `Λ`.
- [ ] Prove a finite observer horizon when the future integral of `dt/a(t)`
  converges. Test why acceleration alone is insufficient with
  `a(t) = t log t` for `t > 1`.

### Charges and the formula

- [ ] `Charges.family` builds one family as three colours, a left-handed weak
  pair of quarks and one of leptons, and right-handed singles, with no
  right-handed neutrino. The W turns an up quark into a down quark and a
  neutrino into an electron, so `down = up - 1` and `neutrino = electron + 1`.
  `charges_forced` takes this shape as given. `hypercharges_forced` takes
  only the multiplets (three colours, left pairs, right singles, no
  right-handed neutrino), with free hypercharges. Derive
  the shape. Until derived, keep the family as an input specifying the
  shape. Why this cast, and the measured numbers, stay on the Bonus line.
- [ ] `anomalies`. A chiral gauge theory is consistent only when the four sums
  over the charges vanish. `Charges` still takes those sums as hypotheses.
  Discharge them. This is the Adler-Bell-Jackiw theorem.
- [ ] The strong force acts on colour. A combination that can travel off on its
  own is a colour singlet. Three quarks in a singlet are a baryon, and a quark
  with an antiquark is a meson. The lightest baryons are the proton, two up
  quarks and one down quark, and the neutron, one up and two down.
  `Charges.proton`, `Charges.neutron` and `Charges.our_world` already fix
  their electric charges, and hydrogen is neutral. The continuum theory that
  keeps colour confined stays the Bonus item.
- [ ] `formula`. The most general low-energy formula built from the cast, obeying
  the rules already proved and keeping the terms with the fewest derivatives,
  is the five-part formula on the box: gravity, forces, matter, the Higgs
  field and the masses. The quantum corrections to Newton's law computed from
  this formula are part of the same item. `Scales.suppression_identity` is
  their size. The corrections themselves are cited (Donoghue 1994). The same
  identity is the size of every higher term. Pure gravity has a divergence at
  two loops that no redefinition of the existing terms absorbs (Goroff and
  Sagnotti 1986). The theory that replaces the formula stays in Bonus.
- [ ] A resting value of the Higgs field that is not zero gives the W and the Z
  their masses and leaves the photon massless. The Yukawa term gives a mass
  to a fermion whose left-handed and right-handed parts carry different
  charges. Three Yukawa matrices give a unitary mixing of the quarks, with
  one phase. The size of each entry stays among the measured numbers. This
  is the mass generation of Weinberg and Salam.

## Fix what the audits found

A full audit of the Lean library ran on 2026-12-14. It read about 60 modules
of `lean/FromAxioms` in full and checked about 110 map boxes, and a skeptic tried to
refute each critical and major finding. No checked theorem was found false.
The problems are claims on the map, in the essay or in docstrings that are
stronger than the Lean statements, inputs that a definition or a hypothesis
puts in without naming them, and hypotheses that only trivial cases meet.
Modules added since (`Links`, `Turns`, `BitChart`, `Evolution`,
`CanonicalPair`, `TwoQubitGroup`, `Schwarzschild`, `FrameLines`, `Helicity`)
were not part of it.
Each line names the box and ends with its audit ID. The findings of a
proof-map audit are being merged into this section too. A line that says
"see" points to an item earlier in this file that already covers it.

### Critical and major

**Relativity and particles**

- [ ] `top-speed`, `particle`:
  `Links.moving_bodies_of_one_mass_are_one_particle` still writes `E = γm`
  and `p = γmw` by hand through `Relativity.energy_momentum` with `c = 1`.
  Rebuild it on `Relativity.energy_momentum_lorentz` with the family
  `Relativity.lorentz 1` (audit B3-1).

**Fields and QED**

- [ ] `coulomb`: add `push-pull` to d, or tie
  `QEDScattering.static_exchange` to
  `Links.coulomb_weight_from_maxwell_equation` and
  `Links.like_charges_repel_and_masses_attract` (audit B9-1).

**Forces and geometry**

- [ ] `range`: `Forces.yukawa_solves` has no derivative in its statement.
  Restate it with `HasDerivAt`, and cite `yukawa_deriv` and `yukawa_deriv2`
  at essay line ~1323. The box g still says the free-field step is argued in
  words, although `FieldLinks.yukawa_solves_static_carrier_equation` proves
  it (audit B4-3).
- [ ] `push-pull`: see the item on
  `Forces.spin_one_and_two_opposite` in
  [Forces and geometry](#forces-and-geometry) above (audit B4-4).

### Minor

**The stage and the bit**

- [ ] `link-needs-three` (`TwoBits`): the module notes (lines 25-31) and the
  docstrings near lines 357, 373 and 396 still call `hL`, the turns about the
  poles, the assumption `given-turns`. On the map `given-turns` is now the
  cited classification, and `Turns.bit_has_three_dimensions_of_transitive`
  reaches `n + 1 = 3` without `hL`. Reword them (TODO audit, 2026-12-14).

**Quantum theory and dynamics**

- [ ] `qubit`: the `Qubit.U_rotates` docstring ("Reversible changes of the
  ball are unitary matrices") and the `Qubit` header speak of all unitaries,
  but the theorem covers only the z-axis turns `U θ`. Reword both, or prove
  that every 2x2 unitary acts on the ball as a rotation in SO(3)
  (audit B2-11).
- [ ] `obeys-axioms`: A3 is checked for the face of one pure outcome
  (`Universal.never_outcome_iff`). Prove it for the face of a projector of
  any rank, or say so in a g line (audit B6-2).

**Entanglement and Bell**

- [ ] `no-signal`: see the item on `Composite.no_signalling` in
  [Relativity and particles](#relativity-and-particles) above (audit B2-8).

**Fields and QED**

- [ ] `g-two`: see the `QEDMagnetic` item in
  [Relativity and particles](#relativity-and-particles) above (audit B10-8).

## Machine-check every connection

- [ ] Run `node map/tools/check.js --strict` after indexing. For every
  `missing` pair prove a theorem applying the earlier result to establish
  the later claim. List it on the destination box. Keep this open until
  the strict check passes. A shared definition alone is insufficient.
- [ ] Review each `premise` and `context` link against the actual theorem
  hypotheses. Formalize the translation from each physical statement.
  Replace `cited` links as proofs land. Keep `open` questions distinct.
  `check.js` now checks a premise when a theorem on the destination box
  takes a Lean name of the source box as a hypothesis (for the setting: uses
  it in its statement), and prints the count. `PartOnePremises` and
  `PremiseLinks` state the axioms and assumed boxes for many of them. Left:
  every premise it prints without a path, every `context` (`~`) arrow, and
  `A2~>link-needs-three`, which needs a chart from the bit to the pair's
  coordinates.
- [ ] For boxes with several claims, verify the dependencies of each claim.
  One theorem call currently establishes a link between two boxes.

## Derive H from the nine axioms

**Target.** Define which experiments belong to a region with boundary area
`A`. From the nine alone, prove that every region in that class has a largest
perfectly readable count `N` with `log N ≤ A / (4 ℓ_P²)`. Separately explain
when a horizon attains the bound. The definition of the class must be
independent of the desired inequality. A conditional proof earns its own
checkmark and leaves the physical premise open.

### Define the claim before choosing a proof

- [ ] State A1 to A5 and S1 to S4 for the same mathematical model. Map each
  field of the model to the essay. Identify extra hypotheses in the existing
  proofs, including dimension, regularity and the connection between energy
  and the spacetime metric. Exhibit a model to check consistency.
- [ ] Build `Region.reads W` from preparations and **one** measurement
  distinguishing all `W` labels. Use `Capacity.capacity_le` and
  `Capacity.capacity_attained` for finite quantum systems. Explain which
  joint experiments a single observer can complete under S2. A1 concerns
  one bit and gives no spatial density of bits.
- [ ] Test the original quantifier over **every closed surface**. Compare a
  spatial ball, the region accessible to an observer and an inward light
  sheet. For the large-ball test below, either construct jointly readable
  records at positive volume density or derive the obstruction to doing so.
  Include closed universes and incomplete sheets. See
  [Bousso, sections IV and VI](https://arxiv.org/pdf/hep-th/0203101#page=16).
- [ ] Derive the required gravitational dynamics from S1 to S4. In
  particular, close the remaining inputs to `given-linear` (the order
  reading, clock-rate reciprocity, the dimension of space),
  `given-two-derivatives`, `einstein` and `given-rays`. Keep Jacobson's
  local entropy law out of this derivation so the proof cannot assume the
  area dependence it is meant to explain.

### Supply one route to the upper bound

Either route suffices. `AreaCapacity.Admissible` lists sufficient hypotheses.
Prove them for the physically defined regions, or find a direct proof.

- [ ] **Light sheets.** Derive the entropy gradient in `given-entropy-flow`.
  Construct the nonexpanding sheet for each region, follow the record up to
  caustics and prove `Crossing.through`. Account for records escaping through
  another boundary. Show that different termination times still give the
  integrability conditions in `Crossing`.
- [ ] **Capture.** Prove what `black-hole-radius` leaves unchecked
  (Birkhoff's theorem and the horizon as the edge of what can signal out;
  the Schwarzschild solution itself is checked) and derive the temperature
  inputs in `given-horizon-fields`. Construct a witness for `Capturable` for an
  isolated sphere. Bound the final area and account for radiation, auxiliary
  matter and any record left outside. Determine which other surfaces qualify.
- [ ] **Heat cost.** Starting with reversible dynamics and a thermal state,
  use [entropy inequalities](#entropy) and
  [Gibbs weights](#temperature-and-thermal-states) to bound the entropy
  lost outside per unit energy absorbed. Derive `HeatLaw` in a controlled
  limit. Track the correction if the temperature law stops at positive mass.
  Invoking a second law with quarter-area entropy inserted would be circular.
- [ ] **Join the proof.** Prove `area_limited_information` for every region
  in the chosen domain with only the nine as physical premises. Audit each
  hypothesis, including those hidden in definitions. State any restriction
  on the original domain explicitly. If the universal version fails, give a
  model satisfying all nine and a region violating it.

### Explain horizon saturation

- [ ] Derive a family of physically distinguishable horizon states. Show
  that a reversible transfer to the full area exists and that the ensemble
  accounts for the transferred entropy. A4 alone describes reversible
  changes of pure states. Establish the thermodynamic equality separately.
- [ ] Determine whether exact equality selects discrete areas
  `A = 4 ℓ_P² log N`, or whether saturation is a large-area limit. In the
  latter case bound the missing entropy `ε(A)` in `horizon_lower_count`
  and prove `ε(A) / (A / (4 ℓ_P²)) → 0`. Separate the arithmetic rounding
  loss from any physical loss.
- [ ] **Close the mission.** Derive the upper bound and the applicable
  equality or limit in the same model. Verify the nine starting points on
  the map and check the final Lean theorem for extra physical premises.
  A clean logical axiom audit alone cannot check those premises.

## Bonus

These are research questions. Keep any additional physical principles visible
as assumptions even when all the mathematics downstream has been checked.

### Measurement and holography

- [ ] `measurement`. Determine which interactions make a stable record,
  and whether the axioms select one outcome. A diagonal reduced state
  still contains the probabilities of every outcome. The repeatable
  projective update belongs to the finite measurement proofs in
  [Entanglement and measurement](#entanglement-and-measurement) below.
- [ ] Construct a boundary theory matching `AdSStress`, `AdSSymmetry` and
  `Holography`. Identify the bulk regions it encodes and test saturation.
- [ ] The AdS/CFT conjecture. Quantum gravity in a space that is
  asymptotically anti-de Sitter in `d + 1` dimensions is the same theory as
  a conformal field theory without gravity on its `d`-dimensional boundary.
  Every state, observable and probability of one is a state, observable and
  probability of the other.
  - The original case (Maldacena 1997): type IIB string theory on
    `AdS₅ × S⁵`, with `N` units of five-form flux, equals `N = 4`
    super Yang-Mills theory with gauge group `SU(N)` in four dimensions. The
    parameters match as `g_s = g²/(4π)` and `(L/ℓ_s)⁴ = g²N`.
    Classical gravity is the limit of large `N` and large `g²N`.
  - The dictionary (Gubser, Klebanov and Polyakov 1998; Witten 1998): the
    bulk partition function, with a field `φ` held at `φ₀` on the boundary,
    equals the boundary generating function,
    `Z_bulk[φ → φ₀] = ⟨exp ∫ φ₀ O⟩_CFT`. A bulk field of mass `m` meets a
    boundary operator `O` of dimension `Δ` with `Δ(Δ - d) = m²L²`.
  - Consequences already checked in Lean as bulk statements. The relation
    `Δ(Δ - d) = m²L²` is `AdSScalar.mass_dimension`. The central charge
    `c = 3L/(2G)` of `AdS₃` (Brown and Henneaux 1986) is
    `AdSSymmetry.central_charge`. With Cardy's formula (`given-cardy`) it
    gives the BTZ entropy as area over `4G`.
  - Consequence still assumed: the Ryu-Takayanagi formula
    `S(A) = Area(γ_A)/(4G)`, the box `given-rt`. Lewkowycz and Maldacena
    (2013) derive it from the dictionary.
  - Proving the conjecture would discharge `given-rt` and close
    `holographic-theory`. No proof is known, even for `AdS₅ × S⁵`. The
    evidence is matched symmetries (the isometries of `AdS_{d+1}` are the
    conformal group of the boundary), matched spectra and many computations
    that agree on both sides. Keep it an assumption until a proof exists.
    See [Maldacena](https://arxiv.org/abs/hep-th/9711200),
    [Gubser, Klebanov and Polyakov](https://arxiv.org/abs/hep-th/9802109),
    [Witten](https://arxiv.org/abs/hep-th/9802150) and
    [Lewkowycz and Maldacena](https://arxiv.org/abs/1304.4926).
- [ ] Construct a description of a cosmological horizon with no AdS
  boundary. Determine whether the area bound applies to its records.

### The measured inputs

- [ ] Derive three spatial dimensions and one time dimension.
- [ ] `given-cast`. Explain the particle content, the number of families
  and measured parameters. Keep unexplained values as experimental inputs.

- [ ] Which neutrino case is ours. `Charges.family` assumes no right-handed
  neutrino, and that shape is the item in Still to prove. A right-handed
  neutrino whose mass works like the electron's leaves one free charge:
  `Charges.charges_with_right_handed_neutrino` leaves the line
  `3 qu + qe = 1`, and `Charges.on_the_line` shows hydrogen stays neutral
  while the neutrino and the neutron carry equal and opposite charges. A
  neutrino that is its own antiparticle closes that freedom. The essay's
  fine print says which case is true is not yet known. Derive the case. If
  the proof will not close, name it in `given-cast`.
- [ ] A continuum interacting quantum field theory in four dimensions, built
  as a mathematical object. The algebraic free fields and the tree amplitudes
  are already checked. No such interacting object is known. For the strong
  force the existence question is a Clay problem. The colour-singlet
  combinations are the item in Still to prove. QED on its own is
  widely expected not to exist at arbitrarily high energy. Until the object
  exists, the join from the axioms to the full formula cannot be checked as
  one object.
- [ ] Dark matter. The quarks, leptons, gauge bosons and Higgs of the cast
  supply the source `T` in
  `Curvature.einstein_equation_with_cosmological_constant`. Galaxies and the
  early universe require a density about five times that source. Derive
  further degrees of freedom whose contribution to `T` is about five times
  the cast's, and whose contribution to the photon's `Maxwell.current` is
  zero. If the proof will not close, add that species to `given-cast`.
- [ ] Why there is more matter than antimatter.
  `SpinStatistics.causality_forces_statistics_and_antimatter` gives the
  exchange sign `ζ ε = -1` and equal weights `‖κ‖ = ‖lam‖` for the particle
  and antiparticle parts of a field. Equal mass enters through the assumed
  `given-field` box, and opposite charge is not proved (audit B7-9). The
  matter term of the formula pairs the two. Derive a nonzero surplus of
  quarks over antiquarks, a net baryon number, from the cast and from the
  expansion `a(t)` in the expanding-universe item in Still to prove. The
  derivation breaks
  conservation of baryon number, treats particles and antiparticles
  differently under charge conjugation and under charge conjugation with
  parity, and uses an expansion that is out of equilibrium.
  Once the four anomaly sums vanish, `Charges.charges_forced` fixes the
  charges of one family of the assumed shape, without a right-handed
  neutrino, and `Charges.three_families` does the same when the three
  families are given the same charges. If
  the proof will not close, name the extra ingredient in `given-cast`.
- [ ] The size of `Λ`. `QuantumField.vacuum_energy` says the empty state carries
  the sum of `ω / 2` over the modes, and `QuantumField.fock_energy_floor`
  says that sum is the lowest level when every `ω` is positive. Cut off at
  `Scales.planck_length_value`, this sum would curve space about `10^120`
  times more than the measured cosmological constant. The essay's range,
  depending on the cutoff, is 55 to 120 powers of ten.
  `Curvature.einstein_equation_with_cosmological_constant` leaves `Λ` free,
  and the formula's `(R - 2Λ) / (16πG)` allows it. Prove which finite part of
  the sum the axioms remove. What remains is the measured `Λ`: nearly zero,
  and yet not zero.

### Quantum gravity

- [ ] Explain the microscopic theory at `Scales.planck_length_value`.
  Recover the low-energy formula and quantify its corrections. Test
  the probe estimate behind `Edge.smallest_length`.
- [ ] `causal-order`. Describe superposed causal orders and recover S2
  where a classical geometry emerges.
- [ ] `information-paradox`. Show how radiation recovers a pure state
  after evaporation without an AdS boundary. Track the correlations
  that allow an approximately thermal spectrum.
- [ ] Give initial conditions and evolution for the early universe.
  Derive the large-scale expansion and explain the entropy arrow.
- [ ] Energy and momentum as Noether charges. Show that the quantities
  conserved because the laws are the same at every time and every place (S1)
  are, for a free body, `m` times its four-velocity, with energy scaled by
  `c²`. Then the definition of four-momentum used for `E² = (pc)² + (mc²)²`
  is derived, not chosen. Needs a Lagrangian or Hamiltonian framework for a
  relativistic particle, which the library does not have yet.

## Verification and handoff

1. Keep the nine starting axioms. State extra inputs as hypotheses and
   track their derivation. No skipped proofs or unchecked shortcuts.
   Keep Lean lines within 100 characters and avoid long dashes. Preserve
   `lean/FromAxioms/` over older drafts.
2. Add modules and rows to `lean/FromAxioms.lean`. From `lean/` run `lake build`
   then `lake env lean Audit.lean`. Require no project axioms and only
   `propext`, `Classical.choice` and `Quot.sound`. Check warnings and hypotheses.
3. Update `map/data-*.js` and `MAP_RECENT`. From the root run
   `python3 map/tools/leanindex.py` then `node map/tools/check.js`.
   The index rebuilds Lean and the checker rejects stale sources.
   Then run `node map/tools/status.js`, which counts the git history and
   the Lean library for the [status page](status/) and the map's color modes.
4. Update `tools/mksources.py`, `tools/checked.html` and `info/index.html`.
   Run `python3 tools/mksources.py` then
   `python3 tools/insert_checked.py THEOREMS FILES LINES` with the printed
   counts. Check both pages, search, proof links and layout locally.
5. GitHub Pages serves the [map](https://kuprel.github.io/physics-lean/),
   [essay](https://kuprel.github.io/physics-lean/info/) and
   [status page](https://kuprel.github.io/physics-lean/status/) from `main`.
   The old map address redirects to the front page. Push `main` after
   each major theorem when publishing.

## Checked proofs

### The stage

- [x] Mixing two preparations and forgetting which one was made mixes the odds.
  `forgotten_eq_combo` says the forgotten mixture is the weighted sum of the
  two states. If that mixture is again a state, the set of states is convex,
  by `convex_of_forgetting`. The odds of one question are a straight line in
  the state, by `outcome_straight`. Both `forgotten_eq_combo` and
  `outcome_straight` hold by unfolding the definition of `forgotten`, so the
  mixing law is a definition, not a result (audit B1-3). Taking every list
  of odds between 0 and 1 as a state, that set is convex, by
  `preparations_convex`. A coin asks one
  question, and its state space is the segment from 0 to 1, by
  `one_question_segment` and `coin_convex`. The setting box keeps the
  straight-line shape of a reversible change.
- [x] A reversible change is a straight-line map of the state set onto itself.
  That set is closed and bounded and has an interior, so the family of such
  maps is bounded, by `reversible_bounded`. This is the boundedness half of
  `given-compact`.
- [x] `given-compact`. The reversible changes of a bit form a closed family,
  by `reversible_closed`. With the bound above, finitely many dimensions make
  the family a compact group, by `reversible_compact`,
  `symmetry_topologicalGroup`, and `symmetry_compactSpace`. The straight-line
  shape is the meaning of a reversible change in these theorems. The closed
  bounded state set, with an interior, is A1.

### The bit

- [x] [SharedBall.lean](lean/FromAxioms/SharedBall.lean) shows by Step 2 that
  the shared bit of a pair is a ball once its states meet the bit axioms
  (`sharedIsBit_of_axioms`), and [QubitFromPairs.lean](lean/FromAxioms/QubitFromPairs.lean)
  takes the chart's dimension from Step 3's count
  (`bit_is_the_bloch_ball_of_pairs`). That the shared bit has as many
  dimensions as each bit is read from A3.
- [x] In [Turns.lean](lean/FromAxioms/Turns.lean), A4 (`BitGroup`), locality
  of changes made on one half of a pair, and one cited step replace the
  assumption that each bit turns freely about its pole. The cited step is
  `TurnsFromTransitivity`, the classification of closed connected groups
  transitive on a sphere of odd dimension (Montgomery and Samelson 1943,
  Borel 1949; Masanes and Müller 2011, Sec. IV E): every turn about a pole, or
  `G₂` in dimension 7, whose turns about a pole include `SU(3)`. `blocks_bound`
  shows those still need at least nine dimensions. `bit_has_three_dimensions`
  runs from the cited step, product measurements, A3, A4, locality and the
  Step 3 count `K` (taken as a hypothesis) to `n + 1 = 3`, and the qubit
  meets every hypothesis.
- [x] In [BitChart.lean](lean/FromAxioms/BitChart.lean), any bit of Step 2 is
  carried by a straight-line map onto the unit ball of
  `EuclideanSpace ℝ (Fin 3)`: symmetries become isometries, measurements
  become `α + ⟪w, r⟫`, and a separating measurement gives the trace rule
  (`bit_is_the_bloch_ball`). The dimension is still a hypothesis there.
- [x] In [TwoBits.lean](lean/FromAxioms/TwoBits.lean), product measurements
  and A3 for the pair give the inputs of `ThreeDimensions`. A pair state is a
  straight-line table of odds, `odds_tripleOf` and `tripleOf_odds`, and
  `products_iff_weight_nonneg` makes odds never negative for every pair of
  measurements the same as the nonnegative joint weights. `SharedIsBit` is A3
  for the pair, and `sharedBit_dimension` gives the dimension of the `00, 11`
  face. `link_needs_three`, `bit_has_three_dimensions_of_pairs` and
  `bit_has_three_dimensions_of_spans` use them. The witness
  `qubitPairs_satisfies_link_hypotheses` covers every state of two qubits with
  every turn about the poles, and `qubit_satisfies_pairs_hypotheses` meets all
  hypotheses of the count together. In TwoBits the turns about the poles are
  the hypothesis `hL`. Turns.lean reaches the same dimension count without
  `hL`, from A4, locality and the cited classification `given-turns`.
- [x] `mem_qubitShared_iff` identifies `qubitShared` with the usual family of
  two-qubit states. `matchingState a b s` is the Step 4 matrix on the span of
  `00` and `11`. It is a state exactly when `s^2 + a^2 + b^2 ≤ 1`, and its
  ball coordinates are `shape s (reflectionOf (a, b))`.
- [x] The pair step, in [PairPauli.lean](lean/FromAxioms/PairPauli.lean),
  [PairLocal.lean](lean/FromAxioms/PairLocal.lean),
  [PairLength.lean](lean/FromAxioms/PairLength.lean) and
  [PairStates.lean](lean/FromAxioms/PairStates.lean) (Masanes and Müller
  2011, Section IV I and Appendix A). Each triple is read from exactly one
  Hermitian 4×4 matrix of trace one, and lies in `qubitPairs` exactly when
  that matrix is positive semidefinite (`exists_unique_trace_rule`,
  `mem_qubitPairs_iff`). Local unitaries act as `localPair A B`, and every
  pair of rotations arises (`blochPair_local`, `exists_unitary_of_rotations`).
  By the Schmidt form, a convex set that holds the shared bit of two qubits
  (`qubitShared`) and is closed under local rotations holds every two-qubit
  state (`qubitPairs_subset`). Their Lemma 8 (`reversible_keeps_length`) and
  the end of Theorem 5 (`shared_is_qubit`) take Lemma 7 as the named
  hypothesis `SwapAndCnot`, which the SWAP and CNOT gates meet
  (`swapAndCnot_of_gates`). `pair_is_two_qubits` joins the four files with
  none of their results as hypotheses: the state set is `qubitPairs` or its
  mirror in the second chart. `measurement_trace_rule` gives the trace rule
  for every measurement, and `pair_keeps_trace` shows that in the first case
  every reversible change keeps `tr(ρσ)`. The named inputs are `haff`,
  `hfix`, `hG`, the form `B`, `hlocG`, `hsc` and `htrans`, and
  `qubitPairs_meets_chain_hypotheses` meets all of them with every unitary
  conjugation and the dot product.
- [x] `ThreeDimensions.bit_has_three_dimensions` takes a continuous flip of the
  pole in place of `2 ≤ n + 1`. `two_le_of_smooth_flip` derives `2 ≤ d` from
  that flip. On a line that flip is `Reversible.no_smooth_flip_line`, from
  `classical_bit_cannot_flip_smoothly`. Its path is free, so the flip
  hypotheses encode only `2 ≤ n + 1`. The A4 content is in
  `AffineBit.two_le_of_affine_bit` and `Turns.two_le_of_bitGroup` (audit B5-1).
- [x] In [AffineBit.lean](lean/FromAxioms/AffineBit.lean), `action_continuous`
  proves joint continuity. `fixed_state` averages an affine orbit in the compact
  group of symmetries. After translation, `linearPart_continuous` and
  `centered_invariant` give a continuous linear action on `S - c`.
- [x] `convex_from_odds` applies `Setting.convex_of_forgetting` to separating
  affine questions. `affine_ball` uses the compact topological group theorems,
  transports the extreme points and `SureYesIsUnique`, and applies
  `BitAxioms.bit_is_a_ball_from_axioms`. A4 is explicit in `SmoothlyTransitive`.
- [x] `Round.pure` identifies the sphere of pure states for a nontrivial bit.
  `Round.smooth_flip` carries the A4 path to continuous orthogonal matrices
  with both endpoints. `two_le_of_affine_bit` applies `two_le_of_smooth_flip`
  to prove `2 ≤ d`. See the [pole flip](index.html#pole-flip).
- [x] In [StateCount.lean](lean/FromAxioms/StateCount.lean), `K` is the
  dimension of the span of weighted preparations. `LocalTomography` is A2
  alone and `ProductPreparations` the separate assumption that independent
  preparations of the parts are states of the pair; `count_multiplies_of_parts`
  and `dimension_choices_of_parts` take them as two hypotheses (audit B5-6).
  Classical probability meets every hypothesis, by
  `classical_meets_count_hypotheses`. `count_multiplies` derives
  `Counting.CountMultiplies` when separate measurements distinguish those
  preparations and independent preparations realize every product.
  `count_increases` derives `Counting.CountIncreases` when each new level is
  the zero face of a new effect. `count_bit` makes `K(2)` one more than the
  dimension of the normalized states, and `dimension_choices` gives
  `2 ^ r - 1`.
- [x] In [Counting.lean](lean/FromAxioms/Counting.lean),
  `real_hermitian_count` is the real dimension of the symmetric matrices,
  `Kreal N = N * (N + 1) / 2`. `quaternion_hermitian_count` is the real
  dimension of the quaternionic Hermitian matrices,
  `Kquaternion N = N * (2 * N - 1)`. `hermitian_counts` places both beside
  `Composite.hermitian_count`, the complex count `N ^ 2`.

### Dynamics, frames and particles

- [x] In [Evolution.lean](lean/FromAxioms/Evolution.lean), composition and
  time homogeneity give `U(s + t) = U(s) U(t)` up to a phase, a continuous
  choice of phases makes it exact (`bargmann_lift`), and
  `schrodinger_from_composition` gives a Hermitian `H`. The one-bit turns have
  `H = σz/2`. Continuity of each matrix entry in time is a hypothesis.
- [x] In [TwoQubitGroup.lean](lean/FromAxioms/TwoQubitGroup.lean), every
  unitary of determinant 1 in any dimension has a traceless anti-Hermitian
  logarithm, and finitely many one-bit changes and `σz ⊗ σz` steps reach all
  of `SU(4)` (`reachable_iff`), so every two-bit change up to a phase.
- [x] In [CanonicalPair.lean](lean/FromAxioms/CanonicalPair.lean), position
  and momentum act on Schwartz functions with the `L²` inner product. Both
  are symmetric, `commutator` gives `(xp - px)ψ = iℏψ`, `heisenberg` applies
  `Uncertainty.canonical_pair`, and `exists_unit` gives a normalized wave
  function (audit B5-4).
- [x] In [FrameLines.lean](lean/FromAxioms/FrameLines.lean), a continuous
  change of frame that treats every event alike is a straight-line map, and
  so is one that carries steady motion to steady motion; both feed
  `galileo_or_einstein_of_maps`.
- [x] In [SignalFrames.lean](lean/FromAxioms/SignalFrames.lean), assume
  homogeneous frame changes with uniformly moving origins, a moving frame,
  reciprocity, mirror symmetry and closure under composition. A resting
  clock can carry a record for any positive time. Every observer sees it
  read later than it was written and within the common speed bound of S2.
  In one space dimension this gives continuity, affine maps and positive
  axis orientation (`affine_frames`). `top_speed` excludes Galileo and
  gives an invariant speed. `lorentz_signal_family` supplies an example.
  In any finite spatial dimension, including three, a homogeneous map is
  affine given signal rays spanning spacetime (`affine_of_spanning_signals`).
- [x] **`given-linear` by Zeeman's theorem.** In
  [CausalCone.lean](lean/FromAxioms/CausalCone.lean),
  [CausalAffine.lean](lean/FromAxioms/CausalAffine.lean),
  [CausalLorentz.lean](lean/FromAxioms/CausalLorentz.lean),
  [Causality.lean](lean/FromAxioms/Causality.lean) and
  [CausalFrames.lean](lean/FromAxioms/CausalFrames.lean), S2 is read as the
  order `BeforeC c` (`q` can be reached from `p` by a signal slower than `c`),
  kept by every change of frame, and S1 as a group of one-to-one maps of all
  events onto all events. When space has at least two dimensions,
  `affine_of_causal` makes a map that keeps the order both ways affine and
  `zeeman` makes it a Lorentz map times a stretch, plus a shift (Zeeman 1964,
  by a different route: parallel light rays from their shadows, additivity
  from parallelograms, real multiples from
  `SignalFrames.affine_of_spanning_signals`).
  Clock-rate reciprocity fixes the stretch (`poincare_of_causal`,
  `poincare_of_relativity`). In 3+1, `relativity_iff`: a group meets
  `Relativity c` exactly when it lies in `poincareGroup`. These inputs are
  needed: `dilation_not_relativity` (reciprocity), `one_way_example`
  (inverses), `plane_relativity` (two space dimensions);
  `galilean_not_relativity` breaks S2, and `reflection_mem_poincareGroup`
  shows the orientation of space is not fixed. Without reciprocity,
  `boostFrames_relativity` derives `Frames.Relativity` (isotropy,
  reciprocity, closure) for the boosts along one direction of a group meeting
  `Causal c`, given the boost form (`IsBoostAlong`) and one moving boost;
  `frames_of_relativity` derives `C v = -(v/c²) A v`, so `K = 1/c²`. In two
  or more space dimensions the order reading, with clock-rate reciprocity,
  takes the place of the frame and clock hypotheses of `SignalFrames`, and
  its spanning signal rays follow from the order. `SignalFrames` is not
  superseded in one space dimension, where the order alone does not give
  straight lines (`plane_example`), and its `affine_of_spanning_signals` is a
  step of `affine_of_causal`.
- [x] In [Helicity.lean](lean/FromAxioms/Helicity.lean), the changes of frame
  that keep a light ray's momentum are exactly the plane motions, with a
  mirror (`light_ray_little_group`). Each massless particle of whole-number
  helicity `n ≠ 0` has two states (`finrank_eq_two`), the graviton's two
  states have helicity `±2`, and a massive spin-2 particle has at least five
  independent states.
- [x] In [Schwarzschild.lean](lean/FromAxioms/Schwarzschild.lean),
  Schwarzschild's metric solves Einstein's vacuum equation in two charts, one
  of which crosses the horizon; the horizon is at `r = 2GM` with area
  `4π(2GM)²`, and inside it every causal path moves inward (`no_escape`).
- [x] In [Links.lean](lean/FromAxioms/Links.lean), one reviewed theorem for
  each of 25 map arrows that joined two checked boxes without a Lean path.

### Entropy

- [x] For one measurement, `state_entropy_eq_shannon` gives the Shannon entropy
  of its outcome probabilities. A system with `W` equally likely levels has
  entropy `k log W`, by `equal_levels_entropy`. The entropy is at most
  `k log W`, with equality exactly when those outcomes are equally likely.
  `shannon_le_log` and `shannon_eq_log_iff` prove that for a list of odds, and
  `state_entropy_le` and `state_entropy_eq_iff` prove it for a state's odds.
  The equal mixture matters for the level count below.
- [x] A permutation of the outcomes leaves the Shannon entropy fixed, by
  `shannon_perm`. Grouping the outcomes into blocks does not raise it.
  `shannon_blockSum_le` says the entropy of the block sums is at most the
  entropy of the list.
- [x] For a positive semidefinite matrix, `S = -k tr(ρ log ρ)`, by
  `vonNeumann`. This is the Shannon entropy of the eigenvalues, by
  `vonNeumann_eq_shannon`. A unitary change leaves `S` fixed, by
  `vonNeumann_unitary`. Grouping those eigenvalues into blocks does not
  raise it. `vonNeumann_blockSum_le` says the Shannon entropy of the block
  sums is at most the von Neumann entropy.
- [x] Both partial traces of a state are states. `ptraceB` sums over Bob and
  leaves Alice, beside `ptraceA`. `ptraceA_posSemidef` and
  `ptraceB_posSemidef` keep positivity. `ptraceA_trace` and `ptraceB_trace`
  keep the trace. `reduced_state_alice` says the expectation of `E ⊗ 1` is
  the expectation of `E` in Alice's reduced state.
- [x] A joint probability table has Shannon entropy at most the sum of its
  marginal entropies. For `k > 0`, `shannon_subadd` proves
  `H(p) ≤ H(pA) + H(pB)`, including zero rows and columns. `shannon_mul`
  is equality for a product table, and `shannon_subadd_eq_iff` says equality
  holds exactly then.
- [x] The von Neumann entropy is at most the Shannon entropy of the diagonal
  in any orthonormal basis. `vonNeumann_le_diag` and `vonNeumann_eq_diag_iff`
  give the bound and the equality case. `vonNeumann_le_diag_basis` and
  `vonNeumann_eq_diag_basis_iff` read them after a unitary change of basis.
  The constant `k` is positive, and zero eigenvalues are included.
- [x] For a positive semidefinite matrix of trace one on a finite product,
  `vonNeumann_subadd` proves `S(ρ) ≤ S(ρA) + S(ρB)`, where `ρA` is
  `ptraceB ρ` and `ρB` is `ptraceA ρ`. `vonNeumann_subadd_eq_iff` says the
  gap vanishes exactly when `ρ = ρA ⊗ ρB`.
- [x] The singlet has entropy zero, by `singlet_entropy`. Each reduced state
  has entropy `k log 2`, by `singlet_reduced_entropy`.
- [x] In `Entanglement.lean`, `purification` uses
  `Universal.mixture_of_orthogonal_pure_states` to express any finite density
  matrix as the partial trace of a normalized pure state.
- [x] `pure_nonzero_spectrum` proves that the parts of a pure state share
  their nonzero eigenvalues with multiplicity, even in unequal dimensions.
  `entropy_from_spectrum` and `pure_reduced_entropy` give equal entropies.
- [x] For any finite bipartite density matrix and `k > 0`, `araki_lieb` proves
  `|S(A) - S(B)| ≤ S(AB)` by applying `pure_triangle` to a purification
  in both orders. See the [proof map](index.html#araki-lieb).
- [x] In [StrongSubadditivity.lean](lean/FromAxioms/StrongSubadditivity.lean),
  `conditional_entropy_variational` expresses `S(B) - S(AB)` as an integral
  of maxima. The formula includes zero eigenvalues.
- [x] `strong_subadditivity` proves `S(ABC) + S(B) ≤ S(AB) + S(BC)` for
  every finite positive semidefinite matrix and `k ≥ 0`. Each test on `AB`
  extends to `ABC` with the same value. The [proof](index.html#strong-subadditivity)
  needs neither trace normalization nor the interval formulas in `Holography`.

### Entanglement and measurement

[Measurement.lean](lean/FromAxioms/Measurement.lean) models a finite orthogonal record.

- [x] `writer_isometry` and `record_state` give a normalized joint state.
  For orthogonal projectors summing to one, `Projective.record_distribution`
  gives the Born probabilities on the diagonal. `Projective.forget_record`
  leaves `∑ᵢ Pᵢ ρ Pᵢ` on the system.
- [x] For a positive-probability label, `Projective.luders_rule` gives
  `Pᵢ ρ Pᵢ / tr(ρ Pᵢ)`. `Projective.post_state` proves positivity and trace
  one. `Projective.repeatable` gives the same label and state on repetition.
  `qubit_record` checks rank one and `Qubit.born_rule`, and `qubit_update`
  identifies the conditional state with the projector.
- [x] `same_odds_different_states` exhibits two recording isometries with
  [the same probabilities and different outputs](index.html#same-odds).
  The Lüders rule assumes each projected component is recorded without
  further change. Why one outcome occurs stays in [Bonus](#measurement-and-holography).

### Temperature and thermal states

[Thermal.lean](lean/FromAxioms/Thermal.lean) separates the finite Gibbs
calculation from the assumptions about fields and horizons.

- [x] At fixed work parameters and `T > 0`, `first_law` turns `dS/dE = 1/T`
  into `dE = T dS`. `black_hole_first_law` changes between `E` and `M` using
  `E = M c²` and `Scales.first_law`.
- [x] `gibbs_pos` and `gibbs_sum` normalize the finite Gibbs weights.
  `gibbs_from_bath` assumes log weights of the form `b - Eᵢ/(kT)`, which is
  the Boltzmann factor itself. `gibbs_from_finite_bath` derives it from a
  finite bath with equally likely joint microstates, given that the bath's
  entropy is linear in its energy with slope `1/T` (hypothesis `hbath`)
  (audit B8-4).
  `gibbs_max_entropy` proves uniqueness at the Gibbs mean energy.
- [x] `gibbs_energy_bound` and `quantum_gibbs_bound` give `T ΔS ≤ ΔE` for a
  change from a [Gibbs state](index.html#gibbs) at fixed levels. The
  horizon transfer in `AreaCapacity.HeatLaw` remains open.
- [x] `mode_sums` normalizes the geometric distribution and gives the mean
  `1/(exp(ℏω/(kT)) - 1)`. `modeWeight_eq_gibbs_limit` and
  `modeMean_eq_gibbs_limit` take the distribution and its mean from the
  finite Gibbs states. `mode_at_unruh_from_modes` matches the mean with the
  mode calculation, the mixing ratio taken from the mode.
- [x] For finite Gibbs states, `kms_boundary` cycles the trace to exchange
  the operators under a backward imaginary shift of `ℏ/(kT)`.
  `unruh_kms_period` uses the evenness and KMS identity of the specified
  worldline correlator. A general operator pair need not be periodic.

### Fields and QED

- [x] `QED.lean` covers Clifford equivalence, four components, spin and frame changes.
  `QEDGauge` has gauge covariance, curvature and current conservation.
- [x] `QEDMagnetic.dirac_square` expands the square of the covariant Dirac
  operator into the wave operator and the six field-tensor terms.
- [x] `QEDScattering` and `QEDCoulomb` cover tree amplitudes and Ward cancellation,
  propagators, the static kernel, Coulomb law and dimensionless coupling.
- [x] `QuantumField.lattice_fock_model` realizes the canonical relations,
  the lattice wave equation and the oscillator levels on polynomials.
  `rate_position` and `rate_momentum` give the two Heisenberg commutators.
  `two_source_energy` gives the cross term for static sources.
  `like_sources_attract` checks the energy sign on two sites.
- [x] `continuum_limit` and `continuum_error` control the dispersion relation.
  `slow_packet_obeys_schrodinger` bounds the Schrödinger residual of a finite
  sum of slow plane waves by the sum of the single-wave errors.
- [x] `boson_exchange_sign` and `fermi_exchange_sign` are the two cases of
  `Exchange.exchange_sign`. On polynomials, swapping two modes multiplies the
  state by `+1`, by `quanta_are_bosons`. On the exterior algebra, swapping two
  different modes multiplies the state by `-1`, by `fermi_exchange`.

### Geometry and holography

- [x] `LightSheets` derives the screen contraction and integrates the area loss over a
  measure of rays. `Bekenstein` proves the paired-sheet width bound with the
  focusing budget, and identifies its shear-free special case.
- [x] `AntiDeSitter` computes the connection, curvature, Ricci and vacuum Einstein
  equation in arbitrary dimension on the smooth Poincaré patch.
- [x] `AdSScalar` contracts the Hessian, proves the mass-dimension relation,
  classifies radial solutions including the threshold logarithm, and proves the
  Breitenlohner-Freedman criterion for real radial exponents.
- [x] `Holography` propagates the entropy inequality by focusing and treats black
  hole saturation, the shortest semicircle, regulated length, the interval limit
  and strong subadditivity. The entropy identification is an explicit input.
- [x] `pairing_switch`, `mutual_information` and `monogamy_products` are proved
  for `κ log((v - u) / ε)`. `monogamy_products` is the product inequality for
  all five noncrossing pairings.
- [x] `three_region_monogamy` carries `monogamy_products` through the logarithms.
  The proof has no `sorry`.
- [x] `pairing_switch_reg`, `mutual_information_reg`, `monogamy_products_reg`
  and `three_region_monogamy_reg` prove the same three facts for the regulated
  arc length `surfaceLength`. The comparison uses `regFactor`, not the raw width.
- [x] The interval box names `pairing_switch`, `mutual_information`,
  `monogamy_products`, `three_region_monogamy` and the four regulated theorems.
- [x] `BTZ` verifies the rotating solution, horizons, generator, surface gravity,
  first law and equality with the Cardy expression under its thermodynamic inputs.
- [x] `BTZ` minimizes the nonrotating free energy and proves the unique
  Hawking-Page crossing for the two classical candidates.
- [x] In the ingoing Bondi gauge of `AdSGravity` on the angular cover, with
  Bondi's `β = 0` assumed as part of the ansatz, smooth vacuum solutions
  with flat boundary are equivalent to two chiral profiles and to symmetric
  traceless conserved stresses on the independent 1+1 plane.
  `AdSStress.unique_metric` and `AdSStress.unique_stress` use limits at infinity.
- [x] `AdSSymmetry.bulk_to_ward` computes the
  two stress variations from the bulk Lie derivative. `btz_scale` fixes the
  normalization and `central_charge` forces c = 3L/(2G) by a cubic test.
- [x] In `AdSKilling` the vacuum Killing fields are the bulk lifts, at
  vanishing stress, of a pair of quadratic chiral profiles. `projective_injective`
  and `killingVector_unique` make the pair of sl(2) matrices unique.
  `projective_bracket` and `killingVector_bracket` send the two matrix
  commutators to the Lie bracket of the bulk fields. The chiral copies commute.

### Area-limited information

[AreaCapacity.lean](lean/FromAxioms/AreaCapacity.lean) uses `c = k_B = 1`,
so `ℓ_P² = Gℏ`. Neither route assumes H. Each starts with a finite experiment
and leaves the capacity of the region unspecified.

- [x] **Count distinguishable states.** `perfect_readout` and `record_entropy`
  give exactly `log W` for an equal mixture of `W` perfectly readable messages.
  `count_of_entropy_le` and `finite_capacity` turn a common entropy bound on
  all these experiments into a largest readable count.
- [x] **Start a light sheet without H.** For zero initial entropy flux and
  nonpositive initial expansion, `LightSheets.Beam.Evolution.of_empty_cut`
  supplies the initial inequality in `given-entropy-flow`.
- [x] **Count messages crossing the sheet.** `count_from_light_sheet` uses
  `LightSheets.light_sheet_bound` and `final_area_nonneg` to prove
  `W ≤ exp(A / (4Gℏ))`. The record must cross the sheet. The field and ray
  equations and the local gradient bound remain hypotheses.
- [x] **Derive the quarter from heat transfer.** Let `s(m)` be the net
  entropy removed from the exterior as a Schwarzschild hole grows.
  `entropy_from_cost` integrates `T(m) s'(m) ≤ 1` using
  `Unruh.hawking_temperature` and `Scales.first_law`. This uses the
  temperature at all positive masses and continuity of `s` at zero.
- [x] **H under capture and the local heat law.** `area_capacity` gives
  a largest count `N ≤ exp(A / (4Gℏ))`. For each readable size,
  `Capturable` requires a process that absorbs the entropy of the equal
  mixture within area `A`. `HeatLaw` bounds the rate for all allowed transfers.
- [x] **Horizon saturation.** If a readable ensemble accounts for the
  entropy of a reversible transfer at the full area, `horizon_saturation`
  forces equality and uniform probabilities. With at most `ε` nats missing,
  `horizon_lower_count` gives at least `exp(A / (4Gℏ) - ε)` levels.
- [x] **Check sharpness.** `sharp_capacity` and `optimal_count` show that the
  largest count across the abstract models is the exponential rounded down.
  `saturation_gap` gives positive masses where the exponential is `n + 1/2`
  for any positive integer `n`. Exact equality at every real mass is impossible.

- [x] **Join the alternatives.** `area_limited_information` proves
  `N ≤ exp(A / (4Gℏ))` for every `Admissible` region, where `A` is the area
  named in its hypotheses. Tying `A` to the region's boundary is open (see
  [Derive H from the nine axioms](#derive-h-from-the-nine-axioms)).
  `readable_bits` translates the result into bits.
  Either route suffices. Proving it applies is a separate task.
- [x] **Test spatial balls.** `large_ball_obstruction` and
  `no_uniform_bit_density` show that a fixed positive density of jointly
  readable bits eventually exceeds the area limit. This leaves open
  whether a physical model of the nine allows that density.
- [x] **Quantify rounding.** `rounding_deficit` bounds the entropy loss
  from rounding down to `N` by less than `1/N` nats.

### Connections between proofs

[Connections.lean](lean/FromAxioms/Connections.lean) links the following results.

- [x] Derive the trace rule for a separating measurement on the three-ball
  and the Schrödinger generator for the qubit rotation.
- [x] Connect the swap decomposition to exclusion and its version for
  amplitudes of two creation operators.
- [x] Rule out Galilean boosts given bounded frame velocities.
- [x] Derive charge conservation from scalar poles and polarization shifts.
- [x] Apply frame invariance to the soft factors of spin 1, spin 2 and
  higher spin, one collision at a time (`SameInEveryFrameAt`,
  `charge_from_frames_at`, `equal_couplings_from_frames_at`,
  `higher_spin_from_frames_at`, `Gauge.soft_frame_invariance_at_iff`), with
  witnesses that nonzero couplings meet it. The older `SameInEveryFrame`
  holds only for zero couplings (`same_in_every_frame_forces_zero`) and is
  kept for compatibility (audit B4-1).
- [x] Prove null propagation for waves of the classified linear equations,
  the slow limit for a positive-frequency Klein-Gordon wave and the
  relation between `α` and the radial Coulomb force.
- [x] Connect horizon periods to Jacobson's heat coefficient, given a
  postulated entropy density per area, and to the Schwarzschild quarter
  among entropies proportional to area. `sphere_from_slab` shows that
  equality requires saturation of the width bound and the gravitational
  radius.
- [x] Evaluate Cardy's expression at the outer BTZ root and with the central
  charge fixed by the stress transformation. Locate the transition horizon.

### Proof paths on the map

- [x] Read compiled proofs with [MapIndex.lean](lean/MapIndex.lean).
  Classify every arrow and show the theorem path in the inspector.
