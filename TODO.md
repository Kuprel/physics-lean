# Lean proof checklist

Updated 2026-12-15 UTC. The aim of [the essay](info/index.html) is to derive
the laws of physics from simple axioms. Formalize the published results and
prove that each step supplies the hypotheses of the next.

## Still to prove

**Next proof** · [B2, the tables of a pair](#from-the-state-set-to-the-qubit).
Start `lean/FromAxioms/PairTables.lean` with `odds_pairTriple` and
`pairTriple_product`. B1 already supplies the single-bit coordinates in
[BitCoords.lean](lean/FromAxioms/BitCoords.lean).

**Order of work** · Follow the [main sequence](lean/drafts/plans/main-next.md)
in dependency order. Finish the published results and their connections
before taking up the research questions in [Bonus](#bonus).

**Deferred mission** · [Derive H from the nine axioms](#derive-h-from-the-nine-axioms).
The only starting axioms are A1 to A5 and S1 to S4. H names a conditional
result on the [proof map](index.html#H). Its two proofs and the conditions
for equality are in [Area-limited information](#area-limited-information).
The step from the nine to the physical conditions is open. No paper
derives it from these nine axioms.

At each milestone move the proved item next to its prerequisites in
[Checked proofs](#checked-proofs), name the theorem and update the local
proof map. Follow [Verification and handoff](#verification-and-handoff).

### How to read the checklist

| Kind | What closes the item |
|---|---|
| Published | Formalize the result with the hypotheses used in the source. |
| Connection | Show that the earlier theorem supplies the later hypotheses for the same model. |
| Input | Identify the assumption and its scope. Keep it visible until derived. |
| Research | Prove the claim or give a counterexample satisfying the stated premises. |

Use one checkbox per task. Refer to it elsewhere by map ID or audit ID.
For a conditional result, list the remaining inputs and exhibit a nontrivial
case. A proof path records a theorem call. Check separately that the call
establishes the claim on the map.

### Work in progress and plans

The [four pair milestones](lean/drafts/pairs/PLAN.md) and B1 are installed.
[Checked proofs](#the-bit) lists their statements and hypotheses. The
[main plan](lean/drafts/plans/main-next.md) continues in this order.

| Stage | Goal | Status |
|---|---|---|
| B1 | Carry the original weighted bit, its tests and its reversible changes into ball coordinates. | Checked |
| B2 | Recover the two local states and the correlations from the same joint table. | Next |
| B3 and B4 | [Assemble the model and check it on two qubits](#from-the-state-set-to-the-qubit). | Pending |
| D1, W1, W2 and D3 | [Derive the pair hypotheses and identify the reversible group](#quantum-theory-and-dynamics). | Pending |
| N1 through N6b | [Extend the model to every finite capacity](#quantum-theory-and-dynamics). | Pending |

The first reviewed proofs for three other plans are in drafts. They are
outside the installed library and leave the corresponding map inputs open.

- [ ] [Vertex](lean/drafts/plans/vertex.md). M1 in
  [Born.lean](lean/drafts/vertex/Born.lean) gives the resolvent series and
  the mixed coefficient. Derive the tree amplitude for the specified interaction.
- [ ] [Einstein](lean/drafts/plans/einstein.md). M6a in
  [Isotropic.lean](lean/drafts/einstein/Isotropic.lean) transports an assumed
  tensor form from the flat metric. M6b must derive the linear classification.
  The four-dimensional affinity step in Lovelock's theorem remains open.
- [ ] [Turns](lean/drafts/plans/turns.md). M1 in
  [Spread.lean](lean/drafts/sphere-groups/Spread.lean) gives the weaker
  condition on pole turns and the qubit example. M2 treats the exceptional
  group G₂. M3 still needs the sphere classification.

Four more reviewed plans cover [higher derivatives](lean/drafts/plans/two-derivatives.md),
[horizon fields](lean/drafts/plans/horizon-fields.md),
[light rays](lean/drafts/plans/rays.md) and
[entropy flow](lean/drafts/plans/entropy-flow.md). The conditional error
bound and the two-mode count are installed. Their physical inputs are
listed under [Assumptions and their scope](#assumptions-and-their-scope).

The [holography](lean/drafts/holo/) and [QED](lean/drafts/qed/) drafts
overlap the installed library. Check them separately. Only imported
modules count toward the [checked proofs](#checked-proofs).

Plans still needed in `lean/drafts/plans/` cover `given-cardy`, `given-field`
(Weinberg's free fields), `given-slab` without gravity and the three items for
`E² = (pc)² + (mc²)²`.

### From the state set to the qubit

- [ ] **B2. Pair tables.** Use the B1 chart to read each normalized table
  of `F 4` as two local vectors and a correlation matrix. Prove equality
  of product odds for every pair of local tests and the formula for
  independent preparations. Prove injectivity using separation. State
  positivity, locality and the identification of the shared face as
  explicit hypotheses wherever they are needed.
- [ ] **B3. One model.** Apply the count and the dimension theorem to the
  very same states and changes. Supply `hn : Module.finrank ℝ V = n + 1`
  in [QubitFromPairs.lean](lean/FromAxioms/QubitFromPairs.lean) from
  `BitCoords.exists_coord_chart`. Check the proper-face identification
  and uniqueness of the sure-yes test separately (audit B5-2).
- [ ] **B4. Quantum example.** Exhibit the joint tables, admissible tests
  and local changes of two complex qubits satisfying the assembled
  hypotheses. The single-bit witness is `BitCoords.qubit_coord_chart`.

The [turns draft](lean/drafts/plans/turns.md) weakens the input needed
from the cited sphere classification. The installed proof still takes
`Turns.TurnsFromTransitivity` as `hTT`.

### Assumptions and their scope

After the main sequence, work through the published parts in dependency
order. Use the [status page](status/) for the current number of results
depending on each input. A published calculation may need a specific model.

| Map input | What can be proved or must be supplied |
|---|---|
| `given-products` | Independent preparations must be allowed joint states. Separation by local tests alone does not supply their existence. |
| `given-action` | A reciprocal spin-2 operator is an extra input. See [Forces and geometry](#forces-and-geometry). |
| `given-linear` | Checked: `Causality.relativity_iff` and `poincare_of_relativity` prove every change of frame a Poincaré map from S1 read as a group and S2 read as the strict light-cone order. Still supplied: every speed below `c` possible in every direction, clock-rate reciprocity (Einstein 1905, Section 3, fixes the same factor by symmetry) and at least two space dimensions. Items in Relativity and particles. |
| `given-vertex` | Derive the tree rules from a specified interaction and the Dyson series. |
| `given-two-derivatives` | `DerivativeExpansion` bounds the full tail given a scale and bounded coefficients. Justify the expansion for each field. |
| `given-horizon-fields` | `ModeCount` proves the vacuum count in polynomial Fock space. Identify the modes, correlator and KMS boundary values of the physical field. |
| `given-rays` | Construct geodesics and derive their deviation equation. |
| `given-entropy-flow` | Check the two inequalities for specified matter in local equilibrium (Flanagan, Marolf and Wald 2000, Bousso, Flanagan and Marolf 2003). |
| `given-capture` | `Landauer` proves finite-bath erasure and a limit giving `HeatLaw`. Construct the local bath approximations and the capture process. |
| `given-cardy` | Derive the asymptotic count with its CFT hypotheses. Track the horizon entropy identification separately. |
| `given-field` | Construct free fields with the required covariance and causality assumptions (Weinberg 1995, chapter 5). |
| `given-slab` | Start with energy conservation in flat space and specify the weak-gravity approximation. |
| `given-horizon-state` | Distinguish an equilibrium state from late-time outgoing radiation after collapse. |
| `given-ads-gravity` | Three bulk dimensions and negative Λ select the AdS model. |
| `given-cast` | Experiment supplies the particle representations and measured parameters. |
| `given-local-heat` | Jacobson assumes a local entropy law and reversible heat flow. |
| `given-rt` | State the holographic entropy prescription and the assumptions of the replica argument. See the [AdS/CFT conjecture](#measurement-and-holography). |
| `given-crossing` | Establish which readable records cross a specified light sheet. See [the upper bound](#supply-one-route-to-the-upper-bound). |

Call an input independent of the nine only with an independence argument.
For example, two models satisfying the same axioms but disagreeing on a
prediction would show that the axioms leave that prediction undetermined.

### Quantum theory and dynamics

The published target for `quantum-theory` is
[Masanes and Müller, section IV I](https://arxiv.org/pdf/1004.1483#page=11).
`obeys-axioms` starts with quantum theory and checks the converse.

[PairPauli and PairStates](#the-bit) already give the trace-one matrix,
the conditional state set and the trace rule. Keep the possible mirror on
the second bit explicit. Nonnegative product odds alone are insufficient.
The swap operator divided by two gives nonnegative odds on product effects
but has eigenvalue `−1/2` on the singlet.

- [ ] **D1. Pair hypotheses.** Derive `PairLength.SwapAndCnot` (Lemma 7),
  affine action and the fixed maximally mixed state (`haff`, `hfix`).
  Obtain the invariant form from `Averaging.exists_invariant_inner` for
  the compact pair group. Derive `hlocG` using locality and the bit turns.
  Supply all hypotheses of `PairStates.pair_is_two_qubits` in the B3 model.
- [ ] **W1 and W2. Symmetries.** For either chart, prove that affine
  automorphisms preserve overlaps. Prove the unitary or antiunitary
  alternatives of Wigner's theorem. `PairStates.pair_keeps_trace` already
  covers the direct chart under the stated pair hypotheses.
- [ ] **D3. Dynamics.** Identify the connected reversible group as `PU(4)`
  in the chosen coordinates. Derive an entangling change. Justify the
  local changes and interaction before using `TwoQubitGroup.reachable_iff`.
- [ ] **N1 to N5. Finite systems.** Build the many-bit coordinates, prove
  generation by two-qubit gates and use A3 to pass from powers of two to
  any number of levels under the matrix hypotheses.
- [ ] **N6a and N6b. Reconstruction.** Construct compatible coordinates from
  the tables and check states, effects, reversible changes and probabilities
  under one embedding. Apply the finite result to that model.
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

- [ ] **`given-action`.** The weak-field equation now takes Feynman's input
  that the spin-2 equation comes from an action (Feynman 1995, sections
  3.5-3.7), stated as `Reciprocity.Reciprocal` on the new assumed box
  `given-action`. `Reciprocity.gauge_of_reciprocal` derives blindness to
  changes of coordinates from it and a conserved source, and
  `reciprocal_iff_gauge` shows that with a conserved source the two are
  equivalent, so the input is a restatement, not a weaker demand. Formalize
  a published route that gives it (van Nieuwenhuizen 1973 was proposed), or
  keep it as a named input.
- [ ] **S4 and spin 2.** Separate a universal long-range source from the
  existence of a massless spin-2 carrier. Specify the field assumptions
  needed to pass from one to the other. The soft-factor argument takes
  the spin as an input when it constrains couplings.
- [ ] `given-two-derivatives`. Derive the normalized expansion used by
  `DerivativeExpansion.two_derivative_error` for the linearized equations of
  light and gravity. Establish the coefficient bounds and scale of validity.
  Suppression alone does not imply vanishing.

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

The [Schwarzschild calculations](#dynamics-frames-and-particles) already
cover the vacuum solution in two charts, the radius, the area, surface
gravity and the inward motion of future causal paths inside.

- [ ] **Uniqueness.** Prove Birkhoff's theorem for spherically symmetric
  vacuum spacetimes with Λ = 0, stating where the Schwarzschild charts apply.
- [ ] **Global horizon.** Identify `r = 2GM/c²` as the boundary of the
  causal past of future null infinity in the Schwarzschild exterior and
  its black hole extension. Specify the asymptotic region.
- [ ] Prove Penrose's theorem for a noncompact Cauchy hypersurface,
  null convergence and a closed future trapped surface. Conclude future
  null geodesic incompleteness.

### Horizon fields and thermodynamics

- [ ] The vacuum two-point function of a massless free field is
  `1/(4π² × interval)`. This is the first fact of `given-horizon-fields`.
- [ ] `given-horizon-fields`. Prove the KMS boundary relation with operator
  order exchanged after an imaginary-time shift of magnitude `ℏ/(k_B T)`.
  Connect the continuum modes to `ModeCount.count_from_modes`, including
  the choice of branch, normalization and `μ = cω/a`. Justify the vacuum
  functional and the adjoint in the Hilbert space of the field.
- [ ] `given-horizon-state`. Derive the late-time outgoing spectrum for a
  collapsing star. Track the difference between this state and an equilibrium
  state satisfying the KMS relation. See B8-2 for the surface gravity step.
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

- [ ] From the representations specified by `given-cast`, derive the charge
  differences within weak doublets, `down = up - 1` and
  `neutrino = electron + 1`. Connect them to `Charges.family`,
  `charges_forced` and `hypercharges_forced`. The choice of representations
  and the absence of a right-handed neutrino in this model are inputs.
- [ ] `anomalies`. A chiral gauge theory is consistent only when the four sums
  over the charges vanish. `Charges` still takes those sums as hypotheses.
  Discharge them. This is the Adler-Bell-Jackiw theorem.
- [ ] Construct the invariant colour tensors for a quark and antiquark
  and for three quarks. Connect the valence assignments `uud` and `udd`
  to `Charges.proton` and `Charges.neutron`. Treat the observed masses
  as inputs. Confinement and the spectrum are [separate questions](#the-measured-inputs).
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

A review of the Lean library ran on 2026-12-14. It read about 60 modules
of `lean/FromAxioms` in full and checked about 110 map boxes, and a skeptic tried to
refute each critical and major finding. No checked theorem was found false.
The problems are claims on the map, in the essay or in docstrings that are
stronger than the Lean statements, inputs that a definition or a hypothesis
puts in without naming them, and hypotheses that only trivial cases meet.
Later modules such as `Links`, `Turns`, `BitChart`, `Evolution`,
`CanonicalPair`, `TwoQubitGroup`, `Schwarzschild`, `FrameLines` and `Helicity`
were outside that review.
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
  in the essay’s checked proofs. The box g still says the free-field step is argued in
  words, although `FieldLinks.yukawa_solves_static_carrier_equation` proves
  it (audit B4-3).

For `push-pull` see the item on `Forces.spin_one_and_two_opposite` in
[Forces and geometry](#forces-and-geometry) above (audit B4-4).

**Horizon fields and thermodynamics**

- [ ] `black-hole-temperature`. The map now lists `given-horizon-state`.
  Use `Schwarzschild.surface_gravity` in the temperature formula, including
  the normalization of Killing time and the factors of `c`. The essay's edge
  section now calls `c⁴/(4GM)` the surface gravity (audit B8-2).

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

See the item on `Composite.no_signalling` in
[Relativity and particles](#relativity-and-particles) above (audit B2-8).

**Fields and QED**

For `g-two`, see the `QEDMagnetic` item in
  [Relativity and particles](#relativity-and-particles) above (audit B10-8).

## Machine-check every connection

- [x] `node map/tools/check.js --strict` passes. The index finds 120 proof
  arrows and no missing links between checked results. Of 257 arrows in all,
  52 are premises, 5 are argued in words, 39 cite results and 41 lead to
  open questions. Run the strict check again after each map change.
- [ ] Verify the eight premises with no matching hypothesis in the index.
  They are A4 and A5 for `two-qubits`, `given-two-derivatives` for `maxwell`,
  `given-horizon-fields` for `warm-horizons`, `given-vertex` for `qed` and
  `coulomb`, `given-rt` for `area-entanglement` and `given-cardy` for `cardy`.
  Review the physical meaning of the 44 matches as well.
- [ ] Formalize the five links argued in words. B2 must supply product odds
  for A2 in `link-needs-three` and `two-qubits`. The others use S4 in
  `equivalence` and `given-cast` in `maxwell` and `qed`.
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
- [ ] **Capture.** Use the checked Schwarzschild radius. State which global
  horizon or uniqueness result is needed, and supply `given-horizon-state`
  and the temperature inputs in `given-horizon-fields`. Construct a witness for `Capturable` for an
  isolated sphere. Bound the final area and account for radiation, auxiliary
  matter and any record left outside. Determine which other surfaces qualify.
- [ ] **Heat cost.** Construct `Landauer.LocalBath` at each interior mass for
  the available transfers, or give a different derivation of `HeatLaw`.
  Account for correlations with the exterior, work and backreaction. Bound
  the correction if the temperature law stops at positive mass. Invoking a
  second law with quarter-area entropy inserted would be circular.
- [ ] **Join the proof.** Prove `area_limited_information` for every region
  in the chosen domain with only the nine as physical premises. Audit each
  hypothesis, including those hidden in definitions. State any restriction
  on the original domain explicitly. If the universal version fails, give a
  model satisfying all nine and a region violating it.

### Readable information with errors

- [ ] **Published.** For a uniform message `X` on `W ≥ 2` labels and
  a decoded label `Y` with error probability `ε`, formalize Fano's inequality
  `log W - h(ε) - ε log(W-1) ≤ I(X,Y)` in nats. Here `h` is binary entropy.
  Recover `AreaCapacity.perfect_readout` at zero error.
- [ ] **Research.** Fix an observer, allowed encodings and a light sheet.
  Bound the information the observer can recover by the sheet's entropy
  budget, or give a physical counterexample. Identify the hypothesis that
  replaces `Crossing.through`. As a finite test, encode a fair bit into
  two orthogonal qubit states. The average state equals the maximally
  mixed reference, so its entropy difference is zero even though a
  measurement recovers `log 2` nats. Compare the
  [quantum Bousso bound](https://arxiv.org/abs/1404.5635) with the
  [communication bound](https://arxiv.org/abs/1611.05821).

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

### Finite quantum systems

- [ ] **How much noise destroys Bell nonlocality?** For one copy of
  `ρ(v) = v |ψ⁻⟩⟨ψ⁻| + (1-v) I/4`, determine the critical visibility for
  a local model for all projective measurements. Use
  `Locc.singlet_chsh_sqrt_two` to obtain `2√2 v` in magnitude for those
  settings. The general threshold is [the reciprocal of the real
  Grothendieck constant of order three](https://arxiv.org/abs/quant-ph/0606138).
  A certified improvement on the [bounds](https://arxiv.org/abs/2302.04721)
  is a useful intermediate result.
- [ ] **Does the four-party Zhang-Yeung inequality hold for quantum states?**
  For all finite density matrices on `ABCD`, prove
  `2 I(A,B|C) + I(A,C|B) + I(B,C|A) + I(A,B|D) + I(C,D) ≥ I(A,B)`
  or certify a counterexample. Define conditional mutual information
  using partial traces and derive its nonnegativity from
  `StrongSubadditivity.strong_subadditivity` first. The
  [five-party violation](https://arxiv.org/pdf/2612.06097#page=1) conditions
  on an extra quantum register. The [four-party question](https://qiqc-op.com/problem/op_42d3766b44e3a89b/)
  has no such condition.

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
- [ ] **Countermodels.** In one precise formulation of the nine axioms,
  construct two models agreeing on the premises and differing in a
  measured parameter, particle content or spatial dimension. Check all
  nine in each model and exhibit the observable that separates them.
- [ ] `given-cast`. Explain the particle content, the number of families
  and measured parameters. Keep unexplained values as experimental inputs.

- [ ] Which neutrino case is ours? `Charges.family` assumes no right-handed
  neutrino as part of `given-cast`. A right-handed
  neutrino whose mass works like the electron's leaves one free charge:
  `Charges.charges_with_right_handed_neutrino` leaves the line
  `3 qu + qe = 1`, and `Charges.on_the_line` shows hydrogen stays neutral
  while the neutrino and the neutron carry equal and opposite charges. A
  neutrino that is its own antiparticle closes that freedom. The essay's
  fine print says which case is true is not yet known. Derive the case. If
  the proof will not close, name it in `given-cast`.
- [ ] **Why is strong CP violation so small?** Fix the conventions for
  the QCD angle and the quark mass matrices. With invertible masses and
  the anomalous chiral transformation law, prove that the physical angle
  is invariant modulo `2π`. Find a mechanism that suppresses it while
  allowing weak CP violation. Keep the neutron electric dipole bound as
  experimental input. See the [strong CP review](https://arxiv.org/abs/2609.00620).
- [ ] **Pure Yang-Mills.** Construct a nontrivial quantum Yang-Mills theory
  on four-dimensional Euclidean space for each compact simple gauge group
  and prove a positive mass gap. This is the
  [Clay problem](https://www.claymath.org/millennium/yang-mills-the-maths-gap/).
- [ ] `interacting-fields`. Construct the continuum theory with dynamical
  quarks. State a precise confinement criterion and derive the low-energy
  hadron spectrum. Keep the separate question of the ultraviolet completion
  of QED explicit. The free fields and tree amplitudes give limited tests
  for an interacting theory.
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
   `python3 map/tools/leanindex.py` then `node map/tools/check.js --strict`.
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
  (`bit_is_the_bloch_ball_of_pairs`) under the dimension match `hn`.
- [x] **B1.** [BitCoords.lean](lean/FromAxioms/BitCoords.lean) proves
  `exists_coord_chart` for the same bit as the weighted count. It derives
  `finrank ℝ V = n + 1` and `K 2 = n + 2`, sends a chosen pure state to the
  pole and carries the action with paths to `Turns.BitGroup`.
  `isMeasurement_iff` and `ruleOf_yes_pole` transport the tests.
  `qubit_coord_chart` checks the single bit with the quantum cone.
  The [pair tables](#from-the-state-set-to-the-qubit) remain open.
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
  hypotheses of the count together. The classification `given-turns` stays cited.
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
  Schwarzschild's metric solves Einstein's vacuum equation in two charts,
  including one across `r = 2GM`. `horizon_area` and `surface_gravity`
  compute the area and surface gravity. `no_escape` shows inward motion
  for future causal paths inside the horizon in the specified chart.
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

- [x] In [Landauer.lean](lean/FromAxioms/Landauer.lean), a memory and a
  finite Gibbs bath start independently and undergo a joint unitary.
  `heat_cost` bounds the memory's entropy loss by the bath's energy gain
  divided by its initial temperature (Reeb and Wolf 2014). `heat_law` gives
  `AreaCapacity.HeatLaw` when the errors in modeling both changes by such
  experiments are `o(Δm)` at each interior mass.
- [x] In [ModeCount.lean](lean/FromAxioms/ModeCount.lean), normalized real
  Bogoliubov coefficients give the oscillator commutator. The vacuum
  coefficient of the number operator is `β²` (`vacuum_count`). Normalized
  principal-branch mode amplitudes give Planck's distribution
  (`count_from_modes`).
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
  local bath approximation needed by `Landauer.heat_law` remains open.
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

- [x] In [DerivativeExpansion.lean](lean/FromAxioms/DerivativeExpansion.lean),
  after factoring out two derivatives, coefficients of operator norm at
  most `C` give a convergent tail bounded by `C ‖x‖ q/(1-q)` for
  `q = E²/E_P² < 1` (`two_derivative_error`). This is an absolute error.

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

- [x] The essay links `CanonicalPair.commutator` and
  `Schwarzschild.lapse_eq_zero_iff`. It separates the solution from
  horizon formation and the global causal and field-state assumptions
  (follow-up to B5-4).

- [x] Read compiled proofs with [MapIndex.lean](lean/MapIndex.lean).
  Classify every arrow and show the theorem path in the inspector.
