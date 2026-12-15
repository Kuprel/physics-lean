# Lean proof checklist

Updated 2026-12-14 UTC. The aim of [the essay](info/index.html) is to derive
the laws of physics from simple axioms. Formalize the published results and
prove that each step supplies the hypotheses of the next.

## Still to prove

**Rule** · Prove every item that a paper or a textbook has already proved
before attempting any other. Work in dependency order with the main sequence
first. Open items wait until then, including
[Derive H from the nine axioms](#derive-h-from-the-nine-axioms) and [Bonus](#bonus).

**Next proof in the main sequence** · [From the state set to the qubit](#from-the-state-set-to-the-qubit).
Every arrow from the axioms to the qubit is checked. Next is the pair step of
`quantum-theory`: from the qubit to two qubits.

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

- [ ] **Pair step of `quantum-theory`** (Masanes and Müller 2011). Plan:
  [lean/drafts/pairs/PLAN.md](lean/drafts/pairs/PLAN.md). Done and
  reviewed: M1 `PairPauli` (Pauli coordinates and the trace rule) and M2
  `PairLocal` (local turns and pure states). Left: M3 `PairLength` (their
  Lemma 8 and Theorem 5, with their Lemma 7 as the named hypothesis
  `SwapAndCnot`) and M4 `PairStates` (the states are the 4×4 density
  matrices, and the trace rule holds for all of them).
- [ ] **`given-linear` by Zeeman's theorem.** Plan:
  [lean/drafts/given-linear/PLAN.md](lean/drafts/given-linear/PLAN.md).
  Done and reviewed: M1 `CausalCone` (light cones, light rays and their
  shadows). Left: M2 `CausalAffine` (a bijection that keeps the causal order
  both ways is affine), M3 `CausalLorentz` (Zeeman's theorem, with the
  stretch fixed by clock reciprocity), M4 `Causality` (S1 and S2 for frame
  changes in 3+1 dimensions, any `c`) and the optional M5 `CausalFrames`.
- [ ] **Two connections.** `gibbs>boson-mode`: route the two limits of
  `Thermal` (`modeWeight_eq_gibbs_limit`, `modeMean_eq_gibbs_limit`) through
  a lemma built on `Thermal.gibbs_from_bath`, so the checker finds the path.
  `polarization-shift>weak-einstein` cannot be proved as drawn
  (`FieldLinks.polarization_shift_fixes_no_equation`). Remove that arrow,
  name the input `FixesExchange` (the equation fixes the exchange between
  two sources) in `given-two-derivatives`, and derive the gauge condition
  from it (`only_einstein_of_fixes_exchange`). Then check every premise and
  context arrow against the hypotheses of the theorems it feeds.
- [ ] **Plans to write next,** by reading only, into `lean/drafts/plans/`:
  the main sequence after the pair step (the chart from the bit of Step 3
  into the pair model; their Lemma 7 and the reversible group `PU(4)`;
  many bits and any number of levels); `given-vertex` (tree rules from a
  named interaction through the Dyson series and Wick's theorem); `einstein`
  (Lovelock's theorem with `Curvature`, or Deser's self-coupling); and the
  scope of `given-turns` (whether the uses need the full classification,
  with `G₂` and `Spin(7)`, or a weaker statement with a short proof).

### From the state set to the qubit

- [ ] `quantum-theory`, the pair step: from the qubit to two qubits. The
  states of two bits in Pauli coordinates are the 4×4 density matrices, an
  interaction between the bits is forced, and the trace rule holds (Masanes
  and Müller 2011). In progress; see the item in Quantum theory and dynamics.

### Assumptions that can be proved

Seven assumed boxes on the map have a published or textbook proof from the
nine axioms, and five more can be proved in part. They come right after the
main sequence, in this order: most checked results resting on them first. Each
line names the box, the proof to formalize and where its item is below. If a
shorter or more elementary proof turns up, use it instead and say how it differs.

1. Done: `given-turns` (61 results) is now the cited classification of
   compact groups transitive on a sphere, used through `Turns`.
2. `given-linear` is proved under the frame and clock assumptions below.
   See [the frame proofs](#dynamics-frames-and-particles).
   The complete three-dimensional boost law remains open.
3. `given-vertex` (28). Perturbation theory on the free fields, from the Dyson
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
8. `given-capture` (4), in part. The heat cost of erasing a record is a theorem
   (Landauer; Reeb and Wolf 2014); a black hole as a succession of heat baths
   is open. Item **Heat cost** in Supply one route to the upper bound.
9. `given-cardy` (3). The temperature `κ/(2π)` follows from the horizon fields,
   `AdSSymmetry.central_charge` already gives `c = 3L/(2G)`, and Cardy's formula
   is a theorem of two-dimensional conformal field theory. Entropy equal to
   area over `4G` stays an input. Item in Horizon fields and thermodynamics.
10. `given-field` (2). Weinberg 1964 and 1995, chapter 5: free fields from
    relativity and causality. Item in Relativity and particles.
11. `given-slab` (2), in part. Exact without gravity, from conservation of
    energy and the divergence theorem; only the weak-gravity version is
    published with gravity. Item in Light sheets and the gravity argument.

Not provable from the nine: `given-cast` (experiment supplies it),
`given-local-heat` (Jacobson's physical input) and `given-rt` (rests on the
[AdS/CFT conjecture](#measurement-and-holography)). `given-crossing` is a
physical argument whose version for every closed surface fails; whether the
version for readable records holds is open.

### Quantum theory and dynamics

- [ ] `quantum-theory`. Complete the Hardy and Masanes-Müller reconstruction
  for pairs and then for arbitrary finite capacity. Identify states, effects,
  reversible dynamics and the trace rule. The existing `obeys-axioms` box
  starts with quantum theory and checks the reverse implication.
- [x] Build position and momentum on a common invariant domain, for example
  Schwartz functions with the `L²` inner product. Prove symmetry and
  `(xp - px)ψ = iℏψ` there and apply `Uncertainty.canonical_pair`.
  `no_canonical_pair_of_matrices` rules out a finite matrix model. Done in
  `CanonicalPair`: `heisenberg`, `commutator` and `exists_unit` (audit B5-4).
- [ ] Extend `QuantumField.slow_packet_obeys_schrodinger` from finite sums
  in one dimension to wave packets in three dimensions. Bound the error
  after removing the rest phase and identify the Hamiltonian `p²/(2m)`.
- [ ] Add the potential from `QEDCoulomb.coulomb_from_exchange`. Derive the
  hydrogen bound energies proportional to `-1/n²`. Use spin and exclusion
  to count two electrons per spatial orbital and `2n²` places in shell `n`.
  The periodic table, bonds and reactions remain outside the scope.

### Relativity and particles

- [ ] `given-linear`. Justify the time order and availability of clock
  records from an operational model of S2. Derive reciprocity, isotropy
  and composition from a precise observer model for S1.
- [ ] In three spatial dimensions derive a spanning family of signal paths
  from the observer model. Extend the one-dimensional boost classification
  to rotations and boosts in different directions. The affine part is proved.
- [ ] `given-linear` by Zeeman's theorem, which would settle both items
  above. Read S2 as an order on events: `p` can influence `q` exactly when
  `q` is inside the future light cone of `p`, with the same `c` in every
  frame. Read S1 as: a change of frame is a one-to-one map of all events onto
  all events, and its inverse is a change of frame. When space has at least
  two dimensions, every such map is a Lorentz map that keeps the direction of
  time, times a uniform stretch, plus a shift
  ([Zeeman 1964](https://doi.org/10.1063/1.1704140)). Composition, isotropy,
  reciprocity, continuity and linearity are then consequences, not inputs.
  In progress in the job `finish-given-linear`, which fixes the stretch by
  clock reciprocity for now.
- [ ] Fix the stretch from a mass in place of clock reciprocity. A uniform
  stretch by `λ` multiplies every clock rate by `1/λ`. If some particle has
  mass `m`, its Compton frequency `mc²/ħ` is a law of physics, so by S1 it is
  the same in every frame, and `λ = 1`. This uses a massive particle, which the
  map reaches only in Step 7; name that dependency on the box.
- [ ] One theorem for `E² = (pc)² + (mc²)²` from the readings of S1 and S2.
  Compose the Zeeman result (with the stretch fixed) and the four-momentum
  theorems of audit B3-1 (`fourMomentum_mass_shell`,
  `energy_momentum_of_frames`): for every change of frame, the energy and
  momentum of a body of mass `m` satisfy the relation. Its only further input
  is the definition of four-momentum as `m` times the rate of change of
  position and of `c²` times time per unit of the body's own time. Cite it on
  `top-speed` and in the essay's Step 6 item (~1272).

- [ ] `all-particles`. Every elementary system is one of the families already
  built, labelled by a mass and a spin or a helicity. Include the integral
  over the mass shell and the half-integer spin. This is the second half of
  Wigner's theorem.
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
  its partner on the lattice. Identify that partner with the rate of change
  of the field at a point. The continuum limit of the lattice is proved for
  the relation between `ω` and `k`. Extend that limit to the field itself.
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
  `Links.like_charges_repel_and_masses_attract` reads the signs as a push and
  a pull, but takes `0 < m₁ * m₂` as a hypothesis, and
  `Links.newton_weight_from_weak_field_equation` leaves the sign of `a` as a
  normalization. Use S3 to prove attraction for any `0 < m₁` and `0 < m₂` and
  to fix the sign of `a`. Name in the `push-pull` g that a spin-0 carrier
  couples only to the trace. Fix the docstring of
  `Forces.spin_one_and_two_opposite`, which cites S3 but treats equal sources
  only (also audit B4-4).
- [ ] A freely falling lab sees the flat-space laws. Written so that they hold in
  every coordinate system, those laws are the laws in curved spacetime.
  `maxwell-curved` makes this step in words. Prove it. The tensor items then
  carry an identity from one chart to every chart on a patch.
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
  length. Those directions are the light cones of the metric. `Maxwell.lorentz_force_from_field_equations` is the same path once
  the charge feels the field. The next item derives `given-rays`, the law for
  how neighboring geodesics separate. In flat space the geodesic is uniform
  straight-line motion. That is Newton's first law.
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
- [ ] `black-hole-radius`. Einstein's equation has the Schwarzschild solution: a
  mass `M` is wrapped in a horizon of radius `2GM/c²`, and nothing inside can
  signal out. This is the only spherically symmetric vacuum solution, so the
  radius is fixed by the mass alone. That is Birkhoff's theorem.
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
- [ ] `given-horizon-fields`. The vacuum two-point function is the massless-field
  item above. A state at temperature `T` repeats in imaginary time with period
  `ℏ/(k_B T)`, the KMS period on the temperature item. The counting rule is
  the Bogoliubov item above, and that number in each mode is Planck's
  distribution at that temperature.
- [ ] `Unruh.hawking_temperature` gives the temperature by matching the horizon
  to an accelerating observer. Prove the same temperature for a star that
  collapses to a black hole.
- [ ] Cardy's count. In a two-dimensional conformal theory the number of states
  at high energy is the leading square-root formula. The central charge is
  `c = 3L/(2G)`, already proved. `BTZ.rotating_cardy` is the comparison that
  uses this count.
- [ ] The classical mass of empty thermal anti-de Sitter space is `-1/(8G)`.
  `BTZ.thermalAdS` defines that value. Compute it.
- [ ] `given-cardy`. The horizon temperature is `κ/(2π)`, the Unruh temperature
  of the near-horizon acceleration. For Schwarzschild, `Unruh.hawking_temperature`
  puts `κ` in place of the acceleration by definition, so the match is not yet
  proved there either (audit B8-2). Apply it to the surface gravity `BTZ`
  already computes. The entropy is the circumference divided by `4G`, as in
  `BTZ.entropy` and `BTZ.first_law`. `Scales.quarter_is_forced` covers only the
  four-dimensional Schwarzschild hole; prove a three-dimensional version
  (also audit B5-8). Cardy's leading count and the vacuum energy `-1/(8G)`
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
  `charges_forced` and `hypercharges_forced` take this shape as given. Derive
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
Each line names the box and ends with its audit ID. The status was checked
again against the current files after the audit. The findings of a
proof-map audit are being merged into this section too. A line that says
"see" points to an item earlier in this file that already covers it.

### Critical and major

**Critical: forces and geometry**

- [ ] `equivalence`, `charge`, `no-spin-three`: `Connections.SameInEveryFrame`
  quantifies over every momentum assignment, with no conservation and no mass
  shell, so only zero couplings meet it. Restate it on the frame orbit of one
  collision that conserves momentum, prove a per-process
  `Gauge.soft_frame_invariance_iff`, and redo `equal_couplings_from_frames`,
  `charge_from_frames` and `higher_spin_from_frames` with a witness where
  `ga = gb ≠ 0`. Until then, drop them from the boxes and point the
  `map/formal.js` edges `polarization-shift>equivalence`, `>charge` and
  `>no-spin-three` at `Links.equivalence_principle_from_poles`,
  `Connections.charge_from_poles` and `Links.no_long_range_force_from_poles`,
  or mark them not checked. The frame-invariance sentence of the
  Connections item under Checked proofs is reopened by this line (audit B4-1).

**Quantum theory and dynamics**

- [ ] Partly done: `schrodinger`. The box g now says continuity in time is
  read from A4 only in words, and d has `A4~`. Still to fix: the
  `Continuity` header (line 7), the `Continuity.schrodinger_from_continuity`
  docstring (line 131), the `Evolution` header (line 8), essay line ~408
  ("A4 says that change is reversible and gradual") and the Step 4 "Taken as
  given" (~1239) credit A4 with continuity in time or leave it out. Name it
  as a separate regularity assumption in each, and in the box g in place of
  "is read from A4 in words", dropping `A4~` from d (audit B2-1).

**Relativity and particles**

- [ ] Partly done: `top-speed`. The box x and g now say that `E = γmc²` and
  `p = γmv` are defined, not derived. Still open: `Relativity.energy_momentum`
  takes `γ` as any real number and `c` not tied to `K`, and
  `Links.moving_bodies_of_one_mass_are_one_particle` writes `E = γm` and
  `p = γmw` in by hand, with `c = 1`.
  The essay's Step 6 item on `E² = (pc)² + (mc²)²` (~1272) lists it as
  checked with no such note. Name the inputs there, or derive `(E, p)` as a
  4-vector under `F.mat` with `γ = F.A v` and `c² = 1/K` (audit B3-1).
- [ ] `particle`: `Wigner.massiveParticle_total_weight` sums with `tsum` over
  the uncountable `Shell m`, so for any smooth wave packet both sides are 0.
  Prove that `d³p/E` is invariant under `timeKeeping` and state the total
  weight as an integral. Until then, change "keeps total probability" in the
  box x and at essay line ~1286 to say it covers only wave functions
  supported on countably many momenta (audit B7-1).
- [ ] Update `given-linear`, `frames` and `top-speed` on the map to cite
  `SignalFrames.affine_frames`, `affine_of_spanning_signals` and `top_speed`.
  Name the clock and frame assumptions and restrict the speed identity
  to allowed velocities (audits B3-4 and B3-6).
- [ ] Partly done: `massless`. `Helicity.light_ray_little_group` and
  `light_ray_little_group_proper` are now in `lean/FromAxioms` and cited on
  the box. Still to fix: the `Wigner` header (line 80) says the converse "is not proved here",
  the `Spin.light_ray_fixed` docstring (line 259) says "exactly" without
  citing `Helicity`, essay line ~1284 cites neither theorem, and the `Wigner`
  header's "No particle without mass is built" (line 81) and the Step 7
  "Taken as given" (~1288) are now false (audit B7-2).
- [ ] `spin-statistics`: `SpinStatistics.fermion_energy_has_a_floor` and
  `commutator_energy_has_no_floor` rest on the mode energy
  `ω(a†a - bb†)`, which only a comment (`SpinStatistics.lean` line 658)
  states. Add "the energy of one spin-½ mode is `ω(a†a - bb†)`" to
  `given-field` and to the Step 8 "Taken as given" (~1304), citing Pauli
  1940 and Weinberg, or make it a named Lean definition used by both
  theorems (audit B7-3).

**Fields and QED**

- [ ] `free-field`: `lattice_fock_model` and `ring_fock_levels` leave `ω`
  unrelated to `K`. State `K = O diag(ω²) Oᵀ` in them, prove the ring
  frequencies `m² + 4 sin²(πn/N)`, and connect them to `latticeMomentum`.
  Until then, drop "So the particles above are the ripples of a field" from
  the box x (audit B10-2).
- [ ] `exchange-force`: `QuantumField.sourced_hamiltonian` is an operator
  identity, and in `lattice_fock_model` the sourced Hamiltonian has no
  eigenvector when `J ≠ 0`. The box x still says "every energy level moves
  down ... Nothing is neglected." Narrow it to "the sourced energy is the
  free energy of a shifted field plus `-½ JᵀK⁻¹J`", or prove the level shift
  on a completed Fock space together with `sourceEnergy ≤ 0` (audit B10-1).
- [ ] Partly done: `coulomb`. d now has `given-vertex~`. Still open:
  `QEDScattering.exchange` puts the minus sign in by definition, and that
  sign is the repulsion the box x credits to Lean. Say in g that the given
  rule includes its sign, and add `push-pull` to d. Then derive the sign
  from a sourced vector field by tying `QEDScattering.static_exchange` to
  `Links.coulomb_weight_from_maxwell_equation` and
  `Links.like_charges_repel_and_masses_attract` (audit B9-1).

**Forces and geometry**

- [ ] `charge`: `Connections.charge_from_frames` applies only to all-zero
  charges. The fix is the critical item at the top of this section (audit B12-1).
- [ ] `equivalence`: `Connections.equal_couplings_from_frames` holds only as
  `0 = 0`. The fix is the critical item at the top of this section (audit B12-2).
- [ ] Partly done: `weak-einstein`. The box x and math now say that
  conservation leaves one free number and blindness to changes of
  coordinates fixes it, and d has `polarization-shift`. Still to fix: the
  essay's Step 9 item (~1314) says conservation alone "leaves only
  Einstein's" (audit B4-2).
- [ ] Partly done: `range`. The box now cites `yukawa_deriv` and
  `yukawa_deriv2`, takes the massive static equation from `free-field` and
  says that step is argued in words. Still open: `Forces.yukawa_solves` has
  no derivative in its statement; restate it with `HasDerivAt`. Say in g
  that the decaying solution is chosen by hand and that `μ = mc/ħ` is put
  in, prove the `free-field>range` arrow (now `missing`), and cite the
  derivative results at essay line ~1318 (audit B4-3).
- [ ] Partly done: `push-pull`. See the item on
  `Forces.spin_one_and_two_opposite` in
  [Forces and geometry](#forces-and-geometry) above (audit B4-4).

**Horizon fields and thermodynamics**

- [ ] Partly done: `warm-horizons`. The box now cites
  `Unruh.planck_from_modes` and `mode_weight_ratio`. Still open:
  `Unruh.planck_from_bogoliubov` assumes the ratio
  `β² = exp(-2πω/a) α²`, which is the Boltzmann factor at the Unruh
  temperature. Name that ratio in `given-horizon-fields` and in the essay's
  "Taken as given" (~1379), or state the principal branch of `cpow` and
  `μ = cω/a` as the assumptions of `planck_from_modes` in a g line. Fix essay
  line ~1372 to match (audit B8-1).
- [ ] Partly done: `black-hole-temperature`. The box x now calls `c⁴/4GM`
  the surface gravity, and g says the state near the horizon is assumed.
  Still open: `Unruh.hawking_temperature` puts `κ` in place of `a` by
  definition. Add an assumed item that the state near the horizon has
  period `2πc/κ` in Killing time, or join `euclidean_no_smaller_period` and
  `near_horizon_limit` for the Schwarzschild metric. Call `c⁴/4GM` the
  surface gravity at essay lines ~1366 and ~1373 (audit B8-2).

### Minor

**The stage and the bit**

- [ ] Partly done: `ball`. `BitChart` is imported, and
  `BitChart.isometries_satisfy_hypotheses` and `bloch_ball_example` give a
  witness with a compact transitive group, but only the `qubit` box cites
  them. The essay's "The ball itself meets every assumption used" (Step 2,
  ~1200) and the `ball` box cite only `Ball.unit_ball_satisfies_hypotheses`,
  which has no symmetry group. Cite the `BitChart` witnesses there, and give
  one for `BallFromSymmetry.bit_is_a_ball_from_symmetry` too, or reword the
  sentence to the hypotheses it covers (audit B1-1).
- [ ] Step 2 essay (~1190): the first item credits the center to
  `Averaging.exists_fixed_state`, which treats linear maps only. Cite
  `AffineBit.fixed_state` there too, or say that the affine fixed point is
  the next item (audit B1-2).
- [ ] Partly done: `setting`, `classical-bit`. The setting x now says Lean
  takes the mixing rule as the definition of a mixture, and the Checked
  proofs entry says so. Still open: the `classical-bit` x presents the
  mixing law, the `[0,1]` state space and `Setting.coin_convex` as results.
  Give it a g line saying they hold by definition (audit B1-3).
- [ ] Partly done: `A1`. `given-compact` now has an A1 edge, and the A1 box
  names closedness and the interior. Still open: `Symmetries.FiniteShape` is
  used by no theorem. State `Symmetries.reversible_compact` and
  `symmetry_compactSpace` with `FiniteShape`, and name closedness and the
  interior in the essay's A1 text (audit B1-4).
- [ ] Step 2 essay (~1196): the joined-theorem item omits that the center lies
  inside the state space. Add "with the center inside" and cite
  `BallFromSymmetry.fixed_state_in_interior` (audit B1-6).
- [ ] `ball`: the `BallFromSymmetry.bit_is_a_ball_from_symmetry` docstring
  (line 389) says "Nothing about the shape is put in by hand", but `hface`
  is strict convexity. Name `hface` as a shape input, the one A3 and A5
  supply (audit B1-7).
- [ ] `classical-bit`: the `Reversible.ball_can_flip_smoothly` docstring says
  the rotations map the ball onto itself and keep the surface, which the
  statement does not prove. Cut the claim to orthogonal matrices with a
  continuous path, or prove the ball and surface facts (audit B1-8).
- [ ] Partly done: `three`. The box now leads with
  `Turns.bit_has_three_dimensions`, and the Checked proofs entry is
  reworded. Still open: the docstring of
  `ThreeDimensions.bit_has_three_dimensions` should say that its free path
  encodes only `2 ≤ n + 1` and point to `AffineBit.two_le_of_affine_bit` and
  `Turns.two_le_of_bitGroup` (audit B5-1).
- [ ] Partly done: `A3`, `A5`. The A3 box now cites
  `BitAxioms.SureYesIsUnique`, the joint A3 and A5 input. Still open: prove
  a link between `StateCount.ProperFace`, `TwoBits.SharedIsBit` and the A3
  half of `SureYesIsUnique`, or say in A3's g that they are three separate
  readings (audit B5-2).
- [ ] `count`, `ball`: no witness meets the hypotheses of
  `StateCount.dimension_choices` or of `AffineBit.affine_ball` in dimension
  2 or more. Build `StateCount.LocalTables` and `ProperFace` for complex
  N-level quantum theory, and show the closed unit ball in `R^3` meets
  `AffineBit.SmoothlyTransitive` with the rest of the `affine_ball`
  hypotheses (`BitChart.isometries_satisfy_hypotheses` already gives
  `SureYesIsUnique` for it) (audit B5-5).
- [ ] Partly done: `complex-only`, `A2`. The box is retitled to compare the
  real, complex and quaternion counts. Still open: the A2 x says "that is
  what selects complex numbers", but classical probability (`K(N) = N`) also
  passes A2. Say so, and that A4 rules it out at `pole-flip` (audit B2-4).
- [ ] `Counting.lean` header (line 23) still calls `r = 2` a cited theorem not
  proved in the file. Point it to `Turns.bit_has_three_dimensions` and
  `ThreeDimensions.three_of_counting`, and name the inputs still open (the
  cited `Turns.TurnsFromTransitivity` and the chart of the bit used for
  pairs) (audit B2-12).

**Quantum theory and dynamics**

- [ ] `obeys-axioms`: A2 is checked in matrix form
  (`Composite.local_tomography_complex`), not as `StateCount.LocalTables`,
  and no `LocalTables` or `ProperFace` instance exists. Construct both for
  N-level complex quantum theory and cite them in the box. One construction
  closes this and the `StateCount` half of audit B5-5 (audit B2-2).
- [ ] `qubit`, essay line ~1229: `Qubit.ρ_eigenvalue` gives a complex root of
  the characteristic equation, and `Qubit.eigenvalue_roots` solves a real
  equation in a free `s`, so they do not combine. Prove that every
  eigenvalue of `ρ x y z` is `(1 ± √(x²+y²+z²))/2` and that both occur, and
  cite it in place of the pair (audit B2-6).
- [ ] `obeys-axioms`: `Capacity.capacity_le` covers pure states only, and its
  docstring ("A1, the upper bound") and the `Capacity` header call it A1,
  although A1 is `Symmetries.FiniteShape`. Extend it to density matrices and
  relabel it as the capacity of N levels (audit B2-7).
- [ ] `obeys-axioms`: the lean list includes the definition
  `Composite.ptraceB` as if it were a check. Remove it and keep
  `ptraceB_posSemidef`, `ptraceB_trace` and `reduced_state_alice`
  (audit B2-10).
- [ ] `qubit`: the `Qubit.U_rotates` docstring ("Reversible changes of the
  ball are unitary matrices") and the `Qubit` header speak of all unitaries,
  but the theorem covers only the z-axis turns `U θ`. Reword both, or prove
  that every 2x2 unitary acts on the ball as a rotation in SO(3)
  (audit B2-11).
- [ ] `obeys-axioms`: `Shannon.state_entropy_eq_shannon` is `rfl` but is listed
  as a check, and the box bundles about 15 entropy lemmas with A2, A3 and
  A4. Drop the `rfl` lemma, and move the Shannon and von Neumann entropy
  facts into their own entropy box below `obeys-axioms` (audit B3-5).
- [ ] `obeys-axioms`: A3 is checked only for the face that never shows the last
  level (`Universal.never_last_iff_padLast`, `padLast_probability`). Cite
  `Universal.pad_probability_block` and `block_effect`. Prove the face of any
  projector, or say in a g line that only the last-level face is checked
  (audit B6-2).
- [ ] Partly done: `universal`. The math line now reads `⊇ su(4)`, and g
  covers the step to the group for `σz ⊗ σz`. Still open: cite
  `Universal.generatedBy_iff_general` (the algebra is `u(4)` when
  `tr X ≠ 0`) and say "every generator up to an overall phase" in x
  (audit B6-3).

**Entanglement and Bell**

- [ ] `no-signal`: see the item on `Composite.no_signalling` in
  [Relativity and particles](#relativity-and-particles) above (audit B2-8).
- [ ] Partly done: `bell`. The box x now says "readings ±1". Still open:
  `Capacity.chsh_separable` and `chsh_product_states` assume `A² = 1`, which
  covers only sharp measurements, and essay line ~1257 does not say so.
  Weaken the hypothesis to `-1 ≤ A ≤ 1`, or qualify the essay too
  (audit B2-9).
- [ ] `bell`, essay line ~1256: `Bell.tsirelson_bound` is one-sided and stays
  at the operator level. Add the lower bound `-2√2 ≤ S` and prove
  `|tr(ρS)| ≤ 2√2` for every density matrix `ρ` (audit B3-2).
- [ ] `universal`, essay line ~1258: `Bell.entangling_dynamics` gives no
  continuity of `V` in `t`, and its docstring claims a "fully entangled"
  state that is not shown. Add `Continuous V` and prove that at `t = π/4`
  the reduced state is `1/2`, or drop "fully" (audit B3-3).
- [ ] `locc`: `Locc.Reachable` keeps the local dimensions fixed, so no
  procedure can add an ancilla or discard a subsystem. Allow rounds that
  change the local types, or say in a g line that the procedures act on
  fixed local systems (audit B3-7).
- [ ] Partly done: `bell`. The box now cites `Locc.singlet_not_separable`.
  Still open: essay line ~1258 cites only `Bell.singlet_entangled`, which
  rules out real product vectors only. Cite `singlet_not_separable` there,
  or restate `singlet_entangled` over `ℂ` (audit B3-8).

**Relativity and particles**

- [ ] Partly done: `massless`. The box cites `Helicity.character_eq_helicity`,
  `mirror_flips_helicity` and `finrank_eq_two`. Still open: say in the g line
  that the two states need the mirror and that differentiability in the
  angle is assumed (audit B4-6).
- [ ] Partly done: `half-steps`. The box now says "at most `2s+1`" rungs.
  Still open: the `Spin.spin_ladder` docstring (line 385) opens with "A
  particle of spin s has 2s+1 spin states". Fix it, and cite
  `Helicity.massive_spin_states`, which shows the `2s+1` lowered states are
  independent, to state "exactly" (audit B4-7).
- [ ] `soft-factor`: `Soft.fermion_soft_numerator` checks only the numerator
  for spin ½, and its docstring's claim that the rest stays finite over the
  pole is not proved. `Soft.graviton_soft_factor_outgoing` takes `trε` as a
  free number with `htr : trε = 0`. Divide the spin-½ numerator by the pole
  and show the leading factor plus a term of lower order in `q`. Define
  `trε` as the metric trace of `ε` (audit B7-6).

**Fields and QED**

- [ ] Partly done: `charges`. The g line now says the W carries one unit, so
  `down = up - 1` and `neutrino = electron + 1`. Still open: name that
  `Charges.family` builds `Q = T3 + Y` into the hypercharges and that
  `Charges.three_families` uses three identical copies. In the essay's
  `hypercharges_forced` item (~1338), replace "a trivial one" with the
  actual branch: no hypercharge on the doublets or the lepton single, and
  `yu = -yd` on the quark singles (audit B4-10).
- [ ] Partly done: `qed`, `coulomb`. Both now have `given-vertex~` in d, and
  `given-vertex` names the spin-½ vertex. Still open: the rule that
  one-photon exchange gives the static energy between two charges is in no
  assumed box (audit B9-2).
- [ ] `dirac`: `QED.full_turn` holds for any `γ`, because `QED.turn` puts the
  half angle in by definition. Prove that any continuous family of spinor
  maps that starts at `1` and intertwines the vector rotation by `t` equals
  `turn γ μ ν t`, or state the half angle as a choice in the box
  (audit B9-3).
- [ ] `coulomb`: `QEDScattering.restCurrent` divides by 2 and takes the
  imaginary part by hand so that the time component is `q`. Derive the
  normalization from the spinor normalization and `QEDGauge.time_component`,
  or state it as an input in the coulomb g line (audit B9-4).
- [ ] Partly done: `qed`. `Links.gauge_principle_selects_maxwell_smooth`
  meets `QEDGauge.PhaseLaw` with a real exponential phase. Still open: no
  model meets the hypotheses of `QEDGauge.current_conserved`,
  `dirac_source_conserved` or `maxwell_dirac_gauge` (conjugation `C`,
  constants `ι : ℂ →+* A`, coupling `c = i e`). Build one, with a nonzero
  conserved current (audit B9-5).
- [ ] Partly done: `exchange-force`. The g line now says the two-point grid
  has one distance, so a falling energy is not checked. Still open: the x
  says "a field of spin 0 pulls like sources together". Prove on a longer
  lattice that the interaction energy of like sources rises toward zero with
  separation, or reword x to "lowers the energy" (audit B10-4).
- [ ] `alpha`: `QEDCoulomb.alpha_free` solves the formula for `e`, which is
  algebra. The x still says "Lean also checks that any positive value would
  do as well. Nothing in the axioms fixes it." Say that Lean checks the
  formula takes every positive value, and that the axioms leave `α` free is a
  claim (audit B10-5).
- [ ] `g-two`: see the `QEDMagnetic` item in
  [Relativity and particles](#relativity-and-particles) above (audit B10-8).
- [ ] `fock`: the `exchange>fock` edge rests on
  `QuantumField.boson_exchange_sign`, where `Exchange.exchange_sign` does no
  work, because `quanta_are_bosons` picks the sign. Cite
  `Links.creation_rule_sign` on `fock`, make it the `exchange>fock` path in
  `map/formal.js`, and list the arrow in the `Links` header (audit B10-9).

**Forces and geometry**

- [ ] `no-spin-three`: `Connections.higher_spin_from_frames` never needs
  `3 ≤ j`. The fix is the critical item at the top of this section (audit B12-3).
- [ ] `equivalence`: every cited theorem proves `ga = gb` for two kinds in one
  collision, but the box states `g_1 = ... = g_n`. Prove the n-kind form by
  chaining the two-kind result over pairs that can scatter, or restate the
  box as pairwise equality (audit B4-5).
- [ ] Partly done: `symmetry-group`. The box x now says Lie algebra. Still
  open: `Forces.charges_form_lie_algebra` also assumes that the carrier
  matrices are linearly independent (`hli`). Name that in its docstring and
  in the box (audit B4-13).
- [ ] `first-order`: the g line says the first-order Riemann tensor is
  "checked for any small field", but `Curvature.riemann_to_first_order` has
  a witness only in the nilpotent `WeakWave` model with one plane wave. Add
  a witness with a general small field, or narrow the wording (audit B8-6).

**Horizon fields and thermodynamics**

- [ ] `black-hole-temperature`: the docstring of
  `Horizon.black_hole_temperature_is_horizon_temperature` (line 201) calls
  `c⁴/4GM` an acceleration and the pull of gravity at the horizon. Call it the
  surface gravity. The essay lines are in the B8-2 item (audit B5-7).
- [ ] Partly done: `given-rays`. The box now says the trace identity is
  checked in the `screen` box, and `screen>jacobson` is marked `missing`.
  Still open: `Raychaudhuri.jacobson_geometric_half` takes `tr K = R(k,k)` as
  the hypothesis `htidal`, and essay line ~1379 calls the law an assumption.
  Discharge `htidal` from `LightSheets.screen_trace` for every light ray
  (audit B7-7).
- [ ] `given-local-heat`: `Raychaudhuri.heat` defines the heat as
  `-κ ∫ s T(k,k) ds`, the flux weighted by the approximate boost Killing
  vector. Name that choice in the box x and in the Jacobson "Taken as
  given" of the essay's edge block (~1379) (audit B7-8).
- [ ] `kms`: the `Thermal.unruh_kms_period` docstring claims a statement about
  exchanging the two insertions, but the proof only restates the
  periodicity of `Unruh.vacuumOnWorldline`. Reword the docstring, or prove
  the KMS relation with the operator order swapped (audit B8-3).
- [ ] Partly done: `gibbs`. The Checked proofs entry now says what
  `gibbs_from_bath` assumes. Still open: its docstring ("Assume a weakly
  coupled bath with equal weights") and essay line ~1368 say the same as
  before. Fix both, or build the bath model and derive the hypothesis
  (audit B8-4).
- [ ] Partly done: `boson-mode`. The box now says the weights are the Gibbs
  weights and that Lean writes them down directly. Still open: add `gibbs`
  to d, or derive `Thermal.modeWeight` from `Thermal.gibbs` on the levels
  `nħω` (audit B8-5).
- [ ] `black-hole-temperature`: the `Unruh.euclidean_no_smaller_period`
  docstring says the plane closes up smoothly only at period `2π/w`, but the
  theorem only shows that no shorter period returns the point. Reword it,
  or prove smoothness at `ρ = 0` exactly at that period (audit B8-9).

**Light sheets, holography and the edge**

- [ ] Partly done: `smallest-length`. The box x now explains the factor `√2`
  between the two estimates. Still open:
  `Connections.uncertain_probe_horizon` does not use `Uncertainty.spread`,
  so its two halves are not linked. Make the probe energy the momentum
  spread times `c`, apply it to `CanonicalPair.position` and `momentum` for a
  non-vacuous instance, and drop the box g's claim that the pair "is not
  built" (audit B12-7).
- [ ] `H`: `AreaCapacity.Crossing` takes no region and `Region` has no area, so
  `A` in `area_limited_information` is a free number. Say this in the H and
  `given-crossing` boxes, or add a surface to `Region` and tie `A` to it.
  Construct a `Crossing` with `W ≥ 2` (audit B11-1).
- [ ] `given-entropy-flow`, `given-slab`, `given-crossing`: no witness exists
  for `LightSheets.Beam.Conditions`, `Bekenstein.Slab` or
  `AreaCapacity.Crossing` with positive entropy. Build one model beam that
  meets each with entropy above zero (audit B11-2).
- [ ] `given-capture`: the heat law `T(m) ds/dm ≤ 1` in `AreaCapacity.HeatLaw`
  is the generalized second law in differential form. Say so in the box x
  and cite Bekenstein (audit B11-4).
- [ ] `equal-record`: `AreaCapacity.perfect_readout` takes any matrix with
  `P i i = 1` and `P i j = 0` and mentions no physical system. Restate it for
  `W` states with `Setting.outcomeProb` or `Measurement.Projective`, or say in
  the box that only the table of odds is used (audit B11-5).
- [ ] `area-entanglement`: `Holography.mutual_information` is the identity
  `x - min x y = max 0 (x - y)` plus nonnegativity. Define the mutual
  information `S(A) + S(B) - S(AB)` from `interval_entropy` and the RT
  minimum and prove it equals the positive part of the gap, or present it
  in the box as a definition (audit B11-6).
- [ ] `given-rt`: the two- and three-interval results minimize only over
  noncrossing pairings of semicircles. Name that restriction in the
  `given-rt` box, or prove that those pairings attain the minimum over all
  admissible curves (audit B11-7).
- [ ] `central-charge`: `AdSSymmetry.btz_scale` inserts `P = 2GM` and
  `Q = -2GJ/L` by hand. Prove that `AdSGravity.metric` with these constants
  equals `BTZ.metric` in the BTZ parameters (audit B12-4).
- [ ] `boundary-gravity`: `AdSGravity.metric` is `BTZ.metric 1 (4P) (-(2Q)) r`,
  which fixes `g_tq = r` (so `g_tr = 1`, Bondi `β = 0`), `g_qq = 0` and
  `g_xx = r²`. Say in the box and the module doc that `β = 0` is part of the
  ansatz, or derive it from the `rr` equation and the boundary condition
  (audit B12-5).

**Wording in TODO and essay only**

- [ ] `given-cardy`: see the `given-cardy` item in
  [Horizon fields and thermodynamics](#horizon-fields-and-thermodynamics)
  above, now reworded (audit B5-8).
- [ ] `warm-horizons`: essay line ~1038 calls the Unruh effect "a theorem
  about the quantum fields of Step 8". Say that it follows from the three
  cited facts in `given-horizon-fields` (audit B8-8).

### Fixed since the audit

- [x] `link-needs-three`: d now has `A2~`, `A3`, `A4`, `A5` and
  `given-turns`, and g names the pair model (audit B5-3).
- [x] `projective-measurement`: d has `quantum-theory`, and g says the
  record model is a choice (audit B6-1).
- [x] `fock`: x and g now state the commuting and anticommuting rules for two
  adding operations next to the displayed rule (audit B10-3).
- [x] `given-compact`: g no longer lists the proved continuity facts as
  given (audit B1-5).
- [x] `classical-bit`: the A4 edge is now `A4~` (audit B1-9).
- [x] The Bonus line on matter and antimatter now says what
  `causality_forces_statistics_and_antimatter` gives, and essay ~660 and ~1119
  state the physics without crediting Lean (audit B7-9).
- [x] `uncertainty`: `CanonicalPair` builds position and momentum on Schwartz
  functions and applies `Uncertainty.canonical_pair` (audit B5-4). The essay's
  "Taken as given" (~1379) still says the pair "was not built" and still lists
  the formula for a black hole's radius as given; fix both.
- [x] `A2`: the x now names independent product preparations (audit B5-6).
- [x] `schrodinger`: d now has `quantum-theory` (audit B2-3).
- [x] `no-signal`: the math line is the Kraus-sum form (audit B2-5).
- [x] `particle`: x says "rotations and reflections" (audit B4-8).
- [x] `exclusion`: x says two bosons can share a state (audit B4-9).
- [x] `exchange`: the math line is the eigenvalue form (audit B4-11).
- [x] `waves`: x and math say plane waves (audit B4-12).
- [x] `spin-statistics`: `Links.pair_swap_sign_is_spin_sum_parity` and
  `spin_half_quanta_anticommute` tie the sign to the creation operators
  (audit B7-4).
- [x] `particle`: x names reflections and the frames that keep the direction
  of time, and no longer claims uniqueness (audit B7-5).
- [x] `alpha`: g says the bound on `1/α` is a consistency check, since the
  CODATA `ε₀` comes from `α` (audit B10-6).
- [x] `wave-equation`: `Links.wave_equation_fixes_free_hamiltonian` gives
  the Hamiltonian `k²/2m`, with a witness (audit B10-7).
- [x] `curvature`: x names the family `a·G + Λg` (audit B8-7).
- [x] `screen`: the box no longer cites `LightSheets.null_einstein`, and its
  equation stops at `tr K = R(k,k)` (audit B11-3).
- [x] `boundary-stress`: g says the tensor is defined as the metric
  coefficients (audit B12-6).

## Machine-check every connection

- [ ] Run `node map/tools/check.js --strict` after indexing. For every
  `missing` pair prove a theorem applying the earlier result to establish
  the later claim. List it on the destination box. Keep this open until
  the strict check passes. A shared definition alone is insufficient.
- [ ] Review each `premise` and `context` link against the actual theorem
  hypotheses. Formalize the translation from each physical statement.
  Replace `cited` links as proofs land. Keep `open` questions distinct.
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
  particular, close the inputs to `given-linear`, `given-two-derivatives`, `einstein` and
  `given-rays`. Keep Jacobson's local entropy law out of this derivation
  so the proof cannot assume the area dependence it is meant to explain.

### Supply one route to the upper bound

Either route suffices. `AreaCapacity.Admissible` lists sufficient hypotheses.
Prove them for the physically defined regions, or find a direct proof.

- [ ] **Light sheets.** Derive the entropy gradient in `given-entropy-flow`.
  Construct the nonexpanding sheet for each region, follow the record up to
  caustics and prove `Crossing.through`. Account for records escaping through
  another boundary. Show that different termination times still give the
  integrability conditions in `Crossing`.
- [ ] **Capture.** Derive `black-hole-radius` and the temperature inputs in
  `given-horizon-fields`. Construct a witness for `Capturable` for an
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
  projective update belongs to the finite measurement proofs above.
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
  `Charges.charges_with_right_handed_neutrino` keeps hydrogen neutral and
  lets the neutrino and the neutron carry equal and opposite charges. A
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
  `Charges.charges_forced` and `Charges.three_families` fix the charges. If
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
   `lean/FromAxioms/` over older drafts. Leave `fermat-abc/` and `hello-lean/` alone.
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
  mixing law is a definition, not a result (audit B1-3). Every list of odds
  between 0 and 1 is such a state, by `preparations_convex`. A coin asks one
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
  runs from product measurements, A3, A4 and locality to `n + 1 = 3`, and the
  qubit meets every hypothesis.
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
  hypotheses of the count together. The turns stay the assumption `given-turns`.
- [x] `mem_qubitShared_iff` identifies `qubitShared` with the usual family of
  two-qubit states. `matchingState a b s` is the Step 4 matrix on the span of
  `00` and `11`. It is a state exactly when `s^2 + a^2 + b^2 ≤ 1`, and its
  ball coordinates are `shape s (reflectionOf (a, b))`.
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
  dimension of the span of weighted preparations. `count_multiplies` derives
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
  the Boltzmann factor itself. No bath, coupling or equal-weight microstates
  appear in Lean (audit B8-4).
  `gibbs_max_entropy` proves uniqueness at the Gibbs mean energy.
- [x] `gibbs_energy_bound` and `quantum_gibbs_bound` give `T ΔS ≤ ΔE` for a
  change from a [Gibbs state](index.html#gibbs) at fixed levels. The
  horizon transfer in `AreaCapacity.HeatLaw` remains open.
- [x] `mode_sums` normalizes the geometric distribution and gives the mean
  `1/(exp(ℏω/(kT)) - 1)`. `mode_at_unruh` matches `Unruh.planck_at_unruh_temperature`
  with its mode normalization and mixing hypotheses.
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
- [x] In the ingoing Bondi gauge of `AdSGravity` on the angular cover, smooth vacuum solutions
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

- [x] **Join the alternatives.** `area_limited_information` proves H for
  every `Admissible` region. `readable_bits` translates the result into bits.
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
  Applying frame invariance to spin 1, spin 2 and higher-spin soft factors
  was reopened: only zero couplings meet `SameInEveryFrame` (audit B4-1).
- [x] Prove null propagation for waves of the classified linear equations,
  the slow limit for a positive-frequency Klein-Gordon wave and the
  relation between `α` and the radial Coulomb force.
- [x] Connect horizon periods to Jacobson's heat coefficient and the
  Schwarzschild quarter. `sphere_from_slab` shows that equality requires
  saturation of the width bound and the gravitational radius.
- [x] Evaluate Cardy's expression at the outer BTZ root and with the central
  charge fixed by the stress transformation. Locate the transition horizon.

### Proof paths on the map

- [x] Read compiled proofs with [MapIndex.lean](lean/MapIndex.lean).
  Classify every arrow and show the theorem path in the inspector.
