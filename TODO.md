# Lean proof checklist

Updated 2026-12-14 UTC. Proved items are above, in dependency order.
A later item rests on what is above it. Unproved items are at the bottom,
in the same order: do not take up an item before the items it rests on.
When an item is proved, move it into the checked section at the place its
dependencies require, and mark it done. Formalize the published theorems,
and connect them through actual theorems. A claim the literature has not
proved is bonus. Update this file and the local proof map at each milestone.
Push `main` after every major theorem. Do not touch `fermat-abc/` or
`hello-lean/`.

## Resume here

- The root imports 52 modules. `QEDMagnetic` is imported. Its `g-two` box stays
  cited, and the module is not named on a box. The map index counts 1,880
  theorems and lemmas. 115 boxes: 73 checked, 8 cited, 12 assumed, 11 open,
  11 axioms. `check.js` reports no problems. The imported sources contain no
  `sorry`. The `lake` audit has not been rerun, and the essay's checked section
  still says 1,237 theorems and 32 files.
- The essay is titled "All of physics from simple axioms" and states the
  mission. The side panel lists `reversible_bounded`, `reversible_closed`,
  and `symmetry_compactSpace` as the latest proofs.
  Do not replace the working copies in `lean/FromAxioms/` with the older drafts.
- RESUME with `S(A) + S(B) ≥ S(AB)`. The reversible changes of a closed,
  bounded state set with an interior form a compact group. The straight-line
  shape stays the setting. Do not start the area-limited count. Continue
  down the unproved list.
  Recheck the build and audit before reporting completion. Claims the
  literature has not proved are bonus, and only after the published results
  are formalized.
- No skipped proofs or unchecked computational shortcuts. Try to prove every
  assumption from the axioms. Only when that proof will not close, make the
  statement an axiom. Keep Lean lines at most 100 characters and avoid long dashes.

## The stage

- [x] Mixing two preparations and forgetting which one was made mixes the odds.
  `forgotten_eq_combo` says the forgotten mixture is the weighted sum of the
  two states. If that mixture is again a state, the set of states is convex,
  by `convex_of_forgetting`. The odds of one question are a straight line in
  the state, by `outcome_straight`. Every list of odds between 0 and 1 is such
  a state, by `preparations_convex`. A coin asks one question, and its state
  space is the segment from 0 to 1, by `one_question_segment` and `coin_convex`.
  The setting box keeps the straight-line shape of a reversible change.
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

## The bit

- [x] `mem_qubitShared_iff` identifies `qubitShared` with the usual family of
  two-qubit states. `matchingState a b s` is the Step 4 matrix on the span of
  `00` and `11`. It is a state exactly when `s^2 + a^2 + b^2 ≤ 1`, and its
  ball coordinates are `shape s (reflectionOf (a, b))`.
- [x] `ThreeDimensions.bit_has_three_dimensions` no longer assumes `2 ≤ n + 1`.
  `two_le_of_smooth_flip` derives `2 ≤ d` from a continuous flip of the pole.
  On a line that flip is `Reversible.no_smooth_flip_line`, from
  `classical_bit_cannot_flip_smoothly`. The flip itself stays an input.
- [x] `slow_packet_obeys_schrodinger` bounds the Schrödinger residual of a finite
  sum of slow plane waves by the sum of the single-wave errors.

## Entropy

- [x] The entropy of a state is the Shannon entropy of its odds.
  `state_entropy_eq_shannon`. A system with `W` equally likely levels has
  entropy `k log W`, by `equal_levels_entropy`. The entropy is at most
  `k log W`, with equality exactly when those outcomes are equally likely.
  `shannon_le_log` and `shannon_eq_log_iff` prove that for a list of odds, and
  `state_entropy_le` and `state_entropy_eq_iff` prove it for a state's odds.
  The area-bound item in Bonus takes this inequality as an input.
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

## Fields and QED

- [x] `QED.lean` covers Clifford equivalence, four components, spin and frame changes.
  `QEDGauge` has gauge covariance, curvature and current conservation.
- [x] `dirac_square` expands the square of the covariant Dirac operator into the
  wave operator and the six field-tensor terms.
- [x] `QEDMagnetic` is imported. It proves the square of the covariant Dirac
  operator. The uniform-field ratio and the one-loop excess are still open, so
  the `g-two` box stays cited.
- [x] `QEDScattering` and `QEDCoulomb` cover tree amplitudes and Ward cancellation,
  propagators, the static kernel, Coulomb law and dimensionless coupling.
- [x] `QuantumField.lean` now contains the full assembled lattice, algebraic Fock
  space, mode energies, boson and exterior-algebra fermion, dispersion, limit,
  two-site, ring and source proofs. A compiled module exists. Recheck in the root.
- [x] `boson_exchange_sign` and `fermi_exchange_sign` are the two cases of
  `Exchange.exchange_sign`. On polynomials, swapping two modes multiplies the
  state by `+1`, by `quanta_are_bosons`. On the exterior algebra, swapping two
  different modes multiplies the state by `-1`, by `fermi_exchange`.
- [x] Field modules are in the root and the source viewer. The `g-two` box stays
  cited.

## Geometry and holography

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
- [x] `AdSGravity`, `AdSBoundary`, `AdSStress` passed Lake builds.
  In a specified ingoing Bondi gauge on the angular cover, smooth vacuum solutions
  with flat boundary are equivalent to two chiral profiles and to symmetric
  traceless conserved stresses on the independent 1+1 plane.
  `unique_metric` and `unique_stress` use actual limits at infinity.
- [x] `AdSSymmetry` passed incremental Lean checking. `bulk_to_ward` computes the
  two stress variations from the bulk Lie derivative. `btz_scale` fixes the
  normalization and `central_charge` forces c = 3L/(2G) by a cubic test.
- [x] `AdSKilling` builds. The vacuum Killing fields are the bulk lifts, at
  vanishing stress, of a pair of quadratic chiral profiles. `projective_injective`
  and `killingVector_unique` make the pair of sl(2) matrices unique.
  `projective_bracket` and `killingVector_bracket` send the two matrix
  commutators to the Lie bracket of the bulk fields. The chiral copies commute.

## Verification and handoff

1. From `lean/` run `lake build` then `lake env lean Audit.lean`. Until an
   assumption has been shown not to follow, require no project axioms beyond
   propext, Classical.choice and Quot.sound. An axiom is allowed only for a
   statement on the assumed list whose proof will not close, and the box must
   say so. Check warnings, line lengths and placeholders.
2. Add imports and rows to `lean/FromAxioms.lean`, source entries to
   `tools/mksources.py`, exact references and hypotheses to `map/data-*.js`.
   Run `python3 map/tools/leanindex.py` then `node map/tools/check.js` from the root.
   The header count now comes from `formal.js`. Improve dependency detection using
   elaborated Lean constants in place of text matching.
3. Update `tools/checked.html` and the short explanatory sections in `info/index.html`.
   Run `python3 tools/mksources.py` then
   `python3 tools/insert_checked.py THEOREMS FILES LINES` with the printed counts.
   Render both local pages and check links, search and layout.
4. The repository is public. GitHub Pages serves this site from `main`.
   The proof map is https://kuprel.github.io/physics-lean/ and the long page
   is https://kuprel.github.io/physics-lean/info/ . The old map address
   redirects to the front page. Push `main` after every major theorem so the
   page stays current.
5. Verify the updated field references and integrated build. Update the
   Schrödinger, uncertainty, smallest length, force sign and area boxes.
   Distinguish algebraic free fields and tree amplitudes from a continuum
   interacting QFT.

## Still to prove (55)

In dependency order. An item comes after the items it rests on. For an
assumption, try to prove it from the axioms. If that proof will not close,
state it as an axiom and change the box. For a cited box, prove it and move
the box to checked.

- [ ] The parts of a density matrix obey `S(A) + S(B) ≥ S(AB)`.
- [ ] Temperature is defined by `1/T = dS/dE`. A small change of energy at that
  temperature obeys `dE = T dS`. The black-hole first law in `Scales` is the
  special case already proved. A system in contact with a bath at temperature
  `T` occupies a level of energy `E` with odds proportional to `e^{-E/kT}`.
  Planck's distribution is that rule for the modes of a field. The same factor
  gives the KMS period: a thermal two-point function repeats in imaginary time
  with period `ℏ/(kT)`. That period is the second fact of
  `given-horizon-fields`.
- [ ] `given-turns`. Step 2 gives enough rotations to carry any pure state to any
  other. The published proof of the three-dimensional ball uses that fact and
  does not need a free turn about every axis. Formalize that argument. It
  discharges the assumption that every rotation about a chosen axis is
  allowed, including when the bit is one half of a pair.
- [ ] From S1, the reversible changes satisfy `U(s + t) = U(s) U(t)`, the
  hypothesis of `Continuity.schrodinger_from_continuity`. Those changes are
  unitary, by `Qubit.U_unitary` for one bit, and that is the hypothesis of
  `Continuity.schrodinger_for_matrices`. From `Universal.generated_iff`, the
  exponentials of the generated trace-zero anti-Hermitian `4×4` matrices are
  every special unitary `4×4` matrix.
- [ ] `quantum-theory`. The five axioms leave only quantum theory for any number
  of levels and for pairs. States are density matrices, reversible changes are
  unitary, and the odds are the trace rule. This is the Hardy and
  Masanes-Müller theorem, and almost every later box passes through it.
- [ ] Position and momentum are built as a pair with `xp - px = iℏ`, so the
  uncertainty relation is not an extra input.
- [ ] A slow particle in space has Hamiltonian `p² / 2m`. An electron bound by
  `QEDCoulomb.coulomb_force` has energies proportional to `-1/n²`. Those are
  the levels of hydrogen, that operator plus the Coulomb potential. The
  exclusion principle, already checked for spin 1/2 and still open for every
  spin, puts at most two electrons in each level. That is why atoms have shells.
  The periodic table, bonds, and reactions stay off the list.
- [ ] `given-linear`. From S1, a change of frame is an affine map of position and
  time: no place and no moment is special. `Relativity.one_parameter_family`
  already turns a straight-line map into the one constant `K`. Extend that
  family from one dimension of space to three. The map keeps the direction of
  one axis. `Relativity` already turns a positive `K` into one top speed shared
  by every observer. S2 is what forces `K > 0`. That top speed is checked once
  this map is in place.
- [ ] `Spin.little_group_massless` and `Spin.translations_act_trivially`
  describe the changes of frame that keep a light ray's momentum, and they
  force the shifts to act as zero. Build the massless particle those rules
  describe: two states of helicity. For spin 2 those two states are the
  graviton. A massive spin-2 particle would have five states.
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
  ratio is g = 2.
- [ ] Prove the one-loop excess `α/2π` over g = 2. Then move the `g-two` box
  from cited to checked.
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
  regions that no signal can connect.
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
- [ ] `given-two-derivatives`. The equations of light and of gravity are linear
  in the field and have exactly two derivatives. Derive that restriction, or
  show that terms with more derivatives are forced to vanish at the energies
  where the axioms apply. `Scales.suppression_identity` makes each extra pair
  of derivatives smaller by `(ℓ_P / r)²`, so the two-derivative classification
  is the equation at those energies. If neither closes, the two-derivative
  restriction is an axiom.
- [ ] `Forces.charges_form_lie_algebra` assumes that the commutator of two charge
  matrices is a sum of those matrices. Prove that assumption from the soft
  factor for two spin-1 carriers at once, the same demand as
  `Forces.charge_conservation`. The sign change of `f` and the Jacobi identity
  are already proved from the assumption.
- [ ] `Forces.spin_one_and_two_opposite` gives the static spin-1 exchange and
  the static spin-2 exchange opposite signs. Prove that the negative sign is
  an attraction and the positive sign is a repulsion. S3 makes the spin-2
  sign an attraction, so like charges repel.
- [ ] A freely falling lab sees the flat-space laws. Written so that they hold in
  every coordinate system, those laws are the laws in curved spacetime.
  `maxwell-curved` makes this step in words. Prove it. The tensor items then
  carry an identity from one chart to every chart on a patch.
- [ ] `Maxwell.fieldStrength` and `Maxwell.current` are tensors. If the equation
  holds in one coordinate system on a patch, it holds in every coordinate
  system on that patch. When the connection vanishes and the metric is
  Minkowski, `Maxwell.current` reduces to the divergence in
  `Forces.maxwell_unique`. The flat case is already checked for one plane wave.
- [ ] The connection, the Riemann tensor and Einstein's tensor in `Curvature`
  are tensors. If an identity among them holds in one coordinate system on a
  patch, it holds in every coordinate system on that patch.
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
- [ ] A closed trapped surface, together with the null energy condition, forces
  a light ray to end after a finite parameter. This is Penrose's theorem.
  Schwarzschild's horizon is the example on the `black-hole-radius` line. The
  quantum theory of the region where the ray ends stays the Bonus item on the
  Planck length, the interior, and the beginning.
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
  of the near-horizon acceleration. That match is checked for Schwarzschild.
  Apply it to the surface gravity `BTZ` already computes. The entropy is
  `Scales.quarter_is_forced` on that horizon, the circumference divided by
  `4G`. Cardy's leading count and the vacuum energy `-1/(8G)` are the two
  items above.
- [ ] `given-entropy-flow`. Along each light ray, matter has a differentiable
  entropy flux. Its derivative is bounded by the null energy density times
  `2π/ℏ`. That bound is `dE = T dS` at the Unruh temperature. The flux starts
  no larger than the rate of area loss. That initial bound is H on a patch,
  so it waits on the area-bound item in Bonus.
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
- [ ] An expanding universe, with scale factor `a(t)` and `ä > 0`, has an
  observer horizon of finite area. The acceleration `ä > 0` is the case of
  the Friedmann equation.
- [ ] `Charges.family` builds one family as three colours, a left-handed weak
  pair of quarks and one of leptons, and right-handed singles, with no
  right-handed neutrino. The W turns an up quark into a down quark and a
  neutrino into an electron, so `down = up - 1` and `neutrino = electron + 1`.
  `charges_forced` and `hypercharges_forced` take this shape as given. Derive
  the shape. If the proof will not close, it is the axiom that names the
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

## Bonus

These have no proof in the literature yet. They come after every published
result on this list is formalized. Easiest first. An assumption the
literature treats as an input stays above, and becomes an axiom if its proof
will not close.

- [ ] A measurement is a partition of the pure states into outcomes. The chance
  that a measurement along a surface point says yes is `Qubit.born_rule`, the
  trace `(1 + r · n) / 2`. `Ball.born_rule_on_the_ball` is the same rule on
  the ball, and `Capacity.probabilities_sum_to_one` says the chances of one
  measurement add to 1. The state after the outcome is the pure state of the
  outcome. That update is the rule Part one left out. Prove it is the only
  update compatible with A2 and A5. A process counts as a measurement when
  the interaction writes the outcome into a record and the reduced state is
  diagonal in that basis. That is the decoherence on the map: a large object
  is then not seen in two places at once. The diagonal record still lists
  every outcome. Prove from A2 and A5 which one occurs. If the update will
  not follow, it is the axiom. If the selection of one outcome will not
  follow, that selection is the axiom.
- [ ] From `Holography.covariant_entropy_bound_for_bundle` and from
  `S ≤ k log W`, the inequality in the Shannon item, the number of mutually
  distinguishable levels inside a closed surface is at most
  `exp(A / (4 ℓ_P²))`. A horizon that saturates
  the quarter-area law reaches that count. The page marks H as a conjecture.
  Prove this count, so H is not an extra axiom. The initial bound in
  `given-entropy-flow` is this count on a patch, so this proof does not use
  that bound.
- [ ] One boundary theory carries all three of these, with the same central
  charge `c = 3L/(2G)`: the stress tensor of `AdSStress.unique_stress`, the
  value `AdSSymmetry.central_charge`, and the interval entropies of
  `Holography.interval_entropy_limit`. Its Hilbert space is the Fock space of
  that theory. H holds for the bulk regions. For a horizon of that area the
  bulk space and the boundary space are the same space. This is Maldacena's
  conjecture. The AdS₃ length-entropy match in `given-rt` stays above,
  because that calculation is published. The free-scalar dictionary and the
  smearing of a bulk field are the items in Still to prove.
- [ ] The finite-area observer horizon is the expanding-universe item in Still
  to prove. The number of levels on that horizon is the bound H for that
  area. Give the
  theory that lives on the horizon. It has no boundary at infinity of the
  anti-de Sitter kind. No such theory is known.
- [ ] Derive the number of dimensions: three of space and one of time. The
  ledger lists this count as put in by hand. If it will not follow from the
  axioms, it is the axiom that names the dimension.
- [ ] `given-cast`. Derive which particles exist: light, eight gluons, the W
  and Z, three families of quarks and leptons, and the Higgs. Derive the
  measured numbers in the formula, apart from `Λ`, which is the later item.
  The shape of one family is the item in Still to prove. This line is why
  that cast is the one in our world. If it will not follow from the axioms,
  it becomes the axiom that names the particles and the numbers.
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
  `SpinStatistics.causality_forces_statistics_and_antimatter` gives every
  charged particle a partner of equal mass and opposite charge, and the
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
- [ ] What the theory does at the Planck length, inside a black hole, and at
  the start of the universe. The length is already
  `Scales.planck_length_exponents`. `Edge.smallest_length` says a probe of
  detail finer than `√(2 G ℏ / c³)` makes a black hole, and
  `Scales.suppression_identity` makes every higher term in the formula as
  large as the terms kept. State the theory that replaces the formula at
  that length, and prove it gives the formula back at distances large
  compared with `Scales.planck_length_value`. The space of a region is the
  finite-dimensional space in the area-bound item above, of dimension at
  most `exp(A / (4 ℓ_P²))`. Name that space, and the rule by which a state
  in it changes with time. It is not a copy of a field at every point.
  `Edge.volume_count_over_area_bound` makes a count of one cell per Planck
  volume larger than the area bound, so the shorter modes are absent from
  that space. Nobody yet knows the statement that replaces S2, nor a theory
  in which the order of events is uncertain and that still gives the formula
  at long distance. State both. A black hole radiates at
  `Unruh.hawking_temperature`. Exact thermality would take a pure state to a
  mixed state, and A4 says a change can be undone, so the final state has to
  be pure. Prove the entropy of the radiation comes back down. The rise and
  fall in anti-de Sitter space is the item in Still to prove. This line is
  the `information-paradox` box for a universe with no anti-de Sitter boundary.
  The theory on the cosmological horizon is the expanding-universe item in
  this section. The flat-space derivation of Einstein's equation stops where
  the curvature is too violent for that starting point, which includes the
  beginning. Penrose's theorem, that a trapped surface ends a light ray, is
  the item in Still to prove. Give the state in that same finite space, and the rule that
  takes it to the later universe with scale factor `a(t)`. That state is
  special enough that the entropy then increases on the way. That is the
  arrow of time.
