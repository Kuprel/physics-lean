# Lean proof checklist

Updated 2026-12-13 UTC. Proved items are above. Unproved items are at the
bottom, easiest first. Prioritize holography and AdS/CFT, connect them to QFT
and QED through actual theorems, and update this file and the local proof map
at each milestone. Push `main` after every major theorem. Do not touch
`fermat-abc/` or `hello-lean/`.

## Resume here

- The root imports 48 modules. `QEDMagnetic.lean` is written and is not
  imported. The map index counts 1,761 theorems and lemmas. 115 boxes: 72
  checked, 8 cited, 13 assumed, 11 open, 11 axioms. `check.js` reports no
  problems. The imported sources contain no `sorry`. The `lake` audit has not
  been rerun, and the essay's checked section still says 1,237 theorems and
  32 files.
- The essay is titled "All of physics from simple axioms" and states the
  mission. The side panel lists `pairing_switch_reg`, `mutual_information_reg`,
  `monogamy_products_reg` and `three_region_monogamy_reg` as the latest proofs.
  Do not replace the working
  copies in `lean/FromAxioms/` with the older drafts.
- RESUME with the import of `QEDMagnetic`, then the finite sum of slow plane
  waves. Continue down the unproved list. Recheck the build and audit before
  reporting completion. The five ledger items are bonus, and only after
  everything else is proved.
- No skipped proofs or unchecked computational shortcuts. Try to prove every
  assumption from the axioms. Only when that proof will not close, make the
  statement an axiom. Keep Lean lines at most 100 characters and avoid long dashes.

## Holography and anti-de Sitter space

- [x] `Holography` propagates the entropy inequality by focusing and treats black
  hole saturation, the shortest semicircle, regulated length, the interval limit
  and strong subadditivity. The entropy identification is an explicit input.
- [x] `LightSheets` derives the screen contraction and integrates the area loss over a
  measure of rays. `Bekenstein` proves the paired-sheet width bound with the
  focusing budget, and identifies its shear-free special case.
- [x] `AntiDeSitter` computes the connection, curvature, Ricci and vacuum Einstein
  equation in arbitrary dimension on the smooth Poincaré patch.
- [x] `AdSScalar` contracts the Hessian, proves the mass-dimension relation,
  classifies radial solutions including the threshold logarithm, and proves the
  Breitenlohner-Freedman criterion for real radial exponents.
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
- [x] `pairing_switch`, `mutual_information` and `monogamy_products` are proved
  for `κ log((v - u) / ε)`. `monogamy_products` is the product inequality for
  all five noncrossing pairings.
- [x] `three_region_monogamy` carries `monogamy_products` through the logarithms.
  The proof has no `sorry`.
- [x] `pairing_switch_reg`, `mutual_information_reg`, `monogamy_products_reg`
  and `three_region_monogamy_reg` prove the same three facts for the regulated
  arc length `surfaceLength`. The comparison uses `regFactor`, not the raw width.
- [x] The side panel lists `pairing_switch`, `mutual_information`,
  `monogamy_products`, `three_region_monogamy` and the four regulated theorems
  under the interval box.

## Fields and QED

- [x] `QuantumField.lean` now contains the full assembled lattice, algebraic Fock
  space, mode energies, boson and exterior-algebra fermion, dispersion, limit,
  two-site, ring and source proofs. A compiled module exists. Recheck in the root.
- [x] `QED.lean` covers Clifford equivalence, four components, spin and frame changes.
  `QEDGauge` has gauge covariance, curvature and current conservation.
- [x] `QEDScattering` and `QEDCoulomb` cover tree amplitudes and Ward cancellation,
  propagators, the static kernel, Coulomb law and dimensionless coupling.
- [x] `dirac_square` expands the square of the covariant Dirac operator into the
  wave operator and the six field-tensor terms.
- [x] Field modules except QEDMagnetic are in the root, map and source viewer.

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

## Still to prove

Easiest first. For an assumption, try to prove it from the axioms. If that
proof will not close, state it as an axiom and change the box. For a cited
box, prove it and move the box to checked.

- [ ] Import `QEDMagnetic` in `FromAxioms.lean`. The `g-two` box stays cited
  until the uniform-field proof and the one-loop excess are both checked.
- [ ] Extend `slow_quantum_obeys_schrodinger` from one plane wave to a finite
  sum. The map still says that a general wave is a sum of plane waves and
  that this step is made in words.
- [ ] `QuantumField.quanta_are_bosons` and `QuantumField.fermi_exchange` are the
  two cases of `Exchange.exchange_sign`. The boson exchange gives `+1` and the
  fermion exchange gives `-1`.
- [ ] The entropy of a state is the Shannon entropy of its odds. A system with
  `W` equally likely levels has entropy `k log W`.
- [ ] Temperature is defined by `1/T = dS/dE`. A small change of energy at that
  temperature obeys `dE = T dS`. The black-hole first law in `Scales` is the
  special case already proved.
- [ ] `given-turns`. Every rotation of a bit about a chosen axis is an allowed
  change, including when the bit is one half of a pair. Step 2 only gives
  enough rotations to move any pure state to any other. The published proof
  uses that weaker fact.
- [ ] `given-compact`. From the requirement that states stay states, the
  reversible changes of a bit form a closed and bounded family. The page
  argues boundedness. Closure is still a choice of setting.
- [ ] `Forces.charges_form_lie_algebra` assumes that the commutator of two charge
  matrices is a sum of those matrices. Prove that assumption from the soft
  factor for two spin-1 carriers at once, the same demand as
  `Forces.charge_conservation`. The sign change of `f` and the Jacobi identity
  are already proved from the assumption.
- [ ] Let `S` be the Shannon entropy of a list of odds. A permutation of the
  outcomes leaves `S` fixed. Replacing the list by its sums over blocks does
  not decrease `S`. For a density matrix, the same two facts hold with
  `S = -tr(ρ log ρ)` and a unitary change.
- [ ] From `Holography.covariant_entropy_bound_for_bundle` and from `S ≤ k log W`,
  the number of mutually distinguishable levels inside a closed surface is at
  most `exp(A / (4 ℓ_P²))`. A horizon that saturates the quarter-area law
  reaches that count. H is not an extra axiom.
- [ ] Finish the uniform-field part of `QEDMagnetic`. For a uniform field along
  z in the symmetric gauge, the linear term is the orbital generator plus
  twice the spin generator, the quadratic term stays, and the tree-level
  ratio is g = 2.
- [ ] Specialize Maxwell to the Poincaré metric in `AntiDeSitter`: the
  source-free equation, charge conservation and the field stress, using that
  metric's Levi-Civita connection.
- [ ] One theorem: the hypotheses of
  `Raychaudhuri.clausius_on_every_light_ray_gives_einstein` imply the
  conclusion of `Curvature.einstein_equation_with_cosmological_constant`.
  The light-ray match and the step that makes the multiple a constant are
  proved apart.
- [ ] From S1, the reversible changes satisfy `U(s + t) = U(s) U(t)`, the
  hypothesis of `Continuity.schrodinger_from_continuity`. Those changes are
  unitary, by `Qubit.U_unitary` for one bit, and that is the hypothesis of
  `Continuity.schrodinger_for_matrices`. From `Universal.generated_iff`, the
  exponentials of the generated trace-zero anti-Hermitian `4×4` matrices are
  every special unitary `4×4` matrix.
- [ ] `given-rays`. Neighboring light rays obey geodesic deviation, `J'' = -KJ`,
  in a frame moving with the rays. The trace of that law is already identified
  with the Ricci tensor.
- [ ] `given-cardy`. The horizon temperature is `κ/(2π)` and its entropy is the
  circumference divided by `4G`. Cardy's leading count uses `c = 3L/(2G)`.
  Thermal AdS has vacuum energy `-1/(8G)`.
- [ ] `black-hole-radius`. Einstein's equation has the Schwarzschild solution: a
  mass `M` is wrapped in a horizon of radius `2GM/c²`, and nothing inside can
  signal out.
- [ ] A one-particle state of `QuantumField.lattice_fock_model` satisfies
  `QuantumField.lattice_klein_gordon`. A one-particle state of the exterior
  algebra satisfies the free Dirac equation whose square is
  `QED.dirac_square_iff_clifford`, with the mass on the mass shell. The tree
  rules remain the `given-vertex` item.
- [ ] `given-linear`. A change of observer is a straight-line map of position
  and time, in three dimensions of space, and it keeps the direction of one
  axis. Straightness is the standard reading of S1. Neither that reading nor
  the step from one dimension of space to three is formalized.
- [ ] `Maxwell.fieldStrength` and `Maxwell.current` are tensors. If the equation
  holds in one coordinate system on a patch, it holds in every coordinate
  system on that patch. When the connection vanishes and the metric is
  Minkowski, `Maxwell.current` reduces to the divergence in
  `Forces.maxwell_unique`. The flat case is already checked for one plane wave.
- [ ] `given-entropy-flow`. Along each light ray, matter has a differentiable
  entropy flux that starts no larger than the rate of area loss, and whose
  derivative is bounded by the null energy density times `2π/ℏ`.
- [ ] `given-slab`. Two opposite light sheets through one slab use equal initial
  area units and zero initial expansion, measure the same total entropy, and
  have matching focusing budgets. With no shear and nonnegative null energy
  the budget is the energy density.
- [ ] Position and momentum are built as a pair with `xp - px = iℏ`, so the
  uncertainty relation is not an extra input.
- [ ] `given-horizon-fields`. The vacuum two-point function is
  `1/(4π² × interval)`. A state at temperature `T` repeats in imaginary time
  with period `ℏ/(k_B T)`. A fixed counting rule turns a mixing of wave modes
  into a number of particles.
- [ ] `every-spin`. For every finite spin, and for fields that interact, a whole
  spin commutes and a half-whole spin anticommutes. Spin 0, spin 1/2 and the
  parity of the spin-1 sum are already proved.
- [ ] `einstein`. Iterating the weak-field equation on its own energy produces
  Einstein's full equation, and that equation is the only one with two
  derivatives that conserves energy and momentum. Conservation of Einstein's
  tensor, and the match at first order, are already proved.
- [ ] `given-rt`. On a static slice in three bulk dimensions, the least length
  of an admissible curve divided by `4G` is the boundary entanglement entropy.
  This is the identification the AdS holographic theory has to discharge.
- [ ] `anomalies`. A chiral gauge theory is consistent only when the four sums
  over the charges vanish. `Charges` still takes those sums as hypotheses.
  Discharge them. This is the Adler-Bell-Jackiw theorem.
- [ ] `all-particles`. Every elementary system is one of the families already
  built, labelled by a mass and a spin or a helicity. Include the integral
  over the mass shell and the half-integer spin. This is the second half of
  Wigner's theorem.
- [ ] Prove the one-loop excess `α/2π` over g = 2. Then move the `g-two` box
  from cited to checked.
- [ ] `given-field`. A free field is a sum over the states of its particle and
  its antiparticle. The two-point combination sums over spin at each momentum,
  the antiparticle sum matches the particle sum at reversed momentum up to one
  sign, and the combination is nonzero at spacelike separation.
- [ ] `given-vertex`. A carrier attaches to one line of a collision at a single
  vertex, and the particle travels with the propagator `1/(p² + m²)`. Derive
  both from the field already built.
- [ ] `given-two-derivatives`. The equations of light and of gravity are linear
  in the field and have exactly two derivatives. Derive that restriction, or
  show that terms with more derivatives are forced to vanish at the energies
  where the axioms apply. If neither closes, the two-derivative restriction
  is an axiom.
- [ ] `formula`. The most general low-energy formula built from the cast, obeying
  the rules already proved and keeping the terms with the fewest derivatives,
  is the five-part formula on the box: gravity, forces, matter, the Higgs
  field and the masses.
- [ ] `quantum-theory`. The five axioms leave only quantum theory for any number
  of levels and for pairs. States are density matrices, reversible changes are
  unitary, and the odds are the trace rule. This is the Hardy and
  Masanes-Müller theorem, and almost every later box passes through it.
- [ ] `given-cast`. Derive which particles exist: light, eight gluons, the W and
  Z, three families of quarks and leptons, and the Higgs. This is the open
  question of the cast. If it will not follow from the axioms, it becomes the
  axiom that names the particles.
- [ ] The Hilbert space of a region is finite-dimensional, of dimension at most
  `exp(A / (4 ℓ_P²))`. It is not a copy of a field at every point. Name that
  space, and the rule by which a state in it changes with time. For a horizon
  of that area it is the same space as the boundary theory below.
- [ ] One boundary theory carries all three of these, with the same central
  charge `c = 3L/(2G)`: the stress tensor of `AdSStress.unique_stress`, the
  value `AdSSymmetry.central_charge`, and the interval entropies of
  `Holography.interval_entropy_limit`. Its Hilbert space is the Fock space of
  that theory. H holds for the bulk regions.
- [ ] An expanding universe, with scale factor `a(t)` and `ä > 0`, has an
  observer horizon of finite area. The number of levels on that horizon is
  the bound H for that area. Give the theory that lives on the horizon. It
  has no boundary at infinity of the anti-de Sitter kind.

## Bonus

These five are what the ledger says the formula does not contain. They come
after every other item on this list is proved. Easiest first.

- [ ] A measurement is a partition of the pure states into outcomes. The odds of
  an outcome are `Qubit.born_rule`, and the state after that outcome is the
  pure state of the outcome. Prove this is the only rule compatible with A2
  and A5. If the proof will not close, this rule is the axiom.
- [ ] Dark matter. Astronomers find about five times more matter than the cast
  supplies. Derive that matter. If the proof will not close, name the extra
  matter in the cast.
- [ ] Why there is more matter than antimatter. Derive the surplus from the
  axioms and the cast.
- [ ] The size of the cosmological constant. The formula allows `Λ` and does not
  fix it. Estimates of the energy of empty space overshoot the measured value
  by 55 to 120 powers of ten. Prove the measured size.
- [ ] The Planck length, the inside of a black hole, and the beginning of the
  universe. This is the proof of H together with the account of the levels
  behind a horizon: what replaces the formula there, and what the universe
  does at its start.
