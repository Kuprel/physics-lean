# Lean proof checklist

Updated 2026-12-13 UTC. Work sequentially. Prioritize holography and AdS/CFT,
connect them to QFT and QED through actual theorems, and update this file and
the local proof map at each milestone. Push `main` after every major theorem.
Do not touch `fermat-abc/` or `hello-lean/`.

## Resume here

- The root imports 48 modules. `QEDMagnetic.lean` is written and is not
  imported. The map index counts 1,748 theorems and lemmas. 115 boxes: 72
  checked, 8 cited, 13 assumed, 11 open, 11 axioms. `check.js` reports no
  problems. The imported sources contain no `sorry`. The `lake` audit has not
  been rerun, and the essay's checked section still says 1,237 theorems and
  32 files.
- The essay is titled "All of physics from simple axioms" and states the
  mission. The side panel lists `pairing_switch`, `mutual_information`,
  `monogamy_products` and `three_region_monogamy`. Do not replace the working
  copies in `lean/FromAxioms/` with the older drafts.
- RESUME with the regulated lengths. Then the wave packet and the one-particle
  join, then the uniform field and the one-loop excess in `QEDMagnetic`.
  Then prove H, the AdS holographic theory, holography for a universe like
  ours, and what the levels behind a horizon are. Then the cited boxes.
  Then the assumed boxes, making one an axiom only when its proof will not
  close. Recheck the build and audit before reporting completion.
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
- [ ] RESUME in `Holography.lean`. Prove the same switch, mutual information and
  three-region monogamy for the regulated lengths. The geometric entropy is
  `surfaceLength`, a different function of the width from `κ log((v - u) / ε)`.
- [ ] Specialize Maxwell to the Poincaré metric in `AntiDeSitter`: the
  source-free equation, charge conservation and the field stress, using that
  metric's Levi-Civita connection.
- [x] The side panel lists `pairing_switch`, `mutual_information`,
  `monogamy_products` and `three_region_monogamy` under the interval box.
- [ ] Prove the holographic bound H from the light-sheet bound and the quarter-area
  law. The number of levels inside a closed surface is at most `exp(A / (4 ℓ_P²))`,
  and a horizon reaches that count. Discharge the entropy-to-counting step in the
  proof. H is not an extra axiom.
- [ ] Prove the AdS holographic theory. Build the boundary quantum system from the
  field modules. The bulk theory has the reconstruction already proved as its
  classical limit. Show that the two theories have the same entropies, charges
  and spectra, and that H holds for the bulk regions.
- [ ] Prove holography for a universe like ours. An expanding universe has an
  observer horizon, and that horizon is one finite quantum system whose bit count
  is fixed by its area. Give the holographic description without a boundary at
  infinity.
- [ ] Prove what the levels behind a horizon are and how they change in time. The
  same proof names what replaces the point-by-point fields of Step 8 once
  information grows with area.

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
- [ ] Extend `slow_quantum_obeys_schrodinger` from one plane wave to a finite sum.
  The map still says that a general wave is a sum of plane waves and that this
  step is made in words.
- [ ] Join the lattice field to the classical equations. The one-particle states
  of the lattice boson obey the Klein-Gordon equation already tied to `Wigner`.
  The one-particle states of the exterior-algebra fermion obey the free Dirac
  equation in `QED`. The tree rules are the `given-vertex` assumption below.
- [ ] Finish `QEDMagnetic`. For a uniform field along z in the symmetric gauge,
  the linear term is the orbital generator plus twice the spin generator, the
  quadratic term stays, and the tree-level ratio is g = 2. Then prove the
  one-loop excess α/2π. Move the `g-two` box from cited to checked.
- [ ] Import `QEDMagnetic` in `FromAxioms.lean`. The `g-two` box moves when the
  uniform-field proof and the one-loop excess are both checked.
- [x] Field modules except QEDMagnetic are in the root, map and source viewer.
- [ ] Verify the updated field references and integrated build.
  Update the Schrödinger, uncertainty, smallest length, force sign and area boxes.
  Distinguish algebraic free fields and tree amplitudes from a continuum interacting QFT.

## Cited boxes

Each of these is a published theorem the map still cites. Prove it and move
the box from cited to checked. `g-two` is the item under Fields and QED.

- [ ] `quantum-theory`. The five axioms leave only quantum theory for any number
  of levels and for pairs. States are density matrices, reversible changes are
  unitary, and the odds are the trace rule. This is the Hardy and
  Masanes-Müller theorem, and almost every later box passes through it.
- [ ] `all-particles`. Every elementary system is one of the families already
  built, labelled by a mass and a spin or a helicity. Include the integral
  over the mass shell and the half-integer spin. This is the second half of
  Wigner's theorem.
- [ ] `every-spin`. For every finite spin, and for fields that interact, a whole
  spin commutes and a half-whole spin anticommutes. Spin 0, spin 1/2 and the
  parity of the spin-1 sum are already proved.
- [ ] `anomalies`. A chiral gauge theory is consistent only when the four sums
  over the charges vanish. `Charges` still takes those sums as hypotheses.
  Discharge them. This is the Adler-Bell-Jackiw theorem.
- [ ] `einstein`. Iterating the weak-field equation on its own energy produces
  Einstein's full equation, and that equation is the only one with two
  derivatives that conserves energy and momentum. Conservation of Einstein's
  tensor, and the match at first order, are already proved.
- [ ] `black-hole-radius`. Einstein's equation has the Schwarzschild solution: a
  mass `M` is wrapped in a horizon of radius `2GM/c²`, and nothing inside can
  signal out.
- [ ] `formula`. The most general low-energy formula built from the cast, obeying
  the rules already proved and keeping the terms with the fewest derivatives,
  is the five-part formula on the box: gravity, forces, matter, the Higgs
  field and the masses.

## Assumed boxes

Prove each assumption from the axioms. Work through the real argument before
deciding it will not close. If it will not, state it as an axiom and change
the box from assumed to axiom.

- [ ] `given-compact`. From the requirement that states stay states, the
  reversible changes of a bit form a closed and bounded family. The page
  argues boundedness. Closure is still a choice of setting.
- [ ] `given-turns`. Every rotation of a bit about a chosen axis is an allowed
  change, including when the bit is one half of a pair. Step 2 only gives
  enough rotations to move any pure state to any other. The published proof
  uses that weaker fact.
- [ ] `given-linear`. A change of observer is a straight-line map of position
  and time, in three dimensions of space, and it keeps the direction of one
  axis. Straightness is the standard reading of S1. Neither that reading nor
  the step from one dimension of space to three is formalized.
- [ ] `given-field`. A free field is a sum over the states of its particle and
  its antiparticle. The two-point combination sums over spin at each momentum,
  the antiparticle sum matches the particle sum at reversed momentum up to one
  sign, and the combination is nonzero at spacelike separation.
- [ ] `given-vertex`. A carrier attaches to one line of a collision at a single
  vertex, and the particle travels with the propagator `1/(p² + m²)`. Derive
  both from the field already built.
- [ ] `given-cast`. Derive which particles exist: light, eight gluons, the W and
  Z, three families of quarks and leptons, and the Higgs. This is the open
  question of the cast. If it will not follow from the axioms, it becomes the
  axiom that names the particles.
- [ ] `given-two-derivatives`. The equations of light and of gravity are linear
  in the field and have exactly two derivatives. Derive that restriction, or
  show that terms with more derivatives are forced to vanish at the energies
  where the axioms apply. If neither closes, the two-derivative restriction
  is an axiom.
- [ ] `given-horizon-fields`. The vacuum two-point function is
  `1/(4π² × interval)`. A state at temperature `T` repeats in imaginary time
  with period `ℏ/(k_B T)`. A fixed counting rule turns a mixing of wave modes
  into a number of particles.
- [ ] `given-rays`. Neighboring light rays obey geodesic deviation, `J'' = -KJ`,
  in a frame moving with the rays. The trace of that law is already identified
  with the Ricci tensor.
- [ ] `given-entropy-flow`. Along each light ray, matter has a differentiable
  entropy flux that starts no larger than the rate of area loss, and whose
  derivative is bounded by the null energy density times `2π/ℏ`.
- [ ] `given-slab`. Two opposite light sheets through one slab use equal initial
  area units and zero initial expansion, measure the same total entropy, and
  have matching focusing budgets. With no shear and nonnegative null energy
  the budget is the energy density.
- [ ] `given-rt`. On a static slice in three bulk dimensions, the least length of
  an admissible curve divided by `4G` is the boundary entanglement entropy.
  This is the identification the AdS holographic theory has to discharge.
- [ ] `given-cardy`. The horizon temperature is `κ/(2π)` and its entropy is the
  circumference divided by `4G`. Cardy's leading count uses `c = 3L/(2G)`.
  Thermal AdS has vacuum energy `-1/(8G)`.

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
