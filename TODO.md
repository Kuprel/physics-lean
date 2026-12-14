# Lean proof checklist

Updated 2026-12-14 UTC. Work sequentially. Prioritize holography and AdS/CFT,
connect them to QFT and QED through actual theorems, and update this file and
the local proof map at each milestone. Claude handles publication of the map.
Do not touch `fermat-abc/` or `hello-lean/`.

## Resume here

- The last pre-expansion audit covered 32 modules and 1,237 theorems.
  Local root and source viewer now list 48 proof modules. The map source index
  counts 1,726 theorems and lemmas. 115 boxes, 72 checked, no layout or name errors.
  These counts precede the new whole-project audit.
- The new Lean sources in `lean/FromAxioms/` are the working copies, including
  files still untracked in git. Do not replace them with the older drafts.
- `AdSKilling` builds. Next prove two intervals, the pairing switch, mutual
  information and three-region monogamy. Then finish `QEDMagnetic`.
  Recheck the build and audit before reporting completion.
- No new axioms, skipped proofs or unchecked computational shortcuts. Physical inputs
  belong in theorem hypotheses and amber boxes. Keep Lean lines at most 100 characters
  and avoid long dashes.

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
- [ ] RESUME in `Holography.lean`. Two intervals, the switch of minimizing
  pairings and mutual information. Prove three-region monogamy with all five
  noncrossing pairings. Then finish the magnetic proof.
- [ ] Connect the field and current modules to the AdS theorems via shared solutions.
- [ ] Keep the full quantum gravity conjecture and holography for our universe
  visibly open. The classical reconstruction is a precise restricted result.

## Fields and QED

- [x] `QuantumField.lean` now contains the full assembled lattice, algebraic Fock
  space, mode energies, boson and exterior-algebra fermion, dispersion, limit,
  two-site, ring and source proofs. A compiled module exists. Recheck in the root.
- [x] `QED.lean` covers Clifford equivalence, four components, spin and frame changes.
  `QEDGauge` has gauge covariance, curvature and current conservation.
- [x] `QEDScattering` and `QEDCoulomb` cover tree amplitudes and Ward cancellation,
  propagators, the static kernel, Coulomb law and dimensionless coupling.
- [ ] Finish `QEDMagnetic` after `dirac_square`. Specialize to uniform B and derive
  the relative orbital and spin coefficients for tree-level g = 2.
- [x] Field modules except QEDMagnetic are in the root, map and source viewer.
- [ ] Verify the updated field references and integrated build.
  Update the Schrödinger, uncertainty, smallest length, force sign and area boxes.
  Distinguish algebraic free fields and tree amplitudes from a continuum interacting QFT.

## Verification and handoff

1. From `lean/` run `lake build` then `lake env lean Audit.lean`. Require no project
   axioms or dependencies beyond propext, Classical.choice and Quot.sound.
   Check warnings, line lengths and placeholders.
2. Add imports and rows to `lean/FromAxioms.lean`, source entries to
   `tools/mksources.py`, exact references and hypotheses to `map/data-*.js`.
   Run `python3 map/tools/leanindex.py` then `node map/tools/check.js` from the root.
   The header count now comes from `formal.js`. Improve dependency detection using
   elaborated Lean constants in place of text matching.
3. Update `tools/checked.html` and the short explanatory sections in `index.html`.
   Run `python3 tools/mksources.py` then
   `python3 tools/insert_checked.py THEOREMS FILES LINES` with the printed counts.
   Render both local pages and check links, search and layout.
4. The repository is public. GitHub Pages serves this site from `main`.
   The proof map is https://kuprel.github.io/physics-lean/map/ and the essay
   is https://kuprel.github.io/physics-lean/ . Update the map at each milestone
   and push `main` so the page stays current.
