# TODO: continue after the usage reset

Written 2026-12-13, when work stopped at the usage limit.

## Done and verified

- Lean project `lean/`: 32 files, 1,237 theorems. `lake build` passes, `lake env lean Audit.lean`
  reports no project axioms and nothing skipped. Includes `Maxwell.lean` (Maxwell's equations in
  curved spacetime, and the Lorentz force from Einstein's equation).
- Proof map and main page are published with the Maxwell results.
- Git: the verified files are pushed to the private repo `kuprel/physics-lean`, branch `main`.

## In progress, not verified (the three requests: QFT, QED, holography)

Nothing in this section compiles yet. None of it is in the build, the audit or the repo.

1. `lean/FromAxioms/QuantumField.lean`: 669 lines, 33 theorems, no `sorry`, 5 errors.
   See them with `cd lean && lake env lean FromAxioms/QuantumField.lean`.
   Small scratch pieces: `lean/drafts/qft/`.
2. QED: no file in the library yet. Partial pieces: `lean/drafts/qed/A.lean`, `B.lean`.
   Target file: `lean/FromAxioms/QED.lean`.
3. Holography: no file in the library yet. Partial pieces: `lean/drafts/holo/p1.lean` to `p7.lean`.
   Target file: `lean/FromAxioms/Holography.lean`.

### What each file should prove

- **QuantumField**: canonical pairs give the Klein-Gordon equation on a lattice; normal modes and
  `H = Σ ω (a†a + 1/2)`; quanta are particles (ladder, bosons); a Fock model on polynomials;
  the relation `ω² = m² + k²` in the fine-grid limit and the slow limit, which gives the free
  Schrödinger wave equation; Fermi modes and exclusion; static sources and the exchange force.
- **QED**: Dirac's equation is forced (Clifford rule iff mass shell); four components are two plus
  two; spin one half carries the changes of frame, a full turn is minus one; the gauge principle
  and `[D, D] = -ieF`; g = 2; the current is conserved; the Ward identity for Compton scattering
  at tree level; the photon propagator and Coulomb's law; the fine-structure constant.
- **Holography**: the covariant entropy bound from focusing, Einstein's equation and two
  conditions on matter; Bekenstein's bound and black holes; anti-de Sitter space in three
  dimensions solves Einstein's equation with `Λ = -1/L²`; the shortest curve for an interval,
  its length, and strong subadditivity; as a stretch, BTZ and Cardy's formula.

Rule from the user: keep the axioms minimal. No new axioms. An input that cannot be derived is an
explicit hypothesis in Lean and an amber "assumed" box on the map, and those are kept few.

## Steps for each Lean file once it compiles

1. Add `import FromAxioms.<Name>` and a table row to `lean/FromAxioms.lean`.
2. `cd lean && lake build`, then `lake env lean Audit.lean`. Scan for `sorry`, long dashes and
   lines over 100 characters.
3. Proof map (`map/`): the boxes for these topics are in `data-4.js` and are shown as
   "cited, not checked here". For each finished proof, change the box to `k: 'pr'`, add its
   `lean: [...]` names, and rewrite its text to say exactly what Lean proves and what is taken as
   given. Then `python3 tools/leanindex.py && node tools/check.js`, update the counts in
   `LEAN_NOTE` in `app.js`, render once, and publish (the artifact is public).
4. Main page: add rows to `tools/checked.html` (Steps 8 and 9, and the edge), add the file to
   `ORDER` in `tools/mksources.py`, run `python3 tools/mksources.py` and
   `python3 tools/insert_checked.py THEOREMS FILES LINES`, render, publish (public).
5. Update older boxes that these proofs change: the Schrödinger box (the free wave equation),
   the uncertainty and smallest-length boxes (a canonical pair is now built), the push-pull box
   (the sign of a spin-0 exchange), the quarter-area box (Bekenstein's bound).
6. Commit and push to `kuprel/physics-lean`.

## First after the reset: go further with holography and anti-de Sitter space

The user asked for this on 2026-12-13 ("try to go further with holographic and AdS").
Finish `Holography.lean` as listed above, then, in rough order of cost:

- Anti-de Sitter space in any dimension: `Ric = -((n-1)/L²) g`, constant curvature.
- A scalar field in anti-de Sitter space: near the boundary it falls off as `z^Δ` with
  `Δ(Δ - d) = m² L²`, and `Δ` is real exactly when `m² L² ≥ -d²/4` (Breitenlohner and Freedman).
- The symmetries of anti-de Sitter space are the conformal symmetries of its boundary
  (Killing vectors of AdS₃ form two copies of sl(2)).
- The BTZ black hole as an exact solution, and its entropy against Cardy's formula.
- Two intervals: the switch between the two smallest surfaces, mutual information is never
  negative, and monogamy of mutual information.
- The covariant entropy bound for a whole sheet of light (a measure of rays, not one ray),
  and Bekenstein's bound as a corollary.
- Thermal anti-de Sitter space against the black hole (Hawking and Page).

Each of these is a known result. On the map they become checked boxes under the holography
boxes. The open boxes "A holographic theory of gravity" and "Holography for a universe like
ours" stay open.

## Also planned

- Short sections of plain prose on the main page for fields, QED and the holographic bound.
- Do not touch `fermat-abc/` or `hello-lean/`.
