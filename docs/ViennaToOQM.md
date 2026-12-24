# Vienna number to OQM ID

The 29 problems still open on the [IQOQI Vienna list](https://oqp.iqoqi.oeaw.ac.at), matched to the
[Open Quantum Problems catalogue](https://github.com/jpbruneton/open_quantum_problems) (OQM) as of
22 December 2026. The Lean statements are in [ViennaTargets.lean](../lean/math/ViennaTargets.lean).

"Cited" means that the OQM entry itself names the Vienna problem. "By subject" is our own match.

## Answered with a proof in Lean

Neither proof is refereed.

- Vienna 12 (OQM N16, cited), Bell violation by the vacuum at long range: yes, if the regions may
  be large. The proof is in [oqm-n16](https://github.com/Kuprel/oqm-n16).
- Vienna 47 (OQM E18, cited), bound information: it exists, as
  [Pauwels, Gisin and Renner](https://arxiv.org/abs/2607.25838) found first. The Lean proof is in
  [oqm-e18](https://github.com/Kuprel/oqm-e18).

## Open, most likely to be proved first

The order is a judgment, and the same as in the Lean file. Ranks 9–11 have been tried here, so
they come last; among them N18 is the closest to done.

| Rank | Vienna | OQM ID | Problem | Match | Basis |
|---:|---:|---|---|---|---|
| 1 | 1 | N15 | All the Bell inequalities, beyond a brute-force search | same | cited |
| 2 | 26 | N17 | Bell inequalities holding for all quantum states | part B, two parties | cited |
| 3 | 35 | E14 | Absolutely maximally entangled states | same | cited |
| 4 | 46 | O6 | Cost of Gibbs-preserving maps | related | by subject |
| 5 | 44 | E3 | Complexity of the separability problem | related | by subject |
| 6 | 48 | E22 | Entanglement cost of f-routing | same | cited |
| 7 | 8 | none | Two-qubit formula for the relative entropy of entanglement |  |  |
| 8 | 45 | A19 | Classical verification with one quantum prover | same | by subject |
| 9 | 32 | N18 | Bell inequalities: many questions | item J only, for projective measurements | cited |
| 10 | 15 | E19 | Separability from the spectrum | OQM asks whether absolutely PPT is enough | cited |
| 11 | 13 | N3 | Mutually unbiased bases | N3 is complete sets; N2 is dimension six, claimed solved | by subject |

## Settled or claimed elsewhere, at least in part

Still shown as open on the Vienna list. In order of Vienna number.

| Vienna | OQM ID | Problem | Match | Basis |
|---:|---|---|---|---|
| 2 | E1 | Undistillability implies PPT? | same; a counterexample is claimed ([arXiv:2611.34921](https://arxiv.org/abs/2611.34921)); E2 is the Werner-state case, our U3 | by subject |
| 14 | A32 | Tough error models | OQM asks for the growth, not exact values | cited |
| 16 | A33 | Complexity of product preparations | OQM counts CNOTs, Vienna rotation angles | cited |
| 20 | E6 | Reversible entanglement manipulation | related | cited |
| 23 | N1 | SIC-POVMs and Zauner's conjecture | same as Vienna's first version | by subject |
| 24 | E16 | Secret key from all entangled states | same | cited |
| 25 | E20 | Lockable entanglement measures | same | cited |
| 27 | N14 | The power of CGLMP inequalities | same | cited |
| 29 | E21 | Entanglement of formation of Gaussian states | same | cited |
| 31 | none | Measuring copies one at a time |  |  |
| 34 | N13 | Algebraic nature of quantum nonlocality | OQM has two parties, Vienna any number | by subject |
| 36 | none | Composition of decoherence functionals |  |  |
| 38 | C12 | The PPT-squared conjecture | same | by subject |
| 40 | M14 | Refined Bessis–Moussa–Villani conjecture | lower half; the upper half is false | cited |
| 42 | F12 | Reversible dynamics on composite systems | OQM also asks for irreducible systems | cited |
| 43 | F9 | Purifying extensibly causal processes | a subproblem of F9 | cited |
