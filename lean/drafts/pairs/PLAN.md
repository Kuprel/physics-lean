# Plan: the pair step (one qubit to two qubits)

TODO.md, "Quantum theory and dynamics", item `finite-quantum-reconstruction`, first half: the
Hardy and Masanes-Mueller reconstruction for two bits. Source read: the local
copy of arXiv:1004.1483 (Masanes and Mueller, New J. Phys. 13 (2011) 063001)
in `scratchpad/dl_1004_1483/paper.txt` (same text as `scratchpad/mm2011.txt`),
Sections IV F to IV I and Lemmas 1, 2, 7, 8 of Appendix A. No web fetch was
needed. Mueller's 2021 review and Dakic and Brukner 2011 were not reread; the
plan does not depend on them.

## The published proof (MM 2011), in the coordinates of this library

1. Bloch representation of a pair `[alpha, beta, C]`, eq. (24). This is the
   library's `Pair 2 = (x, y, T)`; `TwoBits.odds` is eq. (27).
2. Lemma 8: in these coordinates every reversible change is orthogonal. Proof:
   Lemma 2 gives an invariant inner product `S` (compact group). Local
   rotations commute with `S`, so by Schur `S = diag(a I, b I, s I)`. Lemma 7
   (from Requirement 3: a classical swap and a classical CNOT in the pole
   basis) gives `a = b` and `b = s`.
3. Theorem 5, last part (d = 3): states of the shared bit have `x = y` on the
   pole and table `diag(1, C)`; `C` lies in the plane of rotations or the plane
   of reflections; Lemma 8 makes the shared bit a round ball of radius one,
   so its pure states are `psi(u, v)`, eq. (37). The rotation case is the
   partial transpose of the reflection case (a mirror of one chart).
4. Theorem 6: Hermitian representation eq. (41); every rank-one projector is
   a local unitary image of a shared-bit pure state (Schmidt), so all density
   matrices are states; eq. (43) `tr(rho rho') = (1 + <w, w'>)/4`; with
   Lemma 8 and A4 every `tr(|psi><psi| .)` is an allowed measurement, so no
   state has a negative eigenvalue: the states are exactly the density
   matrices. Then Wigner's theorem, exclusion of anti-unitaries, and
   universality give the reversible group PU(4).

## Route chosen, and how it differs

States and measurements first, in MM's order. The suggested shortcut
(identify the reversible group as conjugations first, from
`Universal.generatedBy_iff`) does not work on its own: the orthogonal group
of the 15 coordinates also contains the local rotations and non-local
elements, so the generators do not fix the representation until the state
set is known to be the density matrices. `generatedBy_iff` and
`TwoQubitGroup.reachable_iff` enter only in the dynamics step after this plan.

Differences from the paper, each a shorter or more elementary argument:

* MM's Theorem 5, first part (`x = y` on the pole, `T = diag(1, M)`) and the
  count d = 3 are already in the library (`ThreeDimensions.sharedBit_shape`,
  `Turns`). Only the radius and the plane of `M` are new.
* Radius and center of the shared bit (M3) by a short linear-algebra argument:
  all pure states have length 3, the ball's center is then orthogonal to its
  directions, and the two product poles `00`, `11` pin the center to the
  maximally correlated point. MM instead use orthogonality of all of the
  reversible group and a parametrization.
* The plane of `M` (M3) by one involution `M -> J M J^T` (+1 on rotations,
  -1 on reflections) and quarter turns, not by a remark on representations.
* Schur's lemma (M2 of MM's Lemma 8, here M3) by explicit sign-flip and
  cyclic rotations in SO(3), not by abstract irreducibility.
* The upper inclusion (M4) uses only the product measurement "00 on both"
  transported by one reversible change, and the nonnegative odds of product
  measurements (A5 for each bit). No separate claim that the rank-one effects
  generate all effects. The trace rule for every measurement then follows by
  writing an affine rule as `tr(E rho)`.
* MM's partial-transpose remark becomes a stated alternative: the shared bit is
  the standard one or its mirror in the chart of the second bit, and the
  mirror is undone by relabeling that chart (not a physical change).

## Fixed expressions (so restated hypotheses match after merging)

Write these literally in every exported statement (no new definitions in
exported statements, except `SwapAndCnot`, see M3):

* matrices: `Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ` and `Matrix (Fin 2) (Fin 2) ℂ`
* length of `ω : Pair 2`:
  `ω.1 ⬝ᵥ ω.1 + ω.2.1 ⬝ᵥ ω.2.1 + ∑ i, ∑ j, ω.2.2 i j * ω.2.2 i j`
* dot of `ω ω'`:
  `ω.1 ⬝ᵥ ω'.1 + ω.2.1 ⬝ᵥ ω'.2.1 + ∑ i, ∑ j, ω.2.2 i j * ω'.2.2 i j`
* the product poles:
  `((pole 2, pole 2, Matrix.vecMulVec (pole 2) (pole 2)) : Pair 2)` and the same
  with `-pole 2` in all three places
* the mirror of the second chart: `Turns.localPair 1 (aboutPole !![1, 0; 0, -1])`
* local rotations: `Turns.rotationsThree`, `Turns.localPair`

Each file is self-contained against the built library. A later file uses an
earlier result only as a hypothesis named exactly as the earlier theorem, with
the same statement. So all four files can be written in parallel.

## Milestones

### M1. `main/PairPauli.lean`: Pauli coordinates of a pair (about 4 h)

Namespace `FromAxioms.PairPauli`. Imports `FromAxioms.TwoBits`,
`FromAxioms.Universal`.

Internal definition `pairMatrix ω = (1/4)(1⊗1 + Σ x_i σ_i⊗1 + Σ y_j 1⊗σ_j +
Σ T_ij σ_i⊗σ_j)` with `ThreeDimensions.pauli` (pole = σz). Exported:

* `exists_blochPair_eq (ω : Pair 2) : ∃ ρ, ρ.IsHermitian ∧ ρ.trace = 1 ∧ blochPair ρ = ω`
* `eq_of_blochPair_eq (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian)
  (htr : ρ.trace = σ.trace) (h : blochPair ρ = blochPair σ) : ρ = σ`
* `exists_unique_trace_rule (ω : Pair 2) : ∃! ρ, ρ.IsHermitian ∧ ρ.trace = 1 ∧
  blochPair ρ = ω ∧ ∀ e f : Rule 2, odds ω e f =
  (ρ * (ruleMatrix e ⊗ₖ ruleMatrix f)).trace.re` (MM eq. (41) with (27); the
  odds part is `TwoBits.odds_blochPair`)
* `blochPair_product (x y) : blochPair (ruleMatrix (yes x) ⊗ₖ ruleMatrix (yes y)) =
  (x, y, Matrix.vecMulVec x y)` (product states are Kronecker products, eq. (25))
* `trace_mul_re (hρ Hermitian) (trace one both; σ need not be Hermitian) : (ρ * σ).trace.re =
  (1 + dot (blochPair ρ) (blochPair σ)) / 4` (MM eq. (43))
* `mem_qubitPairs_iff (hρ : ρ.IsHermitian) (htr : ρ.trace = 1) :
  blochPair ρ ∈ qubitPairs ↔ ρ.PosSemidef`
* `blochPair_conj (hU : Uᴴ * U = 1) : ∃ g : Pair 2 →ₗ[ℝ] Pair 2,
  (∀ ρ, ρ.IsHermitian → blochPair (U * ρ * Uᴴ) = g (blochPair ρ)) ∧
  ∀ ω, length (g ω) = length ω` (last; needed only for the M4 witness)

Proof hints: `tr((σi⊗σj)(σk⊗σl)) = tr(σiσk) tr(σjσl)`, `tr(pauli i * pauli k) =
2 δ`; injectivity from `Universal.exists_complex_coefficients` and `P_trace`
(translate `pauli4 = ![1, σx, σy, σz]` to the `Coord 2` order). No hypotheses,
so no witness needed. Cited: none.

### M2. `main/PairLocal.lean`: local changes, pure states, every density matrix is a state (about 5 h)

Namespace `FromAxioms.PairLocal`. Imports `FromAxioms.Turns`,
`FromAxioms.TwoQubitGroup`, `FromAxioms.Universal`.

Internal `blochRot U : Matrix (Coord 2) (Coord 2) ℝ`, entries
`(1/2) re tr(σ_i U σ_j Uᴴ)`. Exported, in order:

1. `blochPair_local (hU) (hV) : ∃ A ∈ rotationsThree, ∃ B ∈ rotationsThree,
   ∀ ρ, ρ.IsHermitian → blochPair ((U ⊗ₖ V) * ρ * (U ⊗ₖ V)ᴴ) = localPair A B (blochPair ρ)`.
   Orthogonal by the trace identities; multiplicative; det 1 because
   `U = W * W` with `W = exp(i S / 2)` (`TwoQubitGroup.exists_hermitian_log`).
2. `exists_unitary_of_rotations (hA : A ∈ rotationsThree) (hB : B ∈ rotationsThree) :
   ∃ U V, Uᴴ * U = 1 ∧ Vᴴ * V = 1 ∧ ∀ ρ, ρ.IsHermitian →
   blochPair ((U ⊗ₖ V) * ρ * (U ⊗ₖ V)ᴴ) = localPair A B (blochPair ρ)`
   (SU(2) covers SO(3), MM eq. (40)). Euler angles from the library:
   `Turns.exists_reach`, `Turns.eq_aboutPole_of_mulVec_pole`, `Turns.eq_planeTurn`;
   `Qubit.U` for turns about the pole, `[[cos(θ/2), -sin(θ/2)], [sin(θ/2), cos(θ/2)]]`
   for `Turns.tilt θ`.
3. `localPair_qubitPairs : ∀ A ∈ rotationsThree, ∀ B ∈ rotationsThree,
   ∀ ω ∈ qubitPairs, localPair A B ω ∈ qubitPairs` (from 2 and
   `Capacity.unitary_keeps_states`).
4. `pure_eq_local_shared (hψ : star ψ ⬝ᵥ ψ = 1) : ∃ U V, Uᴴ * U = 1 ∧ Vᴴ * V = 1 ∧
   ∃ a b s : ℝ, s ^ 2 + a ^ 2 + b ^ 2 = 1 ∧ Universal.ketbra ψ ψ =
   (U ⊗ₖ V) * ThreeDimensions.matchingState a b s * (U ⊗ₖ V)ᴴ` (Schmidt for
   2 by 2: eigenvectors of the reduced state, `ψ = Σ_k w_k ⊗ φ_k`, normalize,
   complete the second basis by `(a, b) ↦ (-b̄, ā)` when one weight is zero).
5. `qubitPairs_subset (hconv : Convex ℝ 𝒮) (hshared : qubitShared ⊆ 𝒮)
   (hloc : ∀ A ∈ rotationsThree, ∀ B ∈ rotationsThree, ∀ ω ∈ 𝒮, localPair A B ω ∈ 𝒮) :
   qubitPairs ⊆ 𝒮` (MM Theorem 6, first paragraph). Uses 1, 4,
   `Universal.mixture_of_pure_states`, `mem_qubitShared_iff`, real-linearity of
   `blochPair`.
6. Witness `qubitPairs_meets_lower_hypotheses`: `Convex ℝ qubitPairs`,
   `TwoBits.qubitShared_subset`, item 3.
7. (Cut line: may move to M4.) `extremePoints_qubitPairs : ω ∈
   qubitPairs.extremePoints ℝ → ∃ ψ, star ψ ⬝ᵥ ψ = 1 ∧ ω = blochPair (ketbra ψ ψ)`
   (spectral form, `Universal.mixture_of_orthogonal_pure_states`) and
   `exists_unitary_mulVec (hψ) : ∃ U, Uᴴ * U = 1 ∧ U *ᵥ e00 = ψ`
   (`Universal.exists_rotation` plus a phase).

Cited: none.

### M3. `main/PairLength.lean`: reversible changes keep length; the shared bit is the round qubit (about 5 h)

Namespace `FromAxioms.PairLength`. Imports `FromAxioms.Turns`,
`FromAxioms.TwoBits`.

* `def SwapAndCnot (𝒢 : Set (Pair 2 →ₗ[ℝ] Pair 2)) : Prop`: some `g ∈ 𝒢` sends
  each pole product `(ε p, δ p)` (ε, δ = ±1, `p = pole 2`) to `(δ p, ε p)`, and
  some `g ∈ 𝒢` sends it to `(ε p, (ε δ) p)`. **Cited**: Masanes and Mueller 2011,
  Lemma 7 (Appendix A), from Requirement 3 (A3 read with transformations) and
  Lemma 5. A named `Prop`, used as a hypothesis, never an axiom.
* `reversible_keeps_length (B : Pair 2 →ₗ[ℝ] Pair 2 →ₗ[ℝ] ℝ)
  (hBsymm : ∀ u v, B u v = B v u) (hBpos : ∀ v, v ≠ 0 → 0 < B v v)
  (hBinv : ∀ g ∈ 𝒢, ∀ u v, B (g u) (g v) = B u v)
  (hloc : ∀ A ∈ rotationsThree, ∀ A' ∈ rotationsThree, localPair A A' ∈ 𝒢)
  (hsc : SwapAndCnot 𝒢) : ∀ g ∈ 𝒢, ∀ ω, length (g ω) = length ω` (MM Lemma 8).
  `B` is what `Averaging.exists_invariant_inner` supplies for a compact group
  (MM Lemma 2); say so in the docstring. Proof: sign-flip rotations
  `diag(1,-1,-1)` etc. kill all cross terms and off-diagonal terms; cyclic
  permutation rotations (via `Turns.coordThree`) equalize the diagonal, so
  `B = a x·x' + b y·y' + s Σ T T'`; swap on `(p,0,0) = (p00 + p01)/2` gives
  `a = b`; CNOT on `(0,0,E) = (p00 + p11)/2` gives `s = b`.
  Witness: `B` = the dot above, `𝒢` = all linear maps keeping length;
  `localPair` of rotations, `(x, y, T) ↦ (y, x, Tᵀ)`, and the map exchanging
  `y_pole` with `T_pole,pole` (the CNOT action on these coordinates) belong to it.
* `shared_is_qubit (hP : Turns.Nonneg 𝒮) (hA3 : SharedIsBit 𝒮)
  (hL : ∀ R ∈ SO(2), ∀ S ∈ SO(2), ∀ ω ∈ 𝒮, turn R S ω ∈ 𝒮) (h00 : p00 ∈ 𝒮)
  (h11 : p11 ∈ 𝒮) (hlen : ∀ ω ∈ (sharedBit 𝒮).extremePoints ℝ, length ω = 3) :
  sharedBit 𝒮 = qubitShared ∨ sharedBit 𝒮 = localPair 1 (aboutPole !![1,0;0,-1]) '' qubitShared`
  (MM Theorem 5, d = 3 part, with the radius). Proof: in `(s, M)` coordinates
  (`sharedBit_shape`) length is `2 s^2 + 1 + |M|^2`. Write the chart of
  `hA3` as `c + L u`. Length 3 on the sphere gives `c ⊥ L u` and
  `|L u|^2 = (2 - |c|^2)|u|^2`; the poles `p00 = shape 1 0`, `p11 = shape (-1) 0`
  lie on the sphere, so `c = shape 0 0` and `|L u|^2 = 2|u|^2`. The span is
  `ℝ(1,0) ⊕ (0, P)` with `P = tables 𝒮` two-dimensional and invariant under
  `M ↦ R M Sᵀ` (`Turns.tables_mul_mem`). Lemma `invariant_plane_cases`: such a
  plane is the rotations or the reflections (involution `J`, then a quarter
  turn). Reflections give `qubitShared`, rotations its mirror.
  Witness: `qubitPairs` (`qubitPairs_sharedIsBit`, `qubitPairs_turn`,
  `sharedBit_qubitPairs`, and extreme points of `qubitShared` lie on its sphere).

Cited: `SwapAndCnot` (MM Lemma 7).

As built: `reversible_keeps_length` has no `hBsymm` (symmetry is never used).
`invariant_plane_cases` takes `P ≠ ⊥` and `P ≠ ⊤`. Added
`swapAndCnot_of_gates` (the SWAP and CNOT gates meet `SwapAndCnot`), and
`invariant_plane_cases_hypotheses_hold`; the Lemma 8 witness `𝒢` is the local
rotations with SWAP and CNOT. `Averaging.exists_invariant_inner` needs an inner
product space, so M4 must carry `Pair 2` to `EuclideanSpace ℝ (Fin 15)` and pull
`B` back. Linearity of `𝒢` on triples also encodes that reversible changes fix
the maximally mixed state (MM eq. (12)); list both with MM Lemma 1 as open.

### M4. `main/PairStates.lean`: the states are the density matrices; the trace rule (about 5 h)

Namespace `FromAxioms.PairStates`. Imports `FromAxioms.Turns`,
`FromAxioms.TwoBits`, `FromAxioms.Universal`. Restates as hypotheses, named
exactly: `exists_blochPair_eq`, `trace_mul_re`, `mem_qubitPairs_iff` (M1),
`blochPair_local`, `pure_eq_local_shared`, `qubitPairs_subset` (M2).

1. `extremePoints_of_sharedBit`: with nonnegative weights, an extreme point of
   `sharedBit 𝒮` is an extreme point of `𝒮` (the shared bit is a face).
2. `length_of_extreme` (A4 link to M3's `hlen`): if `𝒢` keeps length and every
   extreme point of `𝒮` is `g p00` for some `g ∈ 𝒢`, every extreme point of the
   shared bit has length 3.
3. `pure_mem_extremePoints`: with `sharedBit 𝒮 = qubitShared`, `hP` and `hloc`,
   each `blochPair (ketbra ψ ψ)` of a unit `ψ` is an extreme point of `𝒮`.
4. `states_eq_qubitPairs (hconv) (hP : Turns.Nonneg 𝒮)
   (hshared : sharedBit 𝒮 = qubitShared) (hloc) (𝒢 : Set (Pair 2 →ₗ[ℝ] Pair 2))
   (hG : ∀ g ∈ 𝒢, g '' 𝒮 = 𝒮) (hlen : ∀ g ∈ 𝒢, ∀ ω, length (g ω) = length ω)
   (htrans : ∀ ω ∈ 𝒮.extremePoints ℝ, ∃ g ∈ 𝒢, g p00 = ω) : 𝒮 = qubitPairs`.
   Upper inclusion: for `ω = g ω'` with `g p00 = blochPair (ketbra ψ ψ)`,
   `weight ω' pole pole = 1 + dot p00 ω' = 1 + dot (g p00) ω`, which is
   `4 ψᴴ ρ ψ` by `trace_mul_re`; it is nonnegative by `hP`, so `ρ ≥ 0`.
5. `measurement_trace_rule`: every affine `f : Pair 2 →ᵃ[ℝ] ℝ` with values in
   `[0, 1]` on `qubitPairs` is `ρ ↦ (E * ρ).trace.re` with `0 ≤ E ≤ 1`
   (`E = 4 ρ_w + (f 0 - 1) 1`).
6. `reversible_keeps_trace`: each `g ∈ 𝒢` keeps `tr(ρ σ)` between density
   matrices (the hypothesis of Wigner's theorem, for the next step).
7. Witness: `qubitPairs` with `𝒢 = {g_U}` from `blochPair_conj` (restated from
   M1) and transitivity from M2 item 7 (restated).
8. (Cut line.) `pair_is_two_qubits`: the whole chain from the axiom-level
   bundle (convex, product odds nonnegative, `SharedIsBit`, poles, local
   rotations, `𝒢` with invariant `B`, `SwapAndCnot`, A4), with M3's two theorems
   restated (body of `SwapAndCnot` written out, so the merged version
   instantiates by unfolding). Conclusion: `𝒮 = qubitPairs ∨
   localPair 1 (aboutPole !![1,0;0,-1]) '' 𝒮 = qubitPairs`, by moving every
   hypothesis through the mirror chart.

Cited: none new (uses M3's `SwapAndCnot` only through item 8).

## After this plan (not in these four files)

* Pair dynamics: Wigner's theorem (cite as a named `Prop`: E. P. Wigner,
  Gruppentheorie, 1931; V. Bargmann, J. Math. Phys. 5 (1964) 862) turns item 6
  into unitary or anti-unitary conjugation; A4's continuous path excludes
  anti-unitaries; a non-local one-parameter group (Evolution) with
  `Universal.generatedBy_iff` and a version of `TwoQubitGroup.reachable_iff`
  for any non-local `H` gives all of PU(4).
* Linearity of reversible changes (MM Lemma 1, eq. (12)): the fixed state from
  `Averaging.exists_fixed_state` is invariant under local rotations, so it is
  `0`. Small bridge.
* Lemma 7 from A3 read with transformations, to retire `SwapAndCnot`.
* Arbitrary capacity `2^m`, then A3 for other capacities.

As built (M4): `main/PairStates.lean`, clean, no warnings. Restates `exists_blochPair_eq`,
`trace_mul_re`, `mem_qubitPairs_iff`, `blochPair_conj` (M1), `blochPair_local`,
`pure_eq_local_shared`, `qubitPairs_subset`, `localPair_qubitPairs`,
`exists_unitary_of_rotations`, `extremePoints_qubitPairs`, `exists_unitary_mulVec` (M2),
`reversible_keeps_length`, `shared_is_qubit`, `swapAndCnot_of_gates` (M3, `SwapAndCnot` written
out), each only where used. `reversible_keeps_trace` takes `hG` in the form "maps two-qubit
states into two-qubit states" and returns, for density matrices, density-matrix images with the
same `tr(ρ σ)` (complex, not only the real part). `pair_is_two_qubits` derives `hloc`, `hL` and
the product "both read 1" from `hlocG`, `hG` and "both read 0"; its witness is
`qubitPairs_meets_chain_hypotheses`. `main/check/MergeCheck.lean` instantiates every restated
hypothesis with the proved M1-M3 theorems (all four files saved as `Scratch.Main.*` oleans).

Review fixes (M4): docstrings of the module, `reversible_keeps_trace`,
`qubitPairs_meets_states_hypotheses` and `pair_is_two_qubits` reworded so they do not overstate
(Wigner needs the restriction to pure states; B, linearity, hlocG, hG and htrans are named as
further assumptions; hlocG's source is stated). Added the witness
`qubitPairs_meets_trace_hypotheses` (only `blochPair_conj` used) for `reversible_keeps_trace`;
check/MergeCheck.lean fills it with `PairPauli.blochPair_conj`.
