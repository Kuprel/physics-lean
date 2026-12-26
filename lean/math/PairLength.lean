import math.PairLocal

/-!
# Reversible changes of a pair keep length, and the shared bit is the round qubit

This file is the third step of the pair part of the reconstruction of Masanes and Mueller
(New J. Phys. 13 (2011) 063001, arXiv:1004.1483, Appendix A, Lemma 8, and Section IV G,
after Theorem 5). A state of a pair of bits is a triple `ω = (x, y, T)` (`ThreeDimensions.Pair 2`).
Its length is `|x|² + |y|² + Σ T_ij²`, and in the statements below it is always written out in
full.

* `SwapAndCnot`: the reversible changes hold a change that swaps the two bits and a change that
  flips the second bit when the first reads 1, both on the four products of the poles. This is
  Masanes and Mueller's Lemma 7, cited here and used only as a named hypothesis.
* `swapAndCnot_of_gates`: in quantum theory the SWAP and CNOT gates act on the triples by
  linear maps that meet `SwapAndCnot`. So the cited statement holds for two qubits.
* `reversible_keeps_length` (Masanes and Mueller, Lemma 8): if a set `𝒢` of linear changes of
  triples keeps some positive bilinear form `B`, holds every pair of local rotations, and meets
  `SwapAndCnot`, then every change in `𝒢` keeps the length. `B` is what an average over a
  compact group gives (`Averaging.exists_invariant_inner`, Masanes and Mueller's Lemma 2,
  after the triples are carried to a Euclidean space).
* `shared_is_qubit` (Masanes and Mueller, Section IV G after Theorem 5, eqs. (35) to (37)): if every extreme state
  of the shared bit has length 3, the shared bit is exactly the shared bit of two qubits,
  `qubitShared`, or its mirror image in the chart of the second bit.
* `invariant_plane_cases`: a space of 2 by 2 tables that is kept by rotations on both sides,
  and is neither zero nor all tables, consists of all reflections or of all rotations (scaled).
* `reversible_keeps_length_hypotheses_hold`, `invariant_plane_cases_hypotheses_hold`,
  `qubitPairs_meets_shared_hypotheses`: with two qubits all hypotheses hold. For Lemma 8 the
  set `𝒢` is the local rotations together with the SWAP and CNOT gates.

What "a set of linear changes of triples" takes for granted. Masanes and Mueller show that a
reversible change acts linearly on states (their Section II C, Lemma 1), and that it keeps the
maximally mixed state fixed (their eq. (12)). In triples the maximally mixed state of the pair
is the zero triple (their eqs. (16), (25)), so a reversible change is linear on triples, not
only affine. Both facts are assumed here through the type of `𝒢`; neither is proved here.

How the proofs differ from the paper. For Lemma 8 the paper uses Schur's lemma; here it is
replaced by explicit rotations. The rotations that flip the sign of two of the three coordinates
show that `B` has no cross terms between the fifteen coordinates. Rotations carrying the pole to
each coordinate direction then show that `B` gives the same weight to all coordinates of the
same kind. The swap and the CNOT finish the proof as in the paper. Of `B` only `B v v > 0` for
one nonzero `v` is used, not its symmetry. For the shared bit the paper uses that every reversible
change is orthogonal and a parametrization. Here only the length of the extreme states is used.
Length 3 on the whole sphere puts the center of the shared bit orthogonal to all its directions,
and the two product states "both 0" and "both 1" then put the center at the middle point
`shape 0 0` and fix the radius. The plane of tables is found with one involution and a quarter turn
(`invariant_plane_cases`). The paper names the second case a partial transpose; here it is the
mirror `Turns.localPair 1 (aboutPole !![1, 0; 0, -1])` of the second chart, which only relabels
that chart.
-/

namespace Theory.PairLength

open Matrix ThreeDimensions TwoBits Turns
open scoped Kronecker

noncomputable section

/-! ## The dot product of triples -/

/-- The dot product of two triples, as a bilinear map. -/
private def dotB : Pair 2 →ₗ[ℝ] Pair 2 →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ
    (fun ω ω' => ω.1 ⬝ᵥ ω'.1 + ω.2.1 ⬝ᵥ ω'.2.1 + ∑ i, ∑ j, ω.2.2 i j * ω'.2.2 i j)
    (fun a b c => by
      simp only [Prod.fst_add, Prod.snd_add, add_dotProduct, Matrix.add_apply, add_mul,
        Finset.sum_add_distrib]
      ring)
    (fun r a b => by
      simp only [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, Matrix.smul_apply, smul_eq_mul,
        mul_assoc, ← Finset.mul_sum]
      ring)
    (fun a b c => by
      simp only [Prod.fst_add, Prod.snd_add, dotProduct_add, Matrix.add_apply, mul_add,
        Finset.sum_add_distrib]
      ring)
    (fun r a b => by
      simp only [Prod.smul_fst, Prod.smul_snd, dotProduct_smul, Matrix.smul_apply, smul_eq_mul,
        mul_left_comm _ r, ← Finset.mul_sum]
      ring)

private theorem dotB_apply (ω ω' : Pair 2) :
    dotB ω ω' = ω.1 ⬝ᵥ ω'.1 + ω.2.1 ⬝ᵥ ω'.2.1 + ∑ i, ∑ j, ω.2.2 i j * ω'.2.2 i j :=
  rfl

private theorem dotB_comm (ω ω' : Pair 2) : dotB ω ω' = dotB ω' ω := by
  simp only [dotB_apply, dotProduct_comm ω.1, dotProduct_comm ω.2.1, mul_comm (ω.2.2 _ _)]

private theorem sum_sq_nonneg {ι : Type*} [Fintype ι] (v : ι → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

private theorem sum_sum_sq_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ] (M : Matrix ι κ ℝ) :
    0 ≤ ∑ i, ∑ j, M i j * M i j :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg (M i j)

private theorem eq_zero_of_sum_sum_sq {ι κ : Type*} [Fintype ι] [Fintype κ]
    {M : Matrix ι κ ℝ} (h : ∑ i, ∑ j, M i j * M i j = 0) : M = 0 := by
  ext i j
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => mul_self_nonneg (M i j)).mp h i (Finset.mem_univ _)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_self_nonneg (M i j)).mp h1 j
    (Finset.mem_univ _)
  simpa using h2

private theorem dotB_self_nonneg (ω : Pair 2) : 0 ≤ dotB ω ω := by
  rw [dotB_apply]
  linarith [sum_sq_nonneg ω.1, sum_sq_nonneg ω.2.1, sum_sum_sq_nonneg ω.2.2]

private theorem eq_zero_of_dotB_self {ω : Pair 2} (h : dotB ω ω = 0) : ω = 0 := by
  rw [dotB_apply] at h
  have h1 := sum_sq_nonneg ω.1
  have h2 := sum_sq_nonneg ω.2.1
  have h3 := sum_sum_sq_nonneg ω.2.2
  refine Prod.ext (dotProduct_self_eq_zero.mp (by linarith))
    (Prod.ext (dotProduct_self_eq_zero.mp (by linarith)) (eq_zero_of_sum_sum_sq (by linarith)))

/-! ## The fifteen coordinates and the sign-flip rotations -/

/-- The labels of the fifteen coordinates of a triple: three for `x`, three for `y`, nine for
`T`. -/
private abbrev Idx := Coord 2 ⊕ Coord 2 ⊕ (Coord 2 × Coord 2)

/-- The unit triple of each coordinate. -/
private def bv : Idx → Pair 2
  | Sum.inl i => (Pi.single i 1, 0, 0)
  | Sum.inr (Sum.inl j) => (0, Pi.single j 1, 0)
  | Sum.inr (Sum.inr (i, j)) => (0, 0, Matrix.vecMulVec (Pi.single i 1) (Pi.single j 1))

/-- The value of each coordinate. -/
private def coef : Idx → Pair 2 → ℝ
  | Sum.inl i, ω => ω.1 i
  | Sum.inr (Sum.inl j), ω => ω.2.1 j
  | Sum.inr (Sum.inr (i, j)), ω => ω.2.2 i j

private theorem decomp (ω : Pair 2) : ω = ∑ α, coef α ω • bv α := by
  obtain ⟨x, y, T⟩ := ω
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, coef, bv]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext a
    rcases a with ⟨⟩ | a <;> (try fin_cases a) <;> simp
  · funext a
    rcases a with ⟨⟩ | a <;> (try fin_cases a) <;> simp
  · ext a b
    rcases a with ⟨⟩ | a <;> rcases b with ⟨⟩ | b <;> (try fin_cases a) <;> (try fin_cases b) <;>
      simp [Matrix.vecMulVec_apply]

private theorem bilin_expand (B : Pair 2 →ₗ[ℝ] Pair 2 →ₗ[ℝ] ℝ) (u v : Pair 2) :
    B u v = ∑ α, ∑ β, coef α u * coef β v * B (bv α) (bv β) := by
  have hv : ∀ x : Pair 2, B x v = ∑ β, coef β v * B x (bv β) := by
    intro x
    conv_lhs => rw [decomp v]
    simp only [map_sum, map_smul, smul_eq_mul]
  conv_lhs => rw [decomp u]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, hv,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring1

private theorem dotB_eq_sum (ω : Pair 2) : dotB ω ω = ∑ α, coef α ω * coef α ω := by
  simp only [dotB_apply, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, coef]
  ring

/-- `+1` on the coordinate `k`, `-1` on the other two. -/
private def dsZ (k i : Coord 2) : ℤ := if i = k then 1 else -1

/-- The sign that the pair of sign-flip rotations `(k, l)` gives each coordinate. -/
private def sgZ : Idx → Coord 2 → Coord 2 → ℤ
  | Sum.inl i, k, _ => dsZ k i
  | Sum.inr (Sum.inl j), _, l => dsZ l j
  | Sum.inr (Sum.inr (i, j)), k, l => dsZ k i * dsZ l j

/-- Two different coordinates get opposite signs from some pair of sign-flip rotations. -/
private theorem sep (α β : Idx) (h : α ≠ β) :
    ∃ k l : Coord 2, sgZ α k l * sgZ β k l = -1 := by
  fin_cases α <;> fin_cases β <;> first | exact absurd rfl h | decide

/-- The rotation that keeps the coordinate `k` and reverses the other two. -/
private def flipM (k : Coord 2) : Matrix (Coord 2) (Coord 2) ℝ :=
  Matrix.diagonal fun i => ((dsZ k i : ℤ) : ℝ)

private theorem dsZ_sq (k i : Coord 2) : ((dsZ k i : ℤ) : ℝ) * ((dsZ k i : ℤ) : ℝ) = 1 := by
  unfold dsZ
  split_ifs <;> norm_num

private theorem flipM_mem (k : Coord 2) : flipM k ∈ rotationsThree := by
  refine mem_rotations_iff'.mpr ⟨?_, ?_⟩
  · rw [flipM, diagonal_transpose, diagonal_mul_diagonal]
    conv_rhs => rw [← diagonal_one]
    congr 1
    funext i
    exact dsZ_sq k i
  · rw [flipM, det_diagonal]
    rcases k with ⟨⟩ | k
    · simp [dsZ, Fintype.prod_sum_type]
    · fin_cases k <;> simp [dsZ, Fintype.prod_sum_type, Fin.prod_univ_two]

private theorem diagonal_mulVec_single (d : Coord 2 → ℝ) (i : Coord 2) :
    Matrix.diagonal d *ᵥ Pi.single i 1 = d i • Pi.single i 1 := by
  funext a
  by_cases h : a = i
  · subst h
    simp [mulVec_diagonal]
  · simp [mulVec_diagonal, h]

private theorem smul_single_one (c : ℝ) (i : Coord 2) :
    c • (Pi.single i 1 : Coord 2 → ℝ) = Pi.single i c := by
  funext a
  by_cases h : a = i
  · subst h
    simp
  · simp [h]

private theorem flip_bv (k l : Coord 2) (α : Idx) :
    localPair (flipM k) (flipM l) (bv α) = ((sgZ α k l : ℤ) : ℝ) • bv α := by
  rcases α with i | j | ⟨i, j⟩
  · simp [localPair, bv, sgZ, flipM, smul_single_one]
  · simp [localPair, bv, sgZ, flipM, smul_single_one]
  · simp only [localPair, bv, sgZ, flipM, LinearMap.coe_mk, AddHom.coe_mk, mulVec_zero,
      Int.cast_mul]
    refine Prod.ext (by simp) (Prod.ext (by simp) ?_)
    ext a b
    simp only [Prod.smul_snd, diagonal_transpose, diagonal_mul, mul_diagonal, vecMulVec_apply,
      Matrix.smul_apply, Pi.single_apply, smul_eq_mul]
    split_ifs <;> simp_all

private theorem pole_eq_single : pole 2 = Pi.single (Sum.inl ()) 1 := by
  funext a
  rcases a with ⟨⟩ | a <;> simp [pole]

private theorem mul_vecMulVec_mul {ι : Type*} [Fintype ι] (A C : Matrix ι ι ℝ) (u v : ι → ℝ) :
    A * Matrix.vecMulVec u v * Cᵀ = Matrix.vecMulVec (A *ᵥ u) (C *ᵥ v) := by
  ext a b
  simp only [Matrix.mul_apply, vecMulVec_apply, transpose_apply, mulVec, dotProduct, Finset.sum_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring1

/-! ## Masanes and Mueller's Lemma 7, as a named hypothesis -/

/-- **A classical swap and a classical CNOT (cited).** Write `p = pole 2` for the pole of a
bit, so `ε • p` with `ε = 1` or `ε = -1` is "surely 0" or "surely 1". The product of two pole
states is the triple `(ε • p, δ • p, vecMulVec (ε • p) (δ • p))`. The statement asks for one
change in `𝒢` that exchanges the two bits on these four products, and one change in `𝒢` that
flips the second bit exactly when the first reads 1, which in signs sends `δ` to `ε * δ`.

Source: Masanes and Mueller, New J. Phys. 13 (2011) 063001, arXiv:1004.1483, Appendix A,
Lemma 7. They state it for every pair of distinguishable states; only the pair of poles is
asked for here, which is weaker. They derive it from their Requirements 3 and 4 (here the subspace conditions read
with reversible changes, and pure-state reachability), their Lemma 5, and the invariance of the maximally mixed
state (their Lemma 1 and eq. (12)), used twice. It is not proved here from the axioms; it
enters only as a hypothesis, never as an axiom. `swapAndCnot_of_gates` shows that it holds
for two qubits. -/
def SwapAndCnot (𝒢 : Set (Pair 2 →ₗ[ℝ] Pair 2)) : Prop :=
  (∃ g ∈ 𝒢, ∀ ε δ : ℝ, (ε = 1 ∨ ε = -1) → (δ = 1 ∨ δ = -1) →
    g (ε • pole 2, δ • pole 2, Matrix.vecMulVec (ε • pole 2) (δ • pole 2)) =
      (δ • pole 2, ε • pole 2, Matrix.vecMulVec (δ • pole 2) (ε • pole 2))) ∧
  (∃ g ∈ 𝒢, ∀ ε δ : ℝ, (ε = 1 ∨ ε = -1) → (δ = 1 ∨ δ = -1) →
    g (ε • pole 2, δ • pole 2, Matrix.vecMulVec (ε • pole 2) (δ • pole 2)) =
      (ε • pole 2, (ε * δ) • pole 2, Matrix.vecMulVec (ε • pole 2) ((ε * δ) • pole 2)))

/-- The product of two pole states. -/
private def pp (ε δ : ℝ) : Pair 2 :=
  (ε • pole 2, δ • pole 2, Matrix.vecMulVec (ε • pole 2) (δ • pole 2))

/-- The three unit triples used with the swap and the CNOT. -/
private abbrev iX : Idx := Sum.inl (Sum.inl ())
private abbrev iY : Idx := Sum.inr (Sum.inl (Sum.inl ()))
private abbrev iZ : Idx := Sum.inr (Sum.inr (Sum.inl (), Sum.inl ()))

private theorem pairEq {ω ω' : Pair 2} (h1 : ∀ a, ω.1 a = ω'.1 a) (h2 : ∀ a, ω.2.1 a = ω'.2.1 a)
    (h3 : ∀ a b, ω.2.2 a b = ω'.2.2 a b) : ω = ω' :=
  Prod.ext (funext h1) (Prod.ext (funext h2) (Matrix.ext h3))

private theorem bvX_eq : bv iX = (1 / 2 : ℝ) • (pp 1 1 + pp 1 (-1)) := by
  refine pairEq (fun a => ?_) (fun a => ?_) (fun a b => ?_) <;>
    rcases a with ⟨⟩ | a <;> (try rcases b with ⟨⟩ | b) <;>
    norm_num [bv, pp, pole, Pi.single_apply, Sum.inr_ne_inl]

private theorem bvY_eq : bv iY = (1 / 2 : ℝ) • (pp 1 1 + pp (-1) 1) := by
  refine pairEq (fun a => ?_) (fun a => ?_) (fun a b => ?_) <;>
    rcases a with ⟨⟩ | a <;> (try rcases b with ⟨⟩ | b) <;>
    norm_num [bv, pp, pole, Pi.single_apply, Sum.inr_ne_inl]

private theorem bvZ_eq : bv iZ = (1 / 2 : ℝ) • (pp 1 1 + pp (-1) (-1)) := by
  refine pairEq (fun a => ?_) (fun a => ?_) (fun a b => ?_) <;>
    rcases a with ⟨⟩ | a <;> (try rcases b with ⟨⟩ | b) <;>
    norm_num [bv, pp, pole, vecMulVec_apply, Pi.single_apply, Sum.inr_ne_inl]

/-! ## Masanes and Mueller's Lemma 8 -/

/-- **Reversible changes of a pair keep length** (Masanes and Mueller, Lemma 8).

Let `𝒢` be a set of linear changes of triples, and let `B` be a bilinear form on triples with
`B v v > 0` for every nonzero `v` that every change in `𝒢` keeps. For a compact group of
reversible changes such a `B` exists: it is the average of an inner product over the group
(Masanes and Mueller, Lemma 2). In this library that average is
`Averaging.exists_invariant_inner`, which needs an inner product space. The type of triples
`Pair 2` is a product of coordinate spaces and carries no inner product, so to use that lemma
one first carries the triples to a Euclidean space by a linear bijection and then pulls the
form back. Assume also that `𝒢` holds `localPair A A'` for every two rotations `A` and `A'` of
the two balls, and that it meets `SwapAndCnot` (Masanes and Mueller's Lemma 7, cited). Then
every change in `𝒢` keeps the length `|x|² + |y|² + Σ T_ij²` of every triple.

That the changes in `𝒢` are linear on triples is an input: it holds when reversible changes
act linearly and keep the maximally mixed state, the zero triple, fixed (see the module
docstring). The proof shows that `B v v` is a fixed positive multiple of the length of `v`.
The symmetry of `B` is not needed. The set `𝒢` need not be a group. -/
theorem reversible_keeps_length {𝒢 : Set (Pair 2 →ₗ[ℝ] Pair 2)}
    (B : Pair 2 →ₗ[ℝ] Pair 2 →ₗ[ℝ] ℝ) (hBpos : ∀ v, v ≠ 0 → 0 < B v v)
    (hBinv : ∀ g ∈ 𝒢, ∀ u v, B (g u) (g v) = B u v)
    (hloc : ∀ A ∈ rotationsThree, ∀ A' ∈ rotationsThree, localPair A A' ∈ 𝒢)
    (hsc : SwapAndCnot 𝒢) :
    ∀ g ∈ 𝒢, ∀ ω : Pair 2,
      (g ω).1 ⬝ᵥ (g ω).1 + (g ω).2.1 ⬝ᵥ (g ω).2.1 + ∑ i, ∑ j, (g ω).2.2 i j * (g ω).2.2 i j =
        ω.1 ⬝ᵥ ω.1 + ω.2.1 ⬝ᵥ ω.2.1 + ∑ i, ∑ j, ω.2.2 i j * ω.2.2 i j := by
  have hone : (1 : Matrix (Coord 2) (Coord 2) ℝ) ∈ rotationsThree := one_mem _
  -- No cross terms.
  have hoff : ∀ α β : Idx, α ≠ β → B (bv α) (bv β) = 0 := by
    intro α β h
    obtain ⟨k, l, hkl⟩ := sep α β h
    have h1 := hBinv _ (hloc _ (flipM_mem k) _ (flipM_mem l)) (bv α) (bv β)
    rw [flip_bv, flip_bv, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul,
      smul_eq_mul] at h1
    have h2 : ((sgZ α k l : ℤ) : ℝ) * ((sgZ β k l : ℤ) : ℝ) = -1 := by exact_mod_cast hkl
    linear_combination (-1 / 2 : ℝ) * h1 + (B (bv α) (bv β) / 2) * h2
  -- Equal weights within each kind of coordinate.
  have hreach : ∀ i : Coord 2, ∃ A ∈ rotationsThree, A *ᵥ Pi.single (Sum.inl ()) 1 =
      (Pi.single i 1 : Coord 2 → ℝ) := by
    intro i
    obtain ⟨A, hA, -, hAp⟩ := exists_reach (Pi.single i 1) (by simp)
    exact ⟨A, hA, by rw [← pole_eq_single, hAp]⟩
  have hX : ∀ i, B (bv (Sum.inl i)) (bv (Sum.inl i)) = B (bv iX) (bv iX) := by
    intro i
    obtain ⟨A, hA, hAi⟩ := hreach i
    have e : localPair A 1 (bv iX) = bv (Sum.inl i) := by
      simp only [localPair, bv, LinearMap.coe_mk, AddHom.coe_mk, hAi, mulVec_zero,
        Matrix.mul_zero, Matrix.zero_mul]
    rw [← e, hBinv _ (hloc A hA 1 hone)]
  have hY : ∀ j, B (bv (Sum.inr (Sum.inl j))) (bv (Sum.inr (Sum.inl j))) =
      B (bv iY) (bv iY) := by
    intro j
    obtain ⟨A, hA, hAj⟩ := hreach j
    have e : localPair 1 A (bv iY) = bv (Sum.inr (Sum.inl j)) := by
      simp only [localPair, bv, LinearMap.coe_mk, AddHom.coe_mk, hAj, mulVec_zero,
        Matrix.mul_zero, Matrix.zero_mul]
    rw [← e, hBinv _ (hloc 1 hone A hA)]
  have hZ : ∀ i j, B (bv (Sum.inr (Sum.inr (i, j)))) (bv (Sum.inr (Sum.inr (i, j)))) =
      B (bv iZ) (bv iZ) := by
    intro i j
    obtain ⟨A, hA, hAi⟩ := hreach i
    obtain ⟨A', hA', hAj⟩ := hreach j
    have e : localPair A A' (bv iZ) = bv (Sum.inr (Sum.inr (i, j))) := by
      simp only [localPair, bv, LinearMap.coe_mk, AddHom.coe_mk, mulVec_zero]
      rw [mul_vecMulVec_mul, hAi, hAj]
    rw [← e, hBinv _ (hloc A hA A' hA')]
  -- The swap and the CNOT.
  obtain ⟨⟨gs, hgs, hs⟩, ⟨gc, hgc, hc⟩⟩ := hsc
  have hs' : ∀ ε δ : ℝ, (ε = 1 ∨ ε = -1) → (δ = 1 ∨ δ = -1) → gs (pp ε δ) = pp δ ε := hs
  have hc' : ∀ ε δ : ℝ, (ε = 1 ∨ ε = -1) → (δ = 1 ∨ δ = -1) →
      gc (pp ε δ) = pp ε (ε * δ) := hc
  have hXY : B (bv iY) (bv iY) = B (bv iX) (bv iX) := by
    have e : gs (bv iX) = bv iY := by
      rw [bvX_eq, map_smul, map_add, hs' 1 1 (Or.inl rfl) (Or.inl rfl),
        hs' 1 (-1) (Or.inl rfl) (Or.inr rfl), bvY_eq]
    rw [← e, hBinv _ hgs]
  have hZY : B (bv iZ) (bv iZ) = B (bv iY) (bv iY) := by
    have e : gc (bv iZ) = bv iY := by
      rw [bvZ_eq, map_smul, map_add, hc' 1 1 (Or.inl rfl) (Or.inl rfl),
        hc' (-1) (-1) (Or.inr rfl) (Or.inr rfl), bvY_eq]
      norm_num
    rw [← e, hBinv _ hgc]
  have hdiag : ∀ α : Idx, B (bv α) (bv α) = B (bv iX) (bv iX) := by
    rintro (i | j | ⟨i, j⟩)
    · exact hX i
    · rw [hY j, hXY]
    · rw [hZ i j, hZY, hXY]
  -- So `B` is a multiple of the dot product.
  have hB : ∀ ω, B ω ω = B (bv iX) (bv iX) * dotB ω ω := by
    intro ω
    rw [bilin_expand B ω ω, dotB_eq_sum ω, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.sum_eq_single α (fun β _ hβ => by rw [hoff α β (Ne.symm hβ), mul_zero])
      (fun h => absurd (Finset.mem_univ α) h), hdiag α]
    ring
  have hpos : 0 < B (bv iX) (bv iX) := by
    refine hBpos _ fun h => ?_
    have := congrFun (congrArg Prod.fst h) (Sum.inl ())
    simp [bv] at this
  intro g hg ω
  have h := hBinv g hg ω ω
  rw [hB (g ω), hB ω] at h
  rw [← dotB_apply, ← dotB_apply]
  exact mul_left_cancel₀ hpos.ne' h

/-! ## The SWAP and CNOT gates of two qubits -/

/-- The permutation matrix that sends the basis vector `q` to `π q`. -/
private def permGate (π : Fin 2 × Fin 2 → Fin 2 × Fin 2) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun p q => if p = π q then 1 else 0

private theorem permGate_conj {π : Fin 2 × Fin 2 → Fin 2 × Fin 2} (hπ : ∀ p, π (π p) = p)
    (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (p q : Fin 2 × Fin 2) :
    (permGate π * ρ * (permGate π)ᴴ) p q = ρ (π p) (π q) := by
  have key : ∀ a b, (a = π b) ↔ (π a = b) :=
    fun a b => ⟨fun h => by rw [h, hπ], fun h => by rw [← h, hπ]⟩
  have hs : ∀ c : Prop, ∀ _ : Decidable c, star (if c then (1 : ℂ) else 0) = if c then 1 else 0 :=
    fun c _ => by split_ifs <;> simp
  simp only [permGate, Matrix.mul_apply, conjTranspose_apply, of_apply, key, hs, ite_mul, one_mul,
    zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

private theorem permGate_unitary {π : Fin 2 × Fin 2 → Fin 2 × Fin 2} (hπ : ∀ p, π (π p) = p) :
    (permGate π)ᴴ * permGate π = 1 := by
  have hinj : Function.Injective π := Function.LeftInverse.injective hπ
  ext p q
  simp [permGate, Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply, hinj.eq_iff]
  exact if_congr eq_comm rfl rfl

private theorem expect_permGate {π : Fin 2 × Fin 2 → Fin 2 × Fin 2} (hπ : ∀ p, π (π p) = p)
    (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    expect (permGate π * ρ * (permGate π)ᴴ) A B =
      ∑ p, ∑ q, ρ (π p) (π q) * (A ⊗ₖ B) q p := by
  simp only [expect, trace, diag_apply, Matrix.mul_apply (M := permGate π * ρ * (permGate π)ᴴ),
    permGate_conj hπ]

private theorem expect_expand (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    expect ρ A B = ∑ p, ∑ q, ρ p q * (A q.1 p.1 * B q.2 p.2) := by
  simp only [expect, trace, diag_apply, Matrix.mul_apply, kroneckerMap_apply]

private theorem expect_swap (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    expect (permGate Prod.swap * ρ * (permGate Prod.swap)ᴴ) A B = expect ρ B A := by
  rw [expect_permGate Prod.swap_swap]
  simp only [expect, trace, diag_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
    kronecker_apply, Prod.swap_prod_mk]
  ring

/-- The swap of two bits: `(x, y, T) ↦ (y, x, Tᵀ)`. -/
private def swapMap : Pair 2 →ₗ[ℝ] Pair 2 where
  toFun ω := (ω.2.1, ω.1, ω.2.2ᵀ)
  map_add' ω ω' := by simp
  map_smul' c ω := by simp

private theorem swapMap_apply (ω : Pair 2) : swapMap ω = (ω.2.1, ω.1, ω.2.2ᵀ) := rfl

private theorem swap_blochPair (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    blochPair (permGate Prod.swap * ρ * (permGate Prod.swap)ᴴ) = swapMap (blochPair ρ) := by
  refine pairEq (fun a => ?_) (fun a => ?_) (fun a b => ?_) <;>
    simp [blochPair, blochLeft, blochRight, blochCorr, swapMap_apply, expect_swap]

/-- The label map of the CNOT gate: `(a, b) ↦ (a, b + a)`, the sum taken mod 2. -/
private def cnotIdx (p : Fin 2 × Fin 2) : Fin 2 × Fin 2 := (p.1, p.2 + p.1)

private theorem cnot_invol (p : Fin 2 × Fin 2) : cnotIdx (cnotIdx p) = p := by
  obtain ⟨a, b⟩ := p
  fin_cases a <;> fin_cases b <;> rfl

private theorem expect_cnot (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    expect (permGate cnotIdx * ρ * (permGate cnotIdx)ᴴ) A B =
      ∑ p, ∑ q, ρ (cnotIdx p) (cnotIdx q) * (A q.1 p.1 * B q.2 p.2) := by
  rw [expect_permGate cnot_invol]
  rfl

private theorem fin2_cases (a : Fin 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> simp

/-- The three coordinates of a ball: the pole `z` first, then `x` and `y`. -/
private abbrev cz : Coord 2 := Sum.inl ()
private abbrev cx : Coord 2 := Sum.inr 0
private abbrev cy : Coord 2 := Sum.inr 1

/-- The CNOT gate on triples. Each of the fifteen coordinates goes to another one, with a
sign: for instance the `z` coordinate of the second bit becomes the `z z` correlation. -/
private def cnotMap : Pair 2 →ₗ[ℝ] Pair 2 where
  toFun ω := (Sum.elim (fun _ => ω.1 cz) ![ω.2.2 cx cx, ω.2.2 cy cx],
    Sum.elim (fun _ => ω.2.2 cz cz) ![ω.2.1 cx, ω.2.2 cz cy],
    Matrix.of fun i j =>
      Sum.elim (fun _ => Sum.elim (fun _ => ω.2.1 cz) ![ω.2.2 cz cx, ω.2.1 cy] j)
        ![Sum.elim (fun _ => -ω.2.2 cy cy) ![ω.1 cx, ω.2.2 cy cz] j,
          Sum.elim (fun _ => ω.2.2 cx cy) ![ω.1 cy, -ω.2.2 cx cz] j] i)
  map_add' ω ω' := by
    refine pairEq (fun a => ?_) (fun a => ?_) (fun a b => ?_) <;>
      rcases a with ⟨⟩ | a <;> (try rcases b with ⟨⟩ | b) <;> (try fin_cases a) <;>
      (try fin_cases b) <;> simp <;> ring
  map_smul' c ω := by
    refine pairEq (fun a => ?_) (fun a => ?_) (fun a b => ?_) <;>
      rcases a with ⟨⟩ | a <;> (try rcases b with ⟨⟩ | b) <;> (try fin_cases a) <;>
      (try fin_cases b) <;> simp

private theorem cnot_blochPair (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    blochPair (permGate cnotIdx * ρ * (permGate cnotIdx)ᴴ) = cnotMap (blochPair ρ) := by
  refine pairEq (fun a => ?_) (fun a => ?_) (fun a b => ?_) <;>
    rcases a with ⟨⟩ | a <;> (try rcases b with ⟨⟩ | b) <;>
    (try rcases fin2_cases a with rfl | rfl) <;> (try rcases fin2_cases b with rfl | rfl) <;>
    simp only [blochPair, blochLeft, blochRight, blochCorr, cnotMap, LinearMap.coe_mk,
      AddHom.coe_mk, Sum.elim_inl, Sum.elim_inr, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one] <;>
    (first
      | refine congrArg Complex.re ?_
      | refine (congrArg Complex.re ?_).trans (Complex.neg_re _)
     rw [expect_cnot, expect_expand]
     simp [Fintype.sum_prod_type, Fin.sum_univ_two, cnotIdx, pauli, Qubit.σx, Qubit.σy,
       Qubit.σz]
     ring)

private theorem swap_poles : ∀ ε δ : ℝ, (ε = 1 ∨ ε = -1) → (δ = 1 ∨ δ = -1) →
    swapMap (ε • pole 2, δ • pole 2, Matrix.vecMulVec (ε • pole 2) (δ • pole 2)) =
      (δ • pole 2, ε • pole 2, Matrix.vecMulVec (δ • pole 2) (ε • pole 2)) := by
  intro ε δ _ _
  rw [swapMap_apply, transpose_vecMulVec]

private theorem cnot_poles : ∀ ε δ : ℝ, (ε = 1 ∨ ε = -1) → (δ = 1 ∨ δ = -1) →
    cnotMap (ε • pole 2, δ • pole 2, Matrix.vecMulVec (ε • pole 2) (δ • pole 2)) =
      (ε • pole 2, (ε * δ) • pole 2, Matrix.vecMulVec (ε • pole 2) ((ε * δ) • pole 2)) := by
  intro ε δ hε _
  have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  refine pairEq (fun a => ?_) (fun a => ?_) (fun a b => ?_) <;>
    rcases a with ⟨⟩ | a <;> (try rcases b with ⟨⟩ | b) <;>
    (try rcases fin2_cases a with rfl | rfl) <;> (try rcases fin2_cases b with rfl | rfl) <;>
    simp [cnotMap, pole, vecMulVec_apply]
  all_goals first | ring1 | linear_combination (-δ) * hε2

/-- **The SWAP and CNOT gates meet `SwapAndCnot`.** Let `S` be the SWAP gate of two qubits,
which sends the basis state `|a b⟩` to `|b a⟩`, and `C` the CNOT gate, which sends `|a b⟩` to
`|a, b + a⟩` with the sum taken mod 2 (the first qubit is the control). Both are unitary.
Conjugation by each acts on the triples read from 4 by 4 matrices (`blochPair`, the Pauli
averages and their correlations) through a linear map of triples: for `S` it is
`(x, y, T) ↦ (y, x, Tᵀ)`, and for `C` it moves each of the fifteen Pauli coordinates to another
one with a sign (for instance `1 ⊗ σz` becomes `σz ⊗ σz` and `σx ⊗ σz` becomes `-σy ⊗ σy`).
These two maps meet `SwapAndCnot`. So the cited Lemma 7 holds in quantum theory with the
actual gates; this is a check by direct computation, not a proof of Lemma 7 from the axioms. -/
theorem swapAndCnot_of_gates (S C : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (hS : ∀ p q, S p q = if p = q.swap then 1 else 0)
    (hC : ∀ p q, C p q = if p = (q.1, q.2 + q.1) then 1 else 0) :
    Sᴴ * S = 1 ∧ Cᴴ * C = 1 ∧
      ∃ gs gc : Pair 2 →ₗ[ℝ] Pair 2,
        (∀ ρ, blochPair (S * ρ * Sᴴ) = gs (blochPair ρ)) ∧
        (∀ ρ, blochPair (C * ρ * Cᴴ) = gc (blochPair ρ)) ∧ SwapAndCnot {gs, gc} := by
  obtain rfl : S = permGate Prod.swap := Matrix.ext hS
  obtain rfl : C = permGate cnotIdx := Matrix.ext hC
  refine ⟨permGate_unitary Prod.swap_swap, permGate_unitary cnot_invol, swapMap, cnotMap,
    swap_blochPair, cnot_blochPair, ⟨swapMap, Or.inl rfl, swap_poles⟩,
    ⟨cnotMap, Or.inr rfl, cnot_poles⟩⟩

/-! ## The witness for Lemma 8 -/

private theorem frob_eq_trace {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) :
    ∑ i, ∑ j, M i j * M i j = (M * Mᵀ).trace := by
  simp [Matrix.trace, Matrix.mul_apply]

/-- **The hypotheses of `reversible_keeps_length` can hold together, with two qubits.** Take
for `B` the ordinary dot product of triples, and for `𝒢` the set made of the local rotations
`localPair A A'`, the SWAP gate and the CNOT gate, the last two acting on triples as in
`swapAndCnot_of_gates`. Then `B` is positive and kept by every change in `𝒢`, `𝒢` holds every
pair of local rotations, and `𝒢` meets `SwapAndCnot`. The SWAP and CNOT maps are shown here to
be the actions of the quantum gates, and each `localPair A A'` is the action of a product
`U ⊗ V` of one-qubit unitaries by `PairLocal.exists_unitary_of_rotations`. So every change in
`𝒢` is the action of a two-qubit unitary. -/
theorem reversible_keeps_length_hypotheses_hold :
    ∃ (B : Pair 2 →ₗ[ℝ] Pair 2 →ₗ[ℝ] ℝ) (𝒢 : Set (Pair 2 →ₗ[ℝ] Pair 2)),
      (∀ v, v ≠ 0 → 0 < B v v) ∧ (∀ g ∈ 𝒢, ∀ u v, B (g u) (g v) = B u v) ∧
      (∀ A ∈ rotationsThree, ∀ A' ∈ rotationsThree, localPair A A' ∈ 𝒢) ∧ SwapAndCnot 𝒢 := by
  have hrot : ∀ A ∈ rotationsThree, ∀ A' ∈ rotationsThree, ∀ ω,
      dotB (localPair A A' ω) (localPair A A' ω) = dotB ω ω := by
    intro A hA A' hA' ω
    have hAo := rotation_transpose_mul hA
    have hA'o := rotation_transpose_mul hA'
    simp only [dotB_apply, localPair, LinearMap.coe_mk, AddHom.coe_mk]
    rw [orthogonal_dotProduct hAo, orthogonal_dotProduct hA'o,
      frob_eq_trace (A * ω.2.2 * A'ᵀ), frob_eq_trace ω.2.2]
    have e : A * ω.2.2 * A'ᵀ * (A * ω.2.2 * A'ᵀ)ᵀ = A * (ω.2.2 * ω.2.2ᵀ) * Aᵀ := by
      rw [transpose_mul, transpose_mul, transpose_transpose]
      calc A * ω.2.2 * A'ᵀ * (A' * (ω.2.2ᵀ * Aᵀ))
          = A * ω.2.2 * (A'ᵀ * A') * (ω.2.2ᵀ * Aᵀ) := by simp only [Matrix.mul_assoc]
        _ = A * (ω.2.2 * ω.2.2ᵀ) * Aᵀ := by
          rw [hA'o, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
    rw [e, trace_mul_comm (A * (ω.2.2 * ω.2.2ᵀ)) Aᵀ, ← Matrix.mul_assoc Aᵀ A, hAo,
      Matrix.one_mul]
  have hswap : ∀ ω, dotB (swapMap ω) (swapMap ω) = dotB ω ω := by
    intro ω
    simp only [dotB_apply, swapMap_apply, transpose_apply]
    have e : ∑ i, ∑ j, ω.2.2 j i * ω.2.2 j i = ∑ i, ∑ j, ω.2.2 i j * ω.2.2 i j :=
      Finset.sum_comm
    rw [e]
    ring
  have hcnot : ∀ ω, dotB (cnotMap ω) (cnotMap ω) = dotB ω ω := by
    intro ω
    simp only [dotB_apply, cnotMap, LinearMap.coe_mk, AddHom.coe_mk, dotProduct,
      Fintype.sum_sum_type, Fin.sum_univ_two, Finset.univ_unique, Finset.sum_singleton,
      Sum.elim_inl, Sum.elim_inr, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  refine ⟨dotB, {g | (∃ A ∈ rotationsThree, ∃ A' ∈ rotationsThree, g = localPair A A') ∨
    g = swapMap ∨ g = cnotMap}, ?_, ?_, ?_, ?_⟩
  · intro v hv
    exact lt_of_le_of_ne (dotB_self_nonneg v) fun h => hv (eq_zero_of_dotB_self h.symm)
  · intro g hg u v
    have hg' : ∀ ω, dotB (g ω) (g ω) = dotB ω ω := by
      rcases hg with ⟨A, hA, A', hA', rfl⟩ | rfl | rfl
      · exact hrot A hA A' hA'
      · exact hswap
      · exact hcnot
    have h1 := hg' (u + v)
    have h2 := hg' u
    have h3 := hg' v
    simp only [map_add, LinearMap.add_apply] at h1
    rw [dotB_comm (g v) (g u), dotB_comm v u] at h1
    linarith
  · intro A hA A' hA'
    exact Or.inl ⟨A, hA, A', hA', rfl⟩
  · exact ⟨⟨swapMap, Or.inr (Or.inl rfl), swap_poles⟩, ⟨cnotMap, Or.inr (Or.inr rfl), cnot_poles⟩⟩

/-! ## A plane of tables kept by rotations on both sides -/

/-- The quarter turn of the plane. -/
private def qTurn : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]

/-- The part of a table that commutes with turns. -/
private def rotPart (M : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / 2 : ℝ) • (M + qTurn * M * qTurnᵀ)

/-- The part of a table that is a reflection. -/
private def refPart (M : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / 2 : ℝ) • (M - qTurn * M * qTurnᵀ)

private theorem qTurn_mem : qTurn ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ := by
  rw [mem_rotations_iff]
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [qTurn, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [qTurn, det_fin_two]

private theorem split_parts (M : Matrix (Fin 2) (Fin 2) ℝ) : M = rotPart M + refPart M := by
  ext i j
  simp only [rotPart, refPart, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
    smul_eq_mul]
  ring

private theorem rotPart_eq (M : Matrix (Fin 2) (Fin 2) ℝ) :
    rotPart M = !![(M 0 0 + M 1 1) / 2, (M 0 1 - M 1 0) / 2;
      (M 1 0 - M 0 1) / 2, (M 0 0 + M 1 1) / 2] := by
  ext i j
  simp only [rotPart, qTurn, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, transpose_apply,
    Fin.sum_univ_two, smul_eq_mul]
  fin_cases i <;> fin_cases j <;> simp <;> ring

private theorem refPart_eq (M : Matrix (Fin 2) (Fin 2) ℝ) :
    refPart M = !![(M 0 0 - M 1 1) / 2, (M 0 1 + M 1 0) / 2;
      (M 1 0 + M 0 1) / 2, (M 1 1 - M 0 0) / 2] := by
  ext i j
  simp only [refPart, qTurn, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, transpose_apply,
    Fin.sum_univ_two, smul_eq_mul]
  fin_cases i <;> fin_cases j <;> simp <;> ring

private theorem rotPart_entries (M : Matrix (Fin 2) (Fin 2) ℝ) :
    rotPart M 1 1 = rotPart M 0 0 ∧ rotPart M 1 0 = -rotPart M 0 1 := by
  rw [rotPart_eq]
  exact ⟨rfl, by show (M 1 0 - M 0 1) / 2 = -((M 0 1 - M 1 0) / 2); ring⟩

private theorem refPart_mem (M : Matrix (Fin 2) (Fin 2) ℝ) : refPart M ∈ reflections := by
  rw [mem_reflections, refPart_eq]
  refine ⟨?_, ?_⟩ <;> simp <;> ring

private theorem ne_zero_entries {r : Matrix (Fin 2) (Fin 2) ℝ} {p q : ℝ}
    (hr : r = !![p, -q; q, p] ∨ r = !![p, q; q, -p]) (hr0 : r ≠ 0) : p ^ 2 + q ^ 2 ≠ 0 := by
  intro h
  have hp : p = 0 := by nlinarith [sq_nonneg p, sq_nonneg q]
  have hq : q = 0 := by nlinarith [sq_nonneg p, sq_nonneg q]
  subst hp hq
  apply hr0
  rcases hr with rfl | rfl <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp

/-- **A plane of tables kept by rotations on both sides.** Let `P` be a space of 2 by 2 tables
that is neither zero nor all tables, carried into itself by `M ↦ R M Sᵀ` for all rotations
`R`, `S` of the plane. Then `P` is the plane of reflections `[[a, b], [b, -a]]`, or the plane
of tables `[[a, -b], [b, a]]` (rotations times a scale). In particular no such space has one
or three dimensions.

The proof uses only the quarter turn `J`. The map `M ↦ J M Jᵀ` is `+1` on the second plane and
`-1` on the first, so `P` holds both parts of each of its tables. A nonzero table in either
plane, together with `J` times it, spans that whole plane. Both planes together would give all
four dimensions; neither would give zero. -/
theorem invariant_plane_cases (P : Submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ))
    (hinv : ∀ R ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ,
      ∀ S ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ, ∀ M ∈ P, R * M * Sᵀ ∈ P)
    (hne0 : P ≠ ⊥) (hne1 : P ≠ ⊤) :
    P = reflections ∨ ∀ M, M ∈ P ↔ M 1 1 = M 0 0 ∧ M 1 0 = -M 0 1 := by
  have hJM : ∀ M ∈ P, qTurn * M ∈ P := fun M hM => by
    simpa using hinv qTurn qTurn_mem 1 one_mem_rotations M hM
  have hrot : ∀ M ∈ P, rotPart M ∈ P := fun M hM =>
    P.smul_mem _ (P.add_mem hM (hinv qTurn qTurn_mem qTurn qTurn_mem M hM))
  have hrefP : ∀ M ∈ P, refPart M ∈ P := fun M hM =>
    P.smul_mem _ (P.sub_mem hM (hinv qTurn qTurn_mem qTurn qTurn_mem M hM))
  -- A nonzero table of the second kind spans that plane.
  have hspanRot : ∀ r ∈ P, r 1 1 = r 0 0 → r 1 0 = -r 0 1 → r ≠ 0 →
      ∀ X : Matrix (Fin 2) (Fin 2) ℝ, X 1 1 = X 0 0 → X 1 0 = -X 0 1 → X ∈ P := by
    intro r hr r1 r2 hr0 X x1 x2
    have hr' : r = !![r 0 0, -r 1 0; r 1 0, r 0 0] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp <;> linarith
    have hX' : X = !![X 0 0, -X 1 0; X 1 0, X 0 0] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp <;> linarith
    have hD := ne_zero_entries (Or.inl hr') hr0
    have e : X = ((X 0 0 * r 0 0 + X 1 0 * r 1 0) / (r 0 0 ^ 2 + r 1 0 ^ 2)) • r +
        ((X 1 0 * r 0 0 - X 0 0 * r 1 0) / (r 0 0 ^ 2 + r 1 0 ^ 2)) • (qTurn * r) := by
      generalize r 0 0 = p at hr' hD ⊢
      generalize r 1 0 = q at hr' hD ⊢
      generalize X 0 0 = a at hX' ⊢
      generalize X 1 0 = b at hX' ⊢
      subst hX' hr'
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [qTurn] <;> field_simp <;> ring
    rw [e]
    exact P.add_mem (P.smul_mem _ hr) (P.smul_mem _ (hJM r hr))
  -- A nonzero reflection spans the plane of reflections.
  have hspanRef : ∀ r ∈ P, r ∈ reflections → r ≠ 0 → ∀ X ∈ reflections, X ∈ P := by
    intro r hr hrR hr0 X hXR
    obtain ⟨r1, r2⟩ := mem_reflections.mp hrR
    obtain ⟨x1, x2⟩ := mem_reflections.mp hXR
    have hr' : r = !![r 0 0, r 0 1; r 0 1, -r 0 0] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp <;> linarith
    have hX' : X = !![X 0 0, X 0 1; X 0 1, -X 0 0] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp <;> linarith
    have hD := ne_zero_entries (Or.inr hr') hr0
    have e : X = ((X 0 0 * r 0 0 + X 0 1 * r 0 1) / (r 0 0 ^ 2 + r 0 1 ^ 2)) • r +
        ((X 0 1 * r 0 0 - X 0 0 * r 0 1) / (r 0 0 ^ 2 + r 0 1 ^ 2)) • (qTurn * r) := by
      generalize r 0 0 = p at hr' hD ⊢
      generalize r 0 1 = q at hr' hD ⊢
      generalize X 0 0 = a at hX' ⊢
      generalize X 0 1 = b at hX' ⊢
      subst hX' hr'
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [qTurn] <;> field_simp <;> ring
    rw [e]
    exact P.add_mem (P.smul_mem _ hr) (P.smul_mem _ (hJM r hr))
  by_cases hA : ∃ M ∈ P, rotPart M ≠ 0
  · obtain ⟨M, hM, hM0⟩ := hA
    have hRotSub := hspanRot (rotPart M) (hrot M hM) (rotPart_entries M).1
      (rotPart_entries M).2 hM0
    by_cases hB : ∃ M ∈ P, refPart M ≠ 0
    · exfalso
      obtain ⟨M', hM', hM'0⟩ := hB
      have hRefSub := hspanRef (refPart M') (hrefP M' hM') (refPart_mem M') hM'0
      have htop : P = ⊤ := by
        rw [eq_top_iff]
        intro X _
        rw [split_parts X]
        exact P.add_mem (hRotSub _ (rotPart_entries X).1 (rotPart_entries X).2)
          (hRefSub _ (refPart_mem X))
      exact hne1 htop
    · push Not at hB
      right
      intro X
      constructor
      · intro hX
        have e := split_parts X
        rw [hB X hX, add_zero] at e
        rw [e]
        exact rotPart_entries X
      · rintro ⟨x1, x2⟩
        exact hRotSub X x1 x2
  · push Not at hA
    by_cases hB : ∃ M ∈ P, refPart M ≠ 0
    · obtain ⟨M', hM', hM'0⟩ := hB
      have hRefSub := hspanRef (refPart M') (hrefP M' hM') (refPart_mem M') hM'0
      left
      ext X
      constructor
      · intro hX
        have e := split_parts X
        rw [hA X hX, zero_add] at e
        rw [e]
        exact refPart_mem X
      · exact hRefSub X
    · push Not at hB
      exfalso
      have hbot : P = ⊥ := by
        rw [eq_bot_iff]
        intro X hX
        rw [Submodule.mem_bot, split_parts X, hA X hX, hB X hX, add_zero]
      exact hne0 hbot

/-- **The hypotheses of `invariant_plane_cases` can hold.** The plane of reflections, which is
the plane of tables of two qubits (`qubitPairs`), is kept by rotations on both sides and is
neither zero nor all tables. -/
theorem invariant_plane_cases_hypotheses_hold :
    (∀ R ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ,
      ∀ S ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ, ∀ M ∈ reflections, R * M * Sᵀ ∈ reflections) ∧
    reflections ≠ ⊥ ∧ reflections ≠ ⊤ :=
  ⟨fun _ hR _ hS _ hM => reflections_right (transpose_mem_rotations hS) (reflections_left hR hM),
    reflections_invariant.2.2.1, reflections_invariant.2.2.2.1⟩

/-! ## The shared bit is the round qubit -/

private theorem dotB_shape (s s' : ℝ) (M M' : Matrix (Fin 2) (Fin 2) ℝ) :
    dotB (shape s M) (shape s' M') = 2 * (s * s') + 1 + ∑ i, ∑ j, M i j * M' i j := by
  simp [dotB_apply, shape, dotProduct, Fintype.sum_sum_type, pole, Fin.sum_univ_two]
  ring

private theorem dotB_layout (s s' : ℝ) (M M' : Matrix (Fin 2) (Fin 2) ℝ) :
    dotB (layout (s, M)) (layout (s', M')) = 2 * (s * s') + ∑ i, ∑ j, M i j * M' i j := by
  simp [dotB_apply, layout_apply, dotProduct, Fintype.sum_sum_type, pole, Fin.sum_univ_two]
  ring

private theorem shape_eq_layout_add' (s : ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ) :
    shape s M = layout (s, M) + shape 0 0 := by
  simp only [shape, layout_apply, Prod.mk_add_mk, zero_smul, add_zero, zero_add,
    Matrix.fromBlocks_add]

private theorem vecMulVec_pole :
    Matrix.vecMulVec (pole 2) (pole 2) =
      Matrix.fromBlocks 1 0 0 (0 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext a b
  rcases a with ⟨⟩ | a <;> rcases b with ⟨⟩ | b <;> simp [pole, vecMulVec_apply]

private theorem p00_eq :
    ((pole 2, pole 2, Matrix.vecMulVec (pole 2) (pole 2)) : Pair 2) = shape 1 0 := by
  rw [vecMulVec_pole]
  simp [shape]

private theorem p11_eq :
    ((-pole 2, -pole 2, Matrix.vecMulVec (-pole 2) (-pole 2)) : Pair 2) = shape (-1) 0 := by
  rw [neg_vecMulVec, vecMulVec_neg, neg_neg, vecMulVec_pole]
  simp [shape]

/-- A point of the unit sphere is not inside a segment of the unit ball. -/
private theorem eq_of_mem_openSegment_unit {a b u : Coord 2 → ℝ} (ha : a ⬝ᵥ a ≤ 1)
    (hb : b ⬝ᵥ b ≤ 1) (hu : u ⬝ᵥ u = 1) (h : u ∈ openSegment ℝ a b) : a = u := by
  obtain ⟨t, s, ht, hs, hts, rfl⟩ := h
  have e1 : (t • a + s • b) ⬝ᵥ (t • a + s • b) =
      t * t * (a ⬝ᵥ a) + 2 * (t * s) * (a ⬝ᵥ b) + s * s * (b ⬝ᵥ b) := by
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      dotProduct_comm b a]
    ring
  have e2 : (a - b) ⬝ᵥ (a - b) = a ⬝ᵥ a - 2 * (a ⬝ᵥ b) + b ⬝ᵥ b := by
    simp only [sub_dotProduct, dotProduct_sub, dotProduct_comm b a]
    ring
  have key : t * s * ((a - b) ⬝ᵥ (a - b)) = t * (a ⬝ᵥ a) + s * (b ⬝ᵥ b) - 1 := by
    rw [e2, ← hu, e1]
    linear_combination (t * (a ⬝ᵥ a) + s * (b ⬝ᵥ b)) * hts
  have h0 := sum_sq_nonneg (a - b)
  have h1 : t * (a ⬝ᵥ a) ≤ t := by nlinarith
  have h2 : s * (b ⬝ᵥ b) ≤ s := by nlinarith
  have h3 : t * s * ((a - b) ⬝ᵥ (a - b)) ≤ 0 := by linarith
  have h4 : (a - b) ⬝ᵥ (a - b) ≤ 0 := by
    by_contra hc
    push Not at hc
    have := mul_pos (mul_pos ht hs) hc
    linarith
  have hab : a = b := sub_eq_zero.mp (dotProduct_self_eq_zero.mp (le_antisymm h4 h0))
  subst hab
  rw [← add_smul, hts, one_smul]

/-- An injective straight-line map carries each point of the unit sphere to an extreme point of
the image of the unit ball. -/
private theorem image_mem_extremePoints (f : (Coord 2 → ℝ) →ᵃ[ℝ] Pair 2)
    (hf : Function.Injective f) {u : Coord 2 → ℝ} (hu : u ⬝ᵥ u = 1) :
    f u ∈ (f '' unitBall 2).extremePoints ℝ := by
  refine ⟨⟨u, hu.le, rfl⟩, ?_⟩
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hseg
  rw [← image_openSegment] at hseg
  obtain ⟨z, hz, hzu⟩ := hseg
  obtain rfl := hf hzu
  rw [eq_of_mem_openSegment_unit ha hb hu hz]

private theorem exists_unit_smul (u : Coord 2 → ℝ) :
    ∃ r : ℝ, ∃ v : Coord 2 → ℝ, v ⬝ᵥ v = 1 ∧ u = r • v ∧ r * r = u ⬝ᵥ u := by
  by_cases hu : u = 0
  · exact ⟨0, pole 2, pole_dotProduct_pole, by simp [hu], by simp [hu]⟩
  · have hpos : 0 < u ⬝ᵥ u :=
      lt_of_le_of_ne (sum_sq_nonneg u) fun h => hu (dotProduct_self_eq_zero.mp h.symm)
    set r := Real.sqrt (u ⬝ᵥ u) with hrdef
    have hr : 0 < r := Real.sqrt_pos.mpr hpos
    have hr0 : r ≠ 0 := hr.ne'
    have hrr : r * r = u ⬝ᵥ u := Real.mul_self_sqrt hpos.le
    refine ⟨r, r⁻¹ • u, ?_, ?_, hrr⟩
    · rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← hrr]
      field_simp
    · rw [smul_smul, mul_inv_cancel₀ hr0, one_smul]

/-- The mirror of the second chart, on a state of the shared bit. -/
private theorem mirror_shape (s : ℝ) (N : Matrix (Fin 2) (Fin 2) ℝ) :
    localPair 1 (aboutPole !![1, 0; 0, -1]) (shape s N) = shape s (N * !![1, 0; 0, -1]) := by
  have h1 : (1 : Matrix (Coord 2) (Coord 2) ℝ) = aboutPole 1 := by
    simp [aboutPole, Matrix.fromBlocks_one]
  have hF : (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℝ)ᵀ = !![1, 0; 0, -1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [h1, ← turn_eq_localPair, turn_shape, Matrix.one_mul, hF]

/-- **The shared bit is the round qubit** (Masanes and Mueller, Section IV G after Theorem 5,
eqs. (35) to (37), d = 3, with the radius).

Assume nonnegative odds for product measurements (`hP`), the subspace conditions for the pair (`hSubspace`: the shared
bit is a straight-line image of the unit ball of a bit), and that each ball can be turned
about its pole by every rotation (`hL`). Assume that the two products "both read 0" and "both
read 1" are states (`h00`, `h11`). Finally assume that every extreme state of the shared bit
has length 3. This file does not prove this last assumption; `PairStates.length_of_extreme`
does, and `PairStates.pair_is_two_qubits` uses it. It follows from three facts: the
reversible changes keep length (`reversible_keeps_length`); by pure-state reachability they carry the product "both
read 0", which has length 3, to every extreme state of `𝒮`; and every extreme state of the
shared bit is an extreme state of `𝒮`, because the shared bit is a face of `𝒮` (the states
on which the measurement "01 or 10" never fires). Then the shared bit is exactly
the shared bit of two qubits, `qubitShared`, or its mirror image under the reflection
`diag(1, -1)` of the plane across the pole of the second ball, which is a relabeling of that
ball's chart.

The proof differs from the paper. Write the chart of the subspace conditions as `u ↦ c + L u`. Length 3 at `u` and
at `-u` makes `c` orthogonal to every `L u`. The products "both 0" and "both 1" lie in the
shared bit, which puts `c` at the middle point `shape 0 0` and so `|L u|² = 2 |u|²`. The tables
of the shared bit form a plane kept by rotations on both sides, and `invariant_plane_cases`
names the two possible planes. -/
theorem shared_is_qubit {𝒮 : Set (Pair 2)} (hP : Nonneg 𝒮) (hSubspace : SharedIsBit 𝒮)
    (hL : ∀ R ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ,
      ∀ S ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ, ∀ ω ∈ 𝒮, turn R S ω ∈ 𝒮)
    (h00 : ((pole 2, pole 2, Matrix.vecMulVec (pole 2) (pole 2)) : Pair 2) ∈ 𝒮)
    (h11 : ((-pole 2, -pole 2, Matrix.vecMulVec (-pole 2) (-pole 2)) : Pair 2) ∈ 𝒮)
    (hlen : ∀ ω ∈ (sharedBit 𝒮).extremePoints ℝ,
      ω.1 ⬝ᵥ ω.1 + ω.2.1 ⬝ᵥ ω.2.1 + ∑ i, ∑ j, ω.2.2 i j * ω.2.2 i j = 3) :
    sharedBit 𝒮 = qubitShared ∨
      sharedBit 𝒮 = localPair 1 (aboutPole !![1, 0; 0, -1]) '' qubitShared := by
  have hdim := sharedBit_dimension hSubspace
  have hb := tables_bounds hP hdim
  have hinv : ∀ R ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ,
      ∀ S ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ, ∀ M ∈ tables 𝒮, R * M * Sᵀ ∈ tables 𝒮 :=
    fun R hR S hS M hM => tables_mul_mem hP hL hR hS hM
  obtain ⟨f, hf, hfK⟩ := hSubspace
  have hfu : ∀ u, f u = f.linear u + f 0 := by
    intro u
    have h := f.linear_apply_vsub u 0
    rw [vsub_eq_sub, vsub_eq_sub, sub_zero] at h
    rw [h]
    abel
  have hmemK : ∀ u : Coord 2 → ℝ, u ⬝ᵥ u ≤ 1 → f u ∈ sharedBit 𝒮 := fun u hu => by
    rw [← hfK]
    exact ⟨u, hu, rfl⟩
  have hexp : ∀ v w : Pair 2, dotB (v + w) (v + w) = dotB v v + 2 * dotB w v + dotB w w := by
    intro v w
    simp only [map_add, LinearMap.add_apply]
    rw [dotB_comm v w]
    ring
  -- Length 3 on the unit sphere.
  have h3 : ∀ u : Coord 2 → ℝ, u ⬝ᵥ u = 1 →
      dotB (f.linear u + f 0) (f.linear u + f 0) = 3 := by
    intro u hu
    rw [← hfu]
    have h := hlen (f u) (by rw [← hfK]; exact image_mem_extremePoints f hf hu)
    rw [← dotB_apply] at h
    exact h
  have horth1 : ∀ u : Coord 2 → ℝ, u ⬝ᵥ u = 1 → dotB (f 0) (f.linear u) = 0 ∧
      dotB (f.linear u) (f.linear u) = 3 - dotB (f 0) (f 0) := by
    intro u hu
    have h1 := h3 u hu
    have h2 := h3 (-u) (by rw [neg_dotProduct, dotProduct_neg, neg_neg, hu])
    rw [hexp] at h1 h2
    simp only [map_neg, LinearMap.neg_apply, neg_neg] at h2
    refine ⟨by linarith, by linarith⟩
  have horth : ∀ u, dotB (f 0) (f.linear u) = 0 := by
    intro u
    obtain ⟨r, v, hv, rfl, -⟩ := exists_unit_smul u
    rw [map_smul, map_smul, (horth1 v hv).1, smul_zero]
  -- The center.
  have hcK : f 0 ∈ sharedBit 𝒮 := hmemK 0 (by simp)
  have hp00K : shape 1 0 ∈ sharedBit 𝒮 := ⟨by rw [← p00_eq]; exact h00, weight_shape 1 0⟩
  have hp11K : shape (-1) 0 ∈ sharedBit 𝒮 := ⟨by rw [← p11_eq]; exact h11, weight_shape (-1) 0⟩
  have hdiff : ∀ ω ∈ sharedBit 𝒮, dotB (f 0) ω = dotB (f 0) (f 0) := by
    intro ω hω
    rw [← hfK] at hω
    obtain ⟨u, -, rfl⟩ := hω
    rw [hfu u, map_add, horth, zero_add]
  obtain ⟨s0, M0, hcs⟩ := sharedBit_shape hP hcK
  have e1 := hdiff _ hp00K
  have e2 := hdiff _ hp11K
  rw [hcs, dotB_shape, dotB_shape] at e1 e2
  simp only [Matrix.zero_apply, mul_zero, Finset.sum_const_zero, add_zero] at e1 e2
  have hs0 : s0 = 0 := by linarith
  subst hs0
  have hM0 : M0 = 0 := eq_zero_of_sum_sum_sq (by linarith)
  subst hM0
  have hcc : dotB (f 0) (f 0) = 1 := by
    rw [hcs, dotB_shape]
    simp
  have hLL : ∀ u, dotB (f.linear u) (f.linear u) = 2 * (u ⬝ᵥ u) := by
    intro u
    obtain ⟨r, v, hv, rfl, hr⟩ := exists_unit_smul u
    rw [← hr]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    rw [(horth1 v hv).2, hcc]
    ring
  -- The states of the shared bit, in terms of the tables.
  have hspan : vectorSpan ℝ (sharedBit 𝒮) ≤ LinearMap.range f.linear := by
    rw [← hfK, ← AffineMap.map_vectorSpan]
    exact LinearMap.map_le_range
  have hup : layout ((1 : ℝ), (0 : Matrix (Fin 2) (Fin 2) ℝ)) ∈ vectorSpan ℝ (sharedBit 𝒮) := by
    have h := vsub_mem_vectorSpan ℝ hp00K hp11K
    rw [vsub_eq_sub, shape_sub_shape] at h
    have e : layout ((1 : ℝ), (0 : Matrix (Fin 2) (Fin 2) ℝ)) =
        (1 / 2 : ℝ) • layout (1 - -1, (0 : Matrix (Fin 2) (Fin 2) ℝ) - 0) := by
      rw [← map_smul]
      congr 1
      refine Prod.ext ?_ ?_ <;> norm_num
    rw [e]
    exact Submodule.smul_mem _ _ h
  have hchar : ∀ ω, ω ∈ sharedBit 𝒮 ↔ ∃ (s : ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ),
      M ∈ tables 𝒮 ∧ 2 * (s * s) + ∑ i, ∑ j, M i j * M i j ≤ 2 ∧ ω = shape s M := by
    intro ω
    constructor
    · intro hω
      obtain ⟨s, M, rfl⟩ := sharedBit_shape hP hω
      refine ⟨s, M, ?_, ?_, rfl⟩
      · have h1 := vsub_mem_vectorSpan ℝ hω hcK
        rw [vsub_eq_sub, hcs, shape_sub_shape] at h1
        have e : across M = layout (s - 0, M - 0) - s • layout ((1 : ℝ), (0 : Matrix _ _ ℝ)) := by
          rw [← map_smul, ← map_sub, ← layout_zero_left]
          congr 1
          refine Prod.ext ?_ ?_ <;> simp
        show across M ∈ vectorSpan ℝ (sharedBit 𝒮)
        rw [e]
        exact Submodule.sub_mem _ h1 (Submodule.smul_mem _ _ hup)
      · rw [← hfK] at hω
        obtain ⟨u, hu, hfu'⟩ := hω
        have hu' : u ⬝ᵥ u ≤ 1 := hu
        have h : dotB (f u) (f u) = dotB (shape s M) (shape s M) := by rw [hfu']
        rw [hfu u, hexp, horth, hLL, hcc, dotB_shape] at h
        linarith
    · rintro ⟨s, M, hM, hle, rfl⟩
      have hv : layout (s, M) ∈ vectorSpan ℝ (sharedBit 𝒮) := by
        have e : layout (s, M) = s • layout ((1 : ℝ), (0 : Matrix _ _ ℝ)) + across M := by
          rw [← map_smul, ← layout_zero_left, ← map_add]
          congr 1
          refine Prod.ext ?_ ?_ <;> simp
        rw [e]
        exact Submodule.add_mem _ (Submodule.smul_mem _ _ hup) hM
      obtain ⟨u, hu⟩ := hspan hv
      have hdot := hLL u
      rw [hu, dotB_layout] at hdot
      have hu1 : u ⬝ᵥ u ≤ 1 := by linarith
      have h := hmemK u hu1
      rwa [hfu u, hu, hcs, ← shape_eq_layout_add'] at h
  have hne0 : tables 𝒮 ≠ ⊥ := fun h => by
    have h2 := hb.1
    rw [h, finrank_bot] at h2
    omega
  have hne1 : tables 𝒮 ≠ ⊤ := fun h => by
    have h2 := hb.2
    rw [h, finrank_top, Module.finrank_matrix] at h2
    simp at h2
  rcases invariant_plane_cases (tables 𝒮) hinv hne0 hne1 with hT | hT
  · left
    ext ω
    rw [hchar]
    constructor
    · rintro ⟨s, M, hM, hle, rfl⟩
      rw [hT] at hM
      obtain ⟨m1, m2⟩ := mem_reflections.mp hM
      refine ⟨s, (M 0 0, M 0 1), ?_, by rw [← eq_of_mem_reflections hM]⟩
      show s ^ 2 + M 0 0 ^ 2 + M 0 1 ^ 2 ≤ 1
      simp only [Fin.sum_univ_two] at hle
      have m3 : M 1 1 = -M 0 0 := by linarith
      rw [m3, ← m2] at hle
      nlinarith
    · rintro ⟨s, p, hle, rfl⟩
      refine ⟨s, reflectionOf p, hT ▸ ⟨p, rfl⟩, ?_, rfl⟩
      simp [reflectionOf_apply, Fin.sum_univ_two]
      nlinarith
  · right
    ext ω
    rw [hchar]
    constructor
    · rintro ⟨s, M, hM, hle, rfl⟩
      obtain ⟨m1, m2⟩ := (hT M).mp hM
      refine ⟨shape s (reflectionOf (M 0 0, M 1 0)), ⟨s, (M 0 0, M 1 0), ?_, rfl⟩, ?_⟩
      · show s ^ 2 + M 0 0 ^ 2 + M 1 0 ^ 2 ≤ 1
        simp only [Fin.sum_univ_two] at hle
        rw [m1, m2] at hle
        rw [m2]
        nlinarith
      · rw [mirror_shape]
        congr 1
        ext i j
        fin_cases i <;> fin_cases j <;> simp [reflectionOf_apply, Matrix.mul_apply, Fin.sum_univ_two] <;>
          linarith
    · rintro ⟨_, ⟨s, p, hle, rfl⟩, rfl⟩
      rw [mirror_shape]
      refine ⟨s, reflectionOf p * !![1, 0; 0, -1], (hT _).mpr ?_, ?_, rfl⟩
      · simp [reflectionOf_apply, Matrix.mul_apply, Fin.sum_univ_two]
      · simp [reflectionOf_apply, Matrix.mul_apply, Fin.sum_univ_two]
        nlinarith

/-- **The hypotheses of `shared_is_qubit` hold for two qubits.** The states of two qubits,
`qubitPairs`, give nonnegative odds to product measurements, meet the subspace conditions for the pair, can be
turned about the poles, contain the products "both 0" and "both 1", and every extreme state of
their shared bit has length 3. -/
theorem qubitPairs_meets_shared_hypotheses :
    Nonneg qubitPairs ∧ SharedIsBit qubitPairs ∧
    (∀ R ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ,
      ∀ S ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ, ∀ ω ∈ qubitPairs, turn R S ω ∈ qubitPairs) ∧
    ((pole 2, pole 2, Matrix.vecMulVec (pole 2) (pole 2)) : Pair 2) ∈ qubitPairs ∧
    ((-pole 2, -pole 2, Matrix.vecMulVec (-pole 2) (-pole 2)) : Pair 2) ∈ qubitPairs ∧
    ∀ ω ∈ (sharedBit qubitPairs).extremePoints ℝ,
      ω.1 ⬝ᵥ ω.1 + ω.2.1 ⬝ᵥ ω.2.1 + ∑ i, ∑ j, ω.2.2 i j * ω.2.2 i j = 3 := by
  refine ⟨weight_nonneg_of_products qubitPairs_products, qubitPairs_sharedIsBit,
    qubitPairs_turn, ?_, ?_, ?_⟩
  · rw [p00_eq]
    exact qubitShared_subset ⟨1, 0, by norm_num, by rw [map_zero]⟩
  · rw [p11_eq]
    exact qubitShared_subset ⟨-1, 0, by norm_num, by rw [map_zero]⟩
  · rw [sharedBit_qubitPairs]
    rintro ω ⟨⟨s, p, hle, rfl⟩, hext⟩
    have hsph : s ^ 2 + p.1 ^ 2 + p.2 ^ 2 = 1 := by
      by_contra hne
      have hlt := lt_of_le_of_ne hle hne
      set ε := (1 - (s ^ 2 + p.1 ^ 2 + p.2 ^ 2)) / 4 with hε
      have hε0 : 0 < ε := by rw [hε]; linarith
      have hs1 : s ≤ 1 := by nlinarith [sq_nonneg p.1, sq_nonneg p.2]
      have hs2 : -1 ≤ s := by nlinarith [sq_nonneg p.1, sq_nonneg p.2]
      have hε1 : ε ≤ 1 / 4 := by
        rw [hε]
        nlinarith [sq_nonneg s, sq_nonneg p.1, sq_nonneg p.2]
      have hω1 : shape (s + ε) (reflectionOf p) ∈ qubitShared :=
        ⟨s + ε, p, by nlinarith [mul_nonneg hε0.le (by linarith : (0 : ℝ) ≤ 4 - 2 * s - ε)], rfl⟩
      have hω2 : shape (s - ε) (reflectionOf p) ∈ qubitShared :=
        ⟨s - ε, p, by nlinarith [mul_nonneg hε0.le (by linarith : (0 : ℝ) ≤ 4 + 2 * s - ε)], rfl⟩
      have hseg : shape s (reflectionOf p) ∈
          openSegment ℝ (shape (s + ε) (reflectionOf p)) (shape (s - ε) (reflectionOf p)) := by
        refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · simp only [shape, Prod.fst_add, Prod.smul_fst]
          rw [smul_smul, smul_smul, ← add_smul]
          congr 1
          ring
        · simp only [shape, Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst]
          rw [smul_smul, smul_smul, ← add_smul]
          congr 1
          ring
        · simp only [shape, Prod.snd_add, Prod.smul_snd]
          rw [← add_smul]
          norm_num
      have := (shape_inj (hext hω1 hω2 hseg)).1
      linarith
    rw [← dotB_apply, dotB_shape]
    simp [reflectionOf_apply, Fin.sum_univ_two]
    nlinarith
end

end Theory.PairLength
