import FromAxioms.ClassicalContinuity

/-!
# Trace distance and projective readings

Split the Hermitian difference into its positive and negative spectral
parts. Each has mass equal to the trace distance. Reading the two states
in any one orthonormal basis cannot increase this distance, and a basis
diagonalizing the difference attains it.
-/

namespace FromAxioms.TraceDistance

open Matrix Real Shannon ClassicalContinuity
open scoped ComplexOrder
noncomputable section

variable {n : Type*} [Fintype n] [DecidableEq n] {ρ σ : Matrix n n ℂ}

/-- Probabilities in the basis given by the columns of `U`. -/
def readIn (U : Matrix.unitaryGroup n ℂ) (ρ : Matrix n n ℂ) (i : n) :=
  ((star (U : Matrix n n ℂ) * ρ * U) i i).re

theorem read_nonneg (h : ρ.PosSemidef) (U : Matrix.unitaryGroup n ℂ) (i : n) :
    0 ≤ readIn U ρ i :=
  (Complex.nonneg_iff.mp ((h.conjTranspose_mul_mul_same (U : Matrix n n ℂ)).diag_nonneg
    (i := i))).1

theorem read_sum (U : Matrix.unitaryGroup n ℂ) (ρ : Matrix n n ℂ) :
    ∑ i, readIn U ρ i = ρ.trace.re := by
  unfold readIn
  rw [← Complex.re_sum]
  change (star (U : Matrix n n ℂ) * ρ * U).trace.re = _
  rw [trace_mul_cycle, ← Unitary.coe_star, Unitary.coe_mul_star_self, one_mul]

theorem read_sub (U : Matrix.unitaryGroup n ℂ) (ρ σ : Matrix n n ℂ) (i : n) :
    readIn U (ρ - σ) i = readIn U ρ i - readIn U σ i := by
  simp [readIn, mul_sub, sub_mul]

theorem read_eigen (h : ρ.IsHermitian) :
    readIn h.eigenvectorUnitary ρ = h.eigenvalues := by
  have hd := h.conjStarAlgAut_star_eigenvectorUnitary
  rw [Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_star] at hd
  funext i
  rw [readIn, hd, diagonal_apply_eq]
  rfl

theorem entropy_read_eigen (h : ρ.PosSemidef) :
    shannon 1 (readIn h.isHermitian.eigenvectorUnitary ρ) = vonNeumann 1 ρ := by
  rw [read_eigen, vonNeumann_eq_shannon 1 h]

/-- Half the trace norm of the Hermitian difference. -/
def distance (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) : ℝ :=
  (∑ i, |(hρ.isHermitian.sub hσ.isHermitian).eigenvalues i|) / 2

theorem attained (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (ha : ρ.trace = 1)
    (hb : σ.trace = 1) :
    ∃ U : Matrix.unitaryGroup n ℂ, variation (readIn U ρ) (readIn U σ) = distance hρ hσ := by
  let h := hρ.isHermitian.sub hσ.isHermitian
  let U := h.eigenvectorUnitary
  have eq : ∀ i, h.eigenvalues i = readIn U ρ i - readIn U σ i := by
    intro i
    rw [← read_sub]
    exact (congrFun (read_eigen h) i).symm
  have ht := variation_swap (p := readIn U ρ) (q := readIn U σ)
    (by rw [read_sum, ha, Complex.one_re]) (by rw [read_sum, hb, Complex.one_re])
  refine ⟨U, (eq_div_iff (by norm_num : (2 : ℝ) ≠ 0)).mpr ?_⟩
  rw [mul_two]
  conv_lhs => rhs; rw [← ht]
  unfold variation
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eq, abs_eq_max_neg]
  grind

/-- Any decomposition of the difference into two positive operators
bounds the excess in every basis. -/
theorem variation_le_trace {P N : Matrix n n ℂ} (hp : P.PosSemidef) (hn : N.PosSemidef)
    (he : ρ - σ = P - N) (U : Matrix.unitaryGroup n ℂ) :
    variation (readIn U ρ) (readIn U σ) ≤ P.trace.re := by
  rw [← read_sum U P]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← read_sub, he, read_sub]
  exact max_le (sub_le_self _ (read_nonneg hn U i)) (read_nonneg hp U i)

omit [Fintype n] in
theorem real_diagonal_pos {p : n → ℝ} (h : ∀ i, 0 ≤ p i) :
    (diagonal (fun i => (p i : ℂ))).PosSemidef :=
  PosSemidef.diagonal fun i => Complex.nonneg_iff.mpr ⟨h i, rfl⟩

/-- A common extension with equal added masses. Neither state is
required to commute with the spectral parts of the difference. -/
theorem jordan (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (ha : ρ.trace = 1)
    (hb : σ.trace = 1) :
    ∃ P N : Matrix n n ℂ, P.PosSemidef ∧ N.PosSemidef ∧ ρ - σ = P - N ∧
      P.trace = (distance hρ hσ : ℂ) ∧ N.trace = (distance hρ hσ : ℂ) := by
  let h := hρ.isHermitian.sub hσ.isHermitian
  let U := (h.eigenvectorUnitary : Matrix n n ℂ)
  let p := fun i => max (h.eigenvalues i) 0
  let q := fun i => max (-h.eigenvalues i) 0
  let T := fun x : n → ℝ => U * diagonal (fun i => (x i : ℂ)) * star U
  have he : ρ - σ = T p - T q := by
    unfold T
    rw [← sub_mul, ← mul_sub, diagonal_sub]
    have de : (fun i => (p i : ℂ) - q i) = RCLike.ofReal ∘ h.eigenvalues := by
      funext i
      rw [← Complex.ofReal_sub, show p i - q i = h.eigenvalues i by unfold p q; grind]
      rfl
    rw [de]
    exact h.spectral_theorem
  have tr (x : n → ℝ) : (T x).trace = ↑(∑ i, x i) := by
    have hu : star U * U = 1 := Unitary.coe_star_mul_self h.eigenvectorUnitary
    unfold T
    rw [trace_mul_cycle, hu, one_mul, trace_diagonal, Complex.ofReal_sum]
  have hd : (T p).trace = (T q).trace := by
    apply sub_eq_zero.mp
    rw [← trace_sub, ← he, trace_sub, ha, hb, sub_self]
  have hs : (T p).trace + (T q).trace = ↑(2 * distance hρ hσ) := by
    rw [tr, tr, ← Complex.ofReal_add, ← Finset.sum_add_distrib, distance, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by
      change p i + q i = |h.eigenvalues i|
      rw [abs_eq_max_neg]
      unfold p q
      grind
  have heq : (T p).trace = ↑(distance hρ hσ) := by
    rw [← hd, Complex.ofReal_mul, Complex.ofReal_ofNat, ← two_mul] at hs
    exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) hs
  exact ⟨T p, T q,
    (real_diagonal_pos (p := p) fun _ => le_max_right _ _).mul_mul_conjTranspose_same U,
    (real_diagonal_pos (p := q) fun _ => le_max_right _ _).mul_mul_conjTranspose_same U,
    he, heq, hd.symm.trans heq⟩

theorem variation_le (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (ha : ρ.trace = 1)
    (hb : σ.trace = 1) (U : Matrix.unitaryGroup n ℂ) :
    variation (readIn U ρ) (readIn U σ) ≤ distance hρ hσ := by
  obtain ⟨P, N, hp, hn, he, ht, _⟩ := jordan hρ hσ ha hb
  exact (variation_le_trace hp hn he U).trans_eq (congrArg Complex.re ht)

theorem distance_comm (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (ha : ρ.trace = 1)
    (hb : σ.trace = 1) :
    distance hρ hσ = distance hσ hρ := by
  have aux {X Y : Matrix n n ℂ} (hx : X.PosSemidef) (hy : Y.PosSemidef)
      (tx : X.trace = 1) (ty : Y.trace = 1) : distance hx hy ≤ distance hy hx := by
    obtain ⟨U, hu⟩ := attained hx hy tx ty
    rw [← hu, variation_swap (p := readIn U Y) (q := readIn U X)
      (by rw [read_sum, ty, Complex.one_re]) (by rw [read_sum, tx, Complex.one_re])]
    exact variation_le hy hx ty tx U
  exact le_antisymm (aux hρ hσ ha hb) (aux hσ hρ hb ha)

theorem distance_mem (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (ha : ρ.trace = 1)
    (hb : σ.trace = 1) : distance hρ hσ ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨U, hu⟩ := attained hρ hσ ha hb
  rw [← hu]
  refine ⟨variation_nonneg _ _, ?_⟩
  calc
    _ ≤ ∑ i, readIn U ρ i := Finset.sum_le_sum fun i _ =>
      max_le (sub_le_self _ (read_nonneg hσ U i)) (read_nonneg hρ U i)
    _ = 1 := by rw [read_sum, ha, Complex.one_re]

end
end FromAxioms.TraceDistance
