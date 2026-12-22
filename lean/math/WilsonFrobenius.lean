import math.WilsonReflection

/-!
# The Frobenius inner product of matrices

Complex square matrices form a real inner product space with ⟪A,B⟫ = Re tr(A* B). The norm is
the Frobenius norm, which is submultiplicative. For a unitary representation ρ the norm does not
change under multiplication by ρ g, and the cost 1 - Re tr ρ(g h⁻¹)/N of a plaquette is
‖ρ g - ρ h‖²/(2N) (`cost_norm`). So the Wilson weight is a Gaussian weight in the matrix entries.
-/

set_option autoImplicit false

namespace Theory.WilsonFrobenius
open Matrix Finset Theory.WilsonTransfer
open scoped Matrix.Norms.Frobenius InnerProductSpace ComplexConjugate
noncomputable section

section
variable {N : Type} [Fintype N] [DecidableEq N]

theorem frobenius_sq (A : Matrix N N ℂ) : ‖A‖^2 = ∑ i, ∑ j, ‖A i j‖^2 := by
  rw [frobenius_norm_def,← Real.sqrt_eq_rpow,Real.sq_sqrt (by positivity)]
  simp only [Real.rpow_two]

/-- The real part of tr(A* B) is an inner product for the Frobenius norm. -/
scoped instance matrixInner : InnerProductSpace ℝ (Matrix N N ℂ) where
  toNormedSpace := Matrix.frobeniusNormedSpace
  inner A B := (Aᴴ * B).trace.re
  norm_sq_eq_re_inner A := by
    change _ = (Aᴴ * A).trace.re
    rw [frobenius_sq,Finset.sum_comm]
    simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
      Complex.re_sum]
    refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
    rw [Complex.star_def,← Complex.normSq_eq_conj_mul_self,Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]
  conj_inner_symm A B := by
    change (Bᴴ * A).trace.re = (Aᴴ * B).trace.re
    rw [← Complex.conj_re,← Complex.star_def,← Matrix.trace_conjTranspose,conjTranspose_mul,
      conjTranspose_conjTranspose]
  add_left A B C := by
    change ((A+B)ᴴ * C).trace.re = (Aᴴ * C).trace.re + (Bᴴ * C).trace.re
    rw [conjTranspose_add,Matrix.add_mul,trace_add,Complex.add_re]
  smul_left A B r := by
    change ((r • A)ᴴ * B).trace.re = r * (Aᴴ * B).trace.re
    rw [conjTranspose_smul,Matrix.smul_mul,trace_smul]
    simp

theorem inner_def (A B : Matrix N N ℂ) : ⟪A,B⟫_ℝ = (Aᴴ * B).trace.re := rfl

theorem inner_mul_left (U A B : Matrix N N ℂ) : ⟪U * A,B⟫_ℝ = ⟪A,Uᴴ * B⟫_ℝ := by
  rw [inner_def,inner_def,conjTranspose_mul,Matrix.mul_assoc]

theorem inner_mul_right (U A B : Matrix N N ℂ) : ⟪A * U,B⟫_ℝ = ⟪A,B * Uᴴ⟫_ℝ := by
  rw [inner_def,inner_def,conjTranspose_mul,Matrix.mul_assoc,trace_mul_comm,Matrix.mul_assoc]

end

section
variable {G N : Type} [Group G] [TopologicalSpace G] [Fintype N] [DecidableEq N] (R : Colour G N)

theorem star_mul_self (g : G) : (R.ρ g)ᴴ * R.ρ g = 1 := by
  rw [← R.unitary,← map_mul,inv_mul_cancel,map_one]

theorem mul_star_self (g : G) : R.ρ g * (R.ρ g)ᴴ = 1 := by
  rw [← R.unitary,← map_mul,mul_inv_cancel,map_one]

theorem norm_left (g : G) (A : Matrix N N ℂ) : ‖R.ρ g * A‖ = ‖A‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq,inner_mul_left,← Matrix.mul_assoc,star_mul_self,Matrix.one_mul]

theorem norm_right (g : G) (A : Matrix N N ℂ) : ‖A * R.ρ g‖ = ‖A‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq,inner_mul_right,Matrix.mul_assoc,mul_star_self,Matrix.mul_one]

theorem norm_sq (g : G) : ‖R.ρ g‖^2 = Fintype.card N := by
  rw [← real_inner_self_eq_norm_sq,inner_def,star_mul_self,trace_one]
  simp

theorem norm_rho (g : G) : ‖R.ρ g‖ = √(Fintype.card N) := by
  rw [← norm_sq R g,Real.sqrt_sq (norm_nonneg _)]

theorem norm_star (g : G) (A : Matrix N N ℂ) : ‖A * (R.ρ g)ᴴ‖ = ‖A‖ := by
  rw [← R.unitary,norm_right]

/-- The distance of g h⁻¹ from the identity is the distance of g and h. -/
theorem norm_ratio (g h : G) : ‖R.ρ (g * h⁻¹) - 1‖ = ‖R.ρ g - R.ρ h‖ := by
  rw [← norm_right R h,sub_mul,← map_mul,inv_mul_cancel_right,one_mul]

theorem norm_inv_sub (g h : G) : ‖R.ρ g⁻¹ - R.ρ h⁻¹‖ = ‖R.ρ g - R.ρ h‖ := by
  rw [R.unitary,R.unitary,← conjTranspose_sub,frobenius_norm_conjTranspose]

theorem norm_mul_sub (g h g' h' : G) :
    ‖R.ρ (g * h) - R.ρ (g' * h')‖ ≤ ‖R.ρ g - R.ρ g'‖ + ‖R.ρ h - R.ρ h'‖ := by
  have e : R.ρ (g * h) - R.ρ (g' * h') =
      (R.ρ g - R.ρ g') * R.ρ h + R.ρ g' * (R.ρ h - R.ρ h') := by
    rw [map_mul,map_mul]
    noncomm_ring
  rw [e]
  exact (norm_add_le _ _).trans_eq (by rw [norm_right,norm_left])

/-- The cost of a plaquette is a squared distance. -/
theorem cost_norm [Nonempty N] (g h : G) :
    1 - R.trace (g * h⁻¹) = ‖R.ρ g - R.ρ h‖^2 / (2 * Fintype.card N) := by
  have c : (Fintype.card N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have t : ⟪R.ρ h,R.ρ g⟫_ℝ = Fintype.card N * R.trace (g * h⁻¹) := by
    rw [R.cyclic,inner_def,← R.unitary,← map_mul,Colour.trace,mul_div_cancel₀ _ c]
  rw [norm_sub_sq_real,norm_sq,norm_sq,real_inner_comm,t]
  field_simp
  ring

end

/-! ## Inner products are sums of squares -/

section
variable {X V : Type} [TopologicalSpace X] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

theorem squares_inner {u : X → V} (hu : Continuous u) : Squares fun x y => ⟪u x,u y⟫_ℝ := by
  let b := stdOrthonormalBasis ℝ V
  have e : (fun x y => ⟪u x,u y⟫_ℝ) = fun x y => ∑ i, ⟪u x,b i⟫_ℝ * ⟪u y,b i⟫_ℝ := by
    funext x y
    rw [← b.sum_inner_mul_inner]
    exact sum_congr rfl fun i _ => by rw [real_inner_comm (u y)]
  rw [e]
  exact Squares.sum univ (fun i x y => ⟪u x,b i⟫_ℝ * ⟪u y,b i⟫_ℝ) fun i =>
    Squares.basic _ (hu.inner continuous_const)

theorem squares_comp {Y : Type} [TopologicalSpace Y] {K : X → X → ℝ} (h : Squares K) {g : Y → X}
    (hg : Continuous g) : Squares fun x y => K (g x) (g y) := by
  induction h with
  | basic f c => exact Squares.basic _ (c.comp hg)
  | add _ _ a b => exact a.add b

end

end
end Theory.WilsonFrobenius
