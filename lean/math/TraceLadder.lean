import math.TraceQuadratic

/-!
# The exact quadratic trace ladder

The trace constraint removes one oscillator. Multiplication by the
quadratic trace and its adjoint therefore have commutator 4E + 2(n²−1)
on singlets, where E counts total degree.
-/
namespace Theory.MatrixOscillator
noncomputable section
set_option autoImplicit false
open MvPolynomial
variable {n : ℕ}

def adjointDim (n : ℕ) := n^2 - 1

theorem dim_cast [NeZero n] : (adjointDim n : ℂ) = (n:ℂ)^2 - 1 := by
  have h := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  rw [adjointDim, Nat.cast_sub (show 1 ≤ n^2 by exact Nat.one_le_pow 2 n h),
    Nat.cast_pow, Nat.cast_one]

theorem lap_linear (f : Poly (Entry n)) :
    lap Prod.swap (powerTrace n 1 * f) =
      2 * scalarD f + powerTrace n 1 * lap Prod.swap f := by
  have h : Function.Involutive (Prod.swap : Entry n → Entry n) := fun _ => rfl
  simp only [linear_trace, Finset.sum_mul, map_sum, lap_X _ h, Prod.swap_prod_mk, scalarD,
    Finset.sum_add_distrib, Finset.mul_sum]

theorem lap_raw {f : Poly (Entry n)} {k : ℕ} (hf : f.IsHomogeneous k) :
    lap Prod.swap (powerTrace n 2 * f) =
      (2 * (n:ℂ)^2 + 4 * k) • f + powerTrace n 2 * lap Prod.swap f := by
  have h : Function.Involutive (Prod.swap : Entry n → Entry n) := fun _ => rfl
  have e (a : Entry n) : lap Prod.swap (X a * X a.swap * f) =
      2 * f + 2 * (X a * pderiv a f) + 2 * (X a.swap * pderiv a.swap f) +
        X a * X a.swap * lap Prod.swap f := by
    rw [mul_assoc, lap_X _ h, lap_X _ h, Prod.swap_swap, pderiv_mul, pderiv_X_self]
    ring
  have s : ∑ a : Entry n, X a.swap * pderiv a.swap f = k • f :=
    ((Equiv.prodComm (Fin n) (Fin n)).sum_comp (fun a => X a * pderiv a f)).trans
      hf.sum_X_mul_pderiv
  rw [square_trace, Finset.sum_mul, map_sum, Finset.sum_mul]
  simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, hf.sum_X_mul_pderiv, s,
    Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_mul, MvPolynomial.smul_eq_C_mul, map_add, map_mul, map_pow,
    map_natCast, map_ofNat]
  ring

variable [NeZero n]

theorem lap_quadratic {f : Poly (Entry n)} (hs : f ∈ singlets n)
    {k : ℕ} (hf : f.IsHomogeneous k) :
    lap Prod.swap (matrixPower n 2 * f) =
      (2 * (adjointDim n : ℂ) + 4 * k) • f + matrixPower n 2 * lap Prod.swap f := by
  have h : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have e : lap Prod.swap (powerTrace n 1 ^ 2 * f) =
      (2 * (n:ℂ)) • f + powerTrace n 1 ^ 2 * lap Prod.swap f := by
    rw [sq, mul_assoc, lap_linear, scalarD_mul, scalarD_trace, scalarD_zero hs, lap_linear,
      scalarD_zero hs, MvPolynomial.smul_eq_C_mul, map_mul, map_ofNat, map_natCast]
    ring
  rw [quadratic, sub_mul, map_sub, lap_raw hf, mul_assoc (C _),
    ← MvPolynomial.smul_eq_C_mul, map_smul, e, smul_add, smul_smul, dim_cast,
    show (n:ℂ)⁻¹ * (2 * n) = 2 by field_simp, sub_mul, mul_assoc (C _),
    ← MvPolynomial.smul_eq_C_mul]
  module

def ladderStep (n k : ℕ) : ℝ := 2 * (k+1 : ℝ) * (adjointDim n + 2 * (k:ℝ))

theorem lap_power (k : ℕ) :
    lap Prod.swap (matrixPower n 2 ^ (k+1)) =
      (ladderStep n k : ℂ) • (matrixPower n 2 ^ k) := by
  induction k with
  | zero =>
    rw [pow_succ', pow_zero, lap_quadratic ((singlets n).one_mem) (isHomogeneous_one _ _)]
    simp [ladderStep, lap_apply]
  | succ k ih =>
    rw [pow_succ' _ (k+1), lap_quadratic ((singlets n).pow_mem (power_mem _) _)
      ((matrix_homogeneous n 2).pow _), ih, mul_smul_comm, ← pow_succ']
    simp only [ladderStep, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_one,
      Complex.ofReal_ofNat, Complex.ofReal_natCast, Nat.cast_succ, Nat.cast_mul]
    module

theorem lower_power (k : ℕ) :
    lower Prod.swap 2 (matrixPower n 2) (matrixPower n 2 ^ (k+1)) =
      (ladderStep n k : ℂ) • (matrixPower n 2 ^ k) := by
  rw [lower_square ((singlets n).pow_mem (power_mem _) _), lap_power]

theorem lower_vacuum :
    lower Prod.swap 2 (matrixPower n 2) 1 = 0 := by
  rw [lower_square (one_mem (singlets n))]
  simp [lap_apply]

end
end Theory.MatrixOscillator
