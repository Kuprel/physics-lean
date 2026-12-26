import Mathlib
import math.Irreducible

/-!
# A finite Schur bound for complex matrices

Bounds on absolute row and column sums give a dimension-independent
operator bound. The matrix need not be square.
-/

namespace Theory.SchurBound
open Matrix
open scoped Matrix.Norms.L2Operator

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J] {M : Matrix I J ℂ} {r c : ℝ}

theorem vector (hr : 0 ≤ r) (rows : ∀ i, ∑ j, ‖M i j‖ ≤ r)
    (cols : ∀ j, ∑ i, ‖M i j‖ ≤ c) (x : EuclideanSpace ℂ J) :
    ‖M.toEuclideanLin x‖^2 ≤ r * c * ‖x‖^2 := by
  have entry (i : I) : ‖M.toEuclideanLin x i‖^2 ≤ r * (∑ j, ‖M i j‖ * ‖x j‖^2) := by
    change ‖∑ j, M i j * x j‖^2 ≤ _
    apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
    refine (Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
      (f := fun j => ‖M i j‖) (g := fun j => ‖M i j‖ * ‖x j‖^2)
      (fun j _ => norm_nonneg _) (fun j _ => by positivity) ?_).trans
      (mul_le_mul_of_nonneg_right (rows i) (by positivity))
    intro j _
    rw [norm_mul,mul_pow,sq, mul_assoc]
  rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,mul_assoc]
  apply (Finset.sum_le_sum (fun i _ => entry i)).trans
  rw [← Finset.mul_sum,Finset.sum_comm]
  apply mul_le_mul_of_nonneg_left _ hr
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (cols j) (sq_nonneg _)

theorem bound (hr : 0 ≤ r) (rows : ∀ i, ∑ j, ‖M i j‖ ≤ r)
    (cols : ∀ j, ∑ i, ‖M i j‖ ≤ r) : ‖M‖ ≤ r := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hr fun x => ?_
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq r]
  exact vector hr rows cols x

end Theory.SchurBound
