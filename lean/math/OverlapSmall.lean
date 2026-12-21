import math.OverlapTable

/-!
# A second qubit inequality for small overlaps

The small eigenvalue contributes at most the square of the forward
reading. In the other column the fourth root is at least five sixths.
-/
namespace Theory.OverlapDimension
noncomputable section
set_option autoImplicit false

open Real Finset
open scoped Classical


namespace Table

variable (D : Table)

def U := ∑ j, ∑ i, D.w i j * (D.x i ^ 3 * D.y j)
def Vcol (j) := ∑ i, D.w i j * (D.x i * D.y j ^ 3)
def V := ∑ j, D.Vcol j

theorem Vcol_nn (j : Fin 2) : 0 ≤ D.Vcol j :=
  sum_nonneg fun i _ => mul_nonneg (D.nn i j) (mul_nonneg (D.lo i) (pow_nonneg (D.low j) _))

theorem min_le_forward (j : Fin 2) (h : ∀ k, D.y j ≤ D.y k) : D.y j ≤ D.U := by
  calc
    _ = ∑ k, ∑ i, D.w i k * (D.x i^4 * D.y j) := by
      simp_rw [← mul_assoc,← sum_mul,D.mass,one_mul]
    _ ≤ _ := by
      refine sum_le_sum fun k _ => sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left ?_ (D.nn i k)
      exact mul_le_mul (pow_le_pow_of_le_one (D.lo i) (D.hi i) (by decide : 3 ≤ 4))
        (h k) (D.low j) (pow_nonneg (D.lo i) _)

theorem min_column (j : Fin 2) (h : ∀ k, D.y j ≤ D.y k) : D.F j ≤ D.U^2 := by
  calc
    _ ≤ ∑ i, D.w i j * D.y j ^2 := by
      refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (D.nn i j)
      exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (D.lo i) (D.hi i))
    _ = D.y j ^2 := by rw [← sum_mul,D.col,one_mul]
    _ ≤ _ := pow_le_pow_left₀ (D.low j) (D.min_le_forward j h) _

theorem max_column (j : Fin 2) (h : 1/2 ≤ D.y j ^4) : D.F j ≤ 6/5 * D.V := by
  have l : 5/6 ≤ D.y j := by
    by_contra! k
    linarith only [h,pow_le_pow_left₀ (D.low j) k.le 4]
  have e : D.Vcol j ≤ D.V := single_le_sum (f:=D.Vcol)
    (fun k _ => D.Vcol_nn k) (mem_univ j)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left e (by norm_num : (0:ℝ) ≤ 6/5))
  rw [Vcol,mul_sum,F]
  refine sum_le_sum fun i _ => ?_
  rw [mul_left_comm (6/5:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (D.nn i j)
  have u : D.x i ≤ 6/5*D.y j := by linarith only [l,D.hi i]
  linarith only [mul_le_mul_of_nonneg_left u (mul_nonneg (D.lo i) (sq_nonneg (D.y j)))]

theorem simple : D.overlap ≤ D.U^2 + 6/5 * D.V := by
  rw [overlap,Fin.sum_univ_two]
  rcases le_total (D.y 0) (D.y 1) with h|h
  · have e : 1/2 ≤ D.y 1 ^4 := by
      linarith only [pow_le_pow_left₀ (D.low 0) h 4,D.spectrum]
    exact add_le_add (D.min_column 0 (by intro j; fin_cases j; exact le_rfl; exact h))
      (D.max_column 1 e)
  have e : 1/2 ≤ D.y 0 ^4 := by
    linarith only [pow_le_pow_left₀ (D.low 1) h 4,D.spectrum]
  rw [add_comm (D.F 0)]
  exact add_le_add (D.min_column 1 (by intro j; fin_cases j; exact h; exact le_rfl))
    (D.max_column 0 e)

end Table

end
end Theory.OverlapDimension
