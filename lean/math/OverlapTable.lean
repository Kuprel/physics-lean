import math.OverlapCells

/-!
# Sharp separation of a three-level example from qubit data

No row may contain a negative transition weight. The normalization
of each column bounds how much affinity can come from a small
eigenvalue of the second state.
-/
namespace Theory.OverlapDimension
noncomputable section
set_option autoImplicit false

open Real Finset
open scoped Classical


structure Table where
  x : Fin 2 → ℝ
  y : Fin 2 → ℝ
  w : Fin 2 → Fin 2 → ℝ
  lo : ∀ i, 0 ≤ x i
  hi : ∀ i, x i ≤ 1
  low : ∀ j, 0 ≤ y j
  high : ∀ j, y j ≤ 1
  nn : ∀ i j, 0 ≤ w i j
  col : ∀ j, ∑ i, w i j = 1
  mass : ∑ j, ∑ i, w i j * x i ^4 = 1
  spectrum : y 0 ^ 4 + y 1 ^ 4 = 1

namespace Table

variable (D : Table)

def F (j : Fin 2) := ∑ i, D.w i j * (D.x i ^2 * D.y j ^2)
def T (j : Fin 2) := ∑ i, D.w i j * cell (D.x i) (D.y j)
def overlap := ∑ j, D.F j
def penalty := ∑ j, D.T j

theorem penalty_nn (j) : 0 ≤ D.T j :=
  sum_nonneg fun i _ => mul_nonneg (D.nn i j) (cell_nn (D.lo i) (D.low j))

theorem all_mid (h : ∀ j, 1/4 ≤ D.y j) : 9/20 - D.overlap ≤ D.penalty := by
  have e : 9/20 - D.overlap =
      ∑ j, ∑ i, D.w i j * (9/20*D.x i ^4-D.x i ^2*D.y j ^2) := by
    calc
      _ = 9/20*(∑ j, ∑ i, D.w i j * D.x i ^4) - ∑ j, D.F j := by
        rw [D.mass,mul_one,overlap]
      _ = _ := by
        rw [mul_sum,← sum_sub_distrib]
        refine sum_congr rfl fun j _ => ?_
        rw [mul_sum,F,← sum_sub_distrib]
        exact sum_congr rfl fun i _ => by ring
  rw [e]
  exact sum_le_sum fun j _ => sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (cell_mid (D.lo i) (D.hi i) (h j)) (D.nn i j)

theorem small {j : Fin 2} (h : D.y j < 1/4) : D.F j ≤ 1/16 := by
  calc
    _ ≤ ∑ i, D.w i j * (1/16) :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
        (low_root (D.lo i) (D.hi i) (D.low j) h) (D.nn i j)
    _ = _ := by rw [← sum_mul,D.col,one_mul]

theorem large {j : Fin 2} (h : 399/400 ≤ D.y j) : 49/50*D.F j ≤ D.T j := by
  rw [F,mul_sum,T]
  refine sum_le_sum fun i _ => ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (cell_high (D.lo i) (D.hi i) h (D.high j)) (D.nn i j)

theorem qubit_floor :
    min (9/20-D.overlap) (49/50*(D.overlap-1/16)) ≤ D.penalty := by
  by_cases h : ∀ j, 1/4 ≤ D.y j
  · exact min_le_of_left_le (D.all_mid h)
  push Not at h
  obtain ⟨j,k⟩ := h
  apply min_le_of_right_le
  rw [overlap,Fin.sum_univ_two,penalty,Fin.sum_univ_two]
  fin_cases j
  · have m := D.large (opposite_root (D.low 0) (D.low 1) k D.spectrum)
    have b : D.y 0 < 1/4 := k
    linarith only [m,D.small b,D.penalty_nn 0]
  have m := D.large (opposite_root (D.low 1) (D.low 0) k ((add_comm _ _).trans D.spectrum))
  have b : D.y 1 < 1/4 := k
  linarith only [m,D.small b,D.penalty_nn 1]

end Table

end
end Theory.OverlapDimension
