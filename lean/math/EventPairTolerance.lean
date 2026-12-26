import math.EventPairLimit

/-!
# A finite error test for the number of canonical pairs

N is any approximate left inverse of the measured response. The
hypothesis includes the residual, so a rounded inverse suffices.
The competing table may include both row and column gains.
-/

namespace Theory.JacobiEvolution.Coupled.Full
noncomputable section
open Matrix Real
open scoped Matrix.Norms.Operator NNReal

variable {m d : ℕ} {p q : Record m} {ε : ℝ}

def LogError (ε : ℝ) (p q : Record m) :=
  ∀ i j, |log (entry p i j) - log (entry q i j)| ≤ ε

theorem response_error (h : LogError ε p q) (a : 0 ≤ ε) :
    ‖response p - response q‖ ≤ (2*m:ℝ)*(ε/π) := by
  have bound (i j : Label m) : |(response p - response q) i j| ≤ ε/π := by
    rw [Matrix.sub_apply,response_eq,response_eq,← mul_sub,abs_mul,
      show |sign j| = 1 by cases j <;> simp [sign],one_mul]
    have b := abs_le.mp (h i none)
    have c := abs_le.mp (h i (some j))
    simp only [Relational.cost,abs_le]
    constructor <;> field_simp <;> linarith
  let r : ℝ≥0 := ⟨2*m*(ε/π),by positivity⟩
  rw [Matrix.linfty_opNorm_def]
  change _ ≤ (r : ℝ)
  apply NNReal.coe_le_coe.mpr
  apply Finset.sup_le
  intro i _
  apply NNReal.coe_le_coe.mp
  simp only [NNReal.coe_sum,coe_nnNorm,Real.norm_eq_abs]
  refine (Finset.sum_le_sum (fun j _ => bound i j)).trans ?_
  simp [Label,r,two_mul]
  exact le_rfl

def Margin (p : Record m) (N : Matrix (Label m) (Label m) ℝ) (ε : ℝ) :=
  ‖1 - N * response p‖ + ‖N‖ * (2*m*(ε/π)) < 1

theorem robust_pairs (N : Matrix (Label m) (Label m) ℝ)
    (a : 0 ≤ ε) (n : Margin p N ε) (h : LogError ε p q) (f : Fits q (2*d)) :
    m ≤ d := by
  have k : ‖1 - N * response q‖ < 1 := by
    have id : 1 - N * response q = 1 - N * response p + N * (response p - response q) := by
      rw [mul_sub]; abel
    rw [id]
    exact lt_of_le_of_lt ((norm_add_le _ _).trans (add_le_add le_rfl
      ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (response_error h a) (norm_nonneg _))))) n
  have u := isUnit_one_sub_of_norm_lt_one k
  rw [sub_sub_cancel] at u
  have b := (rank_mul_le_right N (response q)).trans f.bound
  rw [rank_of_isUnit _ u] at b
  simp only [Label,Fintype.card_sum,Fintype.card_fin] at b
  omega

end
end Theory.JacobiEvolution.Coupled.Full
