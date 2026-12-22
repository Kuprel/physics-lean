import math.ExpandingFringes

/-!
# Uniform conditioning of the two clock readings

Both phases stay inside [1/64,1/2]. The derivative of either fringe
is bounded away from zero there. This aligns the two fits at the first
history's event times and bounds the remaining proper time discrepancy.
-/
namespace Theory.ExpandingHistory
noncomputable section
set_option autoImplicit false
open UnsolvedTargets.ExpandingProbe Set Real

variable {P Q : Parameters} (A : History P) {s t : ℝ}

def alignment : ℝ := 2/rate (7/25) + (4/3)/rate (24/25)

theorem alignment_pos : 0 < alignment := by
  have a := rate_pos (show (7/25:ℝ) ∈ Ioo 0 1 by constructor <;> norm_num)
  have b := rate_pos (show (24/25:ℝ) ∈ Ioo 0 1 by constructor <;> norm_num)
  unfold alignment
  positivity

theorem proper_error (B : History Q) {x y : Fin 3 → ℝ} {ε : ℝ}
    (hx : times x) (hy : times y) (h : UnsolvedTargets.ExpandingProbe.close A B x y ε) (i : Fin 3) :
    |A.τ (x i)-B.τ (x i)| ≤ alignment*ε := by
  obtain ⟨a,b,c⟩ := phase_limits A (limits hx i)
  obtain ⟨d,e,f⟩ := phase_limits B (limits hy i)
  have j := align (p := 7/25) (by constructor <;> norm_num) b e (h i).1
  have k := align (p := 24/25) (by constructor <;> norm_num) c f (h i).2
  rw [← mul_sub,abs_mul,abs_of_pos (show (0:ℝ) < 3/4 by norm_num)] at k
  have u := proper_lip B d a
  rw [abs_sub_comm (y i)] at u
  refine (abs_sub_le _ (B.τ (y i)) _).trans ?_
  unfold alignment
  simp only [div_eq_mul_inv] at j k ⊢
  linarith

end
end Theory.ExpandingHistory
