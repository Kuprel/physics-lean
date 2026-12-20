import math.BMNStanding

/-!
# Quantized wavenumbers on the trace
-/
namespace Theory.PlaneWave
noncomputable section
set_option autoImplicit false

open Matrix Real
variable {J n : ℕ}

def angle (J n : ℕ) := (n:ℝ)*π/(J+1)

theorem nodes (J n : ℕ) : ((J:ℝ)+1)*angle J n = n*π := by
  rw [angle]
  field_simp

theorem resonance (J n : ℕ) : sin (((J:ℝ)+1)*angle J n) = 0 := by
  rw [nodes,sin_nat_mul_pi]

theorem length_eigen (hJ : 2 ≤ J) (n : ℕ) :
    first J *ᵥ standing J (angle J n) = eigen (angle J n) • standing J (angle J n) := by
  rw [residual hJ,mismatch,resonance,mul_zero,zero_mul,zero_smul,add_zero]

theorem boundary_value (J n : ℕ) :
    cos ((J:ℝ)*angle J n) = cos (((J:ℝ)+1)*angle J n) * cos (angle J n) := by
  rw [show (J:ℝ)*angle J n = ((J:ℝ)+1)*angle J n - angle J n by ring,
    cos_sub,resonance,zero_mul,add_zero]

theorem endpoint (J : ℕ) (θ : ℝ) :
    boundary J *ᵥ standing J θ = cos ((J:ℝ)*θ) • edge J := by
  funext i
  rw [boundary,mulVec_diagonal,Pi.smul_apply,smul_eq_mul]
  unfold edge standing
  by_cases a : i.val = 0
  · simp [a]
  by_cases b : i.val = J
  · simp [b,show 2*(J:ℝ)-J = J by ring]
  simp [a,b]

theorem angle_lt (h : 2*n ≤ J) : angle J n < π/2 := by
  rw [angle,div_lt_div_iff₀ (by positivity) (by norm_num : (0:ℝ)<2)]
  have a : 2*(n:ℝ) < J+1 := by exact_mod_cast (show 2*n < J+1 by omega)
  linear_combination π*a

theorem standing_ne (h : 2*n ≤ J) : standing J (angle J n) ≠ 0 := by
  have hc : 0 < cos (angle J n) :=
    cos_pos_of_mem_Ioo ⟨by
      have : 0 ≤ angle J n := by unfold angle; positivity
      linarith [pi_pos],angle_lt h⟩
  intro z
  have a := congrFun z 0
  simp only [standing,Fin.val_zero,Nat.cast_zero,mul_zero,zero_sub,neg_mul,
    cos_neg,boundary_value,nodes,cos_nat_mul_pi,Pi.zero_apply] at a
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hc.ne' a

theorem eigen_pos (hn : 0 < n) (h : 2*n ≤ J) : 0 < eigen (angle J n) := by
  have a : 0 < angle J n := by unfold angle; positivity
  have b : 0 < sin (angle J n) := sin_pos_of_pos_of_lt_pi a (by linarith [angle_lt h,pi_pos])
  unfold eigen
  positivity

end
end Theory.PlaneWave
