import math.UnsolvedTargets

/-!
# Charge windows and their entropy

Reformulate U31 using actual finite sets of basis states and exponential
bounds. The outer limit concerns all sufficiently small, fixed radii.
The threshold in rank may depend on that radius.
-/
namespace Theory.ChargeGrowth
noncomputable section
set_option autoImplicit false
open UnsolvedTargets AdSCharges Set Filter Real

def growth (S : ℝ) (N : ℕ) := exp (S * (N:ℝ)^2)

theorem growth_pos (S : ℝ) (N : ℕ) : 0 < growth S N := exp_pos _

theorem growth_le {S T : ℝ} (a : S ≤ T) (N : ℕ) : growth S N ≤ growth T N :=
  exp_le_exp.mpr (mul_le_mul_of_nonneg_right a (sq_nonneg _))

theorem growth_add (a b : ℝ) (N : ℕ) : growth (a+b) N = growth a N * growth b N := by
  rw [growth,add_mul,exp_add,growth,growth]

end
end Theory.ChargeGrowth
