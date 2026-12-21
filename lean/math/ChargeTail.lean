import math.ChargeAverage

/-!
# Absorbing a cubic cost into any smaller exponential rate
-/
namespace Theory.ChargeDecay
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology Real
open scoped InnerProductSpace Classical


variable {a b c R : ℝ}

theorem cubic (l : b < a) (p : 0 < c) (K : ℝ) :
    ∀ᶠ R : ℝ in atTop, K*R^3 ≤ c * exp (a*R) * exp (-b*R) := by
  have u : 0 < a-b := sub_pos.mpr l
  have k := (tendsto_exp_div_pow_atTop 3).comp (tendsto_id.const_mul_atTop u)
  filter_upwards [k.eventually_ge_atTop (K/(c*(a-b)^3)),eventually_gt_atTop 0] with R h q
  change K/(c*(a-b)^3) ≤ exp ((a-b)*R)/((a-b)*R)^3 at h
  rw [mul_pow] at h
  have j := (div_le_div_iff₀ (by positivity) (by positivity)).mp h
  rw [mul_assoc c,← exp_add,show a*R + -b*R = (a-b)*R by ring]
  apply le_of_mul_le_mul_right _ (pow_pos u 3)
  linarith only [j]

theorem decay (l : b < a) (K : ℝ) :
    ∀ᶠ R : ℝ in atTop, ∀ z : ℝ, 0 ≤ z →
      normalization a R * z ≤ K*R^3 → z ≤ exp (-b*R) := by
  obtain ⟨b',h,g⟩ := exists_between l
  obtain ⟨c,p,u⟩ := lower g
  filter_upwards [cubic h p K,eventually_ge_atTop 0] with R j q
  intro z e f
  exact le_of_mul_le_mul_left
    ((mul_le_mul_of_nonneg_right (u R q) e).trans (f.trans j)) (by positivity)

end
end Theory.ChargeDecay
