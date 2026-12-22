import math.MassAbel
import physics.MassBeta

/-!
# A compact energy test that integrates the mass shell exactly

At energy scale t the response to the compact probe
2y √(c−y²) is proportional to (c−t²x²)₊²/t² for mass x.
Its seventh moment fixes the normalization.
-/
namespace Theory.MassUV
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Real

variable {x t c : ℝ}

theorem shell_probe (b : 0 ≤ x) (a : 0 < t) (c : ℝ) :
    (∫ E in Ioi x, √(E^2-x^2)*probe c (t*E)) =
      area/t^2 * square c ((t*x)^2) := by
  rcases le_or_gt c ((t*x)^2) with h|h
  · rw [square,max_eq_right (sub_nonpos.mpr h),zero_pow (by decide : 2 ≠ 0),mul_zero]
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro E k
    have e : c ≤ (t*E)^2 := h.trans (by have : x ≤ E := le_of_lt k; gcongr)
    rw [probe,Real.sqrt_eq_zero_of_nonpos (sub_nonpos.mpr e),mul_zero,mul_zero]
  let d := c-(t*x)^2
  have z : 0 < d := sub_pos.mpr h
  have u : 0 < d/t^2 := by positivity
  rw [square,max_eq_left z.le,area,subshell b u,div_eq_mul_inv (∫ E in Ioi x, _),
    ← integral_mul_const,← integral_mul_const]
  refine setIntegral_congr_fun measurableSet_Ioi fun E e => ?_
  have v : x < E := e
  have q : 0 ≤ E^2-x^2 := sub_nonneg.mpr ((sq_le_sq₀ b (b.trans v.le)).mpr v.le)
  have g : d/t^2 - (E^2-x^2) = (c-(t*E)^2)/t^2 := by unfold d; field_simp; ring
  rw [probe,arc_rescale u,g,Real.sqrt_mul q,Real.sqrt_div' _ (sq_nonneg _),
    Real.sqrt_sq a.le]
  change _ = _ * d^2
  field_simp

theorem probe_moment (p : 0 < c) :
    (∫ y in Ioi (0:ℝ), y^7*probe c y) = c^5*(7/32*area) := by
  rw [← third,subshell le_rfl p (fun z => z^3 * arc z),← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun y e => ?_
  have v : 0 < y := e
  rw [probe,zero_pow (by decide : 2 ≠ 0),sub_zero,arc_rescale p,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq v.le]
  field_simp

end
end Theory.MassUV
