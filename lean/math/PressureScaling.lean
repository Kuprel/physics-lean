import math.PressureSlope

/-!
# Leading powers and their measured responses

Rescale the argument as well as the pressure. The rescaled curves have
a differentiable limit at one. Two secants identify the response, so
no derivative bound on the remainder of the power law is needed.
-/

namespace Theory.PressureSlope
noncomputable section
open Filter Topology Set Real

variable {p a : ℝ → ℝ} {c b S : ℝ}

/-- A power law at infinity controls every choice of supporting slopes.
The power can be negative and a residual constant is allowed. -/
theorem leading (h : ∀ᶠ t in atTop, Supports (Ioi 0) p t (a t))
    (asymp : Tendsto (fun t : ℝ => (p t - S) / t ^ b) atTop (𝓝 c)) :
    Tendsto (fun t : ℝ => t * a t / t ^ b) atTop (𝓝 (c*b)) := by
  let q (t y : ℝ) := (p (t*y) - S) / t ^ b
  have lim (y : ℝ) (hy : y ∈ Ioi (0 : ℝ)) :
      Tendsto (fun t => q t y) atTop (𝓝 (c*y^b)) := by
    have pos := mem_Ioi.mp hy
    have v := asymp.comp (tendsto_id.atTop_mul_const pos)
    apply (v.mul_const (y^b)).congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    change (p (t*y) - S) / (t*y)^b * y^b = _
    rw [mul_rpow ht.le pos.le]
    unfold q
    have hn := (rpow_pos_of_pos pos b).ne'
    field_simp
  have deriv : HasDerivAt (fun y : ℝ => c * y^b) (c*b) 1 := by
    simpa using (((hasDerivAt_id' (1 : ℝ)).rpow_const (p := b) (Or.inl one_ne_zero)).const_mul c)
  apply response (f := q) (Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)) lim _ deriv
  filter_upwards [eventually_gt_atTop (0 : ℝ),h] with t ht ha
  intro y hy
  have v := ha (t*y) (mul_pos ht (mem_Ioi.mp hy))
  dsimp [q]
  rw [mul_one,div_mul_eq_mul_div,← sub_div]
  apply (div_le_div_iff_of_pos_right (rpow_pos_of_pos ht b)).mpr
  linarith

/-- The linear case is the relation between a Euclidean mass exponent
and the limiting slope of the log correlation. -/
theorem linear (h : ∀ᶠ t in atTop, Supports (Ioi 0) p t (a t))
    (asymp : Tendsto (fun t : ℝ => p t / t) atTop (𝓝 c)) :
    Tendsto a atTop (𝓝 c) := by
  have e := leading (S := 0) (b := 1) (c := c) h (by simpa using asymp)
  simp only [mul_one,rpow_one] at e
  apply e.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  exact mul_div_cancel_left₀ _ ht.ne'

/-- In thermal variables a correction of order `T^q` to the log partition
function becomes one of order `T^(q+1)` to the energy. -/
theorem thermal (h : ∀ᶠ t in atTop, Supports (Ioi 0) p t (-a t))
    (asymp : Tendsto (fun t : ℝ => (p t - S) / t ^ (-b)) atTop (𝓝 c)) :
    Tendsto (fun T : ℝ => a T⁻¹ / T ^ (b+1)) (𝓝[>] 0) (𝓝 (c*b)) := by
  have e := (leading (a := fun t => -a t) h asymp).neg.comp tendsto_inv_nhdsGT_zero
  rw [mul_neg,neg_neg] at e
  apply e.congr'
  filter_upwards [self_mem_nhdsWithin] with T hT
  have pos : 0 < T := hT
  simp only [Function.comp_def,inv_rpow pos.le,rpow_neg pos.le, inv_inv,rpow_add pos,rpow_one]
  ring

end
end Theory.PressureSlope
