import math.AdSCone

/-!
# A two-sided comparison with a transported mass level

The path speed can depend on a proposed mass level. The local mass
along the path need not be above this level in advance. A positive
integrating factor gives the comparison in either time direction.
-/
namespace Theory.AdSConcentration
noncomputable section
set_option autoImplicit false
open UnsolvedTargets.AdSDynamics Set Real

variable {f g w : ℝ → ℝ} {a b σ : ℝ}

def integratingWeight (w : ℝ → ℝ) (σ t : ℝ) := exp (∫ z in (0:ℝ)..t, σ*w z)

theorem weight_deriv (c : Continuous w) (σ t : ℝ) :
    HasDerivAt (integratingWeight w σ) (integratingWeight w σ t * (σ*w t)) t := by
  have v : Continuous (fun z => σ*w z) := continuous_const.mul c
  exact (intervalIntegral.integral_hasDerivAt_right (v.intervalIntegrable 0 t)
    (v.stronglyMeasurableAtFilter _ _) v.continuousAt).exp

theorem weighted_mono (l : σ^2 = 1) (c : Continuous w) (d : ContinuousOn f (Icc a b))
    (e : ∀ t ∈ Ioo a b, HasDerivAt f (g t) t)
    (ineq : ∀ t ∈ Ioo a b, 0 ≤ σ * g t + w t * f t) :
    MonotoneOn (fun t => σ * integratingWeight w σ t * f t) (Icc a b) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg
    (f' := fun t => integratingWeight w σ t * (σ*g t + w t*f t)) (convex_Icc _ _)
    (((continuousOn_const.mul (fun t _ =>
      (weight_deriv c σ t).continuousAt.continuousWithinAt))).mul d) ?_ ?_
  · rw [interior_Icc]
    intro t h
    have u := ((weight_deriv c σ t).const_mul σ).mul (e t h)
    apply HasDerivAt.hasDerivWithinAt
    apply u.congr_deriv
    linear_combination integratingWeight w σ t * w t * f t * l
  rw [interior_Icc]
  exact fun t h => mul_nonneg (exp_pos _).le (ineq t h)

theorem compare_ends (l : σ^2 = 1) (c : Continuous w) (d : ContinuousOn f (Icc a b))
    (e : ∀ t ∈ Ioo a b, HasDerivAt f (g t) t)
    (ineq : ∀ t ∈ Ioo a b, 0 ≤ σ * g t + w t * f t) (ab : a ≤ b) :
    (σ = 1 → 0 ≤ f a → 0 ≤ f b) ∧ (σ = -1 → 0 ≤ f b → 0 ≤ f a) := by
  have q := weighted_mono l c d e ineq (left_mem_Icc.mpr ab) (right_mem_Icc.mpr ab) ab
  dsimp only at q
  have y : 0 < integratingWeight w σ a := exp_pos _
  have z : 0 < integratingWeight w σ b := exp_pos _
  constructor
  · intro r h
    rw [r,one_mul,one_mul] at q
    rw [r] at y z
    exact nonneg_of_mul_nonneg_right ((mul_nonneg y.le h).trans q) z
  intro r h
  rw [r,neg_one_mul,neg_one_mul,neg_mul,neg_mul,neg_le_neg_iff] at q
  rw [r] at y z
  exact nonneg_of_mul_nonneg_right ((mul_nonneg z.le h).trans q) y

end
end Theory.AdSConcentration
