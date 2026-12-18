import math.PremiseLinks
import math.PhysicalLinks

/-!
# The scaling kernel in normalized Schwarzschild time

In units c=1, hold the Killing time separation fixed and take the
proper distance to zero. The tangent Rindler singularity scales as the
inverse square of that distance. This file controls the holomorphic
strip and bounded remainders. It does not construct a global scalar
state or assert that a given state has the required singularity.
-/
namespace Theory.KillingStrip
noncomputable section
open Real Filter Topology Unruh

def gravity (R : ℝ) := 1 / (2 * R)
def period (R : ℝ) := 2 * π / gravity R
def kernel (R : ℝ) := vacuumOnWorldline 1 (gravity R)

variable {R : ℝ}

theorem normalized (hR : 0 < R) :
    Tendsto (fun r => Schwarzschild.ingoing (R/2) r r⁻¹ 1 0 0) atTop (𝓝 (-1)) ∧
    surfaceGravity 1 R = gravity R := by
  refine ⟨by simpa using PhysicalLinks.normalized_time (R/2) 1 1, ?_⟩
  rw [surfaceGravity_eq 1 R hR.ne', gravity]
  ring

theorem holomorphic (hR : 0 < R) :
    DifferentiableOn ℂ (kernel R) {z | 0 < z.im ∧ z.im < period R} := by
  have hκ : 0 < gravity R := by unfold gravity; positivity
  intro z hz
  obtain ⟨h0, h1⟩ := hz
  have ha : (gravity R : ℂ) * z / 2 =
      ((gravity R * z.re / 2 : ℝ) : ℂ) +
        ((gravity R * z.im / 2 : ℝ) : ℂ) * Complex.I := by
    push_cast
    linear_combination -(gravity R : ℂ) / 2 * Complex.re_add_im z
  have hn : Complex.sinh (gravity R * z / 2) ≠ 0 := by
    rw [ha, sinh_add_mul_I]
    intro h
    have hi := congrArg Complex.im h
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_I_im,
      Complex.ofReal_re, zero_add, Complex.zero_im] at hi
    have hu : gravity R * z.im / 2 < π := by
      unfold period at h1
      linarith [(lt_div_iff₀ hκ).mp h1]
    have hp := Real.sin_pos_of_pos_of_lt_pi (by positivity) hu
    exact (mul_pos (Real.cosh_pos _) hp).ne' hi
  apply DifferentiableAt.differentiableWithinAt
  rw [show kernel R = _ from funext (vacuumOnWorldline_natural_units (gravity R))]
  exact (differentiableAt_const _).div (by fun_prop) (pow_ne_zero _ hn)

theorem boundary (hR : 0 < R) (z : ℂ) :
    kernel R (z - (period R : ℂ) * Complex.I) = kernel R (-z) := by
  have hp : 0 < gravity R := by unfold gravity; positivity
  simpa [kernel,period] using vacuumOnWorldline_kms 1 (gravity R) one_ne_zero hp.ne' z

theorem least (hR : 0 < R) {b : ℝ} (hb : 0 < b)
    (he : ∀ t : ℝ, t ≠ 0 → kernel R (t + b * Complex.I) = kernel R t) : period R ≤ b := by
  have hp : 0 < gravity R := by unfold gravity; positivity
  by_contra! ht
  exact (vacuumOnWorldline_no_smaller_period 1 (gravity R) b one_pos hp hb
    (by simpa [period] using ht) 1 one_ne_zero).2.2 (he 1 one_ne_zero)

/-- The acceleration scale is the reciprocal of the proper distance.
The limit below is taken at fixed Killing time, not fixed proper time. -/
theorem scaling (hR : 0 < R) (z : ℂ) (W : ℝ → ℂ) (C : ℝ)
    (local_form : ∀ᶠ r in 𝓝[>] R,
      ‖W r - vacuumOnWorldline 1 (properDistance R r)⁻¹
        (↑(gravity R / (properDistance R r)⁻¹) * z)‖ ≤ C) :
    Tendsto (fun r => (lapse R r : ℂ) * W r) (𝓝[>] R) (𝓝 (kernel R z)) := by
  have hκ : 0 < gravity R := by unfold gravity; positivity
  have hl : Tendsto (lapse R) (𝓝[>] R) (𝓝 0) := by
    simpa only [lapse_horizon R hR.ne'] using
      ((lapse_hasDerivAt R R hR.ne').continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi R)))
  let U := fun r => vacuumOnWorldline 1 (properDistance R r)⁻¹
    (↑(gravity R / (properDistance R r)⁻¹) * z)
  have he : Tendsto (fun r => (lapse R r : ℂ) * (W r - U r)) (𝓝[>] R) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (show Tendsto (fun r => |lapse R r| * C) (𝓝[>] R) (𝓝 0) by
        simpa using hl.abs.mul_const C) (Eventually.of_forall fun _ => norm_nonneg _) ?_
    filter_upwards [local_form] with r hr
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hr (abs_nonneg _)
  have hh : Tendsto (fun r => lapse R r / properDistance R r ^ 2 / gravity R ^ 2)
      (𝓝[>] R) (𝓝 1) := by
    have ht := near_horizon_surface_gravity 1 R one_pos hR
    rw [(normalized hR).2, one_pow, div_one] at ht
    have hh := ht.div_const (gravity R ^ 2)
    have hn : gravity R ^ 2 ≠ 0 := pow_ne_zero 2 hκ.ne'
    rw [div_self hn] at hh
    exact hh
  have hu : Tendsto (fun r => (lapse R r : ℂ) * U r) (𝓝[>] R) (𝓝 (kernel R z)) := by
    have ht := hh.ofReal.mul_const (kernel R z)
    rw [Complex.ofReal_one, one_mul] at ht
    refine ht.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hp := properDistance_pos R r hR hr
    dsimp only [U, kernel]
    rw [PremiseLinks.rescale 1 _ _ (inv_ne_zero hp.ne') hκ.ne']
    push_cast
    ring
  simpa only [mul_sub, sub_add_cancel, zero_add] using he.add hu

end
end Theory.KillingStrip
