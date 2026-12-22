import math.BMNBESIncreasing
import physics.BMNBESSeries
import physics.BMNBESSign

/-!
# The leading phase weight increases strictly at every positive coupling
-/
namespace Theory.PlaneWave.BES
noncomputable section
set_option autoImplicit false

open Real Filter Topology Set

theorem moment_pos {f : ℝ → ℝ} (hc : Continuous f)
    (hf : StrictAntiOn (fun z => f z / z) (Ioi 0)) : 0 < moment 1 0 f := by
  let F (p : ℝ × ℝ) := harmonicS 1 p.1 * harmonicS 0 p.2 * f (gap p)
  have c : Continuous F := integrand_cont 1 0 hc
  let g (y : ℝ) := mean π fun x => F (x,y)
  have m : Continuous g := slices (F := fun p => F (p.2,p.1)) (c.comp continuous_swap)
  have k (y : ℝ) : g y = sin y * mean π (fun x => harmonicS 1 x * f (4*sin y*sin x)) := by
    rw [← mean_mul]
    unfold g
    congr 1
    funext x
    simp only [F,odd_start,gap]
    rw [show 4*sin x*sin y = 4*sin y*sin x by ring]
    ring
  have p (y : ℝ) (hy : 0 < sin y) : 0 < g y := by
    rw [k]
    exact mul_pos hy (positive_slice hc hf (by positivity))
  change 0 < square π F
  rw [square_swap pi_pos.le c]
  change 0 < mean π g
  apply div_pos _ pi_pos
  apply intervalIntegral.integral_pos pi_pos m.continuousOn
  · intro y hy
    rcases (sin_nonneg_of_mem_Icc (Ioc_subset_Icc_self hy)).eq_or_lt with a|a
    · rw [k,← a,zero_mul]
    exact (p y a).le
  exact ⟨π/2,⟨by positivity,by linarith [pi_pos]⟩,p _ (by simp)⟩

theorem curve_strict : StrictMonoOn curve (Ioi 0) := by
  intro h hh k hk e
  have t := moment_pos (f := fun z => k⁻¹*kernel (k*z)-h⁻¹*kernel (h*z))
    ((continuous_const.mul (kernel_cont.comp (continuous_const.mul continuous_id))).sub
      (continuous_const.mul (kernel_cont.comp (continuous_const.mul continuous_id))))
    (increment hh e)
  have c (b : ℝ) : Continuous (fun z => b⁻¹*kernel (b*z)) :=
    continuous_const.mul (kernel_cont.comp (continuous_const.mul continuous_id))
  rw [moment_sub 1 0 (c k) (c h),moment_mul _ _ k⁻¹ (fun z => kernel (k*z)),
    moment_mul _ _ h⁻¹ (fun z => kernel (h*z)),← coeff_kernel (by decide),
    ← coeff_kernel (by decide)] at t
  change 2*(coeff h 1 0/h) < 2*(coeff k 1 0/k)
  rw [div_eq_inv_mul,div_eq_inv_mul]
  exact mul_lt_mul_of_pos_left (sub_pos.mp t) (by norm_num)

end
end Theory.PlaneWave.BES
