import math.RadialShellMoments
import math.RadialShellDerivative

/-!
# Radial differentiation of a positive superposition

Differentiation raises the dimension index. It leaves the invariant
mass measure, including any mass at zero, unchanged.
-/
namespace Theory.RadialShell
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology Real

variable {μ : Measure ℝ} {F : ℝ → ℝ} {n k : ℕ} {m E s t a : ℝ}

theorem moment_diff (d : MassUV.Law F μ) (k n : ℕ) (p : 0 < t) :
    HasDerivAt (moment μ k n) (-t/(2*(n:ℝ)+3)*moment μ k (n+1) t) t := by
  let w := 2*(n:ℝ)+3
  have h : 0 < w := by unfold w; positivity
  have i := moment_finite d k n p
  have u := half_pos p
  have v := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=fun s m => m^k * kernel n s m)
    (F':=fun s m => -s/w * (m^k * kernel (n+1) s m))
    (Ioo_mem_nhds (half_lt_self p) (lt_add_one t))
    (by filter_upwards [lt_mem_nhds p] with s q using
          (moment_finite d k n q).aestronglyMeasurable)
    i ((moment_finite d k (n+1) p).const_mul (-t/w)).aestronglyMeasurable
    (by
      filter_upwards [MassLaplace.supported.mp d.support] with m a
      intro s b
      have r := u.trans b.1
      have g := mul_nonneg (pow_nonneg a k) (kernel_nonneg (n+1) s m)
      rw [neg_div,neg_mul,norm_neg,Real.norm_of_nonneg (mul_nonneg (by positivity) g)]
      exact mul_le_mul (div_le_div_of_nonneg_right b.2.le h.le)
        (mul_le_mul_of_nonneg_left (kernel_anti _ a u b.1.le) (by positivity)) g (by positivity))
    ((moment_finite d k (n+1) u).const_mul ((t+1)/w)) (by
      filter_upwards [MassLaplace.supported.mp d.support] with m a
      intro s b
      exact ((kernel_diff n (u.trans b.1) a).const_mul (m^k)).congr_deriv
        (mul_left_comm _ _ _))
  exact v.2.congr_deriv (integral_const_mul _ _)

theorem total_diff (d : MassUV.Law F μ) (n : ℕ) (p : 0 < t) :
    HasDerivAt (total μ n) (-t/(2*(n:ℝ)+3)*total μ (n+1) t) t := by
  simpa only [moment_zero] using moment_diff d 0 n p

theorem total_zero (d : MassUV.Law F μ) (p : 0 < t) :
    total μ 0 t = F t := by rw [total,zero_kernel,← d.value _ p]

end
end Theory.RadialShell
