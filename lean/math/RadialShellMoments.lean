import math.RadialShellFinite

/-!
# Absolute moments of the invariant mass at positive time

Every power of mass is bounded by the corresponding power of
energy inside the shell integral.
-/
namespace Theory.RadialShell
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology Real

variable {μ : Measure ℝ} {F : ℝ → ℝ} {n k : ℕ} {m E s t a : ℝ}

def moment (μ : Measure ℝ) (k n : ℕ) (t : ℝ) := ∫ m, m^k*kernel n t m ∂μ

theorem moment_zero (μ : Measure ℝ) (n : ℕ) : moment μ 0 n = total μ n := by
  funext t
  simp [moment,total]

theorem moment_bound (k n : ℕ) (p : 0 < t) (h : 0 ≤ m) :
    m^k * kernel n t m ≤ ((k+2*n).factorial:ℝ)/(t-t/2)^(k+2*n) * MassProfile.kernel (t/2) m := by
  rw [kernel,MassProfile.kernel,← integral_const_mul,← integral_const_mul]
  refine integral_mono_ae ((finite _ p h).const_mul _)
    ((MassUV.at_positive_time h (half_pos p)).const_mul _) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with E w
  have b := (mem_Ioi.mp w).le
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h b k) (weight_nonneg n t m E)).trans
    (majorant _ _ (half_lt_self p) (h.trans b) m)

theorem moment_finite (d : MassUV.Law F μ) (k n : ℕ) (p : 0 < t) :
    Integrable (fun m => m^k*kernel n t m) μ := by
  have w : StronglyMeasurable (fun m => m^k*kernel n t m) :=
    (continuous_id'.pow k).stronglyMeasurable.mul (kernel_measurable _ _)
  refine ((d.integrable _ (half_pos p)).const_mul
    (((k+2*n).factorial:ℝ)/(t-t/2)^(k+2*n))).mono' w.aestronglyMeasurable ?_
  filter_upwards [MassLaplace.supported.mp d.support] with m h
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg h k) (kernel_nonneg _ _ _))]
  exact moment_bound _ _ p h

end
end Theory.RadialShell
