import math.RadialShellBounds

/-!
# Integrability in energy and in invariant mass

The same positive-time scalar law controls arbitrarily many powers
of energy and all dimension steps.
-/
namespace Theory.RadialShell
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology Real

variable {μ : Measure ℝ} {F : ℝ → ℝ} {n k : ℕ} {m E s t a : ℝ}

theorem finite_power (k n : ℕ) (p : 0 < t) (h : 0 ≤ m) :
    IntegrableOn (fun E => E^k * weight n t m E) (Ioi m) := by
  refine ((MassUV.at_positive_time h (half_pos p)).const_mul
    (((k+2*n).factorial:ℝ)/(t-t/2)^(k+2*n))).mono'
      (by unfold weight momentum; fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with E w
  have q := h.trans (mem_Ioi.mp w).le
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (weight_nonneg _ _ _ _))]
  exact majorant _ _ (half_lt_self p) q m

theorem finite (n : ℕ) (p : 0 < t) (h : 0 ≤ m) :
    IntegrableOn (weight n t m) (Ioi m) := by
  simpa only [pow_zero,one_mul] using finite_power 0 n p h

theorem first_finite (n : ℕ) (p : 0 < t) (h : 0 ≤ m) :
    IntegrableOn (fun E => E*weight n t m E) (Ioi m) := by
  simpa only [pow_one] using finite_power 1 n p h

theorem kernel_measurable (n : ℕ) (t : ℝ) : StronglyMeasurable (kernel n t) := by
  let f (z : ℝ × ℝ) := weight n t z.1 z.2
  let U := {z : ℝ × ℝ | z.1 < z.2}
  have v : MeasurableSet U := measurableSet_lt measurable_fst measurable_snd
  have c : Continuous f := by unfold f weight momentum; fun_prop
  have b := (c.stronglyMeasurable.indicator v).integral_prod_right' (ν:=volume)
  convert b using 1
  funext m
  rw [kernel,← integral_indicator measurableSet_Ioi]
  rfl

theorem kernel_bound (n : ℕ) (p : 0 < t) (h : 0 ≤ m) :
    kernel n t m ≤ ((2*n).factorial:ℝ)/(t-t/2)^(2*n) * MassProfile.kernel (t/2) m := by
  rw [MassProfile.kernel,← integral_const_mul]
  refine integral_mono_ae (finite _ p h)
    ((MassUV.at_positive_time h (half_pos p)).const_mul _) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with E w
  simpa only [Nat.zero_add,pow_zero,one_mul] using
    majorant 0 n (half_lt_self p) (h.trans (mem_Ioi.mp w).le) m

theorem kernel_finite (d : MassUV.Law F μ) (n : ℕ) (p : 0 < t) :
    Integrable (kernel n t) μ := by
  refine ((d.integrable _ (half_pos p)).const_mul
    (((2*n).factorial:ℝ)/(t-t/2)^(2*n))).mono' (kernel_measurable _ _).aestronglyMeasurable ?_
  filter_upwards [MassLaplace.supported.mp d.support] with m h
  rw [Real.norm_of_nonneg (kernel_nonneg _ _ _)]
  exact kernel_bound n p h

theorem kernel_anti (n : ℕ) (h : 0 ≤ m) (p : 0 < s) (b : s ≤ t) :
    kernel n t m ≤ kernel n s m := by
  refine integral_mono_ae (finite _ (p.trans_le b) h) (finite _ p h) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with E q
  exact weight_anti _ _ b (h.trans (mem_Ioi.mp q).le)

end
end Theory.RadialShell
