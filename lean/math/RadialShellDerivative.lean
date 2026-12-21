import math.RadialShellStep

/-!
# Differentiating in time at fixed mass

A smaller positive time supplies the common integrable majorant
for a whole neighborhood of the chosen time.
-/
namespace Theory.RadialShell
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology Real

variable {μ : Measure ℝ} {F : ℝ → ℝ} {n k : ℕ} {m E s t a : ℝ}

theorem time_diff (n : ℕ) (m t E : ℝ) :
    HasDerivAt (fun s => weight n s m E) (-(E*weight n t m E)) t := by
  refine (((hasDerivAt_id' t).neg.mul_const E).exp.const_mul
    (momentum m E ^ (2*n+1))).congr_deriv ?_
  simp only [weight,Pi.neg_apply]
  ring

theorem kernel_diff (n : ℕ) (p : 0 < t) (h : 0 ≤ m) :
    HasDerivAt (fun s => kernel n s m)
      (-t/(2*(n:ℝ)+3)*kernel (n+1) t m) t := by
  have u := half_pos p
  have y := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=fun s E => weight n s m E) (F':=fun s E => -(E*weight n s m E))
    (Ioi_mem_nhds (half_lt_self p))
    (Eventually.of_forall fun s => by unfold weight momentum; fun_prop)
    (finite n p h) (first_finite n p h).neg.aestronglyMeasurable
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with E a
      have q := h.trans (mem_Ioi.mp a).le
      intro s k
      rw [norm_neg,Real.norm_of_nonneg (mul_nonneg q (weight_nonneg _ _ _ _))]
      exact mul_le_mul_of_nonneg_left (weight_anti n m (mem_Ioi.mp k).le q) q)
    (first_finite n u h) (ae_of_all _ fun E s _ => time_diff _ _ _ _)
  refine y.2.congr_deriv ?_
  rw [integral_neg,neg_div,neg_mul,neg_inj,div_mul_eq_mul_div,eq_div_iff (by positivity),mul_comm]
  exact step n p h

end
end Theory.RadialShell
